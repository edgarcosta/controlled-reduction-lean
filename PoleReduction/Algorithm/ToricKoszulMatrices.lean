import PoleReduction.Algorithm.LaurentCoefficientMatrices

/-!
# Supported toric Koszul matrices

The equation and its logarithmic derivatives act on the finite Newton windows.
Exterior faces index the higher terms, with the equation first in the generator order.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open Projective.Toric Projective.ToricChart Matrix
open scoped BigOperators

variable {C : CoefficientInput} (I : ToricInput C)

/-- Put the equation first, followed by derivatives, keeping monomials last. -/
def toricGeneratorColumnIndex (k : Nat) :
    (Option (Fin I.N) × Fin (laurentMonomials I (k - 1)).length) ≃
      Fin ((I.N + 1) * (laurentMonomials I (k - 1)).length) :=
  (Equiv.prodCongr (finSuccEquiv I.N).symm (Equiv.refl _)).trans finProdFinEquiv

def toricRelationMatrix {R : Type} [CommRing R]
    (f : AddMonoidAlgebra R (Fin I.N -> Int)) (k : Nat) :=
  (laurentGeneratorMatrix I f k).submatrix id (toricGeneratorColumnIndex I k).symm

theorem toricRelationMatrix_apply {R : Type} [CommRing R]
    (f : AddMonoidAlgebra R (Fin I.N -> Int))
    (hf : SupportedIn (newtonPolytope I.equation) 1 f) (k : Nat) (hk : 1 <= k)
    (c : Fin ((I.N + 1) * (laurentMonomials I (k - 1)).length) -> R) :
    (supportedSynthesis I R k ((toricRelationMatrix I f k).mulVec c)).val =
      laurentGeneratorNumerator I f k (fun j => c (toricGeneratorColumnIndex I k j)) := by
  have he : (toricRelationMatrix I f k).mulVec c =
      (laurentGeneratorMatrix I f k).mulVec
        (fun j => c (toricGeneratorColumnIndex I k j)) := by
    ext row
    exact Fintype.sum_equiv (toricGeneratorColumnIndex I k).symm _ _
      (fun j => by simp [toricRelationMatrix])
  rw [he]
  exact laurentGeneratorMatrix_spec I f hf k hk _

theorem toricRelationMatrix_map {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) (f : AddMonoidAlgebra R (Fin I.N -> Int)) (k : Nat) :
    toricRelationMatrix I (AddMonoidAlgebra.mapRingHom _ phi f) k =
      (toricRelationMatrix I f k).map phi := by
  unfold toricRelationMatrix
  rw [laurentGeneratorMatrix_map]
  rfl

/-- Exterior faces carry the supported coefficients of each Koszul term.
The first two terms retain the existing numerator and relation coordinates. -/
abbrev ToricKoszulIndex (k : Nat) : Nat -> Type
  | 0 => Fin (laurentMonomials I k).length
  | 1 => Fin ((I.N + 1) * (laurentMonomials I (k - 1)).length)
  | q + 2 => {s : Finset (Fin (I.N + 1)) // s.card = q + 2 ∧ q + 2 <= k} ×
      Fin (laurentMonomials I (k - (q + 2))).length

instance toricKoszulIndexFintype (k : Nat) : (q : Nat) -> Fintype (ToricKoszulIndex I k q)
  | 0 => inferInstanceAs (Fintype (Fin _))
  | 1 => inferInstanceAs (Fintype (Fin _))
  | _ + 2 => inferInstanceAs (Fintype (_ × _))

/-- The supported Koszul maps multiply by f and its logarithmic derivatives.
The exterior sign counts the preceding generators in the fixed block order. -/
def toricKoszulDifferential {R : Type} [CommRing R]
    (f : AddMonoidAlgebra R (Fin I.N -> Int)) (k : Nat) :
    (q : Nat) -> Matrix (ToricKoszulIndex I k q) (ToricKoszulIndex I k (q + 1)) R
  | 0 => toricRelationMatrix I f k
  | 1 => fun row col =>
      let r := (toricGeneratorColumnIndex I k).symm row
      ∑ i ∈ col.1.val, if col.1.val.erase i = {(finSuccEquiv I.N).symm r.1} then
        (-1 : R) ^ (col.1.val.filter (· < i)).card *
          (AddMonoidAlgebra.single ((laurentMonomials I (k - 2)).get col.2) 1 *
            laurentGenerator I f k (finSuccEquiv I.N i)).coeff
              ((laurentMonomials I (k - 1)).get r.2)
        else 0
  | q + 2 => fun row col =>
      ∑ i ∈ col.1.val, if col.1.val.erase i = row.1.val then
        (-1 : R) ^ (col.1.val.filter (· < i)).card *
          (AddMonoidAlgebra.single ((laurentMonomials I (k - (q + 3))).get col.2) 1 *
            laurentGenerator I f k (finSuccEquiv I.N i)).coeff
              ((laurentMonomials I (k - (q + 2))).get row.2)
        else 0

/-- The Kouchnirenko-Batyrev theorem for a face-nondegenerate field equation with
the prescribed normal Newton polytope: positive supported Koszul terms are exact.
Paper Section 7.2 cites Costa-Harvey-Kedlaya, Section 3 (2019), and
Batyrev, Duke Math. J. 69 (1993), 349-409. -/
def ToricKoszulExactness {K : Type} [Field K]
    (f : AddMonoidAlgebra K (Fin I.N -> Int)) : Prop :=
  ∀ k : Nat, 2 <= k -> k <= I.N + 1 -> ∀ q : Nat,
    Function.Exact (toricKoszulDifferential I f k (q + 1)).mulVecLin
      (toricKoszulDifferential I f k q).mulVecLin

end Projective.VerifiedAlgorithm
