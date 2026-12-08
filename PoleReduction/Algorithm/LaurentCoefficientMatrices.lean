import PoleReduction.Algorithm.LaurentEnumeration
import PoleReduction.Algorithm.TruncatedCoefficients
import PoleReduction.Toric.ToricPoleBound
import Mathlib.Data.Matrix.Mul

/-!
# Supported Laurent generator matrices

The ordered Newton coordinates give the columns of multiplication by the
Laurent equation and its logarithmic derivatives. At degree one, derivative
columns are zero: the quotient there is `P_1/Rf`.
-/

noncomputable section

open Projective.Toric Projective.ToricChart
open scoped BigOperators

namespace Projective.VerifiedAlgorithm

variable {C : CoefficientInput} (I : ToricInput C)
variable {R S : Type} [CommRing R] [CommRing S]

/-- The chart derivative is the derivative used in the actual Laurent presentation. -/
theorem logDeriv_eq_logarithmicDerivative {n : Nat} (i : Fin (n + 1))
    (f : AddMonoidAlgebra R (Fin (n + 1) -> Int)) :
    logDeriv i f = logarithmicDerivative i f := rfl

private theorem logDeriv_supported {m : Nat}
    {f : AddMonoidAlgebra R (Fin I.N -> Int)}
    (hf : SupportedIn (newtonPolytope I.equation) m f) (i : Fin I.N) :
    SupportedIn (newtonPolytope I.equation) m (logDeriv i f) := by
  intro u hu
  apply hf u
  by_contra h
  have hz : f.coeff u = 0 := Finsupp.notMem_support_iff.mp h
  have he : (logDeriv i f).coeff u = 0 := by
    simp [logDeriv, CHKToricRow.weighted, hz]
  exact (Finsupp.mem_support_iff.mp hu) he

/-- The first block uses the equation; higher degrees also use its logarithmic derivatives. -/
def laurentGenerator (f : AddMonoidAlgebra R (Fin I.N -> Int)) (k : Nat) :
    Option (Fin I.N) -> AddMonoidAlgebra R (Fin I.N -> Int)
  | none => f
  | some i => if k = 1 then 0 else logDeriv i f

/-- Each column multiplies an enumerated monomial by its displayed generator. -/
def laurentGeneratorMatrix (f : AddMonoidAlgebra R (Fin I.N -> Int)) (k : Nat) :
    Matrix (Fin (laurentMonomials I k).length)
      (Option (Fin I.N) × Fin (laurentMonomials I (k - 1)).length) R :=
  fun row col =>
    (AddMonoidAlgebra.single ((laurentMonomials I (k - 1)).get col.2) 1 *
      laurentGenerator I f k col.1).coeff ((laurentMonomials I k).get row)

/-- This is the actual Laurent numerator represented by the block array. -/
def laurentGeneratorNumerator (f : AddMonoidAlgebra R (Fin I.N -> Int)) (k : Nat)
    (c : Option (Fin I.N) × Fin (laurentMonomials I (k - 1)).length -> R) :
    AddMonoidAlgebra R (Fin I.N -> Int) :=
  f * (supportedSynthesis I R (k - 1) (fun j => c (none, j))).val +
    if k = 1 then 0 else ∑ i,
      (supportedSynthesis I R (k - 1) (fun j => c (some i, j))).val * logDeriv i f

private theorem laurentGeneratorNumerator_sum
    (f : AddMonoidAlgebra R (Fin I.N -> Int)) (k : Nat)
    (c : Option (Fin I.N) × Fin (laurentMonomials I (k - 1)).length -> R) :
    laurentGeneratorNumerator I f k c =
      ∑ b, (supportedSynthesis I R (k - 1) (fun j => c (b, j))).val *
        laurentGenerator I f k b := by
  classical
  by_cases hk : k = 1 <;>
    simp [laurentGeneratorNumerator, laurentGenerator, Fintype.sum_option, hk, mul_comm]

theorem laurentGeneratorNumerator_supported
    (f : AddMonoidAlgebra R (Fin I.N -> Int))
    (hf : SupportedIn (newtonPolytope I.equation) 1 f) (k : Nat) (hk : 1 <= k)
    (c : Option (Fin I.N) × Fin (laurentMonomials I (k - 1)).length -> R) :
    SupportedIn (newtonPolytope I.equation) k (laurentGeneratorNumerator I f k c) := by
  classical
  rw [laurentGeneratorNumerator_sum]
  change Membership.mem (supportedNumeratorSpace I R k)
    (∑ b, (supportedSynthesis I R (k - 1) (fun j => c (b, j))).val *
      laurentGenerator I f k b)
  apply Submodule.sum_mem
  intro b _
  have hb : SupportedIn (newtonPolytope I.equation) 1 (laurentGenerator I f k b) := by
    cases b with
    | none => exact hf
    | some i =>
      by_cases h : k = 1
      · simp only [laurentGenerator, h, ite_true]
        exact (supportedNumeratorSpace I R 1).zero_mem
      · simp only [laurentGenerator, h, ite_false]
        exact logDeriv_supported I hf i
  have h := supportedIn_mul (Delta := newtonPolytope I.equation)
    (f := (supportedSynthesis I R (k - 1) (fun j => c (b, j))).val) (g := laurentGenerator I f k b)
    (convex_convexHull Real _) (supportedSynthesis I R (k - 1) (fun j => c (b, j))).property hb
  exact (mem_supportedNumeratorSpace I R k _).mpr (by
    simpa only [Nat.sub_add_cancel hk] using h)

private theorem laurentGeneratorMatrix_coeff
    (f : AddMonoidAlgebra R (Fin I.N -> Int)) (k : Nat)
    (c : Option (Fin I.N) × Fin (laurentMonomials I (k - 1)).length -> R)
    (row : Fin (laurentMonomials I k).length) :
    (laurentGeneratorMatrix I f k).mulVec c row =
      (laurentGeneratorNumerator I f k c).coeff ((laurentMonomials I k).get row) := by
  classical
  rw [laurentGeneratorNumerator_sum]
  simp only [laurentGeneratorMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    supportedSynthesis, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro j _
  rw [show AddMonoidAlgebra.single ((laurentMonomials I (k - 1)).get j) (c (b, j)) =
    c (b, j) • AddMonoidAlgebra.single ((laurentMonomials I (k - 1)).get j) (1 : R) by
      simp]
  simp [mul_comm]

/-- Matrix multiplication gives the full splitting numerator, with its degree-one exception. -/
theorem laurentGeneratorMatrix_spec (f : AddMonoidAlgebra R (Fin I.N -> Int))
    (hf : SupportedIn (newtonPolytope I.equation) 1 f) (k : Nat) (hk : 1 <= k)
    (c : Option (Fin I.N) × Fin (laurentMonomials I (k - 1)).length -> R) :
    (supportedSynthesis I R k ((laurentGeneratorMatrix I f k).mulVec c)).val =
      f * (supportedSynthesis I R (k - 1) (fun j => c (none, j))).val +
        if k = 1 then 0 else ∑ i,
          (supportedSynthesis I R (k - 1) (fun j => c (some i, j))).val * logDeriv i f := by
  let g : supportedNumeratorSpace I R k :=
    ⟨laurentGeneratorNumerator I f k c, laurentGeneratorNumerator_supported I f hf k hk c⟩
  have he : (laurentGeneratorMatrix I f k).mulVec c =
      (supportedCoordinates I R k).symm g := by
    funext row
    exact laurentGeneratorMatrix_coeff I f k c row
  rw [he]
  exact congrArg Subtype.val ((supportedCoordinates I R k).apply_symm_apply g)

/-- At degree one, the derivative blocks contribute zero. -/
theorem laurentGeneratorMatrix_degree_one (f : AddMonoidAlgebra R (Fin I.N -> Int))
    (hf : SupportedIn (newtonPolytope I.equation) 1 f)
    (c : Option (Fin I.N) × Fin (laurentMonomials I 0).length -> R) :
    (supportedSynthesis I R 1 ((laurentGeneratorMatrix I f 1).mulVec c)).val =
      f * (supportedSynthesis I R 0 (fun j => c (none, j))).val := by
  simpa using laurentGeneratorMatrix_spec I f hf 1 (by decide) c

theorem laurentGeneratorMatrix_higher_degree
    (f : AddMonoidAlgebra R (Fin I.N -> Int))
    (hf : SupportedIn (newtonPolytope I.equation) 1 f) (k : Nat) (hk : 2 <= k)
    (c : Option (Fin I.N) × Fin (laurentMonomials I (k - 1)).length -> R) :
    (supportedSynthesis I R k ((laurentGeneratorMatrix I f k).mulVec c)).val =
      f * (supportedSynthesis I R (k - 1) (fun j => c (none, j))).val + ∑ i,
        (supportedSynthesis I R (k - 1) (fun j => c (some i, j))).val * logDeriv i f := by
  simpa only [ite_eq_right (show k ≠ 1 by omega)] using
    laurentGeneratorMatrix_spec I f hf k (by omega) c

private theorem logDeriv_map (phi : RingHom R S)
    (f : AddMonoidAlgebra R (Fin I.N -> Int)) (i : Fin I.N) :
    logDeriv i (AddMonoidAlgebra.mapRingHom _ phi f) =
      AddMonoidAlgebra.mapRingHom _ phi (logDeriv i f) := by
  ext u
  simp [logDeriv, CHKToricRow.weighted]

theorem laurentGeneratorMatrix_map (phi : RingHom R S)
    (f : AddMonoidAlgebra R (Fin I.N -> Int)) (k : Nat) :
    laurentGeneratorMatrix I (AddMonoidAlgebra.mapRingHom _ phi f) k =
      (laurentGeneratorMatrix I f k).map phi := by
  have hb (b : Option (Fin I.N)) :
      laurentGenerator I (AddMonoidAlgebra.mapRingHom _ phi f) k b =
        AddMonoidAlgebra.mapRingHom _ phi (laurentGenerator I f k b) := by
    cases b with
    | none => rfl
    | some i =>
      by_cases h : k = 1 <;> simp [laurentGenerator, h, logDeriv_map]
  ext row col
  simp only [laurentGeneratorMatrix, hb, Matrix.map_apply]
  rw [← AddMonoidAlgebra.coeff_mapRingHom, map_mul, AddMonoidAlgebra.mapRingHom_single,
    map_one]

private theorem supported_map (phi : RingHom R S)
    (f : AddMonoidAlgebra R (Fin I.N -> Int)) {k : Nat}
    (hf : SupportedIn (newtonPolytope I.equation) k f) :
    SupportedIn (newtonPolytope I.equation) k
      (AddMonoidAlgebra.mapRingHom _ phi f) := by
  intro u hu
  apply hf u
  rw [Finsupp.mem_support_iff] at hu ⊢
  exact fun hz => hu (by simp [hz])

theorem laurentGeneratorMatrix_mulVec_map (phi : RingHom R S)
    (f : AddMonoidAlgebra R (Fin I.N -> Int)) (k : Nat)
    (c : Option (Fin I.N) × Fin (laurentMonomials I (k - 1)).length -> R) :
    (laurentGeneratorMatrix I (AddMonoidAlgebra.mapRingHom _ phi f) k).mulVec (phi ∘ c) =
      phi ∘ (laurentGeneratorMatrix I f k).mulVec c := by
  rw [laurentGeneratorMatrix_map]
  funext row
  exact (RingHom.map_mulVec phi _ c row).symm

/-- Coefficient truncation commutes with the matrix and retains its Newton window. -/
theorem laurentGeneratorMatrix_truncate (phi : RingHom R S)
    (f : AddMonoidAlgebra R (Fin I.N -> Int))
    (hf : SupportedIn (newtonPolytope I.equation) 1 f) (k : Nat) (hk : 1 <= k) :
    laurentGeneratorMatrix I (AddMonoidAlgebra.mapRingHom _ phi f) k =
        (laurentGeneratorMatrix I f k).map phi ∧
      ∀ c : Option (Fin I.N) × Fin (laurentMonomials I (k - 1)).length -> S,
        SupportedIn (newtonPolytope I.equation) k
          (laurentGeneratorNumerator I (AddMonoidAlgebra.mapRingHom _ phi f) k c) :=
  ⟨laurentGeneratorMatrix_map I phi f k,
    laurentGeneratorNumerator_supported I _ (supported_map I phi f hf) k hk⟩

theorem laurentGeneratorMatrix_witt_truncate (j : Nat)
    (f : AddMonoidAlgebra (WittVector C.p C.k) (Fin I.N -> Int)) (k : Nat) :
    laurentGeneratorMatrix I (AddMonoidAlgebra.mapRingHom _ (WittVector.truncate j) f) k =
      (laurentGeneratorMatrix I f k).map (WittVector.truncate j) :=
  laurentGeneratorMatrix_map I _ f k

theorem laurentGeneratorMatrix_transition {j M : Nat} (h : j <= M)
    (f : AddMonoidAlgebra (A C M) (Fin I.N -> Int)) (k : Nat) :
    laurentGeneratorMatrix I (AddMonoidAlgebra.mapRingHom _
      (TruncatedWittVector.truncate h) f) k =
      (laurentGeneratorMatrix I f k).map (TruncatedWittVector.truncate h) :=
  laurentGeneratorMatrix_map I _ f k

end Projective.VerifiedAlgorithm
