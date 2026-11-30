import PoleReduction.Arithmetic.CountedRing
import PoleReduction.DifferentialForms.ControlledProjectiveReduction
import PoleReduction.DifferentialForms.GradedMonomialBasis
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace Projective.OperationCount
open Projective.DifferentialForms Projective.Koszul

variable {R : Type*} [CommRing R] {n d D : ℕ}

abbrev ControlledSpace (R : Type*) [CommRing R] (n d : ℕ) :=
  coefficientSpace R (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ)

def controlledEnd {f : MvPolynomial (Fin (n + 2)) R}
    {T : Finset (Fin (n + 2))} (s : ControlledSplitting f d T D)
    (v : Fin (n + 2) →₀ ℕ) (hv : v.degree + T.card = d)
    (hD : (n + 1) * (d - 1) + v.degree = D) (c : Fin (n + 2) → R) :
    ControlledSpace R n d →ₗ[R] ControlledSpace R n d :=
  (controlledMatrix s v hD c).codRestrict _
    (controlledMatrix_homogeneous R s v hv hD c)

theorem degreeMonomials_card (n q : ℕ) :
    Nat.card (degreeMonomials (Fin (n + 2)) (q : ℤ)) =
      (q + n + 1).choose (n + 1) := by
  classical
  let e : degreeMonomials (Fin (n + 2)) (q : ℤ) ≃
      {u : Fin (n + 2) →₀ ℕ // u.sum (fun _ => id) = q} :=
    Equiv.subtypeEquivRight fun u => by
      rw [weight_one_int, Nat.cast_inj, Finsupp.degree_eq_sum]
      simp [Finsupp.sum_fintype]
  rw [Nat.card_congr e, ← Nat.card_congr (Sym.equivNatSum (Fin (n + 2)) q),
    Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]
  have h : n + 2 + q - 1 = q + n + 1 := by omega
  rw [h, ← Nat.choose_symm (show q ≤ q + n + 1 by omega)]
  congr 1
  omega

theorem controlled_basis_size [Nontrivial R] {slen : ℕ} (hd : 0 < d)
    (b : Module.Basis (Fin slen) R (ControlledSpace R n d)) :
    slen = ((n + 1) * d).choose (n + 1) := by
  have h := (Module.finrank_eq_nat_card_basis b).symm.trans
    (Module.finrank_eq_nat_card_basis
      (homogeneousMonomialBasis R (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ)))
  rw [Nat.card_fin, degreeMonomials_card] at h
  have he : (n + 1) * (d - 1) + n + 1 = (n + 1) * d := by
    have := Nat.sub_add_cancel hd
    nlinarith
  simpa only [he] using h

theorem controlledEnd_affine_line {f : MvPolynomial (Fin (n + 2)) R}
    {T : Finset (Fin (n + 2))} (s : ControlledSplitting f d T D)
    (v : Fin (n + 2) →₀ ℕ) (hv : v.degree + T.card = d)
    (hD : (n + 1) * (d - 1) + v.degree = D)
    (c w : Fin (n + 2) → R) (x : R) :
    controlledEnd s v hv hD (fun i => c i + x * w i) =
      controlledEnd s v hv hD c + x •
        (controlledEnd s v hv hD w - controlledEnd s v hv hD 0) := by
  have hline : controlledMatrix s v hD (fun i => c i + x * w i) =
      controlledMatrix s v hD c +
        x • (controlledMatrix s v hD w - controlledMatrix s v hD 0) := by
    rw [controlledMatrix_affine R s v hD (fun i => c i + x * w i),
      controlledMatrix_affine R s v hD c, controlledMatrix_affine R s v hD w]
    simp only [add_sub_cancel_left, add_smul, mul_smul, Finset.sum_add_distrib,
      Finset.smul_sum]
    abel
  ext g : 1
  apply Subtype.ext
  exact LinearMap.congr_fun hline g

theorem counted_controlled_step {f : MvPolynomial (Fin (n + 2)) R}
    {T : Finset (Fin (n + 2))} (s : ControlledSplitting f d T D)
    (v : Fin (n + 2) →₀ ℕ) (hv : v.degree + T.card = d)
    (hD : (n + 1) * (d - 1) + v.degree = D) {slen : ℕ}
    (b : Module.Basis (Fin slen) R (ControlledSpace R n d))
    (c w : Fin (n + 2) → R) (x : R) (g : ControlledSpace R n d) :
    let A := LinearMap.toMatrix b b (controlledEnd s v hv hD c)
    let B := LinearMap.toMatrix b b
      (controlledEnd s v hv hD w - controlledEnd s v hv hD 0)
    (affineStep A B x (fun i => b.repr g i)).value =
      (fun i => b.repr (controlledEnd s v hv hD (fun j => c j + x * w j) g) i) ∧
    (affineStep A B x (fun i => b.repr g i)).cost = 4 * slen ^ 2 := by
  dsimp only
  refine ⟨?_, affineStep_cost _ _ _ _⟩
  rw [affineStep_value, controlledEnd_affine_line]
  simpa only [map_add, map_smul] using LinearMap.toMatrix_mulVec_repr b b
    (controlledEnd s v hv hD c +
      x • (controlledEnd s v hv hD w - controlledEnd s v hv hD 0)) g

theorem counted_controlled_step_cost [Nontrivial R]
    {f : MvPolynomial (Fin (n + 2)) R} {T : Finset (Fin (n + 2))}
    (s : ControlledSplitting f d T D) (hd : 0 < d)
    (v : Fin (n + 2) →₀ ℕ) (hv : v.degree + T.card = d)
    (hD : (n + 1) * (d - 1) + v.degree = D) {slen : ℕ}
    (b : Module.Basis (Fin slen) R (ControlledSpace R n d))
    (c w : Fin (n + 2) → R) (x : R) (g : ControlledSpace R n d) :
    (affineStep (LinearMap.toMatrix b b (controlledEnd s v hv hD c))
      (LinearMap.toMatrix b b (controlledEnd s v hv hD w - controlledEnd s v hv hD 0))
      x (fun i => b.repr g i)).cost =
        4 * (((n + 1) * d).choose (n + 1)) ^ 2 := by
  rw [affineStep_cost, controlled_basis_size hd b]

end Projective.OperationCount
