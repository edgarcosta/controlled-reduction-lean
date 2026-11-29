import PoleReduction.DifferentialForms.KaehlerPoleReduction
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-! # Contraction and the exactness condition for Euler reduction

Contraction is defined on the actual exterior powers. The final lemma proves
the precise weight-zero condition under which contraction preserves the
particular exact forms needed for homogeneous pole reduction.
-/

noncomputable section
open scoped BigOperators
open KaehlerDifferential

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- Interior multiplication by a linear functional on the differential module. -/
def contraction (e : Ω[A⁄R] →ₗ[A] A) (n : ℕ) :
    Forms R A (n + 1) →ₗ[A] Forms R A n :=
  exteriorPower.alternatingMapLinearEquiv
    (AlternatingMap.alternatizeUncurryFin (e.smulRight (exteriorPower.ιMulti A n)))

theorem contraction_ιMulti (e : Ω[A⁄R] →ₗ[A] A) {n : ℕ}
    (v : Fin (n + 1) → Ω[A⁄R]) :
    contraction R A e n (exteriorPower.ιMulti A (n + 1) v) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
        (e (v i) • exteriorPower.ιMulti A n (i.removeNth v)) := by
  simp [contraction, AlternatingMap.alternatizeUncurryFin_apply]

/-- Interior multiplication squares to zero over every commutative ring. -/
theorem contraction_contraction (e : Ω[A⁄R] →ₗ[A] A) (n : ℕ)
    (w : Forms R A (n + 2)) :
    contraction R A e n (contraction R A e (n + 1) w) = 0 := by
  suffices hc : (contraction R A e n).comp (contraction R A e (n + 1)) = 0 from
    LinearMap.congr_fun hc w
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  let b := e.smulRight (e.smulRight (exteriorPower.ιMulti A n (M := Ω[A⁄R])))
  have hb : ∀ x y, b x y = b y x := by
    intro x y
    simp only [b, LinearMap.smulRight_apply, LinearMap.smul_apply]
    exact smul_comm (e x) (e y) _
  have h := DFunLike.congr_fun
    (AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric hb) v
  simpa only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    contraction_ιMulti, map_sum, map_zsmul, map_smul,
    AlternatingMap.alternatizeUncurryFin_apply, AlternatingMap.alternatizeUncurryFinLM_apply,
    b, LinearMap.smulRight_apply, LinearMap.smul_apply, AlternatingMap.smul_apply,
    Finset.smul_sum, AlternatingMap.zero_apply, LinearMap.zero_apply] using h

/-- A form with one entry replaced, expressed by moving that entry to the front. -/
theorem wedgeAt_eq_cons {n : ℕ} (t : Fin (n + 1) → A)
    (i : Fin (n + 1)) (v : Ω[A⁄R]) :
    wedgeAt R A t i v = (-1 : ℤ) ^ (i : ℕ) •
      exteriorPower.ιMulti A (n + 1)
        (Fin.cons v (fun j => D R A (i.removeNth t j))) := by
  change exteriorPower.ιMulti A (n + 1)
    (Function.update (fun j => D R A (t j)) i v) = _
  rw [← Fin.insertNth_removeNth, AlternatingMap.map_insertNth]
  rfl

/-- Contraction of a wedge whose first factor is arbitrary. -/
theorem contraction_cons (e : Ω[A⁄R] →ₗ[A] A) {n : ℕ}
    (v : Ω[A⁄R]) (t : Fin (n + 1) → A) :
    contraction R A e (n + 1)
        (exteriorPower.ιMulti A (n + 2) (Fin.cons v (fun i => D R A (t i)))) =
      e v • exteriorPower.ιMulti A (n + 1) (fun i => D R A (t i)) -
        ∑ i : Fin (n + 1), e (D R A (t i)) • wedgeAt R A t i v := by
  rw [contraction_ιMulti, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.cons_succ,
    Fin.val_succ, pow_succ]
  have h0 : (0 : Fin (n + 2)).removeNth
      (Fin.cons v (fun i => D R A (t i)) : Fin (n + 2) → Ω[A⁄R]) =
      (fun i => D R A (t i)) := by
    ext i
    simp [Fin.removeNth]
  rw [h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.succ.removeNth
      (Fin.cons v (fun j => D R A (t j)) : Fin (n + 2) → Ω[A⁄R]) =
      Fin.cons v (fun j => D R A (i.removeNth t j)) := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Fin.removeNth]
    · simp [Fin.removeNth]
  rw [hi, wedgeAt_eq_cons]
  simp only [mul_neg_one, neg_smul, smul_comm (e (D R A (t i)))]

/-- Integration by parts in one slot, without dividing by any scalar. -/
theorem wedgeAt_leibniz_mem {n : ℕ} (t : Fin (n + 1) → A)
    (i : Fin (n + 1)) (a b : A) :
    a • wedgeAt R A t i (D R A b) + b • wedgeAt R A t i (D R A a) ∈
      exactDifferentialSpan R A n := by
  have h := wedgeAt_D_mem R A t i (a * b)
  simpa only [Derivation.leibniz, map_add, map_smul] using h

/-- Contraction preserves this exact form when the primitive has total weight zero.
The condition `e (d a) = -(n+1) a` compensates for its `n+1` coordinate factors. -/
theorem contraction_exact_cons_mem (e : Ω[A⁄R] →ₗ[A] A) {n : ℕ}
    (t : Fin (n + 1) → A) (ht : ∀ i, e (D R A (t i)) = t i)
    (a : A) (ha : e (D R A a) = -((n + 1 : ℕ) : A) * a) :
    contraction R A e (n + 1)
        (exteriorPower.ιMulti A (n + 2) (Fin.cons (D R A a) (fun i => D R A (t i)))) ∈
      exactDifferentialSpan R A n := by
  rw [contraction_cons, ha]
  simp only [ht]
  have hsum := (exactDifferentialSpan R A n).sum_mem
    (fun (i : Fin (n + 1)) (_ : i ∈ Finset.univ) => wedgeAt_leibniz_mem R A t i a (t i))
  have hs : (∑ i : Fin (n + 1),
      (a • wedgeAt R A t i (D R A (t i)) + t i • wedgeAt R A t i (D R A a))) =
      (n + 1) • (a • exteriorPower.ιMulti A (n + 1) (fun i => D R A (t i))) +
        ∑ i : Fin (n + 1), t i • wedgeAt R A t i (D R A a) := by
    simp only [wedgeAt, MultilinearMap.toLinearMap_apply, Function.update_eq_self,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  rw [hs] at hsum
  convert (exactDifferentialSpan R A n).neg_mem hsum using 1
  rw [← Nat.cast_smul_eq_nsmul A, smul_smul]
  module

/-- The same exactness test with the differentiated numerator in any slot. -/
theorem contraction_wedgeAt_D_mem (e : Ω[A⁄R] →ₗ[A] A) {n : ℕ}
    (t : Fin (n + 2) → A) (ht : ∀ i, e (D R A (t i)) = t i)
    (i : Fin (n + 2)) (a : A)
    (ha : e (D R A a) = -((n + 1 : ℕ) : A) * a) :
    contraction R A e (n + 1) (wedgeAt R A t i (D R A a)) ∈
      exactDifferentialSpan R A n := by
  rw [wedgeAt_eq_cons, map_zsmul]
  exact (exactDifferentialSpan R A n).toAddSubgroup.zsmul_mem
    (contraction_exact_cons_mem R A e (i.removeNth t) (fun j => ht _) a ha) _

end Projective.DifferentialForms
