import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Matrix.Mul

/-! # Matrix rounding modulo a power -/

set_option autoImplicit false

namespace Matrix

/-- Entrywise congruence modulo `p^M` is preserved by matrix-vector multiplication
over a commutative ring. -/
theorem mulVec_congr_mod_pow {R : Type*} [CommRing R] {i : Type*} [Fintype i]
    (p M : Nat) (A B : Matrix i i R) (x y : i -> R)
    (hA : ∀ i j, (p : R)^M ∣ A i j - B i j)
    (hx : ∀ i, (p : R)^M ∣ x i - y i) :
    ∀ i, (p : R)^M ∣ A.mulVec x i - B.mulVec y i := by
  intro k
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun j _ => dvd_mul_sub_mul (hA k j) (hx j)

end Matrix
