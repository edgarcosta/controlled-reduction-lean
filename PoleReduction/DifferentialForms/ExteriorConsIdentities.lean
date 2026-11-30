import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Two initial factors in an exterior product

These identities record the sign change from exchanging two initial factors
and the vanishing when those factors agree. They apply in every characteristic.
-/

noncomputable section

namespace Projective.ExteriorCons

variable (R : Type*) [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Exchanging the first two factors changes the sign of an exterior product. -/
theorem iotaMulti_cons_cons_swap (q : ℕ) (v w : M) (z : Fin q → M) :
    exteriorPower.ιMulti R (q + 2) (Fin.cons v (Fin.cons w z)) =
      -exteriorPower.ιMulti R (q + 2) (Fin.cons w (Fin.cons v z)) := by
  have hs : Fin.cons w (Fin.cons v z) ∘ Equiv.swap 0 1 =
      Fin.cons v (Fin.cons w z) := Matrix.cons_cons_comp_swap_zero_one w v z
  simpa only [hs] using
    (exteriorPower.ιMulti R (q + 2)).map_swap
      (Fin.cons w (Fin.cons v z)) (i := 0) (j := 1) Fin.zero_ne_one

/-- Repeating the first factor gives zero, without dividing by two. -/
theorem iotaMulti_cons_cons_self (q : ℕ) (v : M) (z : Fin q → M) :
    exteriorPower.ιMulti R (q + 2) (Fin.cons v (Fin.cons v z)) = 0 := by
  exact (exteriorPower.ιMulti R (q + 2)).map_eq_zero_of_eq _
    (i := 0) (j := 1) (by simp) Fin.zero_ne_one

end Projective.ExteriorCons
