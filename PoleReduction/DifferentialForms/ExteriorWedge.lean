import PoleReduction.DifferentialForms.KaehlerPoleReduction
import Mathlib.LinearAlgebra.Alternating.Curry

/-! # Left exterior multiplication on actual differential forms -/

noncomputable section
open KaehlerDifferential

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- Left multiplication by a one-form, as a bilinear map. -/
def wedgeLeft (q : ℕ) : Ω[A⁄R] →ₗ[A] Forms R A q →ₗ[A] Forms R A (q + 1) :=
  exteriorPower.alternatingMapLinearEquiv.toLinearMap.comp
    (exteriorPower.ιMulti A (q + 1)).curryLeft

/-- The same multiplication, viewed as a linear map over the coefficient ring. -/
def wedgeLeftBase (q : ℕ) (v : Ω[A⁄R]) : Forms R A q →ₗ[R] Forms R A (q + 1) where
  toFun := wedgeLeft R A q v
  map_add' := (wedgeLeft R A q v).map_add
  map_smul' r w := by
    change wedgeLeft R A q v ((algebraMap R A r) • w) =
      (algebraMap R A r) • wedgeLeft R A q v w
    exact map_smul _ _ _

theorem wedgeLeftBase_apply (q : ℕ) (v : Ω[A⁄R]) (w : Forms R A q) :
    wedgeLeftBase R A q v w = wedgeLeft R A q v w := rfl

theorem wedgeLeft_ιMulti (q : ℕ) (v : Ω[A⁄R]) (w : Fin q → Ω[A⁄R]) :
    wedgeLeft R A q v (exteriorPower.ιMulti A q w) =
      exteriorPower.ιMulti A (q + 1) (Fin.cons v w) := by
  simp [wedgeLeft, AlternatingMap.curryLeft_apply_apply, Matrix.vecCons]

theorem wedgeLeft_self (q : ℕ) (v : Ω[A⁄R]) (w : Forms R A q) :
    wedgeLeft R A (q + 1) v (wedgeLeft R A q v w) = 0 := by
  suffices h : (wedgeLeft R A (q + 1) v).comp (wedgeLeft R A q v) = 0 from
    LinearMap.congr_fun h w
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro t
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, wedgeLeft_ιMulti,
    LinearMap.zero_apply]
  exact (exteriorPower.ιMulti A (q + 2)).map_eq_zero_of_eq _
    (by simp) (Fin.zero_ne_one)

theorem wedgeLeft_swap (q : ℕ) (v w : Ω[A⁄R]) (z : Forms R A q) :
    wedgeLeft R A (q + 1) v (wedgeLeft R A q w z) =
      -(wedgeLeft R A (q + 1) w (wedgeLeft R A q v z)) := by
  have h := wedgeLeft_self R A q (v + w) z
  simp only [map_add, LinearMap.add_apply, wedgeLeft_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

end Projective.DifferentialForms
