import PoleReduction.DifferentialForms.JetDifferentials
import PoleReduction.DifferentialForms.ClosedExactForms

/-! # Exterior differentiation between successive module jets -/

noncomputable section
set_option maxSynthPendingDepth 8
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]

-- Keep the scalar tower attached to the chosen module projections.
local instance (priority := 2100) jetFormsScalarTower (q : Nat) :
    @IsScalarTower R A (Forms R A q) _
      (inferInstance :
        Module A (Forms R A q)).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul
      (coefficientModule R A q).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul :=
  coefficientScalarTower R A q

/-- Finite jets of the original exterior-power module. -/
abbrev JetForms (t : A) (q m : Nat) :=
  JetDifferentials.Jet R A (Forms R A q) t m

/-- Explicit divisibility of the exterior derivative of a parameter-power multiple. -/
theorem exteriorDerivative_parameter_pow_smul (t : A) (q m : Nat) (w : Forms R A q) :
    exteriorDerivative R A f q (t ^ (m + 1) • w) =
      t ^ m • ((m + 1) • wedgeLeft R A q (D R A t) w +
        t • exteriorDerivative R A f q w) := by
  rw [exteriorDerivative_smul, Derivation.leibniz_pow, Nat.add_sub_cancel]
  simp only [map_nsmul, map_smul, LinearMap.smul_apply]
  rw [smul_add, pow_succ, mul_smul, smul_comm (m + 1) (t ^ m)]

/-- Exterior differentiation loses at most one parameter-adic order. -/
theorem exteriorDerivative_maps_parameter_multiples (t : A) (q m : Nat) :
    JetDifferentials.multiples R A (Forms R A q) t (m + 1) ≤
      (JetDifferentials.multiples R A (Forms R A (q + 1)) t m).comap
        (exteriorDerivative R A f q) := by
  rintro w ⟨v, rfl⟩
  exact ⟨(m + 1) • wedgeLeft R A q (D R A t) v +
    t • exteriorDerivative R A f q v,
    (exteriorDerivative_parameter_pow_smul R A f t q m v).symm⟩

/-- The actual exterior differential between the correct successive jet orders. -/
def jetExteriorDerivative (t : A) (q m : Nat) :
    JetForms R A t q (m + 1) →ₗ[R] JetForms R A t (q + 1) m :=
  (JetDifferentials.multiples R A (Forms R A q) t (m + 1)).mapQ
    (JetDifferentials.multiples R A (Forms R A (q + 1)) t m)
    (exteriorDerivative R A f q)
    (exteriorDerivative_maps_parameter_multiples R A f t q m)

@[simp]
theorem jetExteriorDerivative_mk (t : A) (q m : Nat) (w : Forms R A q) :
    jetExteriorDerivative R A f t q m
      ((JetDifferentials.multiples R A (Forms R A q) t (m + 1)).mkQ w) =
      (JetDifferentials.multiples R A (Forms R A (q + 1)) t m).mkQ
        (exteriorDerivative R A f q w) := rfl

end Projective.DifferentialForms
