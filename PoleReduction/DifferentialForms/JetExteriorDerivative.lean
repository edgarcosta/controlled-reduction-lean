import PoleReduction.DifferentialForms.JetDifferentials
import PoleReduction.DifferentialForms.ClosedExactForms

/-!
# The actual exterior derivative on successive module jets

The original exterior differential induces maps from forms modulo `t^(m+1)`
to forms modulo `t^m`, in every degree. The maps commute with truncation and
their consecutive composites are zero with the appropriate two-order shift.
No differential on one fixed quotient ring is substituted for this system.
-/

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

/-- All finite exterior differentials are compatible under further truncation. -/
theorem truncate_comp_jetExteriorDerivative (t : A) (q : Nat)
    {m n : Nat} (h : m ≤ n) :
    (JetDifferentials.truncate R A (Forms R A (q + 1)) t h).comp
        (jetExteriorDerivative R A f t q n) =
      (jetExteriorDerivative R A f t q m).comp
        (JetDifferentials.truncate R A (Forms R A q) t
          (Nat.add_le_add_right h 1)) := by
  apply LinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ :=
    (JetDifferentials.multiples R A (Forms R A q) t (n + 1)).mkQ_surjective x
  rfl

/-- Square zero remains valid when the source carries the two necessary extra orders. -/
theorem jetExteriorDerivative_sq (t : A) (q m : Nat)
    (w : JetForms R A t q (m + 2)) :
    jetExteriorDerivative R A f t (q + 1) m
      (jetExteriorDerivative R A f t q (m + 1) w) = 0 := by
  obtain ⟨v, rfl⟩ :=
    (JetDifferentials.multiples R A (Forms R A q) t (m + 2)).mkQ_surjective w
  change (JetDifferentials.multiples R A (Forms R A (q + 1 + 1)) t m).mkQ
    (exteriorDerivative R A f (q + 1) (exteriorDerivative R A f q v)) = 0
  rw [exteriorDerivative_sq, map_zero]

/-- The construction on regular polynomial forms, before the equation is inverted. -/
def polynomialJetExteriorDerivative (t : MvPolynomial σ R) (q m : Nat) :
    JetForms R (MvPolynomial σ R) t q (m + 1) →ₗ[R]
      JetForms R (MvPolynomial σ R) t (q + 1) m := by
  letI : IsLocalization.Away (1 : MvPolynomial σ R) (MvPolynomial σ R) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id
  exact jetExteriorDerivative R (MvPolynomial σ R) (1 : MvPolynomial σ R) t q m

/-- The regular polynomial-chart maps form a differential system with shifted orders. -/
theorem polynomialJetExteriorDerivative_sq (t : MvPolynomial σ R) (q m : Nat)
    (w : JetForms R (MvPolynomial σ R) t q (m + 2)) :
    polynomialJetExteriorDerivative R t (q + 1) m
      (polynomialJetExteriorDerivative R t q (m + 1) w) = 0 := by
  let : IsLocalization.Away (1 : MvPolynomial σ R) (MvPolynomial σ R) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id
  exact jetExteriorDerivative_sq R (MvPolynomial σ R) (1 : MvPolynomial σ R) t q m w

end Projective.DifferentialForms
