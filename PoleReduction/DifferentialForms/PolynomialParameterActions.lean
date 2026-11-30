import PoleReduction.DifferentialForms.PolynomialFormSequences
import PoleReduction.DifferentialForms.ExteriorWedge

/-!
# Exterior multiplication by the actual polynomial parameter differential

In the established polynomial exterior coordinates, wedging with the actual
`dX` sends the tangential component to the normal-first component and kills
the existing normal component.  The same identity holds on all finite form
jets and their coefficient arrays, including exterior degree and jet order
zero.  No characteristic or smoothness assumption is needed.
-/

noncomputable section

open scoped TensorProduct Pointwise
open KaehlerDifferential Polynomial

namespace Projective.PolynomialParameterActions

open DifferentialForms PolynomialCoefficientExterior

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]

/-- The actual `dX` wedged with a tangential exterior form is the normal inclusion. -/
theorem wedgeLeft_tangentialExterior (q : ℕ) (a : PolynomialExterior.TangentialForms R B q) :
    wedgeLeft R B[X] q (D R B[X] X) (PolynomialExterior.tangentialInclusion R B q a) =
      PolynomialExterior.normalInclusion R B q a := by
  have h : (wedgeLeft R B[X] q (D R B[X] X)).comp
      (PolynomialExterior.tangentialInclusion R B q) =
        PolynomialExterior.normalInclusion R B q := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change wedgeLeft R B[X] q (D R B[X] X)
      (PolynomialExterior.tangentialInclusion R B q (exteriorPower.ιMulti B[X] q v)) =
        PolynomialExterior.normalInclusion R B q (exteriorPower.ιMulti B[X] q v)
    rw [PolynomialExterior.tangentialInclusion_ιMulti, wedgeLeft_ιMulti,
      PolynomialExterior.normalInclusion_ιMulti]
  exact LinearMap.congr_fun h a

/-- Actual normal exterior multiplication on the coefficient-form summand. -/
theorem wedgeLeft_tangentialInclusion (q : ℕ) (a : CoefficientForms R B q) :
    wedgeLeft R B[X] q (D R B[X] X) (tangentialInclusion R B q a) =
      normalInclusion R B q a :=
  wedgeLeft_tangentialExterior R B q ((coefficientEquiv R B q).symm a)

/-- A second actual normal differential vanishes by alternation in every characteristic. -/
theorem wedgeLeft_normalInclusion (q : ℕ) (b : CoefficientForms R B q) :
    wedgeLeft R B[X] (q + 1) (D R B[X] X) (normalInclusion R B q b) = 0 := by
  rw [← wedgeLeft_tangentialInclusion]
  exact wedgeLeft_self R B[X] q (D R B[X] X) (tangentialInclusion R B q b)

/-- The actual positive-degree polynomial splitting of multiplication by `dX`. -/
theorem equiv_wedgeLeft (q : ℕ) (w : PolynomialForms R B (q + 1)) :
    equiv R B (q + 1) (wedgeLeft R B[X] (q + 1) (D R B[X] X) w) =
      (0, (equiv R B q w).1) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (equiv R B q).symm.surjective w
  rw [LinearEquiv.apply_symm_apply, equiv_symm_apply, map_add,
    wedgeLeft_tangentialInclusion, wedgeLeft_normalInclusion, add_zero,
    equiv_normalInclusion]

/-- In degree zero the actual normal coefficient is the canonical coefficient form. -/
theorem equiv_wedgeLeft_zero (w : PolynomialForms R B 0) :
    equiv R B 0 (wedgeLeft R B[X] 0 (D R B[X] X) w) =
      (0, PolynomialFormSequences.degreeZeroToCoefficients R B w) := by
  obtain ⟨a, rfl⟩ := (PolynomialFormSequences.degreeZeroToCoefficients R B).symm.surjective w
  rw [LinearEquiv.apply_symm_apply,
    PolynomialFormSequences.degreeZeroToCoefficients_symm_apply,
    wedgeLeft_tangentialInclusion, equiv_normalInclusion]

/-- Polynomial-linear multiplication by the original parameter differential on finite jets. -/
def parameterWedgeFormJet (q m : ℕ) :
    FormJet R B q m →ₗ[B[X] ⧸ (PolynomialCotangent.parameterIdeal B) ^ m]
      FormJet R B (q + 1) m :=
  (wedgeLeft R B[X] q (D R B[X] X)).reduceModIdeal
    ((PolynomialCotangent.parameterIdeal B) ^ m)

@[simp]
theorem parameterWedgeFormJet_mk (q m : ℕ) (w : PolynomialForms R B q) :
    parameterWedgeFormJet R B q m (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (wedgeLeft R B[X] q (D R B[X] X) w) := rfl

/-- The finite two-part exterior coordinates retain actual normal multiplication. -/
theorem jetEquiv_parameterWedgeFormJet (q m : ℕ) (w : FormJet R B (q + 1) m) :
    jetEquiv R B (q + 1) m (parameterWedgeFormJet R B (q + 1) m w) =
      (0, (jetEquiv R B q m w).1) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [parameterWedgeFormJet_mk, jetEquiv_mk, equiv_wedgeLeft, jetEquiv_mk]
  rfl

/-- The finite degree-zero form coordinates give the correct actual normal component. -/
theorem jetEquiv_parameterWedgeFormJet_zero (m : ℕ) (w : FormJet R B 0 m) :
    jetEquiv R B 0 m (parameterWedgeFormJet R B 0 m w) =
      (0, PolynomialFormSequences.finiteZeroToCoefficients R B m w) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [parameterWedgeFormJet_mk, jetEquiv_mk, equiv_wedgeLeft_zero]
  rfl

/-- Normal multiplication sends the tangential coefficient array to the normal array. -/
theorem finiteEquiv_parameterWedgeFormJet (q m : ℕ) (w : FormJet R B (q + 1) m) :
    PolynomialFormSequences.finiteEquiv R B (q + 1) m
        (parameterWedgeFormJet R B (q + 1) m w) =
      (0, (PolynomialFormSequences.finiteEquiv R B q m w).1) := by
  change ((PolynomialCoefficientSequences.finiteEquiv R B (q + 2) m)
      (jetEquiv R B (q + 1) m (parameterWedgeFormJet R B (q + 1) m w)).1,
    (PolynomialCoefficientSequences.finiteEquiv R B (q + 1) m)
      (jetEquiv R B (q + 1) m (parameterWedgeFormJet R B (q + 1) m w)).2) = _
  rw [jetEquiv_parameterWedgeFormJet]
  simp only [map_zero]
  rfl

/-- The same actual normal multiplication on the single degree-zero coefficient array. -/
theorem finiteEquiv_parameterWedgeFormJet_zero (m : ℕ) (w : FormJet R B 0 m) :
    PolynomialFormSequences.finiteEquiv R B 0 m (parameterWedgeFormJet R B 0 m w) =
      (0, PolynomialFormSequences.finiteZeroEquiv R B m w) := by
  change ((PolynomialCoefficientSequences.finiteEquiv R B 1 m)
      (jetEquiv R B 0 m (parameterWedgeFormJet R B 0 m w)).1,
    (PolynomialCoefficientSequences.finiteEquiv R B 0 m)
      (jetEquiv R B 0 m (parameterWedgeFormJet R B 0 m w)).2) = _
  rw [jetEquiv_parameterWedgeFormJet_zero]
  simp only [map_zero]
  rfl

end Projective.PolynomialParameterActions
