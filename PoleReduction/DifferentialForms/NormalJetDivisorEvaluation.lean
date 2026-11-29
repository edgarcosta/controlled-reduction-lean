import PoleReduction.DifferentialForms.LogarithmicPrincipalParts
import PoleReduction.DifferentialForms.LocalizedFormRestriction
import PoleReduction.DifferentialForms.CoefficientExteriorDerivative
import PoleReduction.DifferentialForms.PolynomialModuleDifferential

/-!
# Normal order-zero coefficients are actual divisor restriction

The actual polynomial form pullback along `X = 0` is the constant tangential
coefficient and kills the normal summand. Reduction of the selected normal
function coordinates agrees with the original quotient by the parameter.
Together these facts identify `coefficientAtDivisor` with actual restriction
of relative exterior forms in every degree.
-/

noncomputable section
set_option maxSynthPendingDepth 8

open scoped TensorProduct Pointwise
open KaehlerDifferential Polynomial

namespace Projective.NormalJetDivisorEvaluation

open DifferentialForms PolynomialCoefficientExterior CoefficientDeRham

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
attribute [local instance 2100] NormalJetExterior.formIntermediateTower

section PolynomialEvaluation

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]

/-- Evaluation at zero extracts the actual polynomial constant coefficient. -/
theorem evaluationHom_eq_coeff_zero (p : B[X]) :
    evaluationHom R B p = p.coeff 0 := by
  exact Polynomial.eval₂_at_zero _

/-- The order-zero coefficient map on the actual coefficient tensor module. -/
def coefficientEvaluation (q : ℕ) : CoefficientForms R B q →ₗ[R] Forms R B q :=
  ((LinearMap.proj (0 : Fin 1)).comp
    ((PolynomialCoefficientSequences.finiteEquiv R B q 1).restrictScalars R).toLinearMap).comp
      ((((PolynomialCotangent.parameterIdeal B) ^ 1) •
        (⊤ : Submodule B[X] (CoefficientForms R B q))).mkQ.restrictScalars R)

@[simp]
theorem coefficientEvaluation_tmul (q : ℕ) (p : B[X]) (w : Forms R B q) :
    coefficientEvaluation R B q (p ⊗ₜ[B] w) = p.coeff 0 • w :=
  PolynomialCoefficientSequences.finiteEquiv_mk_tmul R B q 1 p w 0

/-- Actual evaluation of a tangential form is evaluation of its scalar coefficients. -/
theorem evaluate_tangentialInclusion (q : ℕ) (a : CoefficientForms R B q) :
    formMapOfHom R B[X] B (evaluationHom R B) q (tangentialInclusion R B q a) =
      coefficientEvaluation R B q a := by
  let F := (formMapOfHom R B[X] B (evaluationHom R B) q).comp
    ((tangentialInclusion R B q).restrictScalars R)
  let G := coefficientEvaluation R B q
  have hFG : F = G := by
    apply PolynomialModuleDifferential.tensorLinearMap_ext R B (Forms R B q)
    intro n w
    let jn := ((TensorProduct.mk B B[X] (Forms R B q)) (X ^ n)).restrictScalars R
    have hn : F.comp jn = G.comp jn := by
      apply forms_linearMap_ext_general R B q
      intro b v
      change formMapOfHom R B[X] B (evaluationHom R B) q
          (tangentialInclusion R B q ((X ^ n : B[X]) ⊗ₜ[B]
            (b • exteriorPower.ιMulti B q (fun i => D R B (v i))))) =
        coefficientEvaluation R B q ((X ^ n : B[X]) ⊗ₜ[B]
          (b • exteriorPower.ιMulti B q (fun i => D R B (v i))))
      simp only [← PolynomialModuleDifferential.monomial_tmul]
      rw [tangentialInclusion_tmul_ιMulti]
      simp only [KaehlerDifferential.map_D, Polynomial.algebraMap_eq]
      rw [formMapOfHom_smul, formMapOfHom_exact_wedge, coefficientEvaluation_tmul]
      simp only [evaluationHom_eq_coeff_zero, Polynomial.coeff_C, ite_true]
    exact LinearMap.congr_fun hn w
  exact LinearMap.congr_fun hFG a

/-- Actual form evaluation removes the normal differential. -/
theorem evaluate_normalInclusion (q : ℕ) (b : CoefficientForms R B q) :
    formMapOfHom R B[X] B (evaluationHom R B) (q + 1) (normalInclusion R B q b) = 0 := by
  rw [← PolynomialParameterActions.wedgeLeft_tangentialInclusion,
    LocalizedFormRestriction.formMapOfHom_wedge_D, evaluationHom_X, map_zero, map_zero,
    LinearMap.zero_apply]

/-- The actual polynomial form evaluation is the tangential constant coefficient. -/
theorem evaluate_eq_tangential_coefficient (q : ℕ) (w : PolynomialForms R B (q + 1)) :
    formMapOfHom R B[X] B (evaluationHom R B) (q + 1) w =
      coefficientEvaluation R B (q + 1) (equiv R B q w).1 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (equiv R B q).symm.surjective w
  rw [LinearEquiv.apply_symm_apply, equiv_symm_apply, map_add,
    evaluate_tangentialInclusion, evaluate_normalInclusion, add_zero]

/-- Degree-zero evaluation uses the canonical degree-zero exterior coefficient. -/
theorem evaluate_zero_eq_coefficient (w : PolynomialForms R B 0) :
    formMapOfHom R B[X] B (evaluationHom R B) 0 w =
      coefficientEvaluation R B 0 (PolynomialFormSequences.degreeZeroToCoefficients R B w) := by
  obtain ⟨a, rfl⟩ := (PolynomialFormSequences.degreeZeroToCoefficients R B).symm.surjective w
  rw [LinearEquiv.apply_symm_apply,
    PolynomialFormSequences.degreeZeroToCoefficients_symm_apply, evaluate_tangentialInclusion]

/-- Actual polynomial form evaluation on the first standard adic quotient. -/
def evaluateAdicJet (q : ℕ) : FormJet R B q 1 →ₗ[R] Forms R B q :=
  (evaluateJet R B q 0).comp
    (NormalJetExterior.formAdicQuotientEquiv R B[X] X q 1).symm.toLinearMap

@[simp]
theorem evaluateAdicJet_mk (q : ℕ) (w : PolynomialForms R B q) :
    evaluateAdicJet R B q (Submodule.Quotient.mk w) =
      formMapOfHom R B[X] B (evaluationHom R B) q w := rfl

/-- At the first positive stage, actual evaluation is the tangential array entry. -/
theorem evaluateAdicJet_positive (q : ℕ) (x : FormJet R B (q + 1) 1) :
    evaluateAdicJet R B (q + 1) x =
      (PolynomialFormSequences.finiteEquiv R B q 1 x).1 0 := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact evaluate_eq_tangential_coefficient R B q w

/-- At degree zero, actual evaluation is the single array entry. -/
theorem evaluateAdicJet_zero (x : FormJet R B 0 1) :
    evaluateAdicJet R B 0 x = PolynomialFormSequences.finiteZeroEquiv R B 1 x 0 := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact evaluate_zero_eq_coefficient R B w

end PolynomialEvaluation

universe uR uP
variable (R : Type uR) (P : Type uP) [CommRing R] [CommRing P] [Algebra R P]
  (t : P) [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))

local notation "B" => P ⧸ Ideal.span (Singleton.singleton t)

/-- Every selected normal polynomial lift has the original divisor restriction at zero. -/
theorem normalCoordinateLift_evaluation (m : ℕ) (a : P) (p : B[X])
    (hp : NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ a) :
    evaluationHom R B p = Ideal.Quotient.mk _ a := by
  calc
    evaluationHom R B p = p.coeff 0 := evaluationHom_eq_coeff_zero R B p
    _ = NormalJets.reduction R (Ideal.span {t}) m
        (NormalCoordinates.evaluation (NormalJets.sections R (Ideal.span {t}) m)
          (NormalJets.normalParameter t m) p) :=
      (NormalCoordinates.reduction_evaluation _ _
        (NormalJets.reduction_comp_sections R (Ideal.span {t}) m) _
        (NormalJets.reduction_normalParameter t m) p).symm
    _ = NormalJets.reduction R (Ideal.span {t}) m
        (NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ p)) := by
      rw [NormalJets.normalCoordinateEquiv_mk]
    _ = Ideal.Quotient.mk _ a := congrArg (NormalJets.reduction R (Ideal.span {t}) m) hp

/-- Actual normal-coordinate form evaluation recovers actual divisor restriction. -/
theorem normalExterior_evaluation (q : ℕ) (w : Forms R P q) :
    evaluateJet R B q 0 (NormalJetExterior.normalExteriorEquiv R P t ht q 1
      (Submodule.Quotient.mk w)) = formMap R P B q w := by
  let Q : Forms R P q →ₗ[R] FiniteJetExterior.RegularJet R P t q 1 :=
    ((t ^ 1 • (⊤ : Submodule P (Forms R P q))).mkQ.restrictScalars R)
  let F := (evaluateJet R B q 0).comp
    ((NormalJetExterior.normalExteriorEquiv R P t ht q 1).toLinearMap.comp Q)
  have hF : F = formMap R P B q := by
    apply forms_linearMap_ext_general R P q
    intro a v
    obtain ⟨a', ha⟩ := NormalJetExterior.exists_normalCoordinateLift R P t ht 1 a
    choose v' hv using fun i => NormalJetExterior.exists_normalCoordinateLift R P t ht 1 (v i)
    change evaluateJet R B q 0 (NormalJetExterior.normalExteriorEquiv R P t ht q 1
        (Submodule.Quotient.mk
          (a • exteriorPower.ιMulti P q (fun i => D R P (v i))))) = _
    rw [NormalJetExterior.normalExteriorEquiv_weighted_exact_wedge_of_lifts
      R P t ht q 1 a v a' v' ha hv, evaluateJet_weighted_exact_wedge,
      normalCoordinateLift_evaluation R P t ht 1 a a' ha]
    simp only [formMap_smul, formMap_ιMulti, KaehlerDifferential.map_D]
    congr 2
    funext i
    rw [normalCoordinateLift_evaluation R P t ht 1 (v i) (v' i) (hv i)]
    rfl
  exact LinearMap.congr_fun hF w

set_option maxHeartbeats 1000000 in
-- The comparison crosses the original numerator and standard adic quotient conventions.
/-- The selected tangential order-zero coefficient is the actual relative form restriction. -/
theorem coefficientAtDivisor_eq_formMap (q : ℕ) (w : Forms R P q) :
    LogarithmicPrincipalParts.coefficientAtDivisor R P t ht q w = formMap R P B q w := by
  have h : evaluateAdicJet R B q
      (NormalJetExterior.adicNormalExteriorEquiv R P t ht q 1 (Submodule.Quotient.mk w)) =
        formMap R P B q w := by
    change evaluateJet R B q 0
      ((NormalJetExterior.formAdicQuotientEquiv R B[X] X q 1).symm
        (NormalJetExterior.adicNormalExteriorEquiv R P t ht q 1
          (Submodule.Quotient.mk w))) = _
    simp only [NormalJetExterior.adicNormalExteriorEquiv, LinearEquiv.trans_apply,
      NormalJetExterior.formAdicQuotientEquiv_symm_mk, LinearEquiv.symm_apply_apply]
    exact normalExterior_evaluation R P t ht q w
  cases q with
  | zero =>
    exact (evaluateAdicJet_zero R B
      (NormalJetExterior.adicNormalExteriorEquiv R P t ht 0 1
        (Submodule.Quotient.mk w))).symm.trans h
  | succ q =>
    exact (evaluateAdicJet_positive R B q
      (NormalJetExterior.adicNormalExteriorEquiv R P t ht (q + 1) 1
        (Submodule.Quotient.mk w))).symm.trans h

end Projective.NormalJetDivisorEvaluation
