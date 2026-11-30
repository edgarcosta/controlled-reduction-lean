import PoleReduction.DifferentialForms.PrincipalPartPoleMaps
import PoleReduction.DifferentialForms.PrincipalPartsCompletion
import PoleReduction.DifferentialForms.NormalJetParameterActions
import PoleReduction.DifferentialForms.PolynomialFormSequences

/-! # Finite normal coefficients of actual bounded principal parts

The equivalences here start from the existing actual principal-part stages.
They retain the numerator quotient, the selected compatible normal coordinates,
and the original polynomial exterior splitting. Positive degree has tangential
and normal-first arrays; degree zero has only its tangential array. No
rationalization or infinite sequence product is used.
-/

noncomputable section
set_option maxSynthPendingDepth 8

open scoped Pointwise TensorProduct
open Polynomial

namespace Projective.NormalPrincipalPartCoordinates

open DifferentialForms PolynomialCoefficientExterior
open PolynomialCoefficientSequences (BaseForms)

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
attribute [local instance 2100] NormalJetExterior.formIntermediateTower

section Polynomial

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]

/-- Multiplying a coefficient-form numerator by `X` prepends one zero to its
finite coefficient array, with the order increased by one. -/
theorem coefficientFiniteEquiv_mk_X_smul (q m : ℕ) (w : CoefficientForms R B q) :
    PolynomialCoefficientSequences.finiteEquiv R B q (m + 1)
        (Submodule.Quotient.mk ((X : B[X]) • w)) =
      Fin.cons 0 (PolynomialCoefficientSequences.finiteEquiv R B q m
        (Submodule.Quotient.mk w)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change
      (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B
        (BaseForms R B q) ((X : B[X]) • w)).coeff 0 = 0
    rw [map_smul, ← pow_one (X : B[X]),
      PolynomialModuleCoordinates.X_pow_smul_coeff]
    simp
  · change
      (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B
        (BaseForms R B q) ((X : B[X]) • w)).coeff (j.val + 1) =
      (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B
        (BaseForms R B q) w).coeff j.val
    rw [map_smul, ← pow_one (X : B[X]),
      PolynomialModuleCoordinates.X_pow_smul_coeff]
    simp

/-- Actual positive-degree form jets have zero-prefix coordinates after
multiplication of a representative by the normal parameter. -/
theorem finiteEquiv_mk_X_smul (q m : ℕ) (w : PolynomialForms R B (q + 1)) :
    PolynomialFormSequences.finiteEquiv R B q (m + 1)
        (Submodule.Quotient.mk ((X : B[X]) • w)) =
      (Fin.cons 0 (PolynomialFormSequences.finiteEquiv R B q m
          (Submodule.Quotient.mk w)).1,
        Fin.cons 0 (PolynomialFormSequences.finiteEquiv R B q m
          (Submodule.Quotient.mk w)).2) := by
  change
    (PolynomialCoefficientSequences.finiteEquiv R B (q + 1) (m + 1)
        (Submodule.Quotient.mk (equiv R B q ((X : B[X]) • w)).1),
      PolynomialCoefficientSequences.finiteEquiv R B q (m + 1)
        (Submodule.Quotient.mk (equiv R B q ((X : B[X]) • w)).2)) = _
  rw [map_smul]
  exact Prod.ext
    (coefficientFiniteEquiv_mk_X_smul R B (q + 1) m (equiv R B q w).1)
    (coefficientFiniteEquiv_mk_X_smul R B q m (equiv R B q w).2)

/-- The degree-zero polynomial form module has the same one-array shift. -/
theorem finiteZeroEquiv_mk_X_smul (m : ℕ) (w : PolynomialForms R B 0) :
    PolynomialFormSequences.finiteZeroEquiv R B (m + 1)
        (Submodule.Quotient.mk ((X : B[X]) • w)) =
      Fin.cons 0 (PolynomialFormSequences.finiteZeroEquiv R B m
        (Submodule.Quotient.mk w)) := by
  change PolynomialCoefficientSequences.finiteEquiv R B 0 (m + 1)
      (Submodule.Quotient.mk
        (PolynomialFormSequences.degreeZeroToCoefficients R B ((X : B[X]) • w))) = _
  rw [map_smul]
  exact coefficientFiniteEquiv_mk_X_smul R B 0 m
    (PolynomialFormSequences.degreeZeroToCoefficients R B w)

/-- A fixed higher jet contains exactly the data needed to shift its lower
coefficient prefix by one parameter power. -/
theorem finiteEquiv_X_smul (q m : ℕ) (x : FormJet R B (q + 1) (m + 1)) :
    PolynomialFormSequences.finiteEquiv R B q (m + 1) ((X : B[X]) • x) =
      (Fin.cons 0 (PolynomialFormSequences.finiteEquiv R B q m
          (AdicCompletion.transitionMap (PolynomialCotangent.parameterIdeal B)
            (PolynomialForms R B (q + 1)) (Nat.le_succ m) x)).1,
        Fin.cons 0 (PolynomialFormSequences.finiteEquiv R B q m
          (AdicCompletion.transitionMap (PolynomialCotangent.parameterIdeal B)
            (PolynomialForms R B (q + 1)) (Nat.le_succ m) x)).2) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact finiteEquiv_mk_X_smul R B q m w

/-- Degree-zero fixed higher jets give the same finite zero-prefix operation. -/
theorem finiteZeroEquiv_X_smul (m : ℕ) (x : FormJet R B 0 (m + 1)) :
    PolynomialFormSequences.finiteZeroEquiv R B (m + 1) ((X : B[X]) • x) =
      Fin.cons 0 (PolynomialFormSequences.finiteZeroEquiv R B m
        (AdicCompletion.transitionMap (PolynomialCotangent.parameterIdeal B)
          (PolynomialForms R B 0) (Nat.le_succ m) x)) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact finiteZeroEquiv_mk_X_smul R B m w

end Polynomial

section Normal

universe u v
variable (R : Type u) (P : Type v) [CommRing R] [CommRing P] [Algebra R P]
variable (t : P) [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))

/-- Original numerator jets in the standard normal polynomial exterior coordinates. -/
def numeratorNormalEquiv (q m : ℕ) :
    PoleNumeratorJet R P t q m ≃ₗ[R]
      FormJet R (P ⧸ Ideal.span {t}) q m :=
  ((Submodule.quotEquivOfEq _ _
    (poleNumeratorMultiples_eq_idealPower R P t q m)).restrictScalars R).trans
      (NormalJetExterior.adicNormalExteriorEquiv R P t ht q m)

@[simp]
theorem numeratorNormalEquiv_mk (q m : ℕ) (w : Forms R P q) :
    numeratorNormalEquiv R P t ht q m ((poleNumeratorMultiples R P t q m).mkQ w) =
      NormalJetExterior.adicNormalExteriorEquiv R P t ht q m
        (Submodule.Quotient.mk w) := rfl

/-- Tangential and normal-first finite numerator coefficients in positive degree. -/
def finiteNumeratorCoordinates (q m : ℕ) :
    PoleNumeratorJet R P t (q + 1) m ≃ₗ[R]
      (Fin m → BaseForms R (P ⧸ Ideal.span {t}) (q + 1)) ×
        (Fin m → BaseForms R (P ⧸ Ideal.span {t}) q) :=
  (numeratorNormalEquiv R P t ht (q + 1) m).trans
    ((PolynomialFormSequences.finiteEquiv R (P ⧸ Ideal.span {t}) q m).restrictScalars R)

/-- Degree-zero finite numerator coefficients on the original degree-zero forms. -/
def finiteZeroNumeratorCoordinates (m : ℕ) :
    PoleNumeratorJet R P t 0 m ≃ₗ[R]
      (Fin m → BaseForms R (P ⧸ Ideal.span {t}) 0) :=
  (numeratorNormalEquiv R P t ht 0 m).trans
    ((PolynomialFormSequences.finiteZeroEquiv R (P ⧸ Ideal.span {t}) m).restrictScalars R)

set_option maxHeartbeats 1000000 in
-- Parameter transport crosses the original numerator and polynomial adic quotient conventions.
/-- Raising the numerator pole stage prepends zero to both actual finite
normal coefficient arrays. -/
theorem finiteNumeratorCoordinates_poleMap (q m : ℕ)
    (x : PoleNumeratorJet R P t (q + 1) m) :
    finiteNumeratorCoordinates R P t ht q (m + 1)
        (poleNumeratorJetPoleMap R P t (q + 1) (Nat.le_succ m) x) =
      (Fin.cons 0 (finiteNumeratorCoordinates R P t ht q m x).1,
        Fin.cons 0 (finiteNumeratorCoordinates R P t ht q m x).2) := by
  obtain ⟨w, rfl⟩ := (poleNumeratorMultiples R P t (q + 1) m).mkQ_surjective x
  rw [poleNumeratorJetPoleMap_succ_mk]
  change PolynomialFormSequences.finiteEquiv R (P ⧸ Ideal.span {t}) q (m + 1)
      (NormalJetExterior.adicNormalExteriorEquiv R P t ht (q + 1) (m + 1)
        (Submodule.Quotient.mk (t • w))) = _
  rw [Submodule.Quotient.mk_smul, NormalJetExterior.adicNormalExteriorEquiv_parameter_smul]
  erw [finiteEquiv_X_smul, NormalJetExterior.adicNormalExteriorEquiv_truncate]
  rfl

set_option maxHeartbeats 1000000 in
-- Degree-zero transport retains the original scalar actions through the finite quotient comparison.
/-- The degree-zero pole-stage map prepends a zero to its single actual array. -/
theorem finiteZeroNumeratorCoordinates_poleMap (m : ℕ)
    (x : PoleNumeratorJet R P t 0 m) :
    finiteZeroNumeratorCoordinates R P t ht (m + 1)
        (poleNumeratorJetPoleMap R P t 0 (Nat.le_succ m) x) =
      Fin.cons 0 (finiteZeroNumeratorCoordinates R P t ht m x) := by
  obtain ⟨w, rfl⟩ := (poleNumeratorMultiples R P t 0 m).mkQ_surjective x
  rw [poleNumeratorJetPoleMap_succ_mk]
  change PolynomialFormSequences.finiteZeroEquiv R (P ⧸ Ideal.span {t}) (m + 1)
      (NormalJetExterior.adicNormalExteriorEquiv R P t ht 0 (m + 1)
        (Submodule.Quotient.mk (t • w))) = _
  rw [Submodule.Quotient.mk_smul, NormalJetExterior.adicNormalExteriorEquiv_parameter_smul]
  erw [finiteZeroEquiv_X_smul, NormalJetExterior.adicNormalExteriorEquiv_truncate]
  rfl

variable (A : Type v) [CommRing A] [Algebra R A] [Algebra P A]
  [IsScalarTower R P A] [IsLocalization.Away t A]

/-- Finite normal coordinates on the actual bounded principal parts in positive degree. -/
def finitePrincipalPartCoordinates (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A (q + 1))) :
    polePrincipalParts R P A t (q + 1) m ≃ₗ[R]
      (Fin m → BaseForms R (P ⧸ Ideal.span {t}) (q + 1)) ×
        (Fin m → BaseForms R (P ⧸ Ideal.span {t}) q) :=
  ((poleNumeratorJetEquivPrincipalParts R P A t (q + 1) m hinj).symm.restrictScalars R).trans
    (finiteNumeratorCoordinates R P t ht q m)

/-- Degree-zero finite coordinates on actual bounded principal parts. -/
def finiteZeroPrincipalPartCoordinates (m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A 0)) :
    polePrincipalParts R P A t 0 m ≃ₗ[R]
      (Fin m → BaseForms R (P ⧸ Ideal.span {t}) 0) :=
  ((poleNumeratorJetEquivPrincipalParts R P A t 0 m hinj).symm.restrictScalars R).trans
    (finiteZeroNumeratorCoordinates R P t ht m)

@[simp]
theorem finitePrincipalPartCoordinates_numerator (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A (q + 1)))
    (x : PoleNumeratorJet R P t (q + 1) m) :
    finitePrincipalPartCoordinates R P t ht A q m hinj
        (poleNumeratorJetEquivPrincipalParts R P A t (q + 1) m hinj x) =
      finiteNumeratorCoordinates R P t ht q m x := by
  exact congrArg (finiteNumeratorCoordinates R P t ht q m)
    ((poleNumeratorJetEquivPrincipalParts R P A t (q + 1) m hinj).symm_apply_apply x)

@[simp]
theorem finiteZeroPrincipalPartCoordinates_numerator (m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A 0))
    (x : PoleNumeratorJet R P t 0 m) :
    finiteZeroPrincipalPartCoordinates R P t ht A m hinj
        (poleNumeratorJetEquivPrincipalParts R P A t 0 m hinj x) =
      finiteZeroNumeratorCoordinates R P t ht m x := by
  exact congrArg (finiteZeroNumeratorCoordinates R P t ht m)
    ((poleNumeratorJetEquivPrincipalParts R P A t 0 m hinj).symm_apply_apply x)

/-- The actual pole-stage inclusion has zero-prefix normal numerator coordinates. -/
theorem finitePrincipalPartCoordinates_inclusion (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A (q + 1)))
    (x : polePrincipalParts R P A t (q + 1) m) :
    finitePrincipalPartCoordinates R P t ht A q (m + 1) hinj
        (polePrincipalPartsInclusion R P A t (q + 1) (Nat.le_succ m) x) =
      (Fin.cons 0 (finitePrincipalPartCoordinates R P t ht A q m hinj x).1,
        Fin.cons 0 (finitePrincipalPartCoordinates R P t ht A q m hinj x).2) := by
  obtain ⟨z, rfl⟩ := (poleNumeratorJetEquivPrincipalParts R P A t (q + 1) m hinj).surjective x
  rw [← poleNumeratorJetEquivPrincipalParts_poleMap]
  simp only [finitePrincipalPartCoordinates_numerator, finiteNumeratorCoordinates_poleMap]

/-- Degree-zero actual pole inclusions use the same zero-prefix rule. -/
theorem finiteZeroPrincipalPartCoordinates_inclusion (m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A 0))
    (x : polePrincipalParts R P A t 0 m) :
    finiteZeroPrincipalPartCoordinates R P t ht A (m + 1) hinj
        (polePrincipalPartsInclusion R P A t 0 (Nat.le_succ m) x) =
      Fin.cons 0 (finiteZeroPrincipalPartCoordinates R P t ht A m hinj x) := by
  obtain ⟨z, rfl⟩ := (poleNumeratorJetEquivPrincipalParts R P A t 0 m hinj).surjective x
  rw [← poleNumeratorJetEquivPrincipalParts_poleMap]
  simp only [finiteZeroPrincipalPartCoordinates_numerator, finiteZeroNumeratorCoordinates_poleMap]

/-- The final normal numerator coefficient, which is the candidate coefficient
of `dT/T`, is preserved by increasing a positive pole bound. This does not yet
assert the logarithmic residue exact sequence or independence of normal splitting. -/
theorem finitePrincipalPartCoordinates_inclusion_last (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A (q + 1)))
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    (finitePrincipalPartCoordinates R P t ht A q (m + 2) hinj
        (polePrincipalPartsInclusion R P A t (q + 1) (Nat.le_succ (m + 1)) x)).2
          (Fin.last (m + 1)) =
      (finitePrincipalPartCoordinates R P t ht A q (m + 1) hinj x).2 (Fin.last m) := by
  rw [finitePrincipalPartCoordinates_inclusion]
  rfl

end Normal

end Projective.NormalPrincipalPartCoordinates
