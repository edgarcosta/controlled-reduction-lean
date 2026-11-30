import PoleReduction.DifferentialForms.CommonResidue.AdaptedCover
import PoleReduction.Projective.StandardCechRecordedDescent
import PoleReduction.Projective.TensorStandardIntersectionResidue
import PoleReduction.Projective.SmoothDivisorFormScalarExtension
import PoleReduction.Projective.FormsScalarExtensionDifferential
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The standard projective cover with empty boundary

The forms, restrictions, and intrinsic residues on standard intersections
supply the modules and maps of the common residue calculation.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true

open AlgebraicGeometry
open scoped TensorProduct BigOperators

namespace Projective.CommonResidue

open Hypersurface DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms

universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] (n : Nat)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  LocalParameterBaseChange.divisorAlgebra LocalParameterBaseChange.divisorScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
  TensorPrincipalPartBaseChange.tensorComplementIsLocalization
  TensorPrincipalPartBaseChange.tensorComplementMapIsLocalization
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower deRhamStandardIntersectionCoefficientSMul
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
  [IsDomain R] [Module.Flat R K] (hf0 : f ≠ 0)
  [Smooth (divisorToBase R n f hf)]

attribute [local instance] standardIntersectionTensorDivisor_formallySmooth

/-- The integral exterior derivative on a standard divisor intersection. -/
def standardIntersectionDivisorDifferential (I : StandardIntersectionIndex n) (q : Nat) :
    Forms R (StandardDivisorIntersectionRing R n f hf I) q →ₗ[R]
      Forms R (StandardDivisorIntersectionRing R n f hf I) (q + 1) := by
  have := standardDivisorIntersection_formallySmooth R n f hf I
  exact CoefficientDeRham.differential R (StandardIntersectionRing R n I.val)
    (standardIntersectionPolynomial R n I) (standardIntersectionEquation R n f hf I)
    (standardIntersectionEquation_mul_injective R n f hf hf0 I) q

private def coefficientSemilinear {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Module K N] [IsScalarTower R K N]
    (F : M →ₗ[R] N) : M →ₛₗ[algebraMap R K] N where
  toFun := F
  map_add' := F.map_add
  map_smul' r x := (F.map_smul r x).trans (IsScalarTower.algebraMap_smul K r (F x)).symm

local instance (priority := 2500) standardCoverComplementFormsModule
    (I : StandardIntersectionIndex n) (q : Nat) :
    Module K (Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q) :=
  coefficientModule K _ q

local instance (priority := 2500) standardCoverComplementFormsBaseModule
    (I : StandardIntersectionIndex n) (q : Nat) :
    Module R (Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q) :=
  formsScalarModule K _ R q

local instance (priority := 2500) standardCoverDivisorFormsBaseModule
    (I : StandardIntersectionIndex n) (q : Nat) :
    Module R (Forms K (TensorStandardDivisorIntersectionRing R K n f hf I) q) :=
  formsScalarModule K _ R q

local instance (priority := 2500) standardCoverDivisorFormsModule
    (I : StandardIntersectionIndex n) (q : Nat) :
    Module K (Forms K (TensorStandardDivisorIntersectionRing R K n f hf I) q) :=
  coefficientModule K _ q

set_option maxHeartbeats 1000000 in
-- The structure compares the tensor, quotient, and restricted scalar actions on forms.
/-- The standard intersections of the hypersurface complement, with empty boundary. -/
def standardAdaptedCover : AdaptedCover R K (Fin (n + 1)) where
  Int I q := Forms R (StandardComplementIntersectionRing R n f hf I) q
  pole I q s := (localizedPoleForms R (StandardIntersectionRing R n I.val)
    (StandardComplementIntersectionRing R n f hf I)
    (standardIntersectionEquation R n f hf I) q s).restrictScalars R
  intModule I q := coefficientModule R _ q
  Gen I q := Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q
  genModule I q := coefficientModule K _ q
  toGen I q := coefficientSemilinear R K
    (relativeFormMap R K (StandardComplementIntersectionRing R n f hf I)
      (TensorStandardComplementIntersectionRing R K n f hf I) q)
  d I q := standardIntersectionTensorExteriorDerivative R K n f hf I q
  log I q := (standardIntersectionTensorLogarithmicForms R K n f hf I q).restrictScalars K
  Div I q := Forms R (StandardDivisorIntersectionRing R n f hf I) q
  divModule I q := coefficientModule R _ q
  DivK I q := Forms K (TensorStandardDivisorIntersectionRing R K n f hf I) q
  divKModule I q := coefficientModule K _ q
  divToK I q := coefficientSemilinear R K
    (relativeFormMap R K (StandardDivisorIntersectionRing R n f hf I)
      (TensorStandardDivisorIntersectionRing R K n f hf I) q)
  dDiv I q := standardIntersectionDivisorDifferential R n f hf hf0 I q
  dDivK I q := standardIntersectionTensorDivisorDifferential R K n f hf hf0 I q
  res I q := by
    let L := standardIntersectionTensorLogarithmicForms R K n f hf I (q + 1)
    let PP := logarithmicPrincipalParts K (TensorStandardIntersectionRing R K n I)
      (TensorStandardComplementIntersectionRing R K n f hf I)
      (algebraMap (StandardIntersectionRing R n I.val) (TensorStandardIntersectionRing R K n I)
        (standardIntersectionEquation R n f hf I)) (q + 1)
    let Q : L.restrictScalars K →ₗ[K] PP.restrictScalars K :=
      (((regularLocalizedForms K (TensorStandardIntersectionRing R K n I)
        (TensorStandardComplementIntersectionRing R K n f hf I) (q + 1)).mkQ.restrictScalars K).comp
        (L.restrictScalars K).subtype).codRestrict (PP.restrictScalars K) (fun x => x.property)
    exact (standardIntersectionTensorIntrinsicResidue R K n f hf I hf0 q).toLinearMap.comp Q
  restrictInt h q := formMapOfHom R _ _ (standardComplementIntersectionMap R n f hf h) q
  restrictGen h q := formMapOfHom K _ _ (tensorStandardComplementIntersectionMap R K n f hf h) q
  restrictDiv h q := formMapOfHom R _ _ (standardDivisorIntersectionMap R n f hf h) q
  restrictDivK h q := formMapOfHom K _ _ (tensorStandardDivisorIntersectionMap R K n f hf h) q
  missesDivisor _ := False


/-- A generic function with logarithmic differential is regular along the divisor. -/
theorem standardAdaptedCover_terminalRegularity [CharZero K] :
    (standardAdaptedCover R K n f hf hf0).TerminalRegularity := by
  intro I x hx
  exact standardIntersectionTensorFunction_logarithmic_of_logarithmic_differential
    R K n f hf I hf0 x hx

/-- Mixed local reduction retains integral residues with the incoming denominators. -/
theorem standardAdaptedCover_mixedDenominatorReduction [CharZero K] :
    (standardAdaptedCover R K n f hf hf0).MixedDenominatorReduction := by
  classical
  intro I q J _ c hc s eta heta hd
  let P := StandardIntersectionRing R n I.val
  let A := StandardComplementIntersectionRing R n f hf I
  let PK := TensorStandardIntersectionRing R K n I
  let AK := TensorStandardComplementIntersectionRing R K n f hf I
  let t := standardIntersectionEquation R n f hf I
  have := standardDivisorIntersection_formallySmooth R n f hf I
  have := standardIntersectionTensorDivisor_formallySmooth R K n f hf I
  have heta' : ∀ j, eta j ∈ localizedPoleForms R P A t (q + 1) (s j - 1 + 1) := by
    intro j
    exact localizedPoleForms_mono R P A t (q + 1) (by omega) (heta j)
  obtain ⟨beta, w, hp, _, hlog, hres⟩ :=
    ActualMixedDenominatorResidue.exists_mixedForm_reduction_with_residue
      R K P A PK AK (LocalParameterBaseChange.complement_commutes R K P A) t
      (standardIntersectionEquation_mul_injective R n f hf hf0 I)
      (standardIntersectionRegularFormMap_injective R n f hf hf0 I)
      (standardIntersectionPolynomial R n I) (standardComplementIntersectionPolynomial R n f hf I)
      (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I))
      (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I))
      (standardIntersectionTensorEquation_mul_injective R K n f hf I hf0)
      (standardIntersectionTensorRegularFormMap_injective R K n f hf I hf0)
      q (fun j => s j - 1) (Finset.univ.sup (fun j => s j - 1))
      (fun j => Finset.le_sup (f := fun j => s j - 1) (Finset.mem_univ j)) c hc eta heta' hd
  refine ⟨beta, fun j => formMap R P (StandardDivisorIntersectionRing R n f hf I) q (w j),
    hp, hlog, ?_⟩
  change standardIntersectionTensorIntrinsicResidue R K n f hf I hf0 q _ = _
  unfold standardIntersectionTensorIntrinsicResidue
  rw [IntrinsicLogarithmicResidue.residueEquiv_apply]
  exact hres.trans (Finset.sum_congr rfl (fun j _ => congrArg
    (fun z => (algebraMap R K (c j))⁻¹ • z)
    (standardIntersection_residueNumerator_integral R K n f hf I q (w j))))


set_option maxHeartbeats 2000000 in
-- Each field unfolds the same tensor and quotient modules in the cover structure.
/-- Standard restrictions, differentials, and residues satisfy the adapted-cover identities. -/
theorem standardAdaptedCover_isAdapted :
    (standardAdaptedCover R K n f hf hf0).IsAdapted where
  restrictGen_comp h h' q := tensorStandardComplementIntersectionForm_comp R K n f hf h h' q
  restrictDiv_comp h h' q := by
    change (formMapOfHom R _ _ _ q).comp (formMapOfHom R _ _ _ q) = _
    rw [formMapOfHom_comp_general, standardDivisorIntersectionMap_comp]
    rfl
  restrictDivK_comp h h' q := by
    change (formMapOfHom K _ _ _ q).comp (formMapOfHom K _ _ _ q) = _
    rw [formMapOfHom_comp_general, tensorStandardDivisorIntersectionMap_comp]
    rfl
  toGen_restrict h q x := (tensorStandardComplementIntersectionMap_relativeFormMap
    R K n f hf h q x).symm
  restrict_pole h q s x hx := standardComplementIntersectionMap_mem_pole R n f hf h q s x hx
  d_restrict h q x := (tensorStandardComplementIntersectionMap_exteriorDerivative
    R K n f hf h q x).symm
  d_d I q x := exteriorDerivative_sq K _
    (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I)) q x
  restrict_log h q x hx := tensorStandardComplementIntersectionMap_mem_logarithmic
    R K n f hf h q x hx
  d_log I q x hx := exteriorDerivative_mem_logarithmicForms K
    (TensorStandardIntersectionRing R K n I)
    (TensorStandardComplementIntersectionRing R K n f hf I)
    (algebraMap _ _ (standardIntersectionEquation R n f hf I))
    (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I))
    (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I)) q x hx
  res_restrict h q x := by
    exact standardIntersectionTensorIntrinsicResidue_restriction R K n f hf hf0 h q
      ⟨_, x.property⟩
  res_d I q x := by
    exact standardIntersectionTensorIntrinsicResidue_differential R K n f hf hf0 I q
      ⟨_, x.property⟩
  res_d_zero I x := by
    have hx : x.val ∈ regularLocalizedForms K (TensorStandardIntersectionRing R K n I)
        (TensorStandardComplementIntersectionRing R K n f hf I) 0 := by
      have := x.property
      change x.val ∈ logarithmicForms K (TensorStandardIntersectionRing R K n I)
        (TensorStandardComplementIntersectionRing R K n f hf I)
        (algebraMap (StandardIntersectionRing R n I.val) (TensorStandardIntersectionRing R K n I)
          (standardIntersectionEquation R n f hf I)) 0 at this
      rwa [logarithmicForms_zero] at this
    have hd := exteriorDerivative_mem_regularLocalizedForms K
      (TensorStandardIntersectionRing R K n I)
      (TensorStandardComplementIntersectionRing R K n f hf I)
      (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I))
      (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I))
      0 x.val hx
    change standardIntersectionTensorIntrinsicResidue R K n f hf I hf0 0 _ = 0
    apply (standardIntersectionTensorIntrinsicResidue R K n f hf I hf0 0).map_eq_zero_iff.mpr
    apply Subtype.ext
    exact (Submodule.Quotient.mk_eq_zero _).mpr hd
  divToK_injective I q := by
    have : Algebra.IsPushout R K (StandardDivisorIntersectionRing R n f hf I)
        (TensorStandardDivisorIntersectionRing R K n f hf I) :=
      LocalParameterBaseChange.divisor_isPushout R K (StandardIntersectionRing R n I.val)
        (standardIntersectionEquation R n f hf I)
    have : Module.Flat R (Forms R (StandardDivisorIntersectionRing R n f hf I) q) :=
      standardDivisorIntersection_forms_flat R n f hf I q
    exact relativeFormMap_injective_of_flat R K _ _ q
  divToK_restrict {I J} h q x := by
    symm
    apply relativeFormMap_naturality R K
      (StandardDivisorIntersectionRing R n f hf I)
      (TensorStandardDivisorIntersectionRing R K n f hf I)
      (StandardDivisorIntersectionRing R n f hf J)
      (TensorStandardDivisorIntersectionRing R K n f hf J)
      (standardDivisorIntersectionMap R n f hf h)
      (tensorStandardDivisorIntersectionMap R K n f hf h) _ q x
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk _
      (tensorStandardIntersectionMap R K n h (algebraMap _ _ a)) =
      Ideal.Quotient.mk _ (algebraMap _ _ (standardIntersectionMap R n h a))
    exact congrArg (Ideal.Quotient.mk _) (tensorStandardIntersectionMap_includeRight R K n h a)
  divToK_d I q x := by
    have := standardDivisorIntersection_formallySmooth R n f hf I
    exact relativeFormMap_coefficientDifferential R K
      (StandardIntersectionRing R n I.val) (TensorStandardIntersectionRing R K n I)
      (standardIntersectionPolynomial R n I)
      (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I))
      (standardIntersectionEquation R n f hf I)
      (algebraMap _ _ (standardIntersectionEquation R n f hf I))
      (standardIntersectionEquation_mul_injective R n f hf hf0 I)
      (standardIntersectionTensorEquation_mul_injective R K n f hf I hf0) q x
  dDivK_restrict h q x := (tensorStandardDivisorIntersectionMap_differential
    R K n f hf hf0 h q x).symm
  log_of_missesDivisor _ h := h.elim
  res_of_missesDivisor _ h := h.elim

end Projective.CommonResidue
