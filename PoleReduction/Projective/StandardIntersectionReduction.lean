import PoleReduction.Projective.TensorStandardIntersectionGeometry
import PoleReduction.Projective.RecordedMixedDenominatorReduction

/-!
# Uniform actual mixed reduction on nonempty ordered intersections

The integral ambient and complement rings are the original projective
intersection rings. Their generic coefficient extensions are literal tensor
products. Every local smoothness, regularity and injectivity hypothesis used
by mixed reduction and intrinsic residue is derived from the original
projective geometry. A correction appends one smaller positive index to each
incoming denominator record. Its logarithmic remainder uses only the
incoming denominators in its intrinsic residue.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true

open AlgebraicGeometry
open scoped TensorProduct BigOperators

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms
open DecreasingDenominatorRecords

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
  (I : StandardIntersectionIndex n)

local notation "P" => StandardIntersectionRing R n I.val
local notation "A" => StandardComplementIntersectionRing R n f hf I
local notation "PK" => TensorStandardIntersectionRing R K n I
local notation "AK" => TensorStandardComplementIntersectionRing R K n f hf I
local notation "t" => standardIntersectionEquation R n f hf I
local notation "tK" => algebraMap P PK t
local notation "fR" => standardIntersectionPolynomial R n I
local notation "gR" => standardComplementIntersectionPolynomial R n f hf I
local notation "fK" => MvPolynomial.map (algebraMap R K) fR
local notation "gK" => MvPolynomial.map (algebraMap R K) gR
local notation "BK" => PK ⧸ Ideal.span {tK}

variable [IsDomain R] [Module.Flat R K] (hf0 : f ≠ 0)
  [Smooth (divisorToBase R n f hf)]

attribute [local instance] standardIntersectionTensorDivisor_formallySmooth

variable [CharZero K] {J : Type*} [Fintype J]

set_option maxHeartbeats 1000000 in
-- Resolve the original and tensor polynomial presentations in one uniform specialization.
include hf0 in
/-- On every nonempty ordered intersection, actual mixed reduction appends
one strict denominator index. The intrinsic residue of its logarithmic
remainder has only incoming denominators and integral regular numerators. -/
theorem standardIntersectionRecordedReduction (q M : Nat) (source current : J → Nat)
    (hsource : ∀ j, 1 ≤ source j) (hbound : ∀ j, current j ≤ M + 1)
    (records : ∀ j, Record R (source j) (current j))
    (hden : ∀ j, algebraMap R K (records j).originalScalar ≠ 0)
    (eta : J → Forms R A (q + 1))
    (heta : ∀ j, eta j ∈ localizedPoleForms R P A t (q + 1) (current j))
    (hx : standardIntersectionTensorExteriorDerivative R K n f hf I (q + 1)
        (ActualMixedDenominatorForms.mixedInputForm R K A AK (q + 1)
          (fun j => (records j).denominator) eta) ∈
      standardIntersectionTensorLogarithmicForms R K n f hf I (q + 2)) :
    ∃ gamma : ∀ j, Fin (current j - 1) → Forms R A q, ∃ w : J → Forms R P q,
      (∀ j i, gamma j i ∈ localizedPoleForms R P A t q (i.val + 1)) ∧
      RecordedMixedDenominatorReduction.correctionForm R K A AK q records gamma ∈
        localizedPoleForms K PK AK tK q M ∧
      ∃ hlog : ActualMixedDenominatorForms.mixedInputForm R K A AK (q + 1)
            (fun j => (records j).denominator) eta -
          standardIntersectionTensorExteriorDerivative R K n f hf I q
            (RecordedMixedDenominatorReduction.correctionForm R K A AK q records gamma) ∈
          standardIntersectionTensorLogarithmicForms R K n f hf I (q + 1),
        standardIntersectionTensorIntrinsicResidue R K n f hf I hf0 q
            ⟨(regularLocalizedForms K PK AK (q + 1)).mkQ
              (ActualMixedDenominatorForms.mixedInputForm R K A AK (q + 1)
                  (fun j => (records j).denominator) eta -
                standardIntersectionTensorExteriorDerivative R K n f hf I q
                  (RecordedMixedDenominatorReduction.correctionForm R K A AK q records gamma)),
              hlog⟩ =
          ∑ j, (algebraMap R K (records j).denominator)⁻¹ •
            relativeFormMap R K (StandardDivisorIntersectionRing R n f hf I) BK q
              (formMap R P (StandardDivisorIntersectionRing R n f hf I) q (w j)) := by
  have := standardDivisorIntersection_formallySmooth R n f hf I
  have := standardIntersectionTensorDivisor_formallySmooth R K n f hf I
  have hresult :=
    RecordedMixedDenominatorReduction.exists_recorded_reduction_with_residue
    R K P A PK AK (LocalParameterBaseChange.complement_commutes R K P A) t
    (standardIntersectionEquation_mul_injective R n f hf hf0 I)
    (standardIntersectionRegularFormMap_injective R n f hf hf0 I)
    fR gR fK gK
    (standardIntersectionTensorEquation_mul_injective R K n f hf I hf0)
    (standardIntersectionTensorRegularFormMap_injective R K n f hf I hf0)
    q M source current hsource hbound records hden eta heta hx
  let gamma := Classical.choose hresult
  have hwitness := Classical.choose_spec hresult
  let w := Classical.choose hwitness
  have hdata := Classical.choose_spec hwitness
  let hlog := Classical.choose hdata.2.2
  have hres := Classical.choose_spec hdata.2.2
  refine ⟨gamma, w, hdata.1, hdata.2.1, hlog, ?_⟩
  unfold standardIntersectionTensorIntrinsicResidue
  refine (IntrinsicLogarithmicResidue.residueEquiv_apply K PK AK tK
    (standardIntersectionTensorEquation_mul_injective R K n f hf I hf0)
    (standardIntersectionTensorRegularFormMap_injective R K n f hf I hf0) q _).trans ?_
  refine hres.trans ?_
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun z : Forms K BK q =>
    (algebraMap R K (records j).denominator)⁻¹ • z)
    (standardIntersection_residueNumerator_integral R K n f hf I q (w j))

end Projective.Hypersurface
