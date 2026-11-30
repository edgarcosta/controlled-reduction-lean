import PoleReduction.Projective.StandardRecordedForms
import PoleReduction.Projective.StandardIntersectionReduction

/-!
# Local reduction of an actual recorded descent term

The logarithmic-derivative hypothesis concerns the total form represented
by the finite witnesses. The theorem supplies the next actual integral
correction witnesses and integral residue numerators. It does not assume
logarithmic derivatives of the individual summands.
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
attribute [local instance] standardIntersectionTensorDivisor_formallySmooth

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
  (I : StandardIntersectionIndex n)

local notation "P" => StandardIntersectionRing R n I.val
local notation "A" => StandardComplementIntersectionRing R n f hf I
local notation "PK" => TensorStandardIntersectionRing R K n I
local notation "AK" => TensorStandardComplementIntersectionRing R K n f hf I
local notation "t" => standardIntersectionEquation R n f hf I
local notation "tK" => algebraMap P PK t
local notation "BK" => PK ⧸ Ideal.span {tK}

variable [IsDomain R] [Module.Flat R K] [CharZero K] (hf0 : f ≠ 0)
  [Smooth (divisorToBase R n f hf)]

set_option maxHeartbeats 1000000 in
-- The dependent local reduction and residue transport normalize the actual intersection rings.
/-- One local integration of the actual total form increases every history
length by one; its logarithmic residue retains only the incoming histories. -/
theorem standardRecordedForm_exists_reduction {c : R} {m depth q : Nat}
    (hc : algebraMap R K c ≠ 0) (hm : 1 ≤ m)
    (x : StandardRecordedForm R n f hf I c m depth (q + 1))
    (hx : standardIntersectionTensorExteriorDerivative R K n f hf I (q + 1)
        (x.value K) ∈ standardIntersectionTensorLogarithmicForms R K n f hf I (q + 2)) :
    ∃ gamma : ∀ j : x.Index, Fin (x.current j - 1) → Forms R A q,
      ∃ hgamma : StandardRecordedForm.correctionPoleBounds x gamma,
        ∃ w : x.Index → Forms R P q,
        ∃ hlog : x.value K -
            standardIntersectionTensorExteriorDerivative R K n f hf I q
              ((x.correction gamma hgamma).value K) ∈
              standardIntersectionTensorLogarithmicForms R K n f hf I (q + 1),
          standardIntersectionTensorIntrinsicResidue R K n f hf I hf0 q
              ⟨(regularLocalizedForms K PK AK (q + 1)).mkQ
                (x.value K - standardIntersectionTensorExteriorDerivative R K n f hf I q
                  ((x.correction gamma hgamma).value K)), hlog⟩ =
            ∑ j : x.Index, (algebraMap R K (x.records j).denominator)⁻¹ •
              relativeFormMap R K (StandardDivisorIntersectionRing R n f hf I) BK q
                (formMap R P (StandardDivisorIntersectionRing R n f hf I) q (w j)) := by
  have hresult :=
    standardIntersectionRecordedReduction R K n f hf I hf0 q m
      (fun _ : x.Index => m) x.current (fun _ => hm)
      (fun j => (x.records j).path.current_le_source.trans (Nat.le_succ m))
      x.records (fun j => by simpa only [x.originalScalar_eq] using hc)
      x.numerator x.numerator_mem hx
  let gamma := Classical.choose hresult
  have hwitness := Classical.choose_spec hresult
  let w := Classical.choose hwitness
  have hdata := Classical.choose_spec hwitness
  have hgamma : StandardRecordedForm.correctionPoleBounds x gamma := hdata.1
  let hlog := Classical.choose hdata.2.2
  have hres := Classical.choose_spec hdata.2.2
  have hbeta : (x.correction gamma hgamma).value K =
      RecordedMixedDenominatorReduction.correctionForm R K A AK q x.records gamma :=
    StandardRecordedForm.value_correction x gamma hgamma K
  have hlog' : x.value K -
      standardIntersectionTensorExteriorDerivative R K n f hf I q
        ((x.correction gamma hgamma).value K) ∈
        standardIntersectionTensorLogarithmicForms R K n f hf I (q + 1) := by
    rw [hbeta]
    exact hlog
  refine ⟨gamma, hgamma, w, hlog', ?_⟩
  refine (congrArg (standardIntersectionTensorIntrinsicResidue R K n f hf I hf0 q)
    ?_).trans hres
  apply Subtype.ext
  exact congrArg ((regularLocalizedForms K PK AK (q + 1)).mkQ)
    (congrArg (fun z => x.value K -
      standardIntersectionTensorExteriorDerivative R K n f hf I q z) hbeta)

end Projective.Hypersurface
