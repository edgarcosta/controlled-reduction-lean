import PoleReduction.Projective.TensorStandardIntersectionRestriction
import PoleReduction.Projective.RecordedMixedDenominatorReduction

/-!
# Restriction retains actual mixed denominator records

The actual tensor restriction commutes with integral scalar extension.
Consequently it preserves every incoming scalar and every complete appended
record in mixed input and correction sums.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped TensorProduct
open AlgebraicGeometry

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms

universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] (n : Nat)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
  TensorPrincipalPartBaseChange.tensorComplementIsLocalization
  TensorPrincipalPartBaseChange.tensorComplementMapIsLocalization
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower
attribute [local instance 2100] jetFormsScalarTower principalPartsIntermediateTower
  deRhamStandardIntersectionCoefficientSMul
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization
attribute [local instance] standardIntersectionTensorDivisor_formallySmooth

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
  {I J L : StandardIntersectionIndex n}

local notation "Pi" => StandardIntersectionRing R n I.val
local notation "Pj" => StandardIntersectionRing R n J.val
local notation "Ai" => StandardComplementIntersectionRing R n f hf I
local notation "Aj" => StandardComplementIntersectionRing R n f hf J
local notation "PiK" => TensorStandardIntersectionRing R K n I
local notation "PjK" => TensorStandardIntersectionRing R K n J
local notation "AiK" => TensorStandardComplementIntersectionRing R K n f hf I
local notation "AjK" => TensorStandardComplementIntersectionRing R K n f hf J
local notation "ti" => standardIntersectionEquation R n f hf I
local notation "tj" => standardIntersectionEquation R n f hf J
local notation "tiK" => algebraMap Pi PiK ti
local notation "tjK" => algebraMap Pj PjK tj

/-- Restriction retains every incoming scalar in the actual mixed sum. -/
theorem tensorStandardComplementIntersectionMap_mixedInputForm {E : Type*} [Fintype E]
    (hIJ : I.val ⊆ J.val) (q : Nat) (c : E → R) (eta : E → Forms R Ai q) :
    formMapOfHom K AiK AjK (tensorStandardComplementIntersectionMap R K n f hf hIJ) q
        (ActualMixedDenominatorForms.mixedInputForm R K Ai AiK q c eta) =
      ActualMixedDenominatorForms.mixedInputForm R K Aj AjK q c
        (fun e => formMapOfHom R Ai Aj (standardComplementIntersectionMap R n f hf hIJ)
          q (eta e)) := by
  unfold ActualMixedDenominatorForms.mixedInputForm
  simp only [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact ((formMapOfHom K AiK AjK (tensorStandardComplementIntersectionMap R K n f hf hIJ)
    q).map_smul ((algebraMap R K (c e))⁻¹) (relativeFormMap R K Ai AiK q (eta e))).trans
      (congrArg (fun w : Forms K AjK q => (algebraMap R K (c e))⁻¹ • w)
        (tensorStandardComplementIntersectionMap_relativeFormMap R K n f hf hIJ q (eta e)))

/-- Restriction retains the full appended denominator record of each actual correction. -/
theorem tensorStandardComplementIntersectionMap_correctionForm {E : Type*} [Fintype E]
    {source current : E → Nat} (hIJ : I.val ⊆ J.val) (q : Nat)
    (records : ∀ e, DecreasingDenominatorRecords.Record R (source e) (current e))
    (gamma : ∀ e, Fin (current e - 1) → Forms R Ai q) :
    formMapOfHom K AiK AjK (tensorStandardComplementIntersectionMap R K n f hf hIJ) q
        (RecordedMixedDenominatorReduction.correctionForm R K Ai AiK q records gamma) =
      RecordedMixedDenominatorReduction.correctionForm R K Aj AjK q records
        (fun e i => formMapOfHom R Ai Aj (standardComplementIntersectionMap R n f hf hIJ)
          q (gamma e i)) := by
  unfold RecordedMixedDenominatorReduction.correctionForm
  simp only [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact ((formMapOfHom K AiK AjK (tensorStandardComplementIntersectionMap R K n f hf hIJ)
    q).map_smul
      ((algebraMap R K (DecreasingDenominatorRecords.extendFamily records e).denominator)⁻¹)
      (relativeFormMap R K Ai AiK q (gamma e.1 e.2))).trans
        (congrArg (fun w : Forms K AjK q =>
          (algebraMap R K (DecreasingDenominatorRecords.extendFamily records e).denominator)⁻¹ • w)
          (tensorStandardComplementIntersectionMap_relativeFormMap
            R K n f hf hIJ q (gamma e.1 e.2)))

end Projective.Hypersurface
