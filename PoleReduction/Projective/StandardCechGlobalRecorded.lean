import PoleReduction.Projective.StandardCechGlobalAugmentation
import PoleReduction.Projective.StandardCechRecordedForms

/-!
# Empty histories for actual integral global forms

Every original integral global restriction is a single initial summand,
with original scalar one and no integration weights.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

open scoped TensorProduct

namespace Projective.Hypersurface

open DifferentialForms LogarithmicLocalizedForms LogarithmicPrincipalParts

universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] {n d : Nat}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower deRhamStandardIntersectionCoefficientSMul

private theorem mixedInputForm_singleton_one
    (A AK : Type u) [CommRing A] [CommRing AK]
    [Algebra R A] [Algebra R AK] [Algebra K AK] [Algebra A AK]
    [IsScalarTower R A AK] [IsScalarTower R K AK] [SMulCommClass K A AK]
    (q : Nat) (eta : Forms R A q) :
    ActualMixedDenominatorForms.mixedInputForm R K A AK q
        (fun _ : PUnit => (1 : R)) (fun _ => eta) =
      relativeFormMap R K A AK q eta := by
  simp only [ActualMixedDenominatorForms.mixedInputForm, Fintype.sum_unique, map_one, inv_one]
  apply Subtype.ext
  exact one_smul K _

variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) (hd : 0 < d)

/-- The initial finite records consist of one actual integral global
restriction per chart, original scalar one, and no integration weights. -/
def standardCechGlobalRecorded (q m : Nat)
    (w : Forms R (ComplementRing R (n + 1) f) q)
    (hw : w ∈ complementGeometricPoleForms R f hf q m) :
    StandardCechRecordedForms R (n + 1) f hf 1 m 0 0 q :=
  fun I => StandardRecordedForm.initial 1 m
    (standardGlobalFormRestriction R (n + 1) f hf I.val q w)
    (standardGlobalFormRestriction_mem_pole R f hf hd I.val q m w hw)

/-- The retained depth-zero integral witnesses represent the actual global augmentation. -/
theorem standardCechGlobalRecorded_value (q m : Nat)
    (w : Forms R (ComplementRing R (n + 1) f) q)
    (hw : w ∈ complementGeometricPoleForms R f hf q m) :
    (standardCechGlobalRecorded R f hf hd q m w hw).value K =
      standardCechGlobalAugmentation R K (n + 1) f hf q w := by
  funext I
  change ActualMixedDenominatorForms.mixedInputForm R K
      (StandardComplementIntersectionRing R (n + 1) f hf I.val)
      (TensorStandardComplementIntersectionRing R K (n + 1) f hf I.val) q
      (fun _ : PUnit => (DecreasingDenominatorRecords.Record.initial R m (1 : R)).denominator)
      (fun _ => standardGlobalFormRestriction R (n + 1) f hf I.val q w) =
    relativeFormMap R K (StandardComplementIntersectionRing R (n + 1) f hf I.val)
      (TensorStandardComplementIntersectionRing R K (n + 1) f hf I.val) q
      (standardGlobalFormRestriction R (n + 1) f hf I.val q w)
  simp only [DecreasingDenominatorRecords.Record.denominator_initial]
  exact mixedInputForm_singleton_one R K
    (StandardComplementIntersectionRing R (n + 1) f hf I.val)
    (TensorStandardComplementIntersectionRing R K (n + 1) f hf I.val) q
    (standardGlobalFormRestriction R (n + 1) f hf I.val q w)

end Projective.Hypersurface
