import PoleReduction.Projective.StandardComplementSupportedMap
import PoleReduction.Projective.RelativeUnitLogarithmicWedge
import PoleReduction.Projective.AmbientStandardCechScalarExtension

/-!
# The supported model agrees with actual ambient inclusion on the Euler kernel

The explicit zero-weight ambient preimage is a finite integral sum of
actual coordinate-ratio logarithmic wedges. Both maps have the same value
on each such wedge by the proved normalized-equation difference identity.
Thus the comparison has the actual original ambient forms as its source.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct BigOperators
open KaehlerDifferential

namespace Projective.Hypersurface

open DifferentialForms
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
attribute [local instance 2100] numeratorCoefficientTower principalPartsIntermediateTower
  deRhamStandardIntersectionCoefficientSMul standardAnchorChartCoefficientSMul
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization
attribute [local instance 2500] standardCechIntersectionFormsModule
attribute [local instance 2600] standardComplementConstantFormModule
attribute [local instance 2700] standardComplementConstantFormCoefficientTower

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
local notation "L" => CHK.LaurentRing (ι := Fin (n + 1)) R

local instance (priority := 2600) standardAmbientConstantGenericFormModule
    (I : StandardIntersectionIndex n) (q : Nat) :
    Module R (Forms K (TensorStandardIntersectionRing R K n I) q) :=
  formsScalarModule K (TensorStandardIntersectionRing R K n I) R q

local instance (priority := 2700) standardAmbientConstantGenericFormTower
    (I : StandardIntersectionIndex n) (q : Nat) :
    IsScalarTower R K (Forms K (TensorStandardIntersectionRing R K n I) q) :=
  principalPartBaseChangeRelativeTower R K (TensorStandardIntersectionRing R K n I) q

/-- The actual original ambient form extended to the coefficient field and included
in the complement. -/
def standardIntersectionToGenericComplementForm (I : StandardIntersectionIndex n) (q : Nat) :
    Forms R (StandardIntersectionRing R n I.val) q →ₗ[R]
      Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q :=
  (formCoefficientRestrictScalars R K (TensorStandardIntersectionRing R K n I)
    (TensorStandardComplementIntersectionRing R K n f hf I) q q
    (formMap K (TensorStandardIntersectionRing R K n I)
      (TensorStandardComplementIntersectionRing R K n f hf I) q)).comp
      (relativeFormMap R K (StandardIntersectionRing R n I.val)
        (TensorStandardIntersectionRing R K n I) q)

/-- Actual ambient inclusion carries the original ratio wedge to its displayed
generic unit wedge. -/
theorem standardIntersectionToGenericComplementForm_ratioWedge
    (I : StandardIntersectionIndex n) (i : Fin (n + 1)) (hi : i ∈ I.val)
    (q : Nat) (v : Fin q → Fin (n + 1)) (hv : ∀ k, v k ∈ I.val) :
    standardIntersectionToGenericComplementForm R K n f hf I q
      (standardIntersectionLogarithmicRatioWedge R n I i hi q v hv) =
      exteriorPower.ιMulti (TensorStandardComplementIntersectionRing R K n f hf I) q
        (fun k => (↑(tensorStandardComplementCoordinateUnit R K n f hf I i (v k) hi (hv k))⁻¹ :
          TensorStandardComplementIntersectionRing R K n f hf I) •
            D K (TensorStandardComplementIntersectionRing R K n f hf I)
              (tensorStandardComplementCoordinateUnit R K n f hf I i (v k) hi (hv k) :
                TensorStandardComplementIntersectionRing R K n f hf I)) := by
  change formMap K (TensorStandardIntersectionRing R K n I)
    (TensorStandardComplementIntersectionRing R K n f hf I) q
      (relativeFormMap R K (StandardIntersectionRing R n I.val)
        (TensorStandardIntersectionRing R K n I) q
        (exteriorPower.ιMulti (StandardIntersectionRing R n I.val) q
          (fun k => (↑(standardIntersectionCoordinateUnit R n I i (v k) hi (hv k))⁻¹ :
            StandardIntersectionRing R n I.val) •
              D R (StandardIntersectionRing R n I.val)
                (standardIntersectionCoordinateUnit R n I i (v k) hi (hv k) :
                  StandardIntersectionRing R n I.val)))) = _
  exact (congrArg (formMap K (TensorStandardIntersectionRing R K n I)
    (TensorStandardComplementIntersectionRing R K n f hf I) q)
      (relativeFormMap_unitLogarithmicWedge R K (StandardIntersectionRing R n I.val)
        (TensorStandardIntersectionRing R K n I) q
          (fun k => standardIntersectionCoordinateUnit R n I i (v k) hi (hv k)))).trans
      (formMap_unitLogarithmicWedge K (TensorStandardIntersectionRing R K n I)
        (TensorStandardComplementIntersectionRing R K n f hf I) q
          (fun k => Units.map (algebraMap (StandardIntersectionRing R n I.val)
            (TensorStandardIntersectionRing R K n I)).toMonoidHom
              (standardIntersectionCoordinateUnit R n I i (v k) hi (hv k))))

set_option maxHeartbeats 1600000 in
-- Compare the actual integral coefficients through both scalar-linear exterior maps.
/-- On the actual supported Euler kernel, realization equals inclusion of the explicit
ambient preimage. -/
theorem standardLaurentZeroHorizontalToComplement_agrees [CharZero K]
    (hd : 0 < d) (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R L q) (hw : w ∈ standardLaurentZeroHorizontalForms R n I.val q) :
    standardLaurentConstantToComplement R K n f hf I q w =
      standardIntersectionToGenericComplementForm R K n f hf I q
        (standardIntersectionZeroWeightPreimage R n I q w) := by
  classical
  let G := (standardLaurentConstantToComplement R K n f hf I q).comp
    (standardIntersectionFormToLaurent R n I q)
  let F := standardIntersectionToGenericComplementForm R K n f hf I q
  have hagree (s : Set.powersetCard (Fin (n + 1)) q) (hs : s.val ⊆ I.val) :
      G (standardIntersectionLogarithmicRatioWedge R n I I.anchor I.anchor_mem q
        (Set.powersetCard.ofFinEmbEquiv.symm s)
        (fun k => hs (Finset.orderEmbOfFin_mem s.val s.property k))) =
      F (standardIntersectionLogarithmicRatioWedge R n I I.anchor I.anchor_mem q
        (Set.powersetCard.ofFinEmbEquiv.symm s)
        (fun k => hs (Finset.orderEmbOfFin_mem s.val s.property k))) :=
    (standardLaurentConstantToComplement_ratioWedge
      R K n f hf hd I I.anchor I.anchor_mem q _ _).trans
      (standardIntersectionToGenericComplementForm_ratioWedge R K n f hf I
        I.anchor I.anchor_mem q _ _).symm
  have hp : G (standardIntersectionZeroWeightPreimage R n I q w) =
      F (standardIntersectionZeroWeightPreimage R n I q w) := by
    rw [standardIntersectionZeroWeightPreimage, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s.val ⊆ I.val
    · rw [dite_eq_left hs, map_smul, map_smul, hagree s hs]
    · rw [dite_eq_right hs, map_zero, map_zero]
  exact (congrArg (standardLaurentConstantToComplement R K n f hf I q)
    (standardIntersectionZeroWeightPreimage_toLaurent R n I q w hw).symm).trans hp

end Projective.Hypersurface

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] [CharZero K] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2600] standardComplementConstantFormModule
variable {d : Nat} (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

/-- The comparison starts at the actual original zero-weight ambient form,
with no lift hypothesis. -/
theorem standardIntersectionZeroWeightToComplement_agrees (hd : 0 < d)
    (I : StandardIntersectionIndex (n + 1)) (q : Nat)
    (w : Forms R (StandardIntersectionRing R (n + 1) I.val) q)
    (hw : w ∈ standardIntersectionFormWeight R (n + 1) I q 0) :
    standardLaurentConstantToComplement R K (n + 1) f hf I q
      (standardIntersectionFormToLaurent R (n + 1) I q w) =
        standardIntersectionToGenericComplementForm R K (n + 1) f hf I q w := by
  have hh := standardIntersectionFormWeight_zero_image R (n + 1) I q hw
  have hp : standardIntersectionZeroWeightPreimage R (n + 1) I q
      (standardIntersectionFormToLaurent R (n + 1) I q w) = w :=
    standardIntersectionFormToLaurent_injective R n I q
      (standardIntersectionZeroWeightPreimage_toLaurent R (n + 1) I q _ hh)
  exact (standardLaurentZeroHorizontalToComplement_agrees R K (n + 1) f hf hd I q _ hh).trans
    (congrArg (standardIntersectionToGenericComplementForm R K (n + 1) f hf I q) hp)

end Projective.Hypersurface
