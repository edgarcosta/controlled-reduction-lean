import PoleReduction.Projective.StandardComplementConstantExterior
import PoleReduction.Projective.FormCoefficientRestriction

/-!
# Closed compatible images of the supported constant exterior model

The actual coefficient-zero realization is closed. Its restrictions agree
on supported forms because every basis vector involved names a chart
already present. No primitive is chosen, and no compatibility of choices
is assumed.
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

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
local notation "L" => CHK.LaurentRing (ι := Fin (n + 1)) R

local instance (priority := 2700) standardComplementConstantFormCoefficientTower
    (I : StandardIntersectionIndex n) (q : Nat) :
    IsScalarTower R K (Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q) :=
  principalPartBaseChangeRelativeTower R K
    (TensorStandardComplementIntersectionRing R K n f hf I) q

/-- Every actual normalized equation wedge is closed. -/
theorem standardComplementNormalizedEquationWedge_closed
    (I : StandardIntersectionIndex n) (q : Nat) (v : Fin q → Fin (n + 1)) :
    exteriorDerivative K (TensorStandardComplementIntersectionRing R K n f hf I)
      (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I)) q
        (standardComplementNormalizedEquationWedge R K n f hf I q v) = 0 :=
  exteriorDerivative_normalizedUnitLogarithmicWedge K _
    (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I))
    (-((d : K)⁻¹)) q (fun k => standardComplementChartEquationUnit R K n f hf I (v k))

/-- A normalized equation wedge restricts to the same wedge if all its charts are present. -/
theorem standardComplementNormalizedEquationWedge_restriction
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (q : Nat) (v : Fin q → Fin (n + 1)) (hv : ∀ k, v k ∈ I.val) :
    formMapOfHom K _ _ (tensorStandardComplementIntersectionMap R K n f hf hIJ) q
      (standardComplementNormalizedEquationWedge R K n f hf I q v) =
        standardComplementNormalizedEquationWedge R K n f hf J q v := by
  have hu : (fun k => Units.map
      (tensorStandardComplementIntersectionMap R K n f hf hIJ).toMonoidHom
        (standardComplementChartEquationUnit R K n f hf I (v k))) =
        fun k => standardComplementChartEquationUnit R K n f hf J (v k) := by
    funext k
    exact standardComplementChartEquationUnit_restriction R K n f hf hIJ (v k) (hv k)
  exact (formMapOfHom_normalizedUnitLogarithmicWedge K _ _
    (tensorStandardComplementIntersectionMap R K n f hf hIJ) (-((d : K)⁻¹)) q _).trans
      (congrArg (normalizedUnitLogarithmicWedge K _ (-((d : K)⁻¹)) q) hu)

set_option maxHeartbeats 1600000 in
-- Compare the original and generic coefficient actions on the actual form modules.
/-- The coefficient-zero realization takes every form to a closed actual generic form. -/
theorem standardLaurentConstantToComplement_closed
    (I : StandardIntersectionIndex n) (q : Nat) (w : Forms R L q) :
    exteriorDerivative K (TensorStandardComplementIntersectionRing R K n f hf I)
      (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I)) q
        (standardLaurentConstantToComplement R K n f hf I q w) = 0 := by
  let D' : Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q →ₗ[R]
      Forms K (TensorStandardComplementIntersectionRing R K n f hf I) (q + 1) :=
    formCoefficientRestrictScalars R K
      (TensorStandardComplementIntersectionRing R K n f hf I)
      (TensorStandardComplementIntersectionRing R K n f hf I) q (q + 1)
    (exteriorDerivative K (TensorStandardComplementIntersectionRing R K n f hf I)
      (MvPolynomial.map (algebraMap R K)
        (standardComplementIntersectionPolynomial R n f hf I)) q)
  have h : D'.comp (standardComplementConstantRealization R K n f hf I q) = 0 := by
    apply ((Pi.basisFun R (Fin (n + 1))).exteriorPower q).ext
    intro s
    change D' (constantExteriorRealization R _ _
      (standardComplementNormalizedEquationVector R K n f hf I) q
        ((Pi.basisFun R (Fin (n + 1))).exteriorPower q s)) = 0
    rw [constantExteriorRealization_basis]
    exact standardComplementNormalizedEquationWedge_closed R K n f hf I q _
  exact LinearMap.congr_fun h (standardLaurentConstantExterior R n q w)

set_option maxHeartbeats 1600000 in
-- Restriction is checked in the same actual coefficient-linear exterior modules.
/-- The actual realization commutes with restriction on the supported constant model. -/
theorem standardLaurentConstantToComplement_restriction
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (w : Forms R L q) (hw : w ∈ standardLaurentZeroSupportedForms R n I.val q) :
    formMapOfHom K _ _ (tensorStandardComplementIntersectionMap R K n f hf hIJ) q
      (standardLaurentConstantToComplement R K n f hf I q w) =
        standardLaurentConstantToComplement R K n f hf J q w := by
  let F : Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q →ₗ[R]
      Forms K (TensorStandardComplementIntersectionRing R K n f hf J) q :=
    formCoefficientRestrictScalars R K
      (TensorStandardComplementIntersectionRing R K n f hf I)
      (TensorStandardComplementIntersectionRing R K n f hf J) q q
    (formMapOfHom K (TensorStandardComplementIntersectionRing R K n f hf I)
      (TensorStandardComplementIntersectionRing R K n f hf J)
      (tensorStandardComplementIntersectionMap R K n f hf hIJ) q)
  let left := F.comp (standardLaurentConstantToComplement R K n f hf I q)
  let right := standardLaurentConstantToComplement R K n f hf J q
  change left w = right w
  rw [standardLaurentZeroSupportedForms_eq_span] at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨s, hs, rfl⟩ := hw
      change F (standardLaurentConstantToComplement R K n f hf I q _) =
        standardLaurentConstantToComplement R K n f hf J q _
      rw [standardLaurentConstantToComplement_basis, standardLaurentConstantToComplement_basis]
      exact standardComplementNormalizedEquationWedge_restriction R K n f hf hIJ q _
        (fun k => hs (Finset.orderEmbOfFin_mem s.val s.property k))
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => simp only [map_smul, hx]

/-- The actual supported constant model mapped to the actual generic complement forms. -/
def standardLaurentZeroSupportedToComplement (I : StandardIntersectionIndex n) (q : Nat) :
    standardLaurentZeroSupportedForms R n I.val q →ₗ[R]
      Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q :=
  (standardLaurentConstantToComplement R K n f hf I q).comp
    (standardLaurentZeroSupportedForms R n I.val q).subtype

/-- The map on an actual ratio wedge is the corresponding actual generic coordinate-unit wedge. -/
theorem standardLaurentConstantToComplement_ratioWedge [CharZero K]
    (hd : 0 < d) (I : StandardIntersectionIndex n)
    (i : Fin (n + 1)) (hi : i ∈ I.val) (q : Nat)
    (v : Fin q → Fin (n + 1)) (hv : ∀ k, v k ∈ I.val) :
    standardLaurentConstantToComplement R K n f hf I q
      (standardIntersectionFormToLaurent R n I q
        (standardIntersectionLogarithmicRatioWedge R n I i hi q v hv)) =
      exteriorPower.ιMulti (TensorStandardComplementIntersectionRing R K n f hf I) q
        (fun k => (↑(tensorStandardComplementCoordinateUnit R K n f hf I i (v k) hi (hv k))⁻¹ :
          TensorStandardComplementIntersectionRing R K n f hf I) •
            D K (TensorStandardComplementIntersectionRing R K n f hf I)
              (tensorStandardComplementCoordinateUnit R K n f hf I i (v k) hi (hv k) :
                TensorStandardComplementIntersectionRing R K n f hf I)) := by
  exact (congrArg (standardLaurentConstantToComplement R K n f hf I q)
    (standardIntersectionLogarithmicRatioWedge_toLaurent R n I i hi q v hv)).trans
      ((standardLaurentConstantToComplement_sub_anchor R K n f hf I q i v).trans
        (congrArg (exteriorPower.ιMulti _ q) (funext fun k =>
          standardComplementNormalizedEquationVector_difference R K n f hf hd I i (v k) hi (hv k))))

end Projective.Hypersurface
