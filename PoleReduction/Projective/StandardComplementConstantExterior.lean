import PoleReduction.Projective.StandardComplementNormalizedEquations
import PoleReduction.Projective.NormalizedUnitLogarithmicWedge
import PoleReduction.Projective.StandardLaurentConstantExterior
import PoleReduction.Projective.StandardLaurentZeroExteriorSequence

/-!
# The actual supported constant exterior model maps to the generic complement

Each free coordinate vector maps to its normalized actual chart equation
differential. Exterior realization keeps every original constant
coefficient. The map is defined on the ambient Laurent form module using
coefficient zero; on the supported zero-weight submodule it commutes with
restriction and its values are closed actual generic complement forms.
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

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
local notation "L" => CHK.LaurentRing (ι := Fin (n + 1)) R

local instance (priority := 2600) standardComplementConstantFormModule
    (I : StandardIntersectionIndex n) (q : Nat) :
    Module R (Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q) :=
  formsScalarModule K (TensorStandardComplementIntersectionRing R K n f hf I) R q

/-- The normalized actual equation differential as a Kaehler vector. -/
def standardComplementNormalizedEquationVector (I : StandardIntersectionIndex n)
    (j : Fin (n + 1)) :
    KaehlerDifferential K (TensorStandardComplementIntersectionRing R K n f hf I) :=
  -((d : K)⁻¹) •
    ((↑(standardComplementChartEquationUnit R K n f hf I j)⁻¹ :
      TensorStandardComplementIntersectionRing R K n f hf I) •
        D K (TensorStandardComplementIntersectionRing R K n f hf I)
          (standardComplementChartEquationUnit R K n f hf I j :
            TensorStandardComplementIntersectionRing R K n f hf I))

/-- The vector is exactly the already proved normalized logarithmic one-form. -/
theorem standardComplementNormalizedEquationVector_form (I : StandardIntersectionIndex n)
    (j : Fin (n + 1)) :
    (exteriorPower.oneEquiv (TensorStandardComplementIntersectionRing R K n f hf I)
      (KaehlerDifferential K (TensorStandardComplementIntersectionRing R K n f hf I))).symm
        (standardComplementNormalizedEquationVector R K n f hf I j) =
          standardComplementNormalizedEquationForm R K n f hf I j := by
  exact normalizedUnitLogarithmicVector_form K _ _ _

/-- Actual equation vectors have the coordinate-ratio logarithmic difference. -/
theorem standardComplementNormalizedEquationVector_difference [CharZero K]
    (hd : 0 < d) (I : StandardIntersectionIndex n)
    (i j : Fin (n + 1)) (hi : i ∈ I.val) (hj : j ∈ I.val) :
    standardComplementNormalizedEquationVector R K n f hf I j -
      standardComplementNormalizedEquationVector R K n f hf I i =
        (↑(tensorStandardComplementCoordinateUnit R K n f hf I i j hi hj)⁻¹ :
          TensorStandardComplementIntersectionRing R K n f hf I) •
            D K (TensorStandardComplementIntersectionRing R K n f hf I)
              (tensorStandardComplementCoordinateUnit R K n f hf I i j hi hj :
                TensorStandardComplementIntersectionRing R K n f hf I) := by
  apply (exteriorPower.oneEquiv (TensorStandardComplementIntersectionRing R K n f hf I)
    (KaehlerDifferential K (TensorStandardComplementIntersectionRing R K n f hf I))).symm.injective
  let E := (exteriorPower.oneEquiv (TensorStandardComplementIntersectionRing R K n f hf I)
    (KaehlerDifferential K (TensorStandardComplementIntersectionRing R K n f hf I))).symm
  exact (E.map_sub _ _).trans
    ((congrArg₂ (fun x y => x - y)
      (standardComplementNormalizedEquationVector_form R K n f hf I j)
      (standardComplementNormalizedEquationVector_form R K n f hf I i)).trans
      ((standardComplementNormalizedEquationForm_difference R K n f hf hd I i j hi hj).trans
        (E.map_smul _ _).symm))

/-- A normalized wedge of actual logarithmic chart equation differentials. -/
def standardComplementNormalizedEquationWedge (I : StandardIntersectionIndex n)
    (q : Nat) (v : Fin q → Fin (n + 1)) :
    Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q :=
  exteriorPower.ιMulti (TensorStandardComplementIntersectionRing R K n f hf I) q
    (fun k => standardComplementNormalizedEquationVector R K n f hf I (v k))

/-- Free constant exterior realization into the actual generic complement. -/
def standardComplementConstantRealization (I : StandardIntersectionIndex n) (q : Nat) :
    (⋀[R]^q (Fin (n + 1) → R)) →ₗ[R]
      Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q :=
  constantExteriorRealization R (TensorStandardComplementIntersectionRing R K n f hf I)
    (KaehlerDifferential K (TensorStandardComplementIntersectionRing R K n f hf I))
    (standardComplementNormalizedEquationVector R K n f hf I) q

/-- The coefficient-zero realization keeps the original integral constants. -/
def standardLaurentConstantToComplement (I : StandardIntersectionIndex n) (q : Nat) :
    Forms R L q →ₗ[R] Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q :=
  (standardComplementConstantRealization R K n f hf I q).comp
    (standardLaurentConstantExterior R n q)

/-- Each actual logarithmic coordinate basis wedge maps to its normalized equation wedge. -/
theorem standardLaurentConstantToComplement_basis (I : StandardIntersectionIndex n)
    (q : Nat) (s : Set.powersetCard (Fin (n + 1)) q) :
    standardLaurentConstantToComplement R K n f hf I q (standardLaurentExteriorBasis R n q s) =
      standardComplementNormalizedEquationWedge R K n f hf I q
        (Set.powersetCard.ofFinEmbEquiv.symm s) := by
  rw [standardLaurentConstantToComplement, LinearMap.comp_apply,
    standardLaurentConstantExterior_basis]
  exact constantExteriorRealization_basis R _ _ _ q s

/-- The difference comparison is an actual exterior universal-property identity. -/
theorem standardLaurentConstantToComplement_sub_anchor (I : StandardIntersectionIndex n)
    (q : Nat) (i : Fin (n + 1)) (v : Fin q → Fin (n + 1)) :
    standardLaurentConstantToComplement R K n f hf I q
      (exteriorPower.ιMulti L q (fun k =>
        standardLaurentLogarithmicBasis R n (v k) - standardLaurentLogarithmicBasis R n i)) =
      exteriorPower.ιMulti (TensorStandardComplementIntersectionRing R K n f hf I) q
        (fun k => standardComplementNormalizedEquationVector R K n f hf I (v k) -
          standardComplementNormalizedEquationVector R K n f hf I i) := by
  exact (congrArg (standardComplementConstantRealization R K n f hf I q)
    (standardLaurentConstantExterior_sub_anchor R n q i v)).trans
      (constantExteriorRealization_sub_anchor R _ _ _ q i v)

end Projective.Hypersurface
