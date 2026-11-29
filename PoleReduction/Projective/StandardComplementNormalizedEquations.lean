import PoleReduction.Projective.StandardCechHyperplaneBoundary
import PoleReduction.Projective.StandardIntersectionLogarithmicRatioWedge

/-!
# Compatible normalized equation differentials on actual intersections

For a chart present on an intersection, its divisor equation is restricted
from its actual singleton chart. The normalized logarithmic differentials
are closed and compatible with further restriction. Their differences are
the actual coordinate-ratio logarithmic differentials, with the sign used
by the original right-minus-left Cech convention.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
open KaehlerDifferential

namespace Projective.DifferentialForms

universe u
variable (K A : Type u) [Field K] [CharZero K] [CommRing A] [Algebra K A]

/-- Normalizing the logarithm of a degree-powered unit transition has the positive ratio sign. -/
theorem normalizedUnitLogarithmic_difference (d : Nat) (hd : 0 < d)
    (u v w : Aˣ) (h : v = u ^ d * w) :
    -((d : K)⁻¹) • unitLogarithmicForm K A w -
      -((d : K)⁻¹) • unitLogarithmicForm K A v = unitLogarithmicForm K A u := by
  have hdiff : unitLogarithmicForm K A w - unitLogarithmicForm K A v =
      -(d • unitLogarithmicForm K A u) := by
    rw [h, unitLogarithmicForm_mul, unitLogarithmicForm_pow]
    abel
  rw [← smul_sub, hdiff, ← Nat.cast_smul_eq_nsmul K, smul_neg, neg_smul,
    neg_neg, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)), one_smul]

end Projective.DifferentialForms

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

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
attribute [local instance 2500] standardCechIntersectionFormsModule

/-- Each equation is the literal restriction from its chart; absent charts receive the unit one. -/
def standardComplementChartEquationUnit (I : StandardIntersectionIndex n) (j : Fin (n + 1)) :
    (TensorStandardComplementIntersectionRing R K n f hf I)ˣ :=
  if hj : j ∈ I.val then
    Units.map (tensorStandardComplementIntersectionMap R K n f hf
      (show (StandardCechIndex.singleton j).val.val ⊆ I.val from by
        simpa [StandardCechIndex.singleton, FiniteOrderedCech.Index.singleton]
          using Finset.singleton_subset_iff.mpr hj)).toMonoidHom
      (tensorStandardComplementEquationUnit R K n f hf (StandardCechIndex.singleton j).val)
  else 1

/-- On a chart present in the intersection, the unit is its actual singleton restriction. -/
theorem standardComplementChartEquationUnit_of_mem (I : StandardIntersectionIndex n)
    (j : Fin (n + 1)) (hj : j ∈ I.val) :
    standardComplementChartEquationUnit R K n f hf I j =
      Units.map (tensorStandardComplementIntersectionMap R K n f hf
        (show (StandardCechIndex.singleton j).val.val ⊆ I.val from by
          simpa [StandardCechIndex.singleton, FiniteOrderedCech.Index.singleton]
            using Finset.singleton_subset_iff.mpr hj)).toMonoidHom
        (tensorStandardComplementEquationUnit R K n f hf (StandardCechIndex.singleton j).val) :=
  dite_eq_left hj

/-- The original chart equation units commute with all further restrictions. -/
theorem standardComplementChartEquationUnit_restriction
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (j : Fin (n + 1)) (hj : j ∈ I.val) :
    Units.map (tensorStandardComplementIntersectionMap R K n f hf hIJ).toMonoidHom
      (standardComplementChartEquationUnit R K n f hf I j) =
        standardComplementChartEquationUnit R K n f hf J j := by
  rw [standardComplementChartEquationUnit_of_mem R K n f hf I j hj,
    standardComplementChartEquationUnit_of_mem R K n f hf J j (hIJ hj)]
  apply Units.ext
  change tensorStandardComplementIntersectionMap R K n f hf hIJ
    (tensorStandardComplementIntersectionMap R K n f hf _ _) =
      tensorStandardComplementIntersectionMap R K n f hf _ _
  let hsub : (StandardCechIndex.singleton j).val.val ⊆ I.val := by
    simpa [StandardCechIndex.singleton, FiniteOrderedCech.Index.singleton]
      using Finset.singleton_subset_iff.mpr hj
  have h := AlgHom.congr_fun
    (tensorStandardComplementIntersectionMap_comp R K n f hf hsub hIJ)
    (tensorStandardComplementEquationUnit R K n f hf (StandardCechIndex.singleton j).val :
      TensorStandardComplementIntersectionRing R K n f hf (StandardCechIndex.singleton j).val)
  exact h

/-- Two original chart equations have their actual degree-powered coordinate transition. -/
theorem standardComplementChartEquationUnit_compare (I : StandardIntersectionIndex n)
    (i j : Fin (n + 1)) (hi : i ∈ I.val) (hj : j ∈ I.val) :
    standardComplementChartEquationUnit R K n f hf I i =
      tensorStandardComplementCoordinateUnit R K n f hf I i j hi hj ^ d *
        standardComplementChartEquationUnit R K n f hf I j := by
  rw [standardComplementChartEquationUnit_of_mem R K n f hf I i hi,
    standardComplementChartEquationUnit_of_mem R K n f hf I j hj]
  have h := tensorStandardComplementEquationUnit_compare R K n f hf
    (show (StandardCechIndex.singleton i).val.val ⊆ I.val from by
      simpa [StandardCechIndex.singleton, FiniteOrderedCech.Index.singleton]
        using Finset.singleton_subset_iff.mpr hi)
    (show (StandardCechIndex.singleton j).val.val ⊆ I.val from by
      simpa [StandardCechIndex.singleton, FiniteOrderedCech.Index.singleton]
        using Finset.singleton_subset_iff.mpr hj)
  simpa [StandardCechIndex.singleton, FiniteOrderedCech.Index.singleton,
    StandardIntersectionIndex.anchor] using h

/-- The actual normalized logarithmic one-form associated with a selected original chart. -/
def standardComplementNormalizedEquationForm (I : StandardIntersectionIndex n)
    (j : Fin (n + 1)) : Forms K (TensorStandardComplementIntersectionRing R K n f hf I) 1 :=
  -((d : K)⁻¹) • unitLogarithmicForm K
    (TensorStandardComplementIntersectionRing R K n f hf I)
    (standardComplementChartEquationUnit R K n f hf I j)

/-- Normalized equation forms commute with restriction whenever the chart is present. -/
theorem standardComplementNormalizedEquationForm_restriction
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (j : Fin (n + 1)) (hj : j ∈ I.val) :
    formMapOfHom K _ _ (tensorStandardComplementIntersectionMap R K n f hf hIJ) 1
      (standardComplementNormalizedEquationForm R K n f hf I j) =
        standardComplementNormalizedEquationForm R K n f hf J j := by
  let F := formMapOfHom K _ _ (tensorStandardComplementIntersectionMap R K n f hf hIJ) 1
  let u := standardComplementChartEquationUnit R K n f hf I j
  change F (-((d : K)⁻¹) • unitLogarithmicForm K _ u) = _
  exact (F.map_smul _ _).trans
    ((congrArg (fun w => -((d : K)⁻¹) • w)
      (formMapOfHom_unitLogarithmicForm K _ _
        (tensorStandardComplementIntersectionMap R K n f hf hIJ) u)).trans
      (congrArg (fun v => -((d : K)⁻¹) • unitLogarithmicForm K _ v)
        (standardComplementChartEquationUnit_restriction R K n f hf hIJ j hj)))

/-- Each actual normalized equation form is closed. -/
theorem standardComplementNormalizedEquationForm_closed
    (I : StandardIntersectionIndex n) (j : Fin (n + 1)) :
    exteriorDerivative K (TensorStandardComplementIntersectionRing R K n f hf I)
      (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I)) 1
        (standardComplementNormalizedEquationForm R K n f hf I j) = 0 := by
  let D' := exteriorDerivative K (TensorStandardComplementIntersectionRing R K n f hf I)
    (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I)) 1
  let u := standardComplementChartEquationUnit R K n f hf I j
  change D' (-((d : K)⁻¹) • unitLogarithmicForm K _ u) = 0
  exact (D'.map_smul _ _).trans
    ((congrArg (fun w => -((d : K)⁻¹) • w)
      (exteriorDerivative_unitLogarithmicForm K _
        (MvPolynomial.map (algebraMap R K)
          (standardComplementIntersectionPolynomial R n f hf I)) u)).trans
      (smul_zero _))

/-- The difference has the original positive `dlog(x_j/x_i)` sign. -/
theorem standardComplementNormalizedEquationForm_difference [CharZero K]
    (hd : 0 < d) (I : StandardIntersectionIndex n)
    (i j : Fin (n + 1)) (hi : i ∈ I.val) (hj : j ∈ I.val) :
    standardComplementNormalizedEquationForm R K n f hf I j -
      standardComplementNormalizedEquationForm R K n f hf I i =
        unitLogarithmicForm K (TensorStandardComplementIntersectionRing R K n f hf I)
          (tensorStandardComplementCoordinateUnit R K n f hf I i j hi hj) := by
  exact normalizedUnitLogarithmic_difference K _ d hd _ _ _
    (standardComplementChartEquationUnit_compare R K n f hf I i j hi hj)

end Projective.Hypersurface
