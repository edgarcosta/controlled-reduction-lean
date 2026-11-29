import PoleReduction.Projective.TensorStandardIntersectionLogarithmicRestriction
import PoleReduction.Projective.IntrinsicResidueDifferential
import PoleReduction.Projective.CoefficientDeRhamNaturality

/-!
# Intrinsic residue on actual coefficient-extended intersections

Residue commutes with every actual coface restriction and has the
normal-first negative sign against the actual divisor differential.
All local hypotheses come from the original smooth projective geometry.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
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
attribute [local instance 2100] numeratorCoefficientTower principalPartsIntermediateTower
  deRhamStandardIntersectionCoefficientSMul standardAnchorChartCoefficientSMul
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

section IntrinsicResidue

variable [IsDomain R] [Module.Flat R K] (hf0 : f ≠ 0)
  [Smooth (divisorToBase R n f hf)]

/-- The tensor intrinsic residue has the actual divisor restriction generator formula. -/
theorem standardIntersectionTensorIntrinsicResidue_generator
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms K (TensorStandardIntersectionRing R K n I) q) :
    standardIntersectionTensorIntrinsicResidue R K n f hf I hf0 q
        (IntrinsicLogarithmicResidue.logarithmicGenerator K
          (TensorStandardIntersectionRing R K n I)
          (TensorStandardComplementIntersectionRing R K n f hf I)
          (algebraMap (StandardIntersectionRing R n I.val) (TensorStandardIntersectionRing R K n I)
            (standardIntersectionEquation R n f hf I)) q w) =
      formMap K (TensorStandardIntersectionRing R K n I)
        (TensorStandardDivisorIntersectionRing R K n f hf I) q w := by
  have := standardIntersectionTensorDivisor_formallySmooth R K n f hf I
  exact IntrinsicLogarithmicResidue.residueEquiv_generator K
    (TensorStandardIntersectionRing R K n I)
    (TensorStandardComplementIntersectionRing R K n f hf I)
    (algebraMap (StandardIntersectionRing R n I.val) (TensorStandardIntersectionRing R K n I)
      (standardIntersectionEquation R n f hf I))
    (standardIntersectionTensorEquation_mul_injective R K n f hf I hf0)
    (standardIntersectionTensorRegularFormMap_injective R K n f hf I hf0) q w

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1000000 in
-- The actual tensor quotient and exterior-form actions are retained through both restrictions.
/-- Intrinsic residue commutes with every actual tensor coface restriction. -/
theorem standardIntersectionTensorIntrinsicResidue_restriction (hIJ : I.val ⊆ J.val)
    (q : Nat) (x : logarithmicPrincipalParts K PiK AiK tiK (q + 1)) :
    standardIntersectionTensorIntrinsicResidue R K n f hf J hf0 q
        (tensorStandardIntersectionLogarithmicRestriction R K n f hf hIJ q x) =
      formMapOfHom K (TensorStandardDivisorIntersectionRing R K n f hf I)
        (TensorStandardDivisorIntersectionRing R K n f hf J)
        (tensorStandardDivisorIntersectionMap R K n f hf hIJ) q
        (standardIntersectionTensorIntrinsicResidue R K n f hf I hf0 q x) := by
  let w : Forms K PiK q := Classical.choose x.property
  have hw : logarithmicMap K PiK AiK tiK q w = x.val := Classical.choose_spec x.property
  have hx : IntrinsicLogarithmicResidue.logarithmicGenerator K PiK AiK tiK q w = x :=
    Subtype.ext hw
  let resJ := standardIntersectionTensorIntrinsicResidue R K n f hf J hf0 q
  let resI := standardIntersectionTensorIntrinsicResidue R K n f hf I hf0 q
  let fmap := formMapOfHom K (TensorStandardDivisorIntersectionRing R K n f hf I)
    (TensorStandardDivisorIntersectionRing R K n f hf J)
    (tensorStandardDivisorIntersectionMap R K n f hf hIJ) q
  let rlog := tensorStandardIntersectionLogarithmicRestriction R K n f hf hIJ q
  have hRestriction := tensorStandardIntersectionLogarithmicRestriction_generator
    R K n f hf hIJ q w
  have hTarget := standardIntersectionTensorIntrinsicResidue_generator R K n f hf hf0 J q
    (formMapOfHom K PiK PjK (tensorStandardIntersectionMap R K n hIJ) q w)
  have hSource := standardIntersectionTensorIntrinsicResidue_generator R K n f hf hf0 I q w
  have hSquare := tensorStandardDivisorIntersectionMap_formMap R K n f hf hIJ q w
  exact (congrArg (fun z => resJ (rlog z)) hx.symm).trans
    ((congrArg resJ hRestriction).trans (hTarget.trans
      (hSquare.symm.trans ((congrArg fmap hSource.symm).trans
        (congrArg (fun z => fmap (resI z)) hx)))))

/-- The actual relative differential on the generic-fiber divisor quotient. -/
def standardIntersectionTensorDivisorDifferential (I : StandardIntersectionIndex n) (q : Nat) :
    Forms K (TensorStandardDivisorIntersectionRing R K n f hf I) q →ₗ[K]
      Forms K (TensorStandardDivisorIntersectionRing R K n f hf I) (q + 1) := by
  have := standardIntersectionTensorDivisor_formallySmooth R K n f hf I
  exact CoefficientDeRham.differential K (TensorStandardIntersectionRing R K n I)
    (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I))
    (algebraMap (StandardIntersectionRing R n I.val) (TensorStandardIntersectionRing R K n I)
      (standardIntersectionEquation R n f hf I))
    (standardIntersectionTensorEquation_mul_injective R K n f hf I hf0) q

/-- Actual tensor divisor restrictions commute with the intrinsic divisor differential. -/
theorem tensorStandardDivisorIntersectionMap_differential (hIJ : I.val ⊆ J.val)
    (q : Nat) (w : Forms K (TensorStandardDivisorIntersectionRing R K n f hf I) q) :
    formMapOfHom K (TensorStandardDivisorIntersectionRing R K n f hf I)
        (TensorStandardDivisorIntersectionRing R K n f hf J)
        (tensorStandardDivisorIntersectionMap R K n f hf hIJ) (q + 1)
        (standardIntersectionTensorDivisorDifferential R K n f hf hf0 I q w) =
      standardIntersectionTensorDivisorDifferential R K n f hf hf0 J q
        (formMapOfHom K (TensorStandardDivisorIntersectionRing R K n f hf I)
          (TensorStandardDivisorIntersectionRing R K n f hf J)
          (tensorStandardDivisorIntersectionMap R K n f hf hIJ) q w) := by
  have := standardIntersectionTensorDivisor_formallySmooth R K n f hf I
  have := standardIntersectionTensorDivisor_formallySmooth R K n f hf J
  exact CoefficientDeRham.formMapOfHom_differential K PiK PjK
    (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I))
    (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n J)) tiK tjK
    (standardIntersectionTensorEquation_mul_injective R K n f hf I hf0)
    (standardIntersectionTensorEquation_mul_injective R K n f hf J hf0)
    (tensorStandardDivisorIntersectionMap R K n f hf hIJ) q w

/-- Intrinsic residue has the normal-first negative differential sign after scalar extension. -/
theorem standardIntersectionTensorIntrinsicResidue_differential (I : StandardIntersectionIndex n)
    (q : Nat) (x : logarithmicPrincipalParts K
      (TensorStandardIntersectionRing R K n I)
      (TensorStandardComplementIntersectionRing R K n f hf I)
      (algebraMap (StandardIntersectionRing R n I.val) (TensorStandardIntersectionRing R K n I)
        (standardIntersectionEquation R n f hf I)) (q + 1)) :
    standardIntersectionTensorIntrinsicResidue R K n f hf I hf0 (q + 1)
        (LogarithmicPrincipalParts.logarithmicDifferential K
          (TensorStandardIntersectionRing R K n I)
          (TensorStandardComplementIntersectionRing R K n f hf I)
          (algebraMap (StandardIntersectionRing R n I.val) (TensorStandardIntersectionRing R K n I)
            (standardIntersectionEquation R n f hf I))
          (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I))
          (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I))
          (q + 1) x) =
      -standardIntersectionTensorDivisorDifferential R K n f hf hf0 I q
        (standardIntersectionTensorIntrinsicResidue R K n f hf I hf0 q x) := by
  have := standardIntersectionTensorDivisor_formallySmooth R K n f hf I
  exact IntrinsicLogarithmicResidue.residue_logarithmicDifferential K
    (TensorStandardIntersectionRing R K n I)
    (TensorStandardComplementIntersectionRing R K n f hf I)
    (algebraMap (StandardIntersectionRing R n I.val) (TensorStandardIntersectionRing R K n I)
      (standardIntersectionEquation R n f hf I))
    (standardIntersectionTensorEquation_mul_injective R K n f hf I hf0)
    (standardIntersectionTensorRegularFormMap_injective R K n f hf I hf0)
    (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I))
    (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I)) q x

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1000000 in
-- The residue equivalence compares the actual logarithmic quotient modules on both intersections.
include hf0 in
/-- Tensor logarithmic restrictions commute with the actual quotient differential. -/
theorem tensorStandardIntersectionLogarithmicRestriction_differential (hIJ : I.val ⊆ J.val)
    (q : Nat) (x : logarithmicPrincipalParts K PiK AiK tiK (q + 1)) :
    tensorStandardIntersectionLogarithmicRestriction R K n f hf hIJ (q + 1)
        (logarithmicDifferential K PiK AiK tiK
          (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I))
          (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I))
          (q + 1) x) =
      logarithmicDifferential K PjK AjK tjK
        (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n J))
        (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf J))
        (q + 1) (tensorStandardIntersectionLogarithmicRestriction R K n f hf hIJ q x) := by
  let dx := logarithmicDifferential K PiK AiK tiK
    (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I))
    (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I))
    (q + 1) x
  let xJ := tensorStandardIntersectionLogarithmicRestriction R K n f hf hIJ q x
  let fmapNext := formMapOfHom K (TensorStandardDivisorIntersectionRing R K n f hf I)
    (TensorStandardDivisorIntersectionRing R K n f hf J)
    (tensorStandardDivisorIntersectionMap R K n f hf hIJ) (q + 1)
  have hNatDx := standardIntersectionTensorIntrinsicResidue_restriction
    R K n f hf hf0 hIJ (q + 1) dx
  have hSignI := standardIntersectionTensorIntrinsicResidue_differential
    R K n f hf hf0 I q x
  have hNatX := standardIntersectionTensorIntrinsicResidue_restriction
    R K n f hf hf0 hIJ q x
  have hSignJ := standardIntersectionTensorIntrinsicResidue_differential
    R K n f hf hf0 J q xJ
  have hDiv := tensorStandardDivisorIntersectionMap_differential R K n f hf hf0 hIJ q
    (standardIntersectionTensorIntrinsicResidue R K n f hf I hf0 q x)
  apply (standardIntersectionTensorIntrinsicResidue R K n f hf J hf0 (q + 1)).injective
  exact hNatDx.trans ((congrArg fmapNext hSignI).trans ((fmapNext.map_neg _).trans
    ((congrArg Neg.neg hDiv).trans
      ((congrArg (fun z => -standardIntersectionTensorDivisorDifferential
        R K n f hf hf0 J q z) hNatX.symm).trans hSignJ.symm))))

end IntrinsicResidue

end Projective.Hypersurface
