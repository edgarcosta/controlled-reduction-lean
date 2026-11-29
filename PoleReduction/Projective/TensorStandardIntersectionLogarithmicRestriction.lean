import PoleReduction.Projective.TensorStandardIntersectionRestriction

/-!
# Actual tensor logarithmic principal-part restriction

The literal complement restrictions descend to principal parts and their
logarithmic submodules, retaining every composition and coface identity.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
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
  tensorStandardIntersectionRestrictedParameterAway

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

/-- Restriction on the actual quotient of complement forms by regular forms. -/
def tensorStandardIntersectionPrincipalPartRestriction (hIJ : I.val ⊆ J.val) (q : Nat) :=
  IntrinsicResidueNaturality.principalPartRestriction K PiK AiK PjK AjK
    (tensorStandardIntersectionMap R K n hIJ)
    (tensorStandardComplementIntersectionMap R K n f hf hIJ)
    (tensorStandardComplementIntersectionMap_regular R K n f hf hIJ) q

/-- Quotient composition is checked before specializing its module structures. -/
private theorem tensorPrincipalPartRestriction_comp_of_formMaps
    (P A Q B S C : Type u)
    [CommRing P] [CommRing A] [CommRing Q] [CommRing B] [CommRing S] [CommRing C]
    [Algebra K P] [Algebra K A] [Algebra K Q] [Algebra K B] [Algebra K S] [Algebra K C]
    [Algebra P A] [Algebra Q B] [Algebra S C]
    [IsScalarTower K P A] [IsScalarTower K Q B] [IsScalarTower K S C]
    (hPQ : P →ₐ[K] Q) (hAB : A →ₐ[K] B)
    (hQS : Q →ₐ[K] S) (hBC : B →ₐ[K] C) (hPS : P →ₐ[K] S) (hAC : A →ₐ[K] C)
    (h1 : ∀ p, hAB (algebraMap P A p) = algebraMap Q B (hPQ p))
    (h2 : ∀ q, hBC (algebraMap Q B q) = algebraMap S C (hQS q))
    (h3 : ∀ p, hAC (algebraMap P A p) = algebraMap S C (hPS p))
    (q : Nat)
    (hc : (formMapOfHom K B C hBC q).comp (formMapOfHom K A B hAB q) =
      formMapOfHom K A C hAC q) :
    (IntrinsicResidueNaturality.principalPartRestriction K Q B S C hQS hBC h2 q).comp
        (IntrinsicResidueNaturality.principalPartRestriction K P A Q B hPQ hAB h1 q) =
      IntrinsicResidueNaturality.principalPartRestriction K P A S C hPS hAC h3 q := by
  apply LinearMap.ext
  intro x
  let : Module P (Forms K A q) := formsScalarModule K A P q
  let : Module S (Forms K C q) := formsScalarModule K C S q
  obtain ⟨w, rfl⟩ := (regularLocalizedForms K P A q).mkQ_surjective x
  exact congrArg (regularLocalizedForms K S C q).mkQ (LinearMap.congr_fun hc w)

set_option maxHeartbeats 1000000 in
-- Specialize the abstract quotient argument to the actual tensor form restrictions.
/-- Actual principal-part restrictions compose after coefficient extension. -/
theorem tensorStandardIntersectionPrincipalPartRestriction_comp
    (hIJ : I.val ⊆ J.val) (hJL : J.val ⊆ L.val) (q : Nat) :
    (tensorStandardIntersectionPrincipalPartRestriction R K n f hf hJL q).comp
        (tensorStandardIntersectionPrincipalPartRestriction R K n f hf hIJ q) =
      tensorStandardIntersectionPrincipalPartRestriction R K n f hf (hIJ.trans hJL) q := by
  exact tensorPrincipalPartRestriction_comp_of_formMaps K PiK AiK PjK AjK
    (TensorStandardIntersectionRing R K n L)
    (TensorStandardComplementIntersectionRing R K n f hf L)
    (tensorStandardIntersectionMap R K n hIJ)
    (tensorStandardComplementIntersectionMap R K n f hf hIJ)
    (tensorStandardIntersectionMap R K n hJL)
    (tensorStandardComplementIntersectionMap R K n f hf hJL)
    (tensorStandardIntersectionMap R K n (hIJ.trans hJL))
    (tensorStandardComplementIntersectionMap R K n f hf (hIJ.trans hJL))
    (tensorStandardComplementIntersectionMap_regular R K n f hf hIJ)
    (tensorStandardComplementIntersectionMap_regular R K n f hf hJL)
    (tensorStandardComplementIntersectionMap_regular R K n f hf (hIJ.trans hJL)) q
    (tensorStandardComplementIntersectionForm_comp R K n f hf hIJ hJL q)

set_option maxHeartbeats 1000000 in
-- Retain the actual tensor coefficient actions through the unit-equation comparison.
/-- Logarithmic generators restrict after the actual tensor unit change of equation. -/
theorem tensorStandardIntersectionPrincipalPartRestriction_generator (hIJ : I.val ⊆ J.val)
    (q : Nat) (w : Forms K PiK q) :
    tensorStandardIntersectionPrincipalPartRestriction R K n f hf hIJ (q + 1)
        (logarithmicMap K PiK AiK tiK q w) =
      logarithmicMap K PjK AjK tjK q
        (formMapOfHom K PiK PjK (tensorStandardIntersectionMap R K n hIJ) q w) := by
  have h := IntrinsicResidueNaturality.principalPartRestriction_logarithmicMap
    K PiK AiK PjK AjK (tensorStandardIntersectionMap R K n hIJ)
    (tensorStandardComplementIntersectionMap R K n f hf hIJ)
    (tensorStandardComplementIntersectionMap_regular R K n f hf hIJ) tiK q w
  simpa only [tensorStandardIntersectionPrincipalPartRestriction,
    tensorStandardIntersectionMap_equation, UnitEquationChange.logarithmicMap_unit_mul] using h

set_option maxHeartbeats 1000000 in
-- The logarithmic subtype retains the inherited scalar actions of the actual form quotient.
/-- Actual logarithmic principal parts retain the induced tensor restriction. -/
def tensorStandardIntersectionLogarithmicRestriction (hIJ : I.val ⊆ J.val) (q : Nat) :
    logarithmicPrincipalParts K PiK AiK tiK (q + 1) →ₗ[K]
      logarithmicPrincipalParts K PjK AjK tjK (q + 1) where
  toFun x := ⟨tensorStandardIntersectionPrincipalPartRestriction R K n f hf hIJ (q + 1) x.val, by
    obtain ⟨w, hw⟩ := (mem_logarithmicPrincipalParts_iff K PiK AiK tiK q x.val).mp x.property
    refine ⟨formMapOfHom K PiK PjK (tensorStandardIntersectionMap R K n hIJ) q w, ?_⟩
    exact (tensorStandardIntersectionPrincipalPartRestriction_generator
      R K n f hf hIJ q w).symm.trans
      (congrArg (tensorStandardIntersectionPrincipalPartRestriction R K n f hf hIJ (q + 1)) hw)⟩
  map_add' x y := by
    apply Subtype.ext
    exact (tensorStandardIntersectionPrincipalPartRestriction R K n f hf hIJ (q + 1)).map_add
      x.val y.val
  map_smul' a x := by
    apply Subtype.ext
    exact (tensorStandardIntersectionPrincipalPartRestriction R K n f hf hIJ (q + 1)).map_smul
      a x.val

theorem tensorStandardIntersectionLogarithmicRestriction_generator (hIJ : I.val ⊆ J.val)
    (q : Nat) (w : Forms K PiK q) :
    tensorStandardIntersectionLogarithmicRestriction R K n f hf hIJ q
        (IntrinsicLogarithmicResidue.logarithmicGenerator K PiK AiK tiK q w) =
      IntrinsicLogarithmicResidue.logarithmicGenerator K PjK AjK tjK q
        (formMapOfHom K PiK PjK (tensorStandardIntersectionMap R K n hIJ) q w) := by
  apply Subtype.ext
  exact tensorStandardIntersectionPrincipalPartRestriction_generator R K n f hf hIJ q w

set_option maxHeartbeats 1000000 in
-- The composite compares inherited module structures on three actual logarithmic subtypes.
/-- Tensor logarithmic restrictions retain the actual coface composition identities. -/
theorem tensorStandardIntersectionLogarithmicRestriction_comp
    (hIJ : I.val ⊆ J.val) (hJL : J.val ⊆ L.val) (q : Nat) :
    (tensorStandardIntersectionLogarithmicRestriction R K n f hf hJL q).comp
        (tensorStandardIntersectionLogarithmicRestriction R K n f hf hIJ q) =
      tensorStandardIntersectionLogarithmicRestriction R K n f hf (hIJ.trans hJL) q := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.congr_fun
    (tensorStandardIntersectionPrincipalPartRestriction_comp R K n f hf hIJ hJL (q + 1)) x

set_option maxHeartbeats 1000000 in
-- Four actual quotient modules retain their coefficient actions through the coface diamond.
/-- Either coface route gives the same restriction of actual tensor logarithmic principal parts. -/
theorem tensorStandardIntersectionLogarithmicRestriction_coface
    {J' : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (hJL : J.val ⊆ L.val)
    (hIJ' : I.val ⊆ J'.val) (hJ'L : J'.val ⊆ L.val) (q : Nat) :
    (tensorStandardIntersectionLogarithmicRestriction R K n f hf hJL q).comp
        (tensorStandardIntersectionLogarithmicRestriction R K n f hf hIJ q) =
      (tensorStandardIntersectionLogarithmicRestriction R K n f hf hJ'L q).comp
        (tensorStandardIntersectionLogarithmicRestriction R K n f hf hIJ' q) := by
  exact (tensorStandardIntersectionLogarithmicRestriction_comp R K n f hf hIJ hJL q).trans
    (tensorStandardIntersectionLogarithmicRestriction_comp R K n f hf hIJ' hJ'L q).symm

end Projective.Hypersurface
