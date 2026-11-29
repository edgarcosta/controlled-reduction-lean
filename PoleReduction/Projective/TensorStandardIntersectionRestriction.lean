import PoleReduction.Projective.TensorStandardIntersectionGeometry
import PoleReduction.Projective.StandardIntersectionAlgebra
import PoleReduction.Projective.IntrinsicResidueNaturality
import PoleReduction.Projective.UnitEquationChange

/-!
# Actual restrictions on coefficient-extended standard intersections

These are literal tensor extensions of the original ambient and complement
maps. They compose on actual rings and forms, preserve the intrinsic
differential and every prescribed pole bound, and preserve logarithmic
forms. Their divisor maps and intrinsic residues use the actual quotient by
the extended original equation. No new normal coordinates are selected.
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

/-- Ambient restriction extends the original homogeneous algebra map coefficientwise. -/
def tensorStandardIntersectionMap {I J : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) :
    TensorStandardIntersectionRing R K n I →ₐ[K] TensorStandardIntersectionRing R K n J :=
  Algebra.TensorProduct.map (AlgHom.id K K) (standardIntersectionMap R n hIJ)

@[simp]
theorem tensorStandardIntersectionMap_tmul {I J : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) (k : K) (a : StandardIntersectionRing R n I.val) :
    tensorStandardIntersectionMap R K n hIJ (k ⊗ₜ[R] a) =
      k ⊗ₜ[R] standardIntersectionMap R n hIJ a := rfl

@[simp]
theorem tensorStandardIntersectionMap_includeRight {I J : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) (a : StandardIntersectionRing R n I.val) :
    tensorStandardIntersectionMap R K n hIJ
        (algebraMap (StandardIntersectionRing R n I.val)
          (TensorStandardIntersectionRing R K n I) a) =
      algebraMap (StandardIntersectionRing R n J.val) (TensorStandardIntersectionRing R K n J)
        (standardIntersectionMap R n hIJ a) := rfl

/-- Tensor extension preserves the actual ambient composition identity. -/
theorem tensorStandardIntersectionMap_comp {I J L : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) (hJL : J.val ⊆ L.val) :
    (tensorStandardIntersectionMap R K n hJL).comp (tensorStandardIntersectionMap R K n hIJ) =
      tensorStandardIntersectionMap R K n (hIJ.trans hJL) := by
  simp only [tensorStandardIntersectionMap, ← Algebra.TensorProduct.map_id_comp,
    standardIntersectionMap_comp]

/-- Identity restriction remains the identity after literal scalar extension. -/
theorem tensorStandardIntersectionMap_refl (I : StandardIntersectionIndex n) :
    tensorStandardIntersectionMap R K n (show I.val ⊆ I.val from fun _ h => h) =
      AlgHom.id K (TensorStandardIntersectionRing R K n I) := by
  simp only [tensorStandardIntersectionMap, standardIntersectionMap_refl,
    Algebra.TensorProduct.map_id]

/-- The two ambient coface routes are equal before applying any form functor. -/
theorem tensorStandardIntersectionMap_coface {I J J' L : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) (hJL : J.val ⊆ L.val)
    (hIJ' : I.val ⊆ J'.val) (hJ'L : J'.val ⊆ L.val) :
    (tensorStandardIntersectionMap R K n hJL).comp (tensorStandardIntersectionMap R K n hIJ) =
      (tensorStandardIntersectionMap R K n hJ'L).comp
        (tensorStandardIntersectionMap R K n hIJ') := by
  rw [tensorStandardIntersectionMap_comp, tensorStandardIntersectionMap_comp]

/-- The transition unit is the scalar extension of the original integral unit. -/
def tensorStandardIntersectionEquationUnit (d : Nat)
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) :
    (TensorStandardIntersectionRing R K n J)ˣ :=
  Units.map (algebraMap (StandardIntersectionRing R n J.val)
    (TensorStandardIntersectionRing R K n J)).toMonoidHom
      (standardIntersectionEquationUnit R n d hIJ)

/-- The literal tensor transition units satisfy the original cocycle in the ambient ring. -/
theorem tensorStandardIntersectionEquationUnit_cocycle_coe (d : Nat)
    {I J L : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (hJL : J.val ⊆ L.val) :
    tensorStandardIntersectionMap R K n hJL
        (tensorStandardIntersectionEquationUnit R K n d hIJ :
          TensorStandardIntersectionRing R K n J) *
      (tensorStandardIntersectionEquationUnit R K n d hJL :
        TensorStandardIntersectionRing R K n L) =
      (tensorStandardIntersectionEquationUnit R K n d (hIJ.trans hJL) :
        TensorStandardIntersectionRing R K n L) := by
  change tensorStandardIntersectionMap R K n hJL
      (algebraMap (StandardIntersectionRing R n J.val) (TensorStandardIntersectionRing R K n J)
        (standardIntersectionEquationUnit R n d hIJ : StandardIntersectionRing R n J.val)) *
      algebraMap (StandardIntersectionRing R n L.val) (TensorStandardIntersectionRing R K n L)
        (standardIntersectionEquationUnit R n d hJL : StandardIntersectionRing R n L.val) =
    algebraMap (StandardIntersectionRing R n L.val) (TensorStandardIntersectionRing R K n L)
      (standardIntersectionEquationUnit R n d (hIJ.trans hJL) : StandardIntersectionRing R n L.val)
  rw [tensorStandardIntersectionMap_includeRight, ← map_mul,
    standardIntersectionEquationUnit_cocycle_coe]

/-- The same tensor cocycle as an equality of actual units. -/
theorem tensorStandardIntersectionEquationUnit_cocycle (d : Nat)
    {I J L : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (hJL : J.val ⊆ L.val) :
    Units.map (tensorStandardIntersectionMap R K n hJL).toMonoidHom
        (tensorStandardIntersectionEquationUnit R K n d hIJ) *
      tensorStandardIntersectionEquationUnit R K n d hJL =
      tensorStandardIntersectionEquationUnit R K n d (hIJ.trans hJL) := by
  apply Units.ext
  exact tensorStandardIntersectionEquationUnit_cocycle_coe R K n d hIJ hJL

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

/-- Complement restriction is the literal tensor extension of the original map. -/
def tensorStandardComplementIntersectionMap (hIJ : I.val ⊆ J.val) : AiK →ₐ[K] AjK :=
  Algebra.TensorProduct.map (AlgHom.id K K) (standardComplementIntersectionMap R n f hf hIJ)

@[simp]
theorem tensorStandardComplementIntersectionMap_tmul (hIJ : I.val ⊆ J.val)
    (k : K) (a : Ai) :
    tensorStandardComplementIntersectionMap R K n f hf hIJ (k ⊗ₜ[R] a) =
      k ⊗ₜ[R] standardComplementIntersectionMap R n f hf hIJ a := rfl

@[simp]
theorem tensorStandardComplementIntersectionMap_includeRight (hIJ : I.val ⊆ J.val)
    (a : Ai) :
    tensorStandardComplementIntersectionMap R K n f hf hIJ (algebraMap Ai AiK a) =
      algebraMap Aj AjK (standardComplementIntersectionMap R n f hf hIJ a) := rfl

/-- The ambient and complement restrictions form the actual tensor-product square. -/
theorem tensorStandardComplementIntersectionMap_regular (hIJ : I.val ⊆ J.val) (a : PiK) :
    tensorStandardComplementIntersectionMap R K n f hf hIJ (algebraMap PiK AiK a) =
      algebraMap PjK AjK (tensorStandardIntersectionMap R K n hIJ a) := by
  induction a using TensorProduct.inductionOn with
  | tmul k a =>
    change k ⊗ₜ[R] standardComplementIntersectionMap R n f hf hIJ (algebraMap Pi Ai a) =
      k ⊗ₜ[R] algebraMap Pj Aj (standardIntersectionMap R n hIJ a)
    rw [standardComplementIntersectionMap_map]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Original integral form restriction commutes with coefficient extension. -/
theorem tensorStandardComplementIntersectionMap_relativeFormMap (hIJ : I.val ⊆ J.val)
    (q : Nat) (w : Forms R Ai q) :
    formMapOfHom K AiK AjK (tensorStandardComplementIntersectionMap R K n f hf hIJ) q
        (relativeFormMap R K Ai AiK q w) =
      relativeFormMap R K Aj AjK q
        (formMapOfHom R Ai Aj (standardComplementIntersectionMap R n f hf hIJ) q w) :=
  relativeFormMap_naturality R K Ai AiK Aj AjK
    (standardComplementIntersectionMap R n f hf hIJ)
    (tensorStandardComplementIntersectionMap R K n f hf hIJ)
    (tensorStandardComplementIntersectionMap_includeRight R K n f hf hIJ) q w

/-- Actual complement compositions survive coefficient extension. -/
theorem tensorStandardComplementIntersectionMap_comp
    (hIJ : I.val ⊆ J.val) (hJL : J.val ⊆ L.val) :
    (tensorStandardComplementIntersectionMap R K n f hf hJL).comp
        (tensorStandardComplementIntersectionMap R K n f hf hIJ) =
      tensorStandardComplementIntersectionMap R K n f hf (hIJ.trans hJL) := by
  simp only [tensorStandardComplementIntersectionMap, ← Algebra.TensorProduct.map_id_comp,
    standardComplementIntersectionMap_comp]

theorem tensorStandardComplementIntersectionMap_refl (I : StandardIntersectionIndex n) :
    tensorStandardComplementIntersectionMap R K n f hf
        (show I.val ⊆ I.val from fun _ h => h) =
      AlgHom.id K (TensorStandardComplementIntersectionRing R K n f hf I) := by
  simp only [tensorStandardComplementIntersectionMap, standardComplementIntersectionMap_refl,
    Algebra.TensorProduct.map_id]

/-- Both coface routes are equal as maps of actual coefficient-extended complement rings. -/
theorem tensorStandardComplementIntersectionMap_coface {J' : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) (hJL : J.val ⊆ L.val)
    (hIJ' : I.val ⊆ J'.val) (hJ'L : J'.val ⊆ L.val) :
    (tensorStandardComplementIntersectionMap R K n f hf hJL).comp
        (tensorStandardComplementIntersectionMap R K n f hf hIJ) =
      (tensorStandardComplementIntersectionMap R K n f hf hJ'L).comp
        (tensorStandardComplementIntersectionMap R K n f hf hIJ') := by
  rw [tensorStandardComplementIntersectionMap_comp, tensorStandardComplementIntersectionMap_comp]

/-- Actual form restriction preserves the same coface composition identities. -/
theorem tensorStandardComplementIntersectionForm_comp
    (hIJ : I.val ⊆ J.val) (hJL : J.val ⊆ L.val) (q : Nat) :
    (formMapOfHom K AjK (TensorStandardComplementIntersectionRing R K n f hf L)
        (tensorStandardComplementIntersectionMap R K n f hf hJL) q).comp
      (formMapOfHom K AiK AjK (tensorStandardComplementIntersectionMap R K n f hf hIJ) q) =
      formMapOfHom K AiK (TensorStandardComplementIntersectionRing R K n f hf L)
        (tensorStandardComplementIntersectionMap R K n f hf (hIJ.trans hJL)) q := by
  rw [formMapOfHom_comp_general, tensorStandardComplementIntersectionMap_comp]

/-- Tensor restriction is a cochain map for the actual exterior differential. -/
theorem tensorStandardComplementIntersectionMap_exteriorDerivative (hIJ : I.val ⊆ J.val)
    (q : Nat) (w : Forms K AiK q) :
    formMapOfHom K AiK AjK (tensorStandardComplementIntersectionMap R K n f hf hIJ) (q + 1)
        (standardIntersectionTensorExteriorDerivative R K n f hf I q w) =
      standardIntersectionTensorExteriorDerivative R K n f hf J q
        (formMapOfHom K AiK AjK
          (tensorStandardComplementIntersectionMap R K n f hf hIJ) q w) :=
  formMapOfHom_exteriorDerivative K AiK AjK
    (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I))
    (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf J))
    (tensorStandardComplementIntersectionMap R K n f hf hIJ) q w

/-- Scalar extension preserves the original unit-equation transition. -/
theorem tensorStandardIntersectionMap_equation (hIJ : I.val ⊆ J.val) :
    tensorStandardIntersectionMap R K n hIJ tiK =
      (tensorStandardIntersectionEquationUnit R K n d hIJ : PjK) * tjK := by
  rw [tensorStandardIntersectionMap_includeRight, standardIntersectionMap_equation, map_mul]
  rfl

/-- The target complement is also localized at the restricted source equation. -/
local instance tensorStandardIntersectionRestrictedParameterAway (hIJ : I.val ⊆ J.val) :
    IsLocalization.Away (tensorStandardIntersectionMap R K n hIJ tiK) AjK := by
  rw [tensorStandardIntersectionMap_equation]
  exact UnitEquationChange.unitMulIsLocalization PjK AjK tjK
    (tensorStandardIntersectionEquationUnit R K n d hIJ)

/-- Restriction at a fixed pole bound changes only the numerator by the actual unit power. -/
theorem tensorStandardComplementIntersectionMap_poleNumerator (hIJ : I.val ⊆ J.val)
    (q m : Nat) (w : Forms K PiK q) :
    formMapOfHom K AiK AjK (tensorStandardComplementIntersectionMap R K n f hf hIJ) q
        (localizedPoleFormMap K PiK AiK tiK q m w) =
      localizedPoleFormMap K PjK AjK tjK q m
        (((((tensorStandardIntersectionEquationUnit R K n d hIJ)⁻¹ : PjKˣ) : PjK) ^ m) •
          formMapOfHom K PiK PjK (tensorStandardIntersectionMap R K n hIJ) q w) := by
  rw [LocalizedFormRestriction.formMapOfHom_localizedPoleFormMap
    K PiK AiK PjK AjK (tensorStandardIntersectionMap R K n hIJ)
    (tensorStandardComplementIntersectionMap R K n f hf hIJ)
    (tensorStandardComplementIntersectionMap_regular R K n f hf hIJ)]
  simpa only [tensorStandardIntersectionMap_equation] using
    (UnitEquationChange.localizedPoleFormMap_unit_mul K PjK AjK tjK
      (tensorStandardIntersectionEquationUnit R K n d hIJ) q m
      (formMapOfHom K PiK PjK (tensorStandardIntersectionMap R K n hIJ) q w))

/-- Every prescribed ordinary pole bound survives tensor restriction in all degrees. -/
theorem tensorStandardComplementIntersectionMap_mem_pole (hIJ : I.val ⊆ J.val)
    (q m : Nat) (w : Forms K AiK q) (hw : w ∈ localizedPoleForms K PiK AiK tiK q m) :
    formMapOfHom K AiK AjK (tensorStandardComplementIntersectionMap R K n f hf hIJ) q w ∈
      localizedPoleForms K PjK AjK tjK q m := by
  obtain ⟨v, rfl⟩ := hw
  exact ⟨_, (tensorStandardComplementIntersectionMap_poleNumerator R K n f hf hIJ q m v).symm⟩

/-- Actual logarithmic forms restrict to actual logarithmic forms, including degree zero. -/
theorem tensorStandardComplementIntersectionMap_mem_logarithmic (hIJ : I.val ⊆ J.val)
    (q : Nat) (w : Forms K AiK q)
    (hw : w ∈ standardIntersectionTensorLogarithmicForms R K n f hf I q) :
    formMapOfHom K AiK AjK (tensorStandardComplementIntersectionMap R K n f hf hIJ) q w ∈
      standardIntersectionTensorLogarithmicForms R K n f hf J q := by
  change _ ∈ logarithmicForms K PjK AjK tjK q
  have h := LocalizedFormRestriction.formMapOfHom_mem_logarithmicForms
    K PiK AiK PjK AjK (tensorStandardIntersectionMap R K n hIJ)
    (tensorStandardComplementIntersectionMap R K n f hf hIJ)
    (tensorStandardComplementIntersectionMap_regular R K n f hf hIJ) tiK q w hw
  simpa only [tensorStandardIntersectionMap_equation,
    UnitEquationChange.logarithmicForms_unit_mul] using h

/-- The actual divisor quotient of an extended standard intersection. -/
abbrev TensorStandardDivisorIntersectionRing (I : StandardIntersectionIndex n) :=
  TensorStandardIntersectionRing R K n I ⧸
    Ideal.span {algebraMap (StandardIntersectionRing R n I.val)
      (TensorStandardIntersectionRing R K n I) (standardIntersectionEquation R n f hf I)}

/-- The actual quotient map induced by ambient tensor restriction. -/
def tensorStandardDivisorIntersectionMap (hIJ : I.val ⊆ J.val) :
    TensorStandardDivisorIntersectionRing R K n f hf I →ₐ[K]
      TensorStandardDivisorIntersectionRing R K n f hf J :=
  Ideal.quotientMapₐ _ (tensorStandardIntersectionMap R K n hIJ) (by
    apply Ideal.span_le.mpr
    intro a ha
    change tensorStandardIntersectionMap R K n hIJ a ∈ Ideal.span {tjK}
    rw [Set.mem_singleton_iff.mp ha, tensorStandardIntersectionMap_equation]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))

@[simp]
theorem tensorStandardDivisorIntersectionMap_mk (hIJ : I.val ⊆ J.val) (a : PiK) :
    tensorStandardDivisorIntersectionMap R K n f hf hIJ (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (tensorStandardIntersectionMap R K n hIJ a) := rfl

/-- The actual divisor quotient maps retain all composition identities. -/
theorem tensorStandardDivisorIntersectionMap_comp
    (hIJ : I.val ⊆ J.val) (hJL : J.val ⊆ L.val) :
    (tensorStandardDivisorIntersectionMap R K n f hf hJL).comp
        (tensorStandardDivisorIntersectionMap R K n f hf hIJ) =
      tensorStandardDivisorIntersectionMap R K n f hf (hIJ.trans hJL) := by
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.ext
  intro a
  change Ideal.Quotient.mk _
      (tensorStandardIntersectionMap R K n hJL (tensorStandardIntersectionMap R K n hIJ a)) =
    Ideal.Quotient.mk _ (tensorStandardIntersectionMap R K n (hIJ.trans hJL) a)
  exact congrArg (Ideal.Quotient.mk _)
    (AlgHom.congr_fun (tensorStandardIntersectionMap_comp R K n hIJ hJL) a)

/-- The divisor coface maps agree through either intermediate intersection. -/
theorem tensorStandardDivisorIntersectionMap_coface {J' : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) (hJL : J.val ⊆ L.val)
    (hIJ' : I.val ⊆ J'.val) (hJ'L : J'.val ⊆ L.val) :
    (tensorStandardDivisorIntersectionMap R K n f hf hJL).comp
        (tensorStandardDivisorIntersectionMap R K n f hf hIJ) =
      (tensorStandardDivisorIntersectionMap R K n f hf hJ'L).comp
        (tensorStandardDivisorIntersectionMap R K n f hf hIJ') := by
  rw [tensorStandardDivisorIntersectionMap_comp, tensorStandardDivisorIntersectionMap_comp]

/-- Divisor form restriction is induced by the actual ambient restriction. -/
theorem tensorStandardDivisorIntersectionMap_formMap (hIJ : I.val ⊆ J.val)
    (q : Nat) (w : Forms K PiK q) :
    formMapOfHom K (TensorStandardDivisorIntersectionRing R K n f hf I)
        (TensorStandardDivisorIntersectionRing R K n f hf J)
        (tensorStandardDivisorIntersectionMap R K n f hf hIJ) q
        (formMap K PiK (TensorStandardDivisorIntersectionRing R K n f hf I) q w) =
      formMap K PjK (TensorStandardDivisorIntersectionRing R K n f hf J) q
        (formMapOfHom K PiK PjK (tensorStandardIntersectionMap R K n hIJ) q w) :=
  LocalizedFormRestriction.formMapOfHom_regular K _ _ _ _
    (tensorStandardIntersectionMap R K n hIJ) (tensorStandardDivisorIntersectionMap R K n f hf hIJ)
    (fun _ => rfl) q w

end Projective.Hypersurface
