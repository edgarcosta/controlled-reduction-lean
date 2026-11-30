import PoleReduction.Projective.TensorStandardIntersectionGeometry
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.Stability

/-!
# Smooth divisor forms inject into the fraction field

The full projective smoothness hypothesis gives smooth actual divisor
intersection algebras. Their exterior differential forms are projective
over the divisor algebra and flat over the original base. Consequently
coefficient extension to the fraction field is injective in every degree.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory

namespace Projective.DifferentialForms

/-- Exterior powers preserve projectivity, by preserving a split free presentation. -/
theorem exteriorPower_projective (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Projective R M] (q : Nat) :
    Module.Projective R (⋀[R]^q M) := by
  let r : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  have hr : Function.Surjective r := fun x => ⟨Finsupp.single x 1, by simp [r]⟩
  obtain ⟨i, hi⟩ := Module.projective_lifting_property r (LinearMap.id : M →ₗ[R] M) hr
  have h : r.comp i = LinearMap.id := hi
  exact Module.Projective.of_split (exteriorPower.map q i) (exteriorPower.map q r)
    (by rw [← exteriorPower.map_comp, h, exteriorPower.map_id])

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeCoefficientTower

/-- Forms on a smooth algebra are flat over its original base. -/
theorem smooth_forms_flat (R B : Type*) [CommRing R] [CommRing B]
    [Algebra R B] [Algebra.Smooth R B] (q : Nat) : Module.Flat R (Forms R B q) := by
  have : Module.Projective B (Forms R B q) :=
    exteriorPower_projective B (KaehlerDifferential R B) q
  have : IsScalarTower R B (Forms R B q) := coefficientScalarTower R B q
  exact @Module.Flat.trans R B (Forms R B q) _ _ _ _
    (coefficientModule R B q) (inferInstance : Module B (Forms R B q))
    (coefficientScalarTower R B q) inferInstance inferInstance

section Injectivity

variable (R S A AS : Type*)
  [CommRing R] [CommRing S] [CommRing A] [CommRing AS]
  [Algebra R S] [Algebra R A] [Algebra R AS] [Algebra S AS] [Algebra A AS]
  [IsScalarTower R A AS] [IsScalarTower R S AS] [SMulCommClass S A AS]
  [Algebra.IsPushout R S A AS] [FaithfulSMul R S]

/-- Flat actual forms inject under a faithful coefficient-ring map and its algebra pushout. -/
theorem relativeFormMap_injective_of_flat (q : Nat) [Module.Flat R (Forms R A q)] :
    Function.Injective (relativeFormMap R S A AS q) := by
  intro x y hxy
  apply Module.Flat.tensorProduct_mk_injective R (Forms R A q) S
  apply (formsBaseChangeEquiv R S A AS q).injective
  change formsBaseChangeEquiv R S A AS q ((1 : S) ⊗ₜ[R] x) =
    formsBaseChangeEquiv R S A AS q ((1 : S) ⊗ₜ[R] y)
  rw [formsBaseChangeEquiv_tmul, formsBaseChangeEquiv_tmul]
  exact congrArg (fun z : Forms S AS q => (1 : S) • z) hxy

end Injectivity

end Projective.DifferentialForms

namespace Projective.LocalParameterLocalization

universe u v w
variable (R : Type u) (P : Type v) (Q : Type w)
  [CommRing R] [CommRing P] [CommRing Q]
  [Algebra R P] [Algebra R Q] [Algebra P Q] [IsScalarTower R P Q]

attribute [local instance] quotientScalarTower

/-- Smoothness, including finite presentation, survives the actual localized quotient. -/
theorem divisor_smooth (z t : P) [IsLocalization.Away z Q]
    [Algebra.Smooth R (P ⧸ Ideal.span ({t} : Set P))] :
    Algebra.Smooth R (Q ⧸ Ideal.span ({algebraMap P Q t} : Set Q)) := by
  let J := Ideal.span ({t} : Set P)
  have := quotient_isLocalization P Q z J
  have : Algebra.Smooth (P ⧸ J) (Q ⧸ J.map (algebraMap P Q)) :=
    Algebra.Smooth.of_isLocalization_Away (algebraMap P (P ⧸ J) z)
  have : Algebra.Smooth R (Q ⧸ J.map (algebraMap P Q)) :=
    Algebra.Smooth.comp R (P ⧸ J) (Q ⧸ J.map (algebraMap P Q))
  exact Algebra.Smooth.of_equiv
    (Ideal.quotientEquivAlgOfEq R (parameterIdeal_map P Q t))

end Projective.LocalParameterLocalization

namespace Projective.Hypersurface

open DifferentialForms

universe u
variable (R : Type u) [CommRing R] (n : Nat)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeCoefficientTower

/-- Full scheme smoothness gives full algebra smoothness on an original divisor chart. -/
theorem divisorChart_smooth {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    [Smooth (divisorToBase R n f hf)] (i : Fin (n + 1)) :
    Algebra.Smooth R (DivisorChartRing R n f hf i) := by
  have h : Smooth (divisorChartMap R n f hf i ≫ divisorToBase R n f hf) := inferInstance
  rw [divisorChartMap_toBase] at h
  exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)

/-- The actual divisor intersection algebra is smooth, hence flat, over the original base. -/
theorem standardDivisorIntersection_smooth {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) [Smooth (divisorToBase R n f hf)]
    (I : StandardIntersectionIndex n) :
    Algebra.Smooth R (StandardDivisorIntersectionRing R n f hf I) := by
  have := divisorChart_smooth R n f hf I.anchor
  exact LocalParameterLocalization.divisor_smooth R
    (ChartRing R n I.anchor) (StandardIntersectionRing R n I.val)
    (intersectionChartDenominator R n I.val I.anchor) (chartEquation R n f hf I.anchor)

/-- Integral divisor forms are flat over the original base in every exterior degree. -/
theorem standardDivisorIntersection_forms_flat {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) [Smooth (divisorToBase R n f hf)]
    (I : StandardIntersectionIndex n) (q : Nat) :
    Module.Flat R (Forms R (StandardDivisorIntersectionRing R n f hf I) q) := by
  have := standardDivisorIntersection_smooth R n f hf I
  exact smooth_forms_flat R (StandardDivisorIntersectionRing R n f hf I) q

variable (K : Type u) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.divisorAlgebra
  LocalParameterBaseChange.divisorScalarTower
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeRelativeTower

/-- Actual integral divisor forms inject into their actual fraction-field scalar extension. -/
theorem standardDivisorIntersection_relativeFormMap_injective
    {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    [Smooth (divisorToBase R n f hf)] (I : StandardIntersectionIndex n) (q : Nat) :
    Function.Injective
      (relativeFormMap R K (StandardDivisorIntersectionRing R n f hf I)
        ((TensorStandardIntersectionRing R K n I) ⧸ Ideal.span
          {algebraMap (StandardIntersectionRing R n I.val)
            (TensorStandardIntersectionRing R K n I)
              (standardIntersectionEquation R n f hf I)}) q) := by
  let B := StandardDivisorIntersectionRing R n f hf I
  let BK := (TensorStandardIntersectionRing R K n I) ⧸ Ideal.span
    {algebraMap (StandardIntersectionRing R n I.val)
      (TensorStandardIntersectionRing R K n I) (standardIntersectionEquation R n f hf I)}
  have : Algebra.IsPushout R K B BK :=
    LocalParameterBaseChange.divisor_isPushout R K (StandardIntersectionRing R n I.val)
      (standardIntersectionEquation R n f hf I)
  have : Module.Flat R (Forms R B q) := standardDivisorIntersection_forms_flat R n f hf I q
  exact relativeFormMap_injective_of_flat R K B BK q

end Projective.Hypersurface
