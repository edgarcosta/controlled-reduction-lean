import PoleReduction.Projective.StandardIntersectionGeometry
import PoleReduction.Projective.IntrinsicLogarithmicResidue
import PoleReduction.Projective.LocalizedPresentationBaseChange
import PoleReduction.Projective.TensorPrincipalPartBaseChange
import PoleReduction.Projective.DivisorFormScalarExtension

/-!
# Actual standard intersections after coefficient extension

The rings are literal tensor products of the original ambient and
complement intersections. Their equations, polynomial presentations,
regularity, smooth divisor quotients, and all-degree form injectivity are
derived from the original geometry. Residue numerators are identified with
extensions of actual integral divisor forms.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

open AlgebraicGeometry
open scoped TensorProduct BigOperators

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms

universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] (n : Nat)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  LocalParameterBaseChange.divisorAlgebra LocalParameterBaseChange.divisorScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
  TensorPrincipalPartBaseChange.tensorComplementIsLocalization
  TensorPrincipalPartBaseChange.tensorComplementMapIsLocalization
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower deRhamStandardIntersectionCoefficientSMul
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization

/-- Literal coefficient extension of the actual ambient intersection. -/
abbrev TensorStandardIntersectionRing (I : StandardIntersectionIndex n) :=
  K ⊗[R] StandardIntersectionRing R n I.val

/-- Literal coefficient extension of the actual complement intersection. -/
abbrev TensorStandardComplementIntersectionRing {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (I : StandardIntersectionIndex n) :=
  K ⊗[R] StandardComplementIntersectionRing R n f hf I

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
  (I : StandardIntersectionIndex n)

local notation "P" => StandardIntersectionRing R n I.val
local notation "A" => StandardComplementIntersectionRing R n f hf I
local notation "PK" => TensorStandardIntersectionRing R K n I
local notation "AK" => TensorStandardComplementIntersectionRing R K n f hf I
local notation "t" => standardIntersectionEquation R n f hf I
local notation "tK" => algebraMap P PK t
local notation "fR" => standardIntersectionPolynomial R n I
local notation "gR" => standardComplementIntersectionPolynomial R n f hf I
local notation "fK" => MvPolynomial.map (algebraMap R K) fR
local notation "gK" => MvPolynomial.map (algebraMap R K) gR
local notation "BK" => PK ⧸ Ideal.span {tK}

/-- The original differential after coefficient extension, in every degree. -/
def standardIntersectionTensorExteriorDerivative (q : Nat) :
    Forms K AK q →ₗ[K] Forms K AK (q + 1) := exteriorDerivative K AK gK q

/-- The actual geometric logarithmic module in the extended equation. -/
def standardIntersectionTensorLogarithmicForms (q : Nat) : Submodule PK (Forms K AK q) :=
  logarithmicForms K PK AK tK q

/-- The integral divisor acts on the actual generic-fiber divisor quotient. -/
instance standardIntersectionDivisorTensorAlgebra :
    Algebra (StandardDivisorIntersectionRing R n f hf I) BK :=
  LocalParameterBaseChange.divisorAlgebra R K P t

/-- The actual quotient base-change action is compatible with the original base. -/
instance standardIntersectionDivisorTensorScalarTower :
    IsScalarTower R (StandardDivisorIntersectionRing R n f hf I) BK :=
  LocalParameterBaseChange.divisorScalarTower R K P t

/-- Each displayed residue numerator is the extension of an actual integral
divisor form, through the actual quotient of the tensor ambient algebra. -/
theorem standardIntersection_residueNumerator_integral (q : Nat) (w : Forms R P q) :
    formMap K PK BK q (relativeFormMap R K P PK q w) =
      relativeFormMap R K (StandardDivisorIntersectionRing R n f hf I) BK q
        (formMap R P (StandardDivisorIntersectionRing R n f hf I) q w) :=
  LocalParameterBaseChange.divisor_formMap_scalarExtension R K P t q w

variable [IsDomain R] [Module.Flat R K] (hf0 : f ≠ 0)

include hf0 in
/-- Flat coefficient extension preserves the derived regular intersection equation. -/
theorem standardIntersectionTensorEquation_mul_injective :
    Function.Injective (fun x : PK => tK * x) :=
  LocalParameterBaseChange.parameter_mul_injective R K P t
    (standardIntersectionEquation_mul_injective R n f hf hf0 I)

include hf0 in
/-- Generic-fiber regular forms inject into the actual complement forms in all degrees. -/
theorem standardIntersectionTensorRegularFormMap_injective (q : Nat) :
    Function.Injective (formMapAlgebraLinear K PK AK q) :=
  localizedPresentation_formMap_injective K PK AK fK tK q
    (standardIntersectionTensorEquation_mul_injective R K n f hf I hf0)

variable [Smooth (divisorToBase R n f hf)]

omit [IsDomain R] [Module.Flat R K] in
/-- The actual generic-fiber divisor quotient is formally smooth. -/
theorem standardIntersectionTensorDivisor_formallySmooth :
    Algebra.FormallySmooth K BK := by
  have := standardDivisorIntersection_formallySmooth R n f hf I
  exact LocalParameterBaseChange.divisor_formallySmooth R K P t

attribute [local instance] standardIntersectionTensorDivisor_formallySmooth

/-- Intrinsic residue on the actual generic-fiber logarithmic principal parts. -/
def standardIntersectionTensorIntrinsicResidue (q : Nat) :
    logarithmicPrincipalParts K PK AK tK (q + 1) ≃ₗ[K] Forms K BK q := by
  have := standardIntersectionTensorDivisor_formallySmooth R K n f hf I
  exact IntrinsicLogarithmicResidue.residueEquiv K PK AK tK
    (standardIntersectionTensorEquation_mul_injective R K n f hf I hf0)
    (standardIntersectionTensorRegularFormMap_injective R K n f hf I hf0) q

end Projective.Hypersurface
