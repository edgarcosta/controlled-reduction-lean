import PoleReduction.Projective.FinitePrincipalPartBaseChange
import PoleReduction.Projective.LocalizedPresentationBaseChange

/-!
# Principal parts on the actual tensor product local algebras

These wrappers specialize scalar extension to the literal rings `S ⊗[R] P`
and `S ⊗[R] A`. Their algebra structures, localization, pushout squares,
and polynomial presentations come from the original regular restriction.
Flatness is used for bounded and logarithmic submodules, and for preserving
injectivity of regular restriction. The whole quotient comparison does not
require flatness.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 8

open scoped TensorProduct

namespace Projective.TensorPrincipalPartBaseChange

open DifferentialForms LocalParameterBaseChange LogarithmicPrincipalParts

universe u
variable (R S P A : Type u)
  [CommRing R] [CommRing S] [CommRing P] [CommRing A]
  [Algebra R S] [Algebra R P] [Algebra R A] [Algebra P A]
  [IsScalarTower R P A]

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] complementAlgebra complementScalarTower
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower

local notation "PS" => S ⊗[R] P
local notation "AS" => S ⊗[R] A

/-- The actual tensor complement has the same original base action. -/
local instance complementBaseScalarTower : IsScalarTower R PS AS :=
  IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R S r ⊗ₜ[R] (1 : A) =
      algebraMap R S r ⊗ₜ[R] algebraMap P A 1
    rw [map_one]

/-- The actual whole principal-part quotient after coefficient extension. -/
def principalPartsEquiv (q : ℕ) :
    S ⊗[R] LocalizedPrincipalParts R P A q ≃ₗ[S]
      LocalizedPrincipalParts S PS AS q :=
  principalPartsBaseChangeEquiv R S P A PS AS (complement_commutes R S P A) q

section Parameter

variable (t : P) [IsLocalization.Away t A]

/-- The original principal localization is retained by the literal tensor rings. -/
local instance tensorComplementIsLocalization :
    IsLocalization.Away (parameter R S P t) AS :=
  complement_isLocalization R S P A t

/-- The same localization instance in the algebra-map notation of the generic comparison. -/
local instance tensorComplementMapIsLocalization :
    IsLocalization.Away (algebraMap P PS t) AS := by
  change IsLocalization.Away (parameter R S P t) AS
  exact complement_isLocalization R S P A t

variable [Module.Flat R S]

/-- Flat extension identifies each actual bounded stage on the literal tensor complement. -/
def boundedEquiv (q m : ℕ) :
    S ⊗[R] polePrincipalParts R P A t q m ≃ₗ[S]
      polePrincipalParts S PS AS (parameter R S P t) q m :=
  finitePrincipalPartsBaseChangeEquiv
    R S P A PS AS (complement_commutes R S P A) t q m

/-- Flat extension identifies the original geometric logarithmic submodule. -/
def logarithmicEquiv (q : ℕ) :
    S ⊗[R] logarithmicPrincipalParts R P A t q ≃ₗ[S]
      logarithmicPrincipalParts S PS AS (parameter R S P t) q :=
  logarithmicPrincipalPartsBaseChangeEquiv
    R S P A PS AS (complement_commutes R S P A) t q

end Parameter


end Projective.TensorPrincipalPartBaseChange
