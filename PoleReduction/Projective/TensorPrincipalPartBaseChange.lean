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

/-- The comparison retains each actual localized form representative. -/
@[simp]
theorem principalPartsEquiv_tmul_mk (q : ℕ) (s : S) (w : Forms R A q) :
    principalPartsEquiv R S P A q
        (s ⊗ₜ[R] (regularLocalizedForms R P A q).mkQ w) =
      (regularLocalizedForms S PS AS q).mkQ
        (s • relativeFormMap R S A AS q w) :=
  principalPartsBaseChangeEquiv_tmul_mk
    R S P A PS AS (complement_commutes R S P A) q s w

/-- Flat scalar extension preserves injectivity of actual regular-form restriction. -/
theorem regularRestriction_injective [Module.Flat R S] (q : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A q)) :
    Function.Injective (formMapAlgebraLinear S PS AS q) := by
  have hf := Module.Flat.lTensor_preserves_injective_linearMap (M := S)
    ((formMapAlgebraLinear R P A q).restrictScalars R) hinj
  change Function.Injective (((formMapAlgebraLinear R P A q).restrictScalars R).baseChange S)
    at hf
  intro x y hxy
  obtain ⟨x, rfl⟩ := (formsBaseChangeEquiv R S P PS q).surjective x
  obtain ⟨y, rfl⟩ := (formsBaseChangeEquiv R S P PS q).surjective y
  apply congrArg (formsBaseChangeEquiv R S P PS q)
  apply hf
  apply (formsBaseChangeEquiv R S A AS q).injective
  have h := formsBaseChangeEquiv_regular R S P A PS AS (complement_commutes R S P A) q
  exact (LinearMap.congr_fun h x).trans (hxy.trans (LinearMap.congr_fun h y).symm)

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

/-- The whole quotient comparison retains the actual numerator and its ordinary pole. -/
@[simp]
theorem principalPartsEquiv_tmul_poleMap (q m : ℕ) (s : S) (w : Forms R P q) :
    principalPartsEquiv R S P A q (s ⊗ₜ[R] polePrincipalPartMap R P A t q m w) =
      s • polePrincipalPartMap S PS AS (parameter R S P t) q m
        (relativeFormMap R S P PS q w) :=
  principalPartsBaseChangeEquiv_tmul_polePrincipalPartMap
    R S P A PS AS (complement_commutes R S P A) t q m s w

/-- The whole quotient comparison identifies the extended geometric logarithmic image. -/
theorem principalPartsEquiv_mem_logarithmic_iff (q : ℕ)
    (x : S ⊗[R] LocalizedPrincipalParts R P A q) :
    principalPartsEquiv R S P A q x ∈ logarithmicPrincipalParts S PS AS (parameter R S P t) q ↔
      x ∈ ((logarithmicPrincipalParts R P A t q).restrictScalars R).baseChange S :=
  principalPartsBaseChangeEquiv_mem_logarithmic_iff
    R S P A PS AS (complement_commutes R S P A) t q x

variable [Module.Flat R S]

/-- Flat extension identifies each actual bounded stage on the literal tensor complement. -/
def boundedEquiv (q m : ℕ) :
    S ⊗[R] polePrincipalParts R P A t q m ≃ₗ[S]
      polePrincipalParts S PS AS (parameter R S P t) q m :=
  finitePrincipalPartsBaseChangeEquiv
    R S P A PS AS (complement_commutes R S P A) t q m

/-- The bounded comparison retains the original ambient tensor class. -/
@[simp]
theorem boundedEquiv_tmul_coe (q m : ℕ) (s : S)
    (x : polePrincipalParts R P A t q m) :
    (boundedEquiv R S P A t q m (s ⊗ₜ[R] x) : LocalizedPrincipalParts S PS AS q) =
      principalPartsEquiv R S P A q (s ⊗ₜ[R] x.1) :=
  finitePrincipalPartsBaseChangeEquiv_tmul_coe
    R S P A PS AS (complement_commutes R S P A) t q m s x

/-- Original pole representatives remain at their original ordinary pole bound. -/
@[simp]
theorem boundedEquiv_tmul_rangeRestrict (q m : ℕ) (s : S) (w : Forms R P q) :
    boundedEquiv R S P A t q m
        (s ⊗ₜ[R] (polePrincipalPartMap R P A t q m).rangeRestrict w) =
      s • (polePrincipalPartMap S PS AS (parameter R S P t) q m).rangeRestrict
        (relativeFormMap R S P PS q w) :=
  finitePrincipalPartsBaseChangeEquiv_tmul_rangeRestrict
    R S P A PS AS (complement_commutes R S P A) t q m s w

/-- Every inclusion of ordinary pole stages is preserved by the actual tensor comparison. -/
theorem boundedEquiv_inclusion (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (x : S ⊗[R] polePrincipalParts R P A t q m) :
    boundedEquiv R S P A t q n
        (((polePrincipalPartsInclusion R P A t q h).restrictScalars R).baseChange S x) =
      polePrincipalPartsInclusion S PS AS (parameter R S P t) q h
        (boundedEquiv R S P A t q m x) :=
  finitePrincipalPartsBaseChangeEquiv_inclusion
    R S P A PS AS (complement_commutes R S P A) t q h x

/-- Flat extension identifies the original geometric logarithmic submodule. -/
def logarithmicEquiv (q : ℕ) :
    S ⊗[R] logarithmicPrincipalParts R P A t q ≃ₗ[S]
      logarithmicPrincipalParts S PS AS (parameter R S P t) q :=
  logarithmicPrincipalPartsBaseChangeEquiv
    R S P A PS AS (complement_commutes R S P A) t q

/-- The logarithmic comparison retains the original ambient tensor class. -/
@[simp]
theorem logarithmicEquiv_tmul_coe (q : ℕ) (s : S)
    (x : logarithmicPrincipalParts R P A t q) :
    (logarithmicEquiv R S P A t q (s ⊗ₜ[R] x) : LocalizedPrincipalParts S PS AS q) =
      principalPartsEquiv R S P A q (s ⊗ₜ[R] x.1) :=
  logarithmicPrincipalPartsBaseChangeEquiv_tmul_coe
    R S P A PS AS (complement_commutes R S P A) t q s x

end Parameter

section Differential

variable {σ τ : Type*}
  [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ R) A] [IsScalarTower R (MvPolynomial τ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ R) [IsLocalization.Away g A]

attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization

/-- The literal tensor quotient comparison preserves the actual differential. -/
theorem principalPartsEquiv_differential (q : ℕ)
    (x : S ⊗[R] LocalizedPrincipalParts R P A q) :
    principalPartsEquiv R S P A (q + 1)
        ((principalPartDifferential R P A f g q).baseChange S x) =
      principalPartDifferential S PS AS
        (MvPolynomial.map (algebraMap R S) f) (MvPolynomial.map (algebraMap R S) g) q
        (principalPartsEquiv R S P A q x) :=
  principalPartsBaseChangeEquiv_differential R S P A PS AS (complement_commutes R S P A)
    f g (MvPolynomial.map (algebraMap R S) f) (MvPolynomial.map (algebraMap R S) g) q x

variable (t : P) [IsLocalization.Away t A] [Module.Flat R S]

attribute [local instance] tensorComplementIsLocalization tensorComplementMapIsLocalization

/-- The bounded tensor comparison preserves the actual differential and its pole shift. -/
theorem boundedEquiv_differential (q m : ℕ)
    (x : S ⊗[R] polePrincipalParts R P A t q m) :
    boundedEquiv R S P A t (q + 1) (m + 1)
        ((boundedPrincipalPartDifferential R P A f g t q m).baseChange S x) =
      boundedPrincipalPartDifferential S PS AS
        (MvPolynomial.map (algebraMap R S) f) (MvPolynomial.map (algebraMap R S) g)
        (parameter R S P t) q m (boundedEquiv R S P A t q m x) :=
  finitePrincipalPartsBaseChangeEquiv_differential
    R S P A PS AS (complement_commutes R S P A) t f g
    (MvPolynomial.map (algebraMap R S) f) (MvPolynomial.map (algebraMap R S) g) q m x

/-- The actual geometric logarithmic subcomplex is preserved by the tensor comparison. -/
theorem logarithmicEquiv_differential (q : ℕ)
    (x : S ⊗[R] logarithmicPrincipalParts R P A t q) :
    logarithmicEquiv R S P A t (q + 1)
        ((logarithmicDifferential R P A t f g q).baseChange S x) =
      logarithmicDifferential S PS AS (parameter R S P t)
        (MvPolynomial.map (algebraMap R S) f) (MvPolynomial.map (algebraMap R S) g) q
        (logarithmicEquiv R S P A t q x) :=
  logarithmicPrincipalPartsBaseChangeEquiv_differential
    R S P A PS AS (complement_commutes R S P A) t f g
    (MvPolynomial.map (algebraMap R S) f) (MvPolynomial.map (algebraMap R S) g) q x

end Differential

end Projective.TensorPrincipalPartBaseChange
