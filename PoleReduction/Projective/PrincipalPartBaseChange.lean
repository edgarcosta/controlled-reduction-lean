import PoleReduction.DifferentialForms.TensorImageBaseChange
import PoleReduction.DifferentialForms.PrincipalPartPoleMaps
import PoleReduction.Projective.RelativeFormNaturality
import PoleReduction.Projective.FormsScalarExtensionDifferential
import PoleReduction.DifferentialForms.PrincipalPartDifferential

/-!
# Actual principal parts under extension of the coefficient ring

The maps in this file retain regular restriction and the original localized
forms. The comparison of quotients by regular forms needs no flatness.
The bounded image comparison is constructed separately using flatness.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 8

open scoped TensorProduct
open KaehlerDifferential

namespace Projective.DifferentialForms

universe u
variable (R S P A PS AS : Type u)
  [CommRing R] [CommRing S] [CommRing P] [CommRing A] [CommRing PS] [CommRing AS]
  [Algebra R S] [Algebra R P] [Algebra R A] [Algebra R PS] [Algebra R AS]
  [Algebra P A] [Algebra P PS] [Algebra A AS] [Algebra S PS] [Algebra S AS]
  [Algebra PS AS]
  [IsScalarTower R P A] [IsScalarTower R P PS] [IsScalarTower R A AS]
  [IsScalarTower R S PS] [IsScalarTower R S AS] [IsScalarTower S PS AS]
  [IsScalarTower R PS AS]
  [SMulCommClass S P PS] [SMulCommClass S A AS]
  (hcomm : ∀ p : P, algebraMap PS AS (algebraMap P PS p) =
    algebraMap A AS (algebraMap P A p))

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

-- Relative forms retain their differential base while their scalar rings vary.
local instance (priority := 2100) principalPartBaseChangeFormTower
    (T U V W : Type u) [CommRing T] [CommRing U] [CommRing V] [CommRing W]
    [Algebra T W] [Algebra U V] [Algebra U W] [Algebra V W]
    [IsScalarTower U V W] (q : ℕ) : IsScalarTower U V (Forms T W q) := by
  apply IsScalarTower.of_algebraMap_smul
  intro r w
  change (algebraMap V W (algebraMap U V r)) • w = (algebraMap U W r) • w
  rw [← IsScalarTower.algebraMap_apply U V W]

-- The intrinsic derivative's coefficient module is stored independently.
local instance (priority := 2100) principalPartBaseChangeCoefficientTower
    (T C : Type u) [CommRing T] [CommRing C] [Algebra T C] (q : ℕ) :
    @IsScalarTower T C (Forms T C q) _
      (inferInstance :
        Module C (Forms T C q)).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul
      (coefficientModule T C q).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul :=
  coefficientScalarTower T C q

local instance (priority := 2100) principalPartBaseChangeIntermediateTower
    (T C D : Type u) [CommRing T] [CommRing C] [CommRing D]
    [Algebra T C] [Algebra T D] [Algebra C D] [IsScalarTower T C D] (q : ℕ) :
    @IsScalarTower T C (Forms T D q) _
      (inferInstance :
        Module C (Forms T D q)).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul
      (coefficientModule T D q).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul := by
  apply IsScalarTower.of_algebraMap_smul
  intro r w
  change (algebraMap C D (algebraMap T C r)) • w = (algebraMap T D r) • w
  rw [← IsScalarTower.algebraMap_apply T C D]

local instance (priority := 2100) principalPartBaseChangeRelativeTower
    (T U C : Type u) [CommRing T] [CommRing U] [CommRing C]
    [Algebra T U] [Algebra T C] [Algebra U C] [IsScalarTower T U C] (q : ℕ) :
    @IsScalarTower T U (Forms U C q) _
      (coefficientModule U C q).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul
      (inferInstance :
        Module T (Forms U C q)).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul := by
  apply IsScalarTower.of_algebraMap_smul
  intro r w
  change (algebraMap U C (algebraMap T U r)) • w = (algebraMap T C r) • w
  rw [← IsScalarTower.algebraMap_apply T U C]

include hcomm in
/-- Coefficient extension commutes with the original regular-form restriction. -/
theorem relativeFormMap_regular (q : ℕ) (w : Forms R P q) :
    relativeFormMap R S A AS q (formMapAlgebraLinear R P A q w) =
      formMapAlgebraLinear S PS AS q (relativeFormMap R S P PS q w) := by
  have he : (relativeFormMap R S A AS q).comp
      ((formMapAlgebraLinear R P A q).restrictScalars R) =
      ((formMapAlgebraLinear S PS AS q).restrictScalars R).comp
        (relativeFormMap R S P PS q) := by
    apply forms_linearMap_ext_general R P q
    intro a v
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      formMapAlgebraLinear_apply, formMap_smul, relativeFormMap_smul,
      formMap_ιMulti, relativeFormMap_ιMulti, KaehlerDifferential.map_D, ← hcomm]
  exact LinearMap.congr_fun he w

include hcomm in
/-- Coefficient extension maps the actual regular image into the target regular image. -/
theorem relativeFormMap_mem_regularLocalizedForms (q : ℕ) (w : Forms R A q)
    (hw : w ∈ regularLocalizedForms R P A q) :
    relativeFormMap R S A AS q w ∈ regularLocalizedForms S PS AS q := by
  obtain ⟨v, rfl⟩ := hw
  exact ⟨relativeFormMap R S P PS q v,
    (relativeFormMap_regular R S P A PS AS hcomm q v).symm⟩

/-- The actual map on localized forms modulo their original regular images. -/
def relativePrincipalPartMap (q : ℕ) :
    LocalizedPrincipalParts R P A q →ₗ[R] LocalizedPrincipalParts S PS AS q := by
  let J := regularLocalizedForms R P A q
  let K := regularLocalizedForms S PS AS q
  let F : (Forms R A q ⧸ J.restrictScalars R) →ₗ[R]
      Forms S AS q ⧸ K.restrictScalars R :=
    (J.restrictScalars R).mapQ (K.restrictScalars R) (relativeFormMap R S A AS q)
      (fun w hw => relativeFormMap_mem_regularLocalizedForms R S P A PS AS hcomm q w hw)
  exact (Submodule.Quotient.restrictScalarsEquiv R K).toLinearMap.comp
    (F.comp (Submodule.Quotient.restrictScalarsEquiv R J).symm.toLinearMap)

/-- The principal-part map is the original form map followed by the actual quotient. -/
@[simp]
theorem relativePrincipalPartMap_mk (q : ℕ) (w : Forms R A q) :
    relativePrincipalPartMap R S P A PS AS hcomm q
        ((regularLocalizedForms R P A q).mkQ w) =
      (regularLocalizedForms S PS AS q).mkQ (relativeFormMap R S A AS q w) := rfl

section PoleMaps

variable (t : P) [IsLocalization.Away t A]
  [IsLocalization.Away (algebraMap P PS t) AS]

include hcomm in
/-- The original inverse equation maps to the inverse of the extended equation. -/
theorem principalPartBaseChange_invSelf :
    algebraMap A AS (IsLocalization.Away.invSelf (S := A) t) =
      IsLocalization.Away.invSelf (S := AS) (algebraMap P PS t) := by
  let a := algebraMap A AS (IsLocalization.Away.invSelf (S := A) t)
  let b := IsLocalization.Away.invSelf (S := AS) (algebraMap P PS t)
  let c := algebraMap PS AS (algebraMap P PS t)
  have ha : c * a = 1 := by
    dsimp [a, c]
    rw [hcomm, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hb : c * b = 1 := IsLocalization.Away.mul_invSelf (algebraMap P PS t)
  change a = b
  calc
    a = a * (c * b) := by rw [hb, mul_one]
    _ = (c * a) * b := by rw [← mul_assoc, mul_comm a c]
    _ = b := by rw [ha, one_mul]

include hcomm in
/-- Coefficient extension preserves each displayed ordinary pole denominator. -/
theorem relativeFormMap_localizedPoleFormMap (q m : ℕ) (w : Forms R P q) :
    relativeFormMap R S A AS q (localizedPoleFormMap R P A t q m w) =
      localizedPoleFormMap S PS AS (algebraMap P PS t) q m
        (relativeFormMap R S P PS q w) := by
  change relativeFormMap R S A AS q
      (IsLocalization.Away.invSelf (S := A) t ^ m • formMap R P A q w) =
    IsLocalization.Away.invSelf (S := AS) (algebraMap P PS t) ^ m •
      formMap S PS AS q (relativeFormMap R S P PS q w)
  rw [relativeFormMap_smul, map_pow,
    principalPartBaseChange_invSelf P A PS AS hcomm t]
  exact congrArg (fun z =>
    IsLocalization.Away.invSelf (S := AS) (algebraMap P PS t) ^ m • z)
      (relativeFormMap_regular R S P A PS AS hcomm q w)

/-- The actual principal-part map preserves its regular numerator and pole bound. -/
@[simp]
theorem relativePrincipalPartMap_polePrincipalPartMap (q m : ℕ) (w : Forms R P q) :
    relativePrincipalPartMap R S P A PS AS hcomm q
        (polePrincipalPartMap R P A t q m w) =
      polePrincipalPartMap S PS AS (algebraMap P PS t) q m
        (relativeFormMap R S P PS q w) := by
  simp only [polePrincipalPartMap_apply, relativePrincipalPartMap_mk,
    relativeFormMap_localizedPoleFormMap R S P A PS AS hcomm t q m w]

end PoleMaps

section Equivalence

variable [Algebra.IsPushout R S P PS] [Algebra.IsPushout R S A AS]

include hcomm in
/-- The actual form equivalences preserve the original regular restriction map. -/
theorem formsBaseChangeEquiv_regular (q : ℕ) :
    (formsBaseChangeEquiv R S A AS q).toLinearMap.comp
        (((formMapAlgebraLinear R P A q).restrictScalars R).baseChange S) =
      ((formMapAlgebraLinear S PS AS q).restrictScalars S).comp
        (formsBaseChangeEquiv R S P PS q).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s w
  change formsBaseChangeEquiv R S A AS q
      (s ⊗ₜ[R] formMapAlgebraLinear R P A q w) =
    ((formMapAlgebraLinear S PS AS q).restrictScalars S)
      (formsBaseChangeEquiv R S P PS q (s ⊗ₜ[R] w))
  rw [formsBaseChangeEquiv_tmul, formsBaseChangeEquiv_tmul, map_smul]
  exact congrArg (s • ·) (relativeFormMap_regular R S P A PS AS hcomm q w)

/-- Scalar extension of actual principal parts, without any flatness hypothesis. -/
def principalPartsBaseChangeEquiv (q : ℕ) :
    S ⊗[R] LocalizedPrincipalParts R P A q ≃ₗ[S]
      LocalizedPrincipalParts S PS AS q :=
  ((Submodule.Quotient.restrictScalarsEquiv R
    (regularLocalizedForms R P A q)).symm.baseChange R S _ _).trans
      ((TensorImageBaseChange.quotientRangeEquiv R S
        ((formMapAlgebraLinear R P A q).restrictScalars R)
        ((formMapAlgebraLinear S PS AS q).restrictScalars S)
        (formsBaseChangeEquiv R S P PS q) (formsBaseChangeEquiv R S A AS q)
        (formsBaseChangeEquiv_regular R S P A PS AS hcomm q)).trans
          (Submodule.Quotient.restrictScalarsEquiv S
            (regularLocalizedForms S PS AS q)))

/-- The quotient equivalence retains the original localized form representative. -/
@[simp]
theorem principalPartsBaseChangeEquiv_tmul_mk (q : ℕ) (s : S) (w : Forms R A q) :
    principalPartsBaseChangeEquiv R S P A PS AS hcomm q
        (s ⊗ₜ[R] (regularLocalizedForms R P A q).mkQ w) =
      (regularLocalizedForms S PS AS q).mkQ (s • relativeFormMap R S A AS q w) := by
  change (regularLocalizedForms S PS AS q).mkQ
    (formsBaseChangeEquiv R S A AS q (s ⊗ₜ[R] w)) = _
  rw [formsBaseChangeEquiv_tmul]

/-- The scalar-extension equivalence extends the already defined actual quotient map. -/
@[simp]
theorem principalPartsBaseChangeEquiv_tmul (q : ℕ) (s : S)
    (x : LocalizedPrincipalParts R P A q) :
    principalPartsBaseChangeEquiv R S P A PS AS hcomm q (s ⊗ₜ[R] x) =
      s • relativePrincipalPartMap R S P A PS AS hcomm q x := by
  obtain ⟨w, rfl⟩ := (regularLocalizedForms R P A q).mkQ_surjective x
  rw [principalPartsBaseChangeEquiv_tmul_mk, relativePrincipalPartMap_mk]
  exact ((regularLocalizedForms S PS AS q).mkQ.restrictScalars S).map_smul s _

/-- On the original pole representatives the comparison retains the same ordinary pole. -/
@[simp]
theorem principalPartsBaseChangeEquiv_tmul_polePrincipalPartMap
    (t : P) [IsLocalization.Away t A]
    [IsLocalization.Away (algebraMap P PS t) AS]
    (q m : ℕ) (s : S) (w : Forms R P q) :
    principalPartsBaseChangeEquiv R S P A PS AS hcomm q
        (s ⊗ₜ[R] polePrincipalPartMap R P A t q m w) =
      s • polePrincipalPartMap S PS AS (algebraMap P PS t) q m
        (relativeFormMap R S P PS q w) := by
  rw [principalPartsBaseChangeEquiv_tmul,
    relativePrincipalPartMap_polePrincipalPartMap]

end Equivalence

section Differential

variable {σ τ σS τS : Type*}
  [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  [Fintype σS] [LinearOrder σS] [Fintype τS] [LinearOrder τS]
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ R) A] [IsScalarTower R (MvPolynomial τ R) A]
  [Algebra (MvPolynomial σS S) PS] [IsScalarTower S (MvPolynomial σS S) PS]
  [Algebra (MvPolynomial τS S) AS] [IsScalarTower S (MvPolynomial τS S) AS]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ R) [IsLocalization.Away g A]
  (fS : MvPolynomial σS S) [IsLocalization.Away fS PS]
  (gS : MvPolynomial τS S) [IsLocalization.Away gS AS]

/-- The actual principal-part differential commutes with coefficient extension. -/
theorem relativePrincipalPartMap_differential (q : ℕ)
    (x : LocalizedPrincipalParts R P A q) :
    relativePrincipalPartMap R S P A PS AS hcomm (q + 1)
        (principalPartDifferential R P A f g q x) =
      principalPartDifferential S PS AS fS gS q
        (relativePrincipalPartMap R S P A PS AS hcomm q x) := by
  obtain ⟨w, rfl⟩ := (regularLocalizedForms R P A q).mkQ_surjective x
  rw [principalPartDifferential_mk, relativePrincipalPartMap_mk,
    relativePrincipalPartMap_mk, principalPartDifferential_mk,
    relativeFormMap_exteriorDerivative R S A AS g gS q w]

variable [Algebra.IsPushout R S P PS] [Algebra.IsPushout R S A AS]

/-- The actual quotient scalar-extension equivalence intertwines the two differentials. -/
theorem principalPartsBaseChangeEquiv_differential (q : ℕ)
    (x : S ⊗[R] LocalizedPrincipalParts R P A q) :
    principalPartsBaseChangeEquiv R S P A PS AS hcomm (q + 1)
        ((principalPartDifferential R P A f g q).baseChange S x) =
      principalPartDifferential S PS AS fS gS q
        (principalPartsBaseChangeEquiv R S P A PS AS hcomm q x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s w =>
    rw [LinearMap.baseChange_tmul, principalPartsBaseChangeEquiv_tmul,
      principalPartsBaseChangeEquiv_tmul, map_smul,
      relativePrincipalPartMap_differential R S P A PS AS hcomm f g fS gS]
  | add x y hx hy => simp only [map_add, hx, hy]

end Differential

end Projective.DifferentialForms
