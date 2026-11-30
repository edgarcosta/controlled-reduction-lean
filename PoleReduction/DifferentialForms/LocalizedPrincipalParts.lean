import PoleReduction.DifferentialForms.LocalizedPoleFiltration
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Finite principal parts of actual localized forms

The ambient module is the quotient of actual forms on a principal localization
by the image of regular forms. Its bounded pole stages come from the existing
geometric pole maps. When restriction of regular forms is injective, the stage
of pole at most `m` is exactly the regular numerator module modulo multiplication
by `f ^ m`. No completion, choice of normal coordinates, or characteristic-zero
assumption is used here.
-/

noncomputable section
open KaehlerDifferential

namespace Projective.DifferentialForms

universe u v
variable (R : Type u) (P A : Type v) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
variable (f : P) [IsLocalization.Away f A]
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

/-- Regular forms inside the actual localized form module, with source-algebra scalars. -/
def regularLocalizedForms (q : ℕ) : Submodule P (Forms R A q) :=
  LinearMap.range (formMapAlgebraLinear R P A q)

/-- Actual localized forms modulo regular forms. -/
abbrev LocalizedPrincipalParts (q : ℕ) :=
  Forms R A q ⧸ regularLocalizedForms R P A q

/-- The existing divide-by-equation map, bundled over the source algebra. -/
def localizedPoleFormAlgebraLinear (q m : ℕ) : Forms R P q →ₗ[P] Forms R A q where
  toFun := localizedPoleFormMap R P A f q m
  map_add' := (localizedPoleFormMap R P A f q m).map_add
  map_smul' a w := by
    change IsLocalization.Away.invSelf (S := A) f ^ m • formMap R P A q (a • w) =
      a • (IsLocalization.Away.invSelf (S := A) f ^ m • formMap R P A q w)
    rw [formMap_smul]
    change IsLocalization.Away.invSelf (S := A) f ^ m •
        ((algebraMap P A a) • formMap R P A q w) =
      (algebraMap P A a) •
        (IsLocalization.Away.invSelf (S := A) f ^ m • formMap R P A q w)
    simp only [smul_smul, mul_comm]

@[simp]
theorem localizedPoleFormAlgebraLinear_apply (q m : ℕ) (w : Forms R P q) :
    localizedPoleFormAlgebraLinear R P A f q m w =
      localizedPoleFormMap R P A f q m w := rfl

/-- Multiplication by the displayed denominator recovers the restricted numerator. -/
theorem localizedPoleFormAlgebraLinear_denom (q m : ℕ) (w : Forms R P q) :
    f ^ m • localizedPoleFormAlgebraLinear R P A f q m w =
      formMapAlgebraLinear R P A q w := by
  change algebraMap P A (f ^ m) •
      (IsLocalization.Away.invSelf (S := A) f ^ m • formMap R P A q w) =
    formMap R P A q w
  rw [map_pow, smul_smul, ← mul_pow, IsLocalization.Away.mul_invSelf,
    one_pow, one_smul]

/-- Numerators divisible by the displayed denominator give regular forms. -/
theorem localizedPoleFormAlgebraLinear_mul (q m : ℕ) (w : Forms R P q) :
    localizedPoleFormAlgebraLinear R P A f q m (f ^ m • w) =
      formMapAlgebraLinear R P A q w := by
  rw [map_smul, localizedPoleFormAlgebraLinear_denom]

/-- The principal part of a regular numerator divided by the displayed power. -/
def polePrincipalPartMap (q m : ℕ) : Forms R P q →ₗ[P] LocalizedPrincipalParts R P A q :=
  (regularLocalizedForms R P A q).mkQ.comp
    (localizedPoleFormAlgebraLinear R P A f q m)

/-- Principal parts of ordinary pole order at most `m`. -/
def polePrincipalParts (q m : ℕ) : Submodule P (LocalizedPrincipalParts R P A q) :=
  LinearMap.range (polePrincipalPartMap R P A f q m)

/-- Multiples of the displayed denominator in the regular numerator module. -/
def poleNumeratorMultiples (q m : ℕ) : Submodule P (Forms R P q) :=
  LinearMap.range ((f ^ m) • (LinearMap.id : Forms R P q →ₗ[P] Forms R P q))

/-- The finite-jet numerator module. It is a module quotient, not a differential complex. -/
abbrev PoleNumeratorJet (q m : ℕ) :=
  Forms R P q ⧸ poleNumeratorMultiples R P f q m

@[simp]
theorem polePrincipalPartMap_apply (q m : ℕ) (w : Forms R P q) :
    polePrincipalPartMap R P A f q m w =
      (regularLocalizedForms R P A q).mkQ (localizedPoleFormMap R P A f q m w) := rfl

/-- A finite principal part vanishes precisely when its displayed fraction is regular. -/
theorem polePrincipalPartMap_eq_zero_iff (q m : ℕ) (w : Forms R P q) :
    polePrincipalPartMap R P A f q m w = 0 ↔
      localizedPoleFormMap R P A f q m w ∈ regularLocalizedForms R P A q := by
  exact Submodule.Quotient.mk_eq_zero _

/-- The principal-part stage is the image of the independently defined geometric pole stage. -/
theorem mem_polePrincipalParts_iff (q m : ℕ) (x : LocalizedPrincipalParts R P A q) :
    x ∈ polePrincipalParts R P A f q m ↔
      ∃ w : Forms R A q, w ∈ localizedPoleForms R P A f q m ∧
        (regularLocalizedForms R P A q).mkQ w = x := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨localizedPoleFormMap R P A f q m v, ⟨v, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨v, rfl⟩, hx⟩
    exact ⟨v, hx⟩

/-- A bounded principal part is annihilated by the corresponding equation power. -/
theorem polePrincipalParts_annihilated (q m : ℕ)
    (x : LocalizedPrincipalParts R P A q) (hx : x ∈ polePrincipalParts R P A f q m) :
    f ^ m • x = 0 := by
  obtain ⟨w, rfl⟩ := hx
  change f ^ m • (regularLocalizedForms R P A q).mkQ
      (localizedPoleFormAlgebraLinear R P A f q m w) = 0
  rw [← map_smul, localizedPoleFormAlgebraLinear_denom]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, rfl⟩

/-- The equation-power annihilator is exactly the actual bounded-pole stage. -/
theorem mem_polePrincipalParts_iff_smul_eq_zero (q m : ℕ)
    (x : LocalizedPrincipalParts R P A q) :
    x ∈ polePrincipalParts R P A f q m ↔ f ^ m • x = 0 := by
  constructor
  · exact polePrincipalParts_annihilated R P A f q m x
  · intro hx
    obtain ⟨w, rfl⟩ := (regularLocalizedForms R P A q).mkQ_surjective x
    refine (mem_polePrincipalParts_iff R P A f q m _).mpr ⟨w, ?_, rfl⟩
    apply (mem_localizedPoleForms_iff_regular R P A f q m w).mpr
    rw [← map_smul] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mp hx

/-- Every actual principal part has a finite pole bound. -/
theorem exists_mem_polePrincipalParts (q : ℕ) (x : LocalizedPrincipalParts R P A q) :
    ∃ m : ℕ, x ∈ polePrincipalParts R P A f q m := by
  obtain ⟨w, rfl⟩ := (regularLocalizedForms R P A q).mkQ_surjective x
  obtain ⟨m, hm⟩ := exists_mem_localizedPoleForms R P A f q w
  exact ⟨m, (mem_polePrincipalParts_iff R P A f q m _).mpr ⟨w, hm, rfl⟩⟩

/-- Pole zero has no nonzero principal parts. -/
theorem polePrincipalParts_zero (q : ℕ) : polePrincipalParts R P A f q 0 = ⊥ := by
  ext x
  rw [mem_polePrincipalParts_iff_smul_eq_zero]
  simp only [pow_zero, one_smul, Submodule.mem_bot]

/-- Pole stages give an increasing filtration of the principal-part quotient. -/
theorem polePrincipalParts_mono (q : ℕ) :
    Monotone (polePrincipalParts R P A f q) := by
  intro m n hmn x hx
  obtain ⟨w, hw, rfl⟩ := (mem_polePrincipalParts_iff R P A f q m x).mp hx
  exact (mem_polePrincipalParts_iff R P A f q n _).mpr
    ⟨w, localizedPoleForms_mono R P A f q hmn hw, rfl⟩

/-- A regular fraction has a divisible numerator when restriction is injective. -/
theorem polePrincipalPartMap_eq_zero_iff_divisible (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A q)) (w : Forms R P q) :
    polePrincipalPartMap R P A f q m w = 0 ↔ ∃ v : Forms R P q, f ^ m • v = w := by
  rw [polePrincipalPartMap_eq_zero_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, hinj ?_⟩
    rw [map_smul, hv]
    exact localizedPoleFormAlgebraLinear_denom R P A f q m w
  · rintro ⟨v, rfl⟩
    exact ⟨v, (localizedPoleFormAlgebraLinear_mul R P A f q m v).symm⟩

/-- The exact kernel of the principal-part map consists of denominator multiples. -/
theorem ker_polePrincipalPartMap (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A q)) :
    LinearMap.ker (polePrincipalPartMap R P A f q m) = poleNumeratorMultiples R P f q m := by
  ext w
  exact polePrincipalPartMap_eq_zero_iff_divisible R P A f q m hinj w

/-- A finite jet of a regular numerator is equivalent to its actual bounded principal part. -/
def poleNumeratorJetEquivPrincipalParts (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A q)) :
    PoleNumeratorJet R P f q m ≃ₗ[P] polePrincipalParts R P A f q m :=
  (Submodule.quotEquivOfEq _ _ (ker_polePrincipalPartMap R P A f q m hinj).symm).trans
    (polePrincipalPartMap R P A f q m).quotKerEquivRange

@[simp]
theorem poleNumeratorJetEquivPrincipalParts_mk (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A q)) (w : Forms R P q) :
    (poleNumeratorJetEquivPrincipalParts R P A f q m hinj
      ((poleNumeratorMultiples R P f q m).mkQ w) : LocalizedPrincipalParts R P A q) =
      polePrincipalPartMap R P A f q m w := rfl

/-- Two numerator lifts give the same principal part exactly when they agree modulo `f ^ m`. -/
theorem polePrincipalPartMap_eq_iff (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A q)) (w z : Forms R P q) :
    polePrincipalPartMap R P A f q m w = polePrincipalPartMap R P A f q m z ↔
      ∃ v : Forms R P q, f ^ m • v = w - z := by
  rw [← sub_eq_zero, ← map_sub]
  exact polePrincipalPartMap_eq_zero_iff_divisible R P A f q m hinj (w - z)

/-- Regularity of the equation on forms makes the localization of forms injective. -/
theorem formMapAlgebraLinear_injective_of_regular (q : ℕ)
    (hf : IsSMulRegular (Forms R P q) f) :
    Function.Injective (formMapAlgebraLinear R P A q) := by
  let := formMap_isLocalizedModule R P A (.powers f) q
  intro w z hwz
  obtain ⟨⟨_, m, rfl⟩, h⟩ :=
    (IsLocalizedModule.eq_iff_exists (.powers f) (formMapAlgebraLinear R P A q)).mp hwz
  exact hf.pow m h

section Polynomial

variable {σ : Type v} [IsDomain R]
variable (B : Type (max u v)) [CommRing B] [Algebra R B]
variable [Algebra (MvPolynomial σ R) B] [IsScalarTower R (MvPolynomial σ R) B]
variable (g : MvPolynomial σ R) [IsLocalization.Away g B]

/-- A nonzero polynomial has injective localization on forms in every exterior degree. -/
theorem polynomial_formMap_injective (hg : g ≠ 0) (q : ℕ) :
    Function.Injective (formMapAlgebraLinear R (MvPolynomial σ R) B q) := by
  classical
  let : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  let b := (mvPolynomialBasis R σ).exteriorPower q
  apply formMapAlgebraLinear_injective_of_regular R (MvPolynomial σ R) B g q
  intro w z hwz
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  have h := congrArg (fun v => b.repr v i) hwz
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  exact mul_left_cancel₀ hg h

/-- The actual principal-part equivalence on a polynomial chart needs only a nonzero equation. -/
def polynomialPoleNumeratorJetEquivPrincipalParts (hg : g ≠ 0) (q m : ℕ) :
    PoleNumeratorJet R (MvPolynomial σ R) g q m ≃ₗ[MvPolynomial σ R]
      polePrincipalParts R (MvPolynomial σ R) B g q m :=
  poleNumeratorJetEquivPrincipalParts R (MvPolynomial σ R) B g q m
    (polynomial_formMap_injective R B g hg q)

end Polynomial

end Projective.DifferentialForms
