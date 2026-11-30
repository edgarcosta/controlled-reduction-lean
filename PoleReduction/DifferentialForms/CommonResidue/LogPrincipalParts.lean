import PoleReduction.DifferentialForms.CommonResidue.LogBaseChange
import PoleReduction.DifferentialForms.CommonResidue.LogExteriorDerivative
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Localization.BaseChange

/-! # Actual principal parts of logarithmic forms

Restriction to the localization at the normal equation defines regular forms
and bounded pole stages. Injective restriction identifies a bounded principal
part with its regular numerator modulo the corresponding equation power.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise TensorProduct

namespace Projective.CommonResidue

variable (R P A : Type*) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P)

/-- Restriction of regular logarithmic forms to the normal localization. -/
def reg (q : ℕ) : LogForms R P y q →ₗ[P]
    LogForms R A (fun i => algebraMap P A (y i)) q := logFormMap R P y A q

/-- Actual localized logarithmic forms modulo regular forms, with scalars in `P`. -/
abbrev Q (q : ℕ) := LogForms R A (fun i => algebraMap P A (y i)) q ⧸
  LinearMap.range (reg R P A y q)

/-- The principal-part class of an actual localized logarithmic form. -/
def classOf (q : ℕ) : LogForms R A (fun i => algebraMap P A (y i)) q →ₗ[P] Q R P A y q :=
  (LinearMap.range (reg R P A y q)).mkQ

variable (t : P) [IsLocalization.Away t A]

/-- Divide the restricted numerator by the displayed normal-equation power. -/
def divide (q s : ℕ) : LogForms R P y q →ₗ[P]
    LogForms R A (fun i => algebraMap P A (y i)) q where
  toFun w := IsLocalization.Away.invSelf (S := A) t ^ s • reg R P A y q w
  map_add' _ _ := by rw [map_add, smul_add]
  map_smul' a w := by
    dsimp
    rw [map_smul]
    exact smul_comm _ _ _

/-- Forms of normal pole at most `s`. -/
def pole (q s : ℕ) : Submodule P (LogForms R A (fun i => algebraMap P A (y i)) q) :=
  LinearMap.range (divide R P A y t q s)

/-- Principal parts of normal pole at most `s`. -/
def PP (q s : ℕ) : Submodule P (Q R P A y q) :=
  LinearMap.range ((classOf R P A y q).comp (divide R P A y t q s))

/-- The bounded principal part of a regular numerator. -/
def numerator (q s : ℕ) : LogForms R P y q →ₗ[P] PP R P A y t q s :=
  ((classOf R P A y q).comp (divide R P A y t q s)).rangeRestrict

@[simp] theorem numerator_val (q s : ℕ) (w : LogForms R P y q) :
    (numerator R P A y t q s w).val = classOf R P A y q (divide R P A y t q s w) := rfl

theorem divide_denom (q s : ℕ) (w : LogForms R P y q) :
    t ^ s • divide R P A y t q s w = reg R P A y q w := by
  change algebraMap P A (t ^ s) •
    (IsLocalization.Away.invSelf (S := A) t ^ s • reg R P A y q w) = _
  rw [map_pow, smul_smul, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_smul]

theorem divide_mul (q s : ℕ) (w : LogForms R P y q) :
    divide R P A y t q s (t ^ s • w) = reg R P A y q w := by
  rw [map_smul, divide_denom]

theorem divide_succ_mul (q s : ℕ) (w : LogForms R P y q) :
    divide R P A y t q (s + 1) (t • w) = divide R P A y t q s w := by
  change IsLocalization.Away.invSelf (S := A) t ^ (s + 1) • reg R P A y q (t • w) = _
  rw [map_smul]
  change IsLocalization.Away.invSelf (S := A) t ^ (s + 1) •
    (algebraMap P A t • reg R P A y q w) = _
  rw [smul_smul, pow_succ, mul_assoc,
    mul_comm (IsLocalization.Away.invSelf (S := A) t) (algebraMap P A t),
    IsLocalization.Away.mul_invSelf, mul_one]
  rfl

/-- Raising a pole bound keeps the same principal part. -/
def inc {q s : ℕ} : PP R P A y t q s →ₗ[P] PP R P A y t q (s + 1) :=
  Submodule.inclusion (by
    rintro x ⟨w, rfl⟩
    exact ⟨t • w, by simp only [LinearMap.comp_apply, divide_succ_mul]⟩)

@[simp] theorem inc_numerator (q s : ℕ) (w : LogForms R P y q) :
    inc R P A y t (numerator R P A y t q s w) = numerator R P A y t q (s + 1) (t • w) := by
  apply Subtype.ext
  exact congrArg (classOf R P A y q) (divide_succ_mul R P A y t q s w).symm

/-- Pole zero contributes no principal part. -/
theorem PP_zero (q : ℕ) : PP R P A y t q 0 = ⊥ := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    change classOf R P A y q (divide R P A y t q 0 w) = 0
    simp only [divide, classOf, pow_zero, one_smul, LinearMap.coe_mk, AddHom.coe_mk]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, rfl⟩
  · intro hx
    rw [Submodule.mem_bot] at hx
    subst x
    exact ⟨0, map_zero _⟩

/-- The exact kernel of the principal-part numerator map. -/
theorem ker_classOf_divide (q s : ℕ) (hinj : Function.Injective (reg R P A y q)) :
    LinearMap.ker ((classOf R P A y q).comp (divide R P A y t q s)) =
      t ^ s • (⊤ : Submodule P (LogForms R P y q)) := by
  ext w
  change classOf R P A y q (divide R P A y t q s w) = 0 ↔ _
  rw [Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]
  constructor
  · intro hw
    obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp hw
    refine ⟨v, hinj ?_⟩
    rw [map_smul, hv, divide_denom]
  · rintro ⟨v, rfl⟩
    rw [divide_mul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩

/-- Injective restriction identifies numerator jets and bounded principal parts. -/
def logNumeratorEquivOfInjective (q s : ℕ) (hinj : Function.Injective (reg R P A y q)) :
    QuotSMulTop (t ^ s) (LogForms R P y q) ≃ₗ[P] PP R P A y t q s :=
  (Submodule.quotEquivOfEq _ _ (ker_classOf_divide R P A y t q s hinj).symm).trans
    ((classOf R P A y q).comp (divide R P A y t q s)).quotKerEquivRange

@[simp] theorem logNumeratorEquivOfInjective_mk (q s : ℕ)
    (hinj : Function.Injective (reg R P A y q)) (w : LogForms R P y q) :
    logNumeratorEquivOfInjective R P A y t q s hinj (Submodule.Quotient.mk w) =
      numerator R P A y t q s w := rfl

/-- Logarithmic restriction has the module-localization universal property. -/
theorem reg_isLocalizedModule (q : ℕ) : IsLocalizedModule (.powers t) (reg R P A y q) := by
  apply (isLocalizedModule_iff_isBaseChange (.powers t) A _).mpr
  apply IsBaseChange.of_equiv (logLocalizationEquiv R P A y t q)
  intro w
  rw [logLocalizationEquiv_tmul, one_smul]
  rfl

variable {σ : Type*} [LinearOrder σ] [Algebra (MvPolynomial σ R) P]
  [IsScalarTower R (MvPolynomial σ R) P]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (e : I ↪ σ) (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) P (MvPolynomial.X (e i)))
  (ht : Function.Injective (fun p : P => t * p))

include f e hy ht in
/-- A regular normal equation makes restriction injective in every exterior degree. -/
theorem logRestriction_injective (q : ℕ) : Function.Injective (reg R P A y q) := by
  let := reg_isLocalizedModule R P A y t q
  let b := (logCoordinateBasis R P y f e hy).exteriorPower q
  have hreg : IsSMulRegular (LogForms R P y q) t := by
    intro w z hwz
    apply b.repr.injective
    ext j
    have h := congrArg (fun v => b.repr v j) hwz
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    exact ht h
  intro w z hwz
  obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
    (IsLocalizedModule.eq_iff_exists (.powers t) (reg R P A y q)).mp hwz
  exact hreg.pow m hm

/-- Actual bounded principal parts are exactly the regular logarithmic numerator jets. -/
def logNumeratorEquiv (q s : ℕ) :
    QuotSMulTop (t ^ s) (LogForms R P y q) ≃ₗ[P] PP R P A y t q s :=
  logNumeratorEquivOfInjective R P A y t q s (logRestriction_injective R P A y t f e hy ht q)

@[simp] theorem logNumeratorEquiv_mk (q s : ℕ) (w : LogForms R P y q) :
    logNumeratorEquiv R P A y t f e hy ht q s (Submodule.Quotient.mk w) =
      numerator R P A y t q s w := rfl

end Projective.CommonResidue
