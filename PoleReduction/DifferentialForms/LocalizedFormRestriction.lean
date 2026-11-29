import PoleReduction.DifferentialForms.LogarithmicLocalizedForms

/-!
# Restriction of actual forms at an unchanged divisor pole bound

A commuting square of actual ambient and complement algebra maps sends an
arbitrary regular numerator to its actual restricted numerator. The same
integer pole bound is retained in every exterior degree. Geometrically
logarithmic forms restrict to logarithmic forms, including regular functions
in degree zero. No normal coordinates, smoothness, or injectivity are used.
-/

noncomputable section
set_option maxSynthPendingDepth 8

namespace Projective.LocalizedFormRestriction

open DifferentialForms LogarithmicLocalizedForms KaehlerDifferential

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] numeratorCoefficientTower principalPartsIntermediateTower

universe u v

section Wedge

variable (R : Type u) (P Q : Type v) [CommRing R] [CommRing P] [CommRing Q]
  [Algebra R P] [Algebra R Q] (hP : P →ₐ[R] Q)

/-- An explicit algebra restriction preserves the actual parameter differential wedge. -/
theorem formMapOfHom_wedge_D (q : ℕ) (t : P) (w : Forms R P q) :
    formMapOfHom R P Q hP (q + 1) (wedgeLeft R P q (D R P t) w) =
      wedgeLeft R Q q (D R Q (hP t)) (formMapOfHom R P Q hP q w) := by
  let : Algebra P Q := hP.toRingHom.toAlgebra
  let : IsScalarTower R P Q :=
    IsScalarTower.of_algebraMap_eq (fun r => (hP.commutes r).symm)
  change formMap R P Q (q + 1) (wedgeLeft R P q (D R P t) w) =
    wedgeLeft R Q q (D R Q (hP t)) (formMap R P Q q w)
  rw [formMap_wedgeLeft, KaehlerDifferential.map_D]
  rfl

end Wedge

variable (R : Type u) (P A Q B : Type v)
  [CommRing R] [CommRing P] [CommRing A] [CommRing Q] [CommRing B]
  [Algebra R P] [Algebra R A] [Algebra R Q] [Algebra R B]
  [Algebra P A] [IsScalarTower R P A] [Algebra Q B] [IsScalarTower R Q B]
  (hP : P →ₐ[R] Q) (hA : A →ₐ[R] B)
  (hcomm : ∀ p : P, hA (algebraMap P A p) = algebraMap Q B (hP p))

include hcomm

/-- The actual regular restriction square commutes on arbitrary exterior forms. -/
theorem formMapOfHom_regular (q : ℕ) (w : Forms R P q) :
    formMapOfHom R A B hA q (formMap R P A q w) =
      formMap R Q B q (formMapOfHom R P Q hP q w) := by
  have h : (formMapOfHom R A B hA q).comp (formMap R P A q) =
      (formMap R Q B q).comp (formMapOfHom R P Q hP q) := by
    apply forms_linearMap_ext_general R P q
    intro a z
    simp only [LinearMap.comp_apply, formMap_smul, formMapOfHom_smul,
      formMap_ιMulti, KaehlerDifferential.map_D, formMapOfHom_exact_wedge, hcomm]
  exact LinearMap.congr_fun h w

/-- Actual regular forms restrict to actual regular forms. -/
theorem formMapOfHom_mem_regularLocalizedForms (q : ℕ) (w : Forms R A q)
    (hw : w ∈ regularLocalizedForms R P A q) :
    formMapOfHom R A B hA q w ∈ regularLocalizedForms R Q B q := by
  obtain ⟨v, rfl⟩ := hw
  exact ⟨formMapOfHom R P Q hP q v,
    (formMapOfHom_regular R P A Q B hP hA hcomm q v).symm⟩

variable (t : P) [IsLocalization.Away t A] [IsLocalization.Away (hP t) B]

omit [IsScalarTower R P A] [IsScalarTower R Q B] in
/-- The explicit complement restriction carries the original inverse to the restricted inverse. -/
theorem map_invSelf :
    hA (IsLocalization.Away.invSelf (S := A) t) =
      IsLocalization.Away.invSelf (S := B) (hP t) := by
  let a := hA (IsLocalization.Away.invSelf (S := A) t)
  let b := IsLocalization.Away.invSelf (S := B) (hP t)
  let c := algebraMap Q B (hP t)
  have ha : c * a = 1 := by
    dsimp [a, c]
    rw [← hcomm, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hb : c * b = 1 := IsLocalization.Away.mul_invSelf (hP t)
  change a = b
  calc
    a = a * (c * b) := by rw [hb, mul_one]
    _ = (c * a) * b := by rw [← mul_assoc, mul_comm a c]
    _ = b := by rw [ha, one_mul]

/-- Restriction preserves the displayed numerator, parameter, and exact integer pole bound. -/
theorem formMapOfHom_localizedPoleFormMap (q m : ℕ) (w : Forms R P q) :
    formMapOfHom R A B hA q (localizedPoleFormMap R P A t q m w) =
      localizedPoleFormMap R Q B (hP t) q m (formMapOfHom R P Q hP q w) := by
  change formMapOfHom R A B hA q
      (IsLocalization.Away.invSelf (S := A) t ^ m • formMap R P A q w) =
    IsLocalization.Away.invSelf (S := B) (hP t) ^ m •
      formMap R Q B q (formMapOfHom R P Q hP q w)
  rw [formMapOfHom_smul, map_pow, map_invSelf R P A Q B hP hA hcomm t,
    formMapOfHom_regular R P A Q B hP hA hcomm]

/-- An arbitrary integral form keeps its original ordinary divisor-pole bound on restriction. -/
theorem formMapOfHom_mem_localizedPoleForms (q m : ℕ) (w : Forms R A q)
    (hw : w ∈ localizedPoleForms R P A t q m) :
    formMapOfHom R A B hA q w ∈ localizedPoleForms R Q B (hP t) q m := by
  obtain ⟨v, rfl⟩ := hw
  exact ⟨formMapOfHom R P Q hP q v,
    (formMapOfHom_localizedPoleFormMap R P A Q B hP hA hcomm t q m v).symm⟩

/-- The actual restriction as a linear map between the original fixed-pole modules. -/
def poleRestriction (q m : ℕ) :
    localizedPoleForms R P A t q m →ₗ[R] localizedPoleForms R Q B (hP t) q m where
  toFun w := ⟨formMapOfHom R A B hA q w.1,
    formMapOfHom_mem_localizedPoleForms R P A Q B hP hA hcomm t q m w.1 w.2⟩
  map_add' w z := Subtype.ext ((formMapOfHom R A B hA q).map_add w z)
  map_smul' r w := Subtype.ext ((formMapOfHom R A B hA q).map_smul r w)

@[simp]
theorem poleRestriction_coe (q m : ℕ) (w : localizedPoleForms R P A t q m) :
    (poleRestriction R P A Q B hP hA hcomm t q m w : Forms R B q) =
      formMapOfHom R A B hA q w.1 := rfl

/-- The fixed-pole map is compatible with every inclusion into a larger pole stage. -/
theorem poleRestriction_inclusion (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (w : localizedPoleForms R P A t q m) :
    poleRestriction R P A Q B hP hA hcomm t q n
        (Submodule.inclusion (localizedPoleForms_mono R P A t q h) w) =
      Submodule.inclusion (localizedPoleForms_mono R Q B (hP t) q h)
        (poleRestriction R P A Q B hP hA hcomm t q m w) := by
  apply Subtype.ext
  rfl

/-- The actual logarithmic generator restricts to the corresponding actual generator. -/
theorem formMapOfHom_logarithmicFormMap (q : ℕ) (w : Forms R P q) :
    formMapOfHom R A B hA (q + 1) (logarithmicFormMap R P A t q w) =
      logarithmicFormMap R Q B (hP t) q (formMapOfHom R P Q hP q w) := by
  simp only [logarithmicFormMap_apply,
    formMapOfHom_localizedPoleFormMap R P A Q B hP hA hcomm t,
    formMapOfHom_wedge_D]

/-- Geometric logarithmic membership restricts in every degree, including functions. -/
theorem formMapOfHom_mem_logarithmicForms (q : ℕ) (w : Forms R A q)
    (hw : w ∈ logarithmicForms R P A t q) :
    formMapOfHom R A B hA q w ∈ logarithmicForms R Q B (hP t) q := by
  cases q with
  | zero =>
    rw [logarithmicForms_zero] at hw ⊢
    exact formMapOfHom_mem_regularLocalizedForms R P A Q B hP hA hcomm 0 w hw
  | succ q =>
    obtain ⟨a, b, rfl⟩ := (mem_logarithmicForms_iff_regular_add R P A t q w).mp hw
    apply (mem_logarithmicForms_iff_regular_add R Q B (hP t) q _).mpr
    refine ⟨formMapOfHom R P Q hP (q + 1) a, formMapOfHom R P Q hP q b, ?_⟩
    simp only [map_add, formMapAlgebraLinear_apply,
      formMapOfHom_regular R P A Q B hP hA hcomm,
      formMapOfHom_logarithmicFormMap R P A Q B hP hA hcomm t]

/-- Actual geometric logarithmic restriction, without a choice of normal coordinates. -/
def logarithmicRestriction (q : ℕ) :
    logarithmicForms R P A t q →ₗ[R] logarithmicForms R Q B (hP t) q where
  toFun w := ⟨formMapOfHom R A B hA q w.1,
    formMapOfHom_mem_logarithmicForms R P A Q B hP hA hcomm t q w.1 w.2⟩
  map_add' w z := Subtype.ext ((formMapOfHom R A B hA q).map_add w z)
  map_smul' r w := Subtype.ext ((formMapOfHom R A B hA q).map_smul r w)

@[simp]
theorem logarithmicRestriction_coe (q : ℕ) (w : logarithmicForms R P A t q) :
    (logarithmicRestriction R P A Q B hP hA hcomm t q w : Forms R B q) =
      formMapOfHom R A B hA q w.1 := rfl

end Projective.LocalizedFormRestriction
