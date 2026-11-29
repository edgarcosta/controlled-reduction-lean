import PoleReduction.DifferentialForms.GeneralFormMaps

/-! # Pole bounds on differential forms in a principal localization

The pole bound is defined by extendability: after multiplication by the stated
power of the equation, a form comes from the unlocalized algebra. It is not
defined using a homogeneous numerator. The filtration is increasing and every
localized form has some finite pole bound, in every exterior degree.
-/

noncomputable section
open KaehlerDifferential

namespace Projective.DifferentialForms

universe u v
variable (R : Type u) (P A : Type v) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
variable (f : P) [IsLocalization.Away f A]
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

/-- Divide a regular form by a fixed power of the localization equation. -/
def localizedPoleFormMap (q m : ℕ) : Forms R P q →ₗ[R] Forms R A q where
  toFun w := IsLocalization.Away.invSelf (S := A) f ^ m • formMap R P A q w
  map_add' w z := by simp only [map_add, smul_add]
  map_smul' r w := by
    rw [map_smul]
    change IsLocalization.Away.invSelf (S := A) f ^ m •
        ((algebraMap R A r) • formMap R P A q w) =
      (algebraMap R A r) •
        (IsLocalization.Away.invSelf (S := A) f ^ m • formMap R P A q w)
    simp only [smul_smul, mul_comm]

/-- Forms with a regular numerator and the displayed pole denominator. -/
def localizedPoleForms (q m : ℕ) : Submodule R (Forms R A q) :=
  LinearMap.range (localizedPoleFormMap R P A f q m)

/-- Membership asks for a regular form, without a homogeneous presentation. -/
theorem mem_localizedPoleForms_iff (q m : ℕ) (w : Forms R A q) :
    w ∈ localizedPoleForms R P A f q m ↔
      ∃ v : Forms R P q,
        IsLocalization.Away.invSelf (S := A) f ^ m • formMap R P A q v = w :=
  Iff.rfl

/-- Multiplying a regular numerator by the equation raises its displayed pole bound. -/
theorem localizedPoleFormMap_raise (q m : ℕ) (w : Forms R P q) :
    localizedPoleFormMap R P A f q (m + 1) (f • w) =
      localizedPoleFormMap R P A f q m w := by
  simp only [localizedPoleFormMap, LinearMap.coe_mk, AddHom.coe_mk,
    formMap_smul, smul_smul, pow_succ]
  rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf (S := A) f),
    IsLocalization.Away.mul_invSelf, mul_one]

/-- A form satisfying one pole bound satisfies every larger pole bound. -/
theorem localizedPoleForms_mono (q : ℕ) :
    Monotone (localizedPoleForms R P A f q) := by
  apply monotone_nat_of_le_succ
  intro m w hw
  obtain ⟨v, rfl⟩ := hw
  exact ⟨f • v, localizedPoleFormMap_raise R P A f q m v⟩

/-- Multiplying by the denominator gives an equivalent regularity test. -/
theorem mem_localizedPoleForms_iff_regular (q m : ℕ) (w : Forms R A q) :
    w ∈ localizedPoleForms R P A f q m ↔
      algebraMap P A (f ^ m) • w ∈ LinearMap.range (formMap R P A q) := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v, ?_⟩
    change formMap R P A q v =
      algebraMap P A (f ^ m) •
        (IsLocalization.Away.invSelf (S := A) f ^ m • formMap R P A q v)
    rw [map_pow, smul_smul, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_smul]
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    change IsLocalization.Away.invSelf (S := A) f ^ m • formMap R P A q v = w
    rw [hv, map_pow, smul_smul, ← mul_pow,
      mul_comm (IsLocalization.Away.invSelf (S := A) f),
      IsLocalization.Away.mul_invSelf, one_pow, one_smul]

/-- Localization clears finitely many denominators of any differential form. -/
theorem exists_mem_localizedPoleForms (q : ℕ) (w : Forms R A q) :
    ∃ m : ℕ, w ∈ localizedPoleForms R P A f q m := by
  let := formMap_isLocalizedModule R P A (.powers f) q
  obtain ⟨⟨v, s⟩, hs⟩ :=
    IsLocalizedModule.surj (.powers f) (formMapAlgebraLinear R P A q) w
  obtain ⟨m, hm⟩ := s.property
  refine ⟨m, (mem_localizedPoleForms_iff_regular R P A f q m w).mpr ⟨v, ?_⟩⟩
  change algebraMap P A (s : P) • w = formMap R P A q v at hs
  rw [← hm] at hs
  exact hs.symm

/-- The pole filtration exhausts the entire localized form module. -/
theorem iSup_localizedPoleForms (q : ℕ) :
    (⨆ m : ℕ, localizedPoleForms R P A f q m) = ⊤ := by
  apply top_unique
  intro w _
  obtain ⟨m, hm⟩ := exists_mem_localizedPoleForms R P A f q w
  exact (le_iSup (localizedPoleForms R P A f q) m) hm

end Projective.DifferentialForms
