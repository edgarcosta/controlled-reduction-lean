import PoleReduction.DifferentialForms.CommonResidue.LogCotangent
import PoleReduction.DifferentialForms.FiniteJetCotangent

/-! # Finite jets of logarithmic cotangent modules

Passing to functions modulo one extra power preserves the lower jet of
logarithmic differentials. The ordinary cotangent comparison controls the
first summand of the presentation; the boundary symbols and their
relations descend along the same quotient map.
-/

noncomputable section

open KaehlerDifferential
open scoped Pointwise

namespace Projective.CommonResidue.LogFiniteJet

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable {I : Type*} (y : I → A)
variable (B : Type*) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- Restriction on the two summands of the logarithmic presentation. -/
def presentationRestriction (_y : I → A) : (Ω[A⁄R] × (I →₀ A)) →ₗ[A] (Ω[B⁄R] × (I →₀ B)) :=
  (KaehlerDifferential.map R R A B).prodMap
    (Finsupp.mapRange.linearMap (Algebra.linearMap A B))

@[simp] theorem presentationRestriction_relation (i : I) :
    presentationRestriction R A B y (D R A (y i), -Finsupp.single i (y i)) =
      (D R B (algebraMap A B (y i)), -Finsupp.single i (algebraMap A B (y i))) := by
  change (KaehlerDifferential.map R R A B (D R A (y i)),
    (Finsupp.mapRange.linearMap (Algebra.linearMap A B)) (-Finsupp.single i (y i))) = _
  rw [map_neg]
  simp [Finsupp.mapRange.linearMap_apply]

/-- The presentation map carries the relation submodule onto the restricted target relations. -/
theorem relations_map (hf : Function.Surjective (algebraMap A B)) :
    (logRelations R A y).map (presentationRestriction R A B y) =
      (logRelations R B (fun i => algebraMap A B (y i))).restrictScalars A := by
  rw [logRelations, Submodule.map_span, logRelations,
    Submodule.restrictScalars_span _ _ hf, ← Set.range_comp]
  simp only [Function.comp_def, presentationRestriction_relation]

/-- Restriction on the presentation induces the intrinsic logarithmic restriction. -/
theorem restriction_mk (w : Ω[A⁄R]) (a : I →₀ A) :
    LogCotangent.restrictionLinear R A y B ((logRelations R A y).mkQ (w, a)) =
      (logRelations R B (fun i => algebraMap A B (y i))).mkQ
        (presentationRestriction R A B y (w, a)) := by
  let f := ((logRelations R B (fun i => algebraMap A B (y i))).mkQ.restrictScalars A).comp
    (presentationRestriction R A B y)
  have hkill : logRelations R A y ≤ LinearMap.ker f := by
    rw [logRelations, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change (logRelations R B (fun i => algebraMap A B (y i))).mkQ
      (presentationRestriction R A B y _) = 0
    rw [presentationRestriction_relation]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨i, rfl⟩)
  have he : LogCotangent.restrictionLinear R A y B = (logRelations R A y).liftQ f hkill := by
    apply LogCotangent.linearMap_ext_d
    · intro z
      rw [LogCotangent.restrictionLinear_d]
      simp [LogCotangent.d_apply, LogCotangent.ofKaehler, f, presentationRestriction,
        Finsupp.mapRange.linearMap_apply]
    · intro i
      rw [LogCotangent.restrictionLinear_dlog]
      simp [LogCotangent.dlog, f, presentationRestriction, Finsupp.mapRange.linearMap_apply]
  rw [he]
  rfl

/-- A surjective function map gives a surjective map of logarithmic cotangent modules. -/
theorem restriction_surjective (hf : Function.Surjective (algebraMap A B)) :
    Function.Surjective (LogCotangent.restrictionLinear R A y B) := by
  intro z
  obtain ⟨⟨w, a⟩, rfl⟩ := (logRelations R B (fun i => algebraMap A B (y i))).mkQ_surjective z
  obtain ⟨v, rfl⟩ := KaehlerDifferential.map_surjective_of_surjective R R A B hf w
  obtain ⟨b, hb⟩ := Finsupp.mapRange_surjective (algebraMap A B) (map_zero _) hf a
  refine ⟨(logRelations R A y).mkQ (v, b), ?_⟩
  rw [restriction_mk]
  congr 1
  exact Prod.ext rfl hb

variable (t : A) (r : ℕ)

/-- The higher function quotient used for the logarithmic comparison. -/
abbrev Thickening := FiniteJetCotangent.Thickening A t r

private theorem finsupp_ker_le (a : I →₀ A)
    (ha : Finsupp.mapRange (algebraMap A (Thickening A t r)) (map_zero _) a = 0) :
    a ∈ t ^ r • (⊤ : Submodule A (I →₀ A)) := by
  classical
  have hc (i : I) : a i ∈ (Ideal.span {t}) ^ (r + 1) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact congrArg (fun b : I →₀ Thickening A t r => b i) ha
  have hd (i : I) : t ^ r ∣ a i := by
    have h := hc i
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
    exact dvd_trans (pow_dvd_pow t (Nat.le_succ r)) h
  rw [← Finsupp.sum_single a]
  apply Submodule.sum_mem
  intro i hi
  obtain ⟨c, hc⟩ := hd i
  rw [hc]
  exact ⟨Finsupp.single i c, trivial, by simp [Finsupp.smul_single]⟩

/-- The kernel on presentations is killed by the lower jet quotient. -/
theorem presentation_ker_le :
    LinearMap.ker (presentationRestriction R A (Thickening A t r) y) ≤
      t ^ r • (⊤ : Submodule A (Ω[A⁄R] × (I →₀ A))) := by
  rintro ⟨w, a⟩ h
  have hw : KaehlerDifferential.map R R A (Thickening A t r) w = 0 := congrArg Prod.fst h
  have ha : Finsupp.mapRange (algebraMap A (Thickening A t r)) (map_zero _) a = 0 :=
    congrArg Prod.snd h
  obtain ⟨v, _, hv⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
    (FiniteJetCotangent.kaehlerMap_ker_le R A t r hw)
  obtain ⟨b, _, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
    (finsupp_ker_le A t r a ha)
  exact ⟨(v, b), trivial, Prod.ext hv hb⟩

/-- The logarithmic restriction kernel vanishes in the lower cotangent jet. -/
theorem restriction_ker_le :
    LinearMap.ker (LogCotangent.restrictionLinear R A y (Thickening A t r)) ≤
      t ^ r • (⊤ : Submodule A (LogCotangent R A y)) := by
  intro z hz
  obtain ⟨⟨w, a⟩, rfl⟩ := (logRelations R A y).mkQ_surjective z
  have hrel : presentationRestriction R A (Thickening A t r) y (w, a) ∈
      logRelations R (Thickening A t r) (fun i => algebraMap A (Thickening A t r) (y i)) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (logRelations R (Thickening A t r) _).mkQ _ = 0
    rw [← restriction_mk]
    exact hz
  rw [← Submodule.restrictScalars_mem A, ← relations_map R A y (Thickening A t r)
    Ideal.Quotient.mk_surjective] at hrel
  obtain ⟨v, hv, he⟩ := hrel
  have hk : (w, a) - v ∈ LinearMap.ker (presentationRestriction R A (Thickening A t r) y) := by
    rw [LinearMap.mem_ker, map_sub, he, sub_self]
  obtain ⟨u, _, hu⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
    (presentation_ker_le R A y t r hk)
  refine ⟨(logRelations R A y).mkQ u, trivial, ?_⟩
  change t ^ r • (logRelations R A y).mkQ u = _
  have hzv : (logRelations R A y).mkQ v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hv
  rw [← map_smul, hu, map_sub, hzv, sub_zero]

/-- The actual logarithmic restriction induces a bijection on the lower jets. -/
theorem comparison_bijective :
    Function.Bijective (QuotSMulTop.map (t ^ r)
      (LogCotangent.restrictionLinear R A y (Thickening A t r))) :=
  ⟨FiniteJetCotangent.quotSMulTop_map_injective (t ^ r) _
      (restriction_surjective R A y _ Ideal.Quotient.mk_surjective)
      (restriction_ker_le R A y t r),
    QuotSMulTop.map_surjective _
      (restriction_surjective R A y _ Ideal.Quotient.mk_surjective)⟩

/-- The finite-jet equivalence for logarithmic cotangent modules. -/
def equiv : QuotSMulTop (t ^ r) (LogCotangent R A y) ≃ₗ[A]
    QuotSMulTop (t ^ r) (LogCotangent R (Thickening A t r)
      (fun i => algebraMap A (Thickening A t r) (y i))) :=
  LinearEquiv.ofBijective _ (comparison_bijective R A y t r)

@[simp] theorem equiv_mk (w : LogCotangent R A y) :
    equiv R A y t r (Submodule.Quotient.mk w) = Submodule.Quotient.mk
      (LogCotangent.restrictionLinear R A y (Thickening A t r) w) := rfl

/-- The comparison recovers the ordinary finite-jet equivalence for an empty boundary. -/
theorem equiv_empty [IsEmpty I] (z : QuotSMulTop (t ^ r) (LogCotangent R A y)) :
    QuotSMulTop.congr (t ^ r)
        ((LogCotangent.emptyEquiv R (Thickening A t r)
          (fun i => algebraMap A (Thickening A t r) (y i))).restrictScalars A)
        (equiv R A y t r z) =
      FiniteJetCotangent.equiv R A t r
        (QuotSMulTop.congr (t ^ r) (LogCotangent.emptyEquiv R A y) z) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have he :
      ((LogCotangent.emptyEquiv R (Thickening A t r)
        (fun i => algebraMap A (Thickening A t r) (y i))).toLinearMap.restrictScalars A).comp
          (LogCotangent.restrictionLinear R A y (Thickening A t r)) =
      (KaehlerDifferential.map R R A (Thickening A t r)).comp
        (LogCotangent.emptyEquiv R A y).toLinearMap := by
    apply LogCotangent.linearMap_ext_d
    · intro a
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        LinearEquiv.coe_coe, LogCotangent.restrictionLinear_d, LogCotangent.emptyEquiv_d,
        KaehlerDifferential.map_D]
    · intro i
      exact isEmptyElim i
  exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun he w)

section Naturality

variable {M N : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]

/-- A linear map compatible with the quotient scalars induces a map on module jets. -/
def jetMap (s : A) (s' : B) (hs : algebraMap A B s = s') (f : M →ₗ[A] N) :
    QuotSMulTop s M →ₗ[A] QuotSMulTop s' N :=
  (s • (⊤ : Submodule A M)).liftQ
    (((s' • (⊤ : Submodule B N)).mkQ.restrictScalars A).comp f) (by
      intro w hw
      obtain ⟨v, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
      change (s' • (⊤ : Submodule B N)).mkQ (f (s • v)) = 0
      rw [map_smul, ← algebraMap_smul B s, hs]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨f v, trivial, rfl⟩)

@[simp] theorem jetMap_mk (s : A) (s' : B) (hs : algebraMap A B s = s')
    (f : M →ₗ[A] N) (w : M) :
    jetMap A B s s' hs f (Submodule.Quotient.mk w) = Submodule.Quotient.mk (f w) := rfl

/-- Restriction of logarithmic cotangent jets along the coefficient map. -/
def restrictionJet : QuotSMulTop (t ^ r) (LogCotangent R A y) →ₗ[A]
    QuotSMulTop ((algebraMap A B t) ^ r)
      (LogCotangent R B (fun i => algebraMap A B (y i))) :=
  jetMap A B _ _ (map_pow _ _ _) (LogCotangent.restrictionLinear R A y B)

private theorem thickening_ideal_le :
    (Ideal.span {t}) ^ (r + 1) ≤
      ((Ideal.span {algebraMap A B t}) ^ (r + 1)).comap (algebraMap A B) := by
  apply Ideal.map_le_iff_le_comap.mp
  rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton]

/-- The algebra map between the higher function quotients. -/
abbrev thickeningAlgebra :
    Algebra (Thickening A t r) (Thickening B (algebraMap A B t) r) :=
  Ideal.Quotient.algebraQuotientOfLEComap (thickening_ideal_le A B t r)

attribute [local instance] thickeningAlgebra

private instance thickeningTowerA :
    IsScalarTower A (Thickening A t r) (Thickening B (algebraMap A B t) r) := by
  apply IsScalarTower.of_algebraMap_eq'
  ext a
  rfl

private instance thickeningTowerR :
    IsScalarTower R (Thickening A t r) (Thickening B (algebraMap A B t) r) := by
  apply IsScalarTower.of_algebraMap_eq'
  ext a
  change algebraMap R _ a =
    Ideal.Quotient.mk _ (algebraMap A B (algebraMap R A a))
  rw [← IsScalarTower.algebraMap_apply R A B a]
  rfl

/-- Restriction between the logarithmic cotangent modules of the higher function quotients. -/
def thickeningRestriction :
    LogCotangent R (Thickening A t r)
      (fun i => algebraMap A (Thickening A t r) (y i)) →ₗ[A]
    LogCotangent R (Thickening B (algebraMap A B t) r)
      (fun i => algebraMap B (Thickening B (algebraMap A B t) r) (algebraMap A B (y i))) :=
  (LogCotangent.restrictionLinear R (Thickening A t r)
    (fun i => algebraMap A (Thickening A t r) (y i))
    (Thickening B (algebraMap A B t) r)).restrictScalars A

/-- The square of logarithmic restrictions commutes before reducing the modules. -/
theorem thickeningRestriction_comp :
    (thickeningRestriction R A y B t r).comp
        (LogCotangent.restrictionLinear R A y (Thickening A t r)) =
      ((LogCotangent.restrictionLinear R B (fun i => algebraMap A B (y i))
        (Thickening B (algebraMap A B t) r)).restrictScalars A).comp
          (LogCotangent.restrictionLinear R A y B) := by
  apply LogCotangent.linearMap_ext_d
  · intro a
    change (LogCotangent.restrictionLinear R (Thickening A t r) _
      (Thickening B (algebraMap A B t) r))
      (LogCotangent.restrictionLinear R A y (Thickening A t r) (LogCotangent.d R A y a)) =
      (LogCotangent.restrictionLinear R B _ (Thickening B (algebraMap A B t) r))
      (LogCotangent.restrictionLinear R A y B (LogCotangent.d R A y a))
    rw [LogCotangent.restrictionLinear_d, LogCotangent.restrictionLinear_d,
      LogCotangent.restrictionLinear_d, LogCotangent.restrictionLinear_d]
    rfl
  · intro i
    change (LogCotangent.restrictionLinear R (Thickening A t r) _
      (Thickening B (algebraMap A B t) r))
      (LogCotangent.restrictionLinear R A y (Thickening A t r) (LogCotangent.dlog R A y i)) =
      (LogCotangent.restrictionLinear R B _ (Thickening B (algebraMap A B t) r))
      (LogCotangent.restrictionLinear R A y B (LogCotangent.dlog R A y i))
    rw [LogCotangent.restrictionLinear_dlog, LogCotangent.restrictionLinear_dlog,
      LogCotangent.restrictionLinear_dlog, LogCotangent.restrictionLinear_dlog]
    rfl

/-- Restriction of the lower jets of the higher function quotients. -/
def thickeningRestrictionJet :
    QuotSMulTop (t ^ r) (LogCotangent R (Thickening A t r)
      (fun i => algebraMap A (Thickening A t r) (y i))) →ₗ[A]
    QuotSMulTop ((algebraMap A B t) ^ r)
      (LogCotangent R (Thickening B (algebraMap A B t) r)
        (fun i => algebraMap B (Thickening B (algebraMap A B t) r) (algebraMap A B (y i)))) :=
  jetMap A B _ _ (map_pow _ _ _) (thickeningRestriction R A y B t r)

/-- The logarithmic finite-jet equivalences commute with restriction. -/
theorem equiv_naturality (z : QuotSMulTop (t ^ r) (LogCotangent R A y)) :
    equiv R B (fun i => algebraMap A B (y i)) (algebraMap A B t) r
        (restrictionJet R A y B t r z) =
      thickeningRestrictionJet R A y B t r (equiv R A y t r z) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  exact congrArg Submodule.Quotient.mk
    (LinearMap.congr_fun (thickeningRestriction_comp R A y B t r) w).symm

end Naturality

end Projective.CommonResidue.LogFiniteJet
