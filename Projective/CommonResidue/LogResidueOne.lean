import Projective.CommonResidue.LogCotangent

/-! # Residue in degree one

Adjoining a boundary equation gives a surjective residue map to its
function quotient. Its kernel consists of the original logarithmic
forms. A nonzerodivisor equation makes the inclusion injective, and a
unit equation makes it an equivalence.
-/

noncomputable section

open KaehlerDifferential

namespace Projective.CommonResidue.LogResidueOne

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable {I : Type*} (y : I → A) (t : A)

/-- The boundary obtained by adjoining the new equation. -/
def boundary : Option I → A := fun i => i.elim t y

/-- Inclusion of the logarithmic differentials for the original boundary. -/
def inclusion : LogCotangent R A y →ₗ[A] LogCotangent R A (boundary A y t) :=
  LogCotangent.lift (LogCotangent.d R A (boundary A y t))
    (fun i => LogCotangent.dlog R A (boundary A y t) (some i)) (by
      intro i
      exact LogCotangent.relation R A (boundary A y t) (some i))

@[simp] theorem inclusion_d (a : A) :
    inclusion R A y t (LogCotangent.d R A y a) = LogCotangent.d R A (boundary A y t) a := by
  exact LogCotangent.lift_d _ _ _ _

@[simp] theorem inclusion_dlog (i : I) :
    inclusion R A y t (LogCotangent.dlog R A y i) =
      LogCotangent.dlog R A (boundary A y t) (some i) := by
  exact LogCotangent.lift_dlog _ _ _ _

/-- The map of presentations that inserts zero in the new boundary coordinate. -/
def presentationInclusion (_y : I → A) : (Ω[A⁄R] × (I →₀ A)) →ₗ[A] (Ω[A⁄R] × (Option I →₀ A)) :=
  LinearMap.id.prodMap (Finsupp.lmapDomain A A Option.some)

@[simp] theorem presentationInclusion_apply (w : Ω[A⁄R]) (a : I →₀ A) :
    presentationInclusion R A y (w, a) = (w, a.embDomain .some) := by
  simp [presentationInclusion, Finsupp.embDomain_eq_mapDomain]

@[simp] theorem presentationInclusion_relation (i : I) :
    presentationInclusion R A y (D R A (y i), -Finsupp.single i (y i)) =
      (D R A (boundary A y t (some i)), -Finsupp.single (some i) (y i)) := by
  change (D R A (y i),
    (Finsupp.lmapDomain A A Option.some) (-Finsupp.single i (y i))) = _
  rw [map_neg]
  simp [boundary]

theorem inclusion_mk (w : Ω[A⁄R]) (a : I →₀ A) :
    inclusion R A y t ((logRelations R A y).mkQ (w, a)) =
      (logRelations R A (boundary A y t)).mkQ (presentationInclusion R A y (w, a)) := by
  let f := (logRelations R A (boundary A y t)).mkQ.comp (presentationInclusion R A y)
  have hkill : logRelations R A y ≤ LinearMap.ker f := by
    rw [logRelations, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change (logRelations R A (boundary A y t)).mkQ _ = 0
    rw [presentationInclusion_relation R A y t]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨some i, rfl⟩)
  have he : inclusion R A y t = (logRelations R A y).liftQ f hkill := by
    apply LogCotangent.linearMap_ext_d
    · intro z
      rw [inclusion_d]
      simp [LogCotangent.d_apply, LogCotangent.ofKaehler, f, presentationInclusion]
    · intro i
      rw [inclusion_dlog]
      simp [LogCotangent.dlog, f, presentationInclusion]
  rw [he]
  rfl

/-- The degree-one residue reads the new logarithmic coefficient modulo its equation. -/
def residue : LogCotangent R A (boundary A y t) →ₗ[A] A ⧸ Ideal.span {t} :=
  (logRelations R A (boundary A y t)).liftQ
    ((Ideal.span {t}).mkQ.comp ((Finsupp.lapply none).comp (LinearMap.snd A _ _))) (by
      rw [logRelations, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      cases i with
      | none =>
          have h : (Ideal.span {t}).mkQ (-t) = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr
              ((Ideal.span {t}).neg_mem (Ideal.subset_span (Set.mem_singleton t)))
          simpa [LinearMap.mem_ker, boundary] using h
      | some i => simp [LinearMap.mem_ker])

@[simp] theorem residue_mk (w : Ω[A⁄R]) (a : Option I →₀ A) :
    residue R A y t ((logRelations R A (boundary A y t)).mkQ (w, a)) =
      (Ideal.span {t}).mkQ (a none) := rfl

@[simp] theorem residue_d (a : A) :
    residue R A y t (LogCotangent.d R A (boundary A y t) a) = 0 := rfl

@[simp] theorem residue_dlog_none :
    residue R A y t (LogCotangent.dlog R A (boundary A y t) none) = 1 := by
  simp [LogCotangent.dlog, residue]

@[simp] theorem residue_dlog_some (i : I) :
    residue R A y t (LogCotangent.dlog R A (boundary A y t) (some i)) = 0 := by
  simp [LogCotangent.dlog, residue]

theorem residue_surjective : Function.Surjective (residue R A y t) := by
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨a • LogCotangent.dlog R A (boundary A y t) none, ?_⟩
  simp [Ideal.Quotient.algebraMap_eq, Algebra.smul_def]

@[simp] theorem residue_comp_inclusion : (residue R A y t).comp (inclusion R A y t) = 0 := by
  apply LogCotangent.linearMap_ext_d
  · intro a
    simp only [LinearMap.comp_apply, inclusion_d, residue_d, LinearMap.zero_apply]
  · intro i
    simp only [LinearMap.comp_apply, inclusion_dlog, residue_dlog_some, LinearMap.zero_apply]

/-- The residue sequence is exact in the middle. -/
theorem ker_residue : LinearMap.ker (residue R A y t) = LinearMap.range (inclusion R A y t) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨⟨w, a⟩, rfl⟩ := (logRelations R A (boundary A y t)).mkQ_surjective z
    have ha : a none ∈ Ideal.span {t} := (Submodule.Quotient.mk_eq_zero _).mp hz
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨b, hb⟩ := ha
    refine ⟨(logRelations R A y).mkQ (w + b • D R A t, a.some), ?_⟩
    rw [inclusion_mk]
    apply (Submodule.Quotient.eq _).mpr
    have he : presentationInclusion R A y (w + b • D R A t, a.some) - (w, a) =
        b • (D R A t, -Finsupp.single none t) := by
      apply Prod.ext
      · simp [presentationInclusion]
      · ext i
        cases i with
        | none => simp [hb, mul_comm]
        | some i => simp [Finsupp.some_apply]
    rw [he]
    exact (logRelations R A (boundary A y t)).smul_mem b
      (Submodule.subset_span ⟨none, rfl⟩)
  · rintro z ⟨w, rfl⟩
    exact LinearMap.congr_fun (residue_comp_inclusion R A y t) w

/-- Forgetting the new boundary coordinate on the level of presentations. -/
def someLinear : (Option I →₀ A) →ₗ[A] (I →₀ A) where
  toFun := Finsupp.some
  map_add' := Finsupp.some_add
  map_smul' r a := by ext i; rfl

/-- The old logarithmic class of a presentation with its new coordinate removed. -/
def dropPresentation : (Ω[A⁄R] × (Option I →₀ A)) →ₗ[A] LogCotangent R A y :=
  (logRelations R A y).mkQ.comp (LinearMap.id.prodMap (someLinear A))

private theorem relation_invariant (v : Ω[A⁄R] × (Option I →₀ A))
    (hv : v ∈ logRelations R A (boundary A y t)) :
    ∃ b : A, dropPresentation R A y v = b • LogCotangent.d R A y t ∧ v.2 none = -(b * t) := by
  classical
  have hneg (a : Option I →₀ A) : (-a).some = -a.some := by
    ext i
    rfl
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      cases i with
      | none =>
          refine ⟨1, ?_, ?_⟩
          · simp [dropPresentation, someLinear, boundary, hneg, LogCotangent.d_apply,
              LogCotangent.ofKaehler]
          · simp [boundary]
      | some i =>
          refine ⟨0, ?_, ?_⟩
          · change (logRelations R A y).mkQ (D R A (y i), (-Finsupp.single (some i) (y i)).some) = _
            have he : (-Finsupp.single (some i) (y i) : Option I →₀ A).some =
                -Finsupp.single i (y i) := by
                  rw [hneg, Finsupp.some_single_some]
            rw [he, zero_smul]
            exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨i, rfl⟩)
          · simp
  | zero => exact ⟨0, by simp, by simp⟩
  | add v w hv hw ihv ihw =>
      obtain ⟨b, hb, hb'⟩ := ihv
      obtain ⟨c, hc, hc'⟩ := ihw
      refine ⟨b + c, ?_, ?_⟩
      · rw [map_add, hb, hc, add_smul]
      · change v.2 none + w.2 none = _
        rw [hb', hc']
        ring
  | smul r v hv ih =>
      obtain ⟨b, hb, hb'⟩ := ih
      refine ⟨r * b, ?_, ?_⟩
      · rw [map_smul, hb, smul_smul]
      · change r * v.2 none = _
        rw [hb']
        ring

/-- A nonzerodivisor equation gives an injective inclusion of logarithmic differentials. -/
theorem inclusion_injective (ht : Function.Injective (fun a : A => t * a)) :
    Function.Injective (inclusion R A y t) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro z hz
  change z = 0
  obtain ⟨⟨w, a⟩, rfl⟩ := (logRelations R A y).mkQ_surjective z
  rw [LinearMap.mem_ker, inclusion_mk] at hz
  obtain ⟨b, hb, hb'⟩ := relation_invariant R A y t _ ((Submodule.Quotient.mk_eq_zero _).mp hz)
  have hbt : t * b = t * 0 := by
    have hzero : b * t = 0 := by
      simpa [presentationInclusion, Finsupp.mapDomain] using hb'.symm
    simpa [mul_comm] using hzero
  have hb0 : b = 0 := ht hbt
  have he : dropPresentation R A y (presentationInclusion R A y (w, a)) =
      (logRelations R A y).mkQ (w, a) := by
    rw [presentationInclusion_apply]
    change (logRelations R A y).mkQ (w, (a.embDomain .some).some) = _
    rw [Finsupp.some_embDomain_some]
  rw [he, hb0, zero_smul] at hb
  exact hb

/-- A unit equation has zero residue. -/
theorem residue_eq_zero_of_isUnit (ht : IsUnit t) : residue R A y t = 0 := by
  have htop : Ideal.span ({t} : Set A) = ⊤ := Ideal.span_singleton_eq_top.mpr ht
  have : Subsingleton (A ⧸ Ideal.span {t}) := by
    rw [htop]
    infer_instance
  exact Subsingleton.elim _ _

/-- Adjoining a unit equation does not change the logarithmic cotangent module. -/
def unitEquiv (ht : IsUnit t) : LogCotangent R A y ≃ₗ[A] LogCotangent R A (boundary A y t) := by
  apply LinearEquiv.ofBijective (inclusion R A y t)
  refine ⟨inclusion_injective R A y t ht.mul_right_injective, ?_⟩
  apply LinearMap.range_eq_top.mp
  rw [← ker_residue, residue_eq_zero_of_isUnit R A y t ht, LinearMap.ker_zero]

end Projective.CommonResidue.LogResidueOne
