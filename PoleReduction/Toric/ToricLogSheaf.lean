import PoleReduction.Toric.ToricTorusAction
import PoleReduction.DifferentialForms.SheafLogBoundary
import PoleReduction.DifferentialForms.SheafLogForms
import PoleReduction.Toric.ToricLogFrames

/-!
The ray divisors have coordinate equations on containing charts and equation 1 elsewhere.
The monomial overlap maps identify these principal ideals, so they glue on the fan scheme.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open scoped BigOperators

namespace Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> Int)} (F : SmoothFan f)

private instance (c : F.Cone) : IsAffine (F.schemeGlueData.U c) := by
  dsimp [schemeGlueData]
  infer_instance

def Ray := Set.range (fun p : F.Cone × s => F.basis p.1 p.2)

instance : Finite F.Ray := (Set.finite_range _).to_subtype

def rayOf (c : F.Cone) (i : s) : F.Ray := ⟨F.basis c i, ⟨(c, i), rfl⟩⟩

omit [IsDomain R] [DecidableEq s] in
@[simp] theorem rayOf_eq_iff {c d : F.Cone} {i j : s} :
    F.rayOf c i = F.rayOf d j ↔ F.basis c i = F.basis d j := Subtype.ext_iff

def rayEquation (c : F.Cone) (r : F.Ray) : MvPolynomial s R :=
  if h : ∃ i, F.basis c i = r.val then X h.choose else 1

omit [IsDomain R] [DecidableEq s] in
@[simp] theorem rayEquation_present (c : F.Cone) (i : s) :
    F.rayEquation c (F.rayOf c i) = X i := by
  have h : ∃ j, F.basis c j = (F.rayOf c i).val := ⟨i, rfl⟩
  rw [rayEquation, dite_eq_left h]
  congr 1
  exact (F.basis c).injective h.choose_spec

omit [IsDomain R] [DecidableEq s] in
@[simp] theorem rayEquation_absent (c : F.Cone) (r : F.Ray)
    (h : ∀ i, F.basis c i ≠ r.val) : F.rayEquation c r = 1 := by
  rw [rayEquation, dite_eq_right (by simpa only [not_exists] using h)]

omit [IsDomain R] [DecidableEq s] in
private theorem rayEquation_eq (c : F.Cone) (r : F.Ray) (i : s)
    (h : F.basis c i = r.val) : F.rayEquation c r = X i := by
  have hr : r = F.rayOf c i := Subtype.ext h.symm
  rw [hr, F.rayEquation_present]

def rayChartIdeal (c : F.Cone) (r : F.Ray) : (F.schemeGlueData.U c).IdealSheafData :=
  Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
    (Ideal.span {F.rayEquation c r})

omit [IsDomain R] in
private theorem rayEquation_overlap (c d : F.Cone) (r : F.Ray) :
    Ideal.span {F.overlapHom c d (algebraMap (MvPolynomial s R) _ (F.rayEquation d r))} =
      Ideal.span {algebraMap (MvPolynomial s R)
        (Localization.Away (F.overlapElement c d)) (F.rayEquation c r)} := by
  classical
  by_cases hd : ∃ j, F.basis d j = r.val
  · obtain ⟨j, hj⟩ := hd
    rw [F.rayEquation_eq d r j hj, F.overlapHom_X]
    by_cases hc : ∃ i, F.basis c i = r.val
    · obtain ⟨i, hi⟩ := hc
      rw [F.rayEquation_eq c r i hi]
      obtain ⟨u, hu⟩ := F.transitionPoint_common c d (F.overlapPoint c d)
        (F.isUnit_overlapPoint c d) i j (hj.trans hi.symm)
      rw [hu]
      exact Ideal.span_singleton_mul_left_unit u.isUnit _
    · rw [F.rayEquation_absent c r (by simpa only [not_exists] using hc), map_one]
      rw [Ideal.span_singleton_eq_top.mpr ?_, Ideal.span_singleton_one]
      apply F.isUnit_transitionPoint c d _ (F.isUnit_overlapPoint c d) j
      intro h
      obtain ⟨i, hi⟩ := F.mem_commonRays.mp h
      exact hc ⟨i, hi.trans hj⟩
  · rw [F.rayEquation_absent d r (by simpa only [not_exists] using hd), map_one, map_one]
    by_cases hc : ∃ i, F.basis c i = r.val
    · obtain ⟨i, hi⟩ := hc
      rw [F.rayEquation_eq c r i hi, Ideal.span_singleton_one]
      symm
      apply Ideal.span_singleton_eq_top.mpr
      apply F.isUnit_overlapPoint c d i
      intro h
      obtain ⟨j, hj⟩ := F.mem_commonRays.mp h
      exact hd ⟨j, hj.trans hi⟩
    · rw [F.rayEquation_absent c r (by simpa only [not_exists] using hc), map_one]

omit [IsDomain R] in
theorem rayChartIdeal_overlap (c d : F.Cone) (r : F.Ray) :
    (F.rayChartIdeal d r).comap (F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c) =
      (F.rayChartIdeal c r).comap (F.schemeGlueData.f c d) := by
  change (Projective.IdealGlue.specIdeal _).comap (Spec.map _ ≫ Spec.map _) =
    (Projective.IdealGlue.specIdeal _).comap (Spec.map _)
  rw [← Spec.map_comp, Projective.IdealGlue.comap_specIdeal,
    Projective.IdealGlue.comap_specIdeal, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton]
  congr 1
  exact F.rayEquation_overlap c d r

def rayIdeal (r : F.Ray) : F.schemeGlueData.glued.IdealSheafData :=
  ⨅ c, (F.rayChartIdeal c r).map (F.schemeGlueData.ι c)

omit [IsDomain R] in
@[simp] theorem rayIdeal_on_chart (c : F.Cone) (r : F.Ray) :
    (F.rayIdeal r).comap (F.schemeGlueData.ι c) = F.rayChartIdeal c r := by
  classical
  let D := F.schemeGlueData
  have hqc (d : F.Cone) : QuasiCompact (D.ι d) := by
    exact quasiCompact_of_compactSpace _
  rw [rayIdeal, Projective.IdealGlue.comap_iInf_open]
  apply le_antisymm
  · exact (iInf_le _ c).trans (Scheme.IdealSheafData.comap_map_le _ _)
  · apply le_iInf
    intro d
    have := hqc d
    have H : IsPullback (D.f c d) (D.t c d ≫ D.f d c) (D.ι c) (D.ι d) :=
      IsPullback.of_isLimit (D.vPullbackConeIsLimit c d)
    rw [Projective.IdealGlue.comap_map_of_isPullback_open _ _ _ _ _ H,
      F.rayChartIdeal_overlap]
    exact Scheme.IdealSheafData.le_map_comap _ _

omit [DecidableEq s] in
private theorem rayEquation_ne_zero (c : F.Cone) (r : F.Ray) :
    F.rayEquation c r ≠ 0 := by
  classical
  by_cases h : ∃ i, F.basis c i = r.val
  · obtain ⟨i, hi⟩ := h
    rw [F.rayEquation_eq c r i hi]
    exact X_ne_zero i
  · rw [F.rayEquation_absent c r (by simpa only [not_exists] using h)]
    exact one_ne_zero

theorem rayIdeal_cartier (r : F.Ray) :
    IsEffectiveCartierIdeal F.schemeGlueData.glued (F.rayIdeal r) := by
  intro x
  obtain ⟨c, y, rfl⟩ := F.schemeGlueData.ι_jointly_surjective x
  let j : Spec (CommRingCat.of (MvPolynomial s R)) ⟶ F.schemeGlueData.glued :=
    F.schemeGlueData.ι c
  let U : F.schemeGlueData.glued.affineOpens :=
    ⟨j ''ᵁ Top.top, (isAffineOpen_top (F.schemeGlueData.U c)).image_of_isOpenImmersion j⟩
  let e := (j.appIso Top.top).symm.commRingCatIsoToRingEquiv
  let a := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).symm.commRingCatIsoToRingEquiv
  let g := F.rayEquation c r
  refine ⟨U, ?_, e (a g), ?_, ?_⟩
  · exact ⟨y, trivial, rfl⟩
  · have ht : (F.rayChartIdeal c r).ideal ⟨Top.top, isAffineOpen_top _⟩ =
        Ideal.span {a g} := by
      simp [rayChartIdeal, Projective.IdealGlue.specIdeal, a, g, Ideal.map_span,
        Iso.commRingCatIsoToRingEquiv]
      rfl
    have h := congrArg (Ideal.map e.toRingHom)
      (congrArg (fun I : (F.schemeGlueData.U c).IdealSheafData =>
        I.ideal ⟨Top.top, isAffineOpen_top _⟩) (F.rayIdeal_on_chart c r))
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, ht] at h
    change Ideal.map e.toRingHom (Ideal.comap e.toRingHom ((F.rayIdeal r).ideal U)) =
      Ideal.map e.toRingHom (Ideal.span {a g}) at h
    rw [Ideal.map_comap_of_surjective e.toRingHom e.surjective,
      Ideal.map_span, Set.image_singleton] at h
    exact h
  · intro b b' h
    apply (a.trans e).symm.injective
    have h' := congrArg (a.trans e).symm h
    have hg : (a.trans e).symm (e (a g)) = g := (a.trans e).symm_apply_apply g
    simp only [map_mul, hg] at h'
    exact mul_left_cancel₀ (F.rayEquation_ne_zero c r) h'

def toricLogBoundary : LabelledCartierBoundary.{0, 0} F.schemeGlueData.glued where
  J := F.Ray
  component r := ⟨F.rayIdeal r, F.rayIdeal_cartier r⟩

@[simp] theorem toricLogBoundary_on_chart (c : F.Cone) (i : s) :
    ((F.toricLogBoundary.component (F.rayOf c i)).val.comap (F.schemeGlueData.ι c)) =
      Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
        (Ideal.span {X i}) := by
  change (F.rayIdeal _).comap _ = _
  rw [F.rayIdeal_on_chart, rayChartIdeal, F.rayEquation_present]

@[simp] theorem toricLogBoundary_on_absent_chart (c : F.Cone) (r : F.Ray)
    (h : ∀ i, F.basis c i ≠ r.val) :
    ((F.toricLogBoundary.component r).val.comap (F.schemeGlueData.ι c)) = Top.top := by
  change (F.rayIdeal r).comap _ = _
  rw [F.rayIdeal_on_chart, rayChartIdeal, F.rayEquation_absent c r h,
    Ideal.span_singleton_one]
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp [Projective.IdealGlue.specIdeal, Ideal.map_top]

private theorem specIdeal_support {A : Type} [CommRing A] (I : Ideal A) :
    ((Projective.IdealGlue.specIdeal (A := CommRingCat.of A) I).support :
      Set (Spec (CommRingCat.of A))) = PrimeSpectrum.zeroLocus (I : Set A) := by
  rw [← Projective.IdealGlue.ker_SpecQuotient, Scheme.Hom.support_ker]
  change closure (Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I))) = _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  exact (PrimeSpectrum.isClosed_zeroLocus _).closure_eq

theorem toricLogBoundary_support :
    (⋃ r, ((F.toricLogBoundary.component r).val.support : Set F.schemeGlueData.glued)) =
      F.toricBoundary.support := by
  let j (c : F.Cone) : Spec (CommRingCat.of (MvPolynomial s R)) ⟶ F.schemeGlueData.glued :=
    F.schemeGlueData.ι c
  have hc (c : F.Cone) :
      (⋃ r : F.Ray, (((F.rayIdeal r).comap (j c)).support :
        Set (Spec (CommRingCat.of (MvPolynomial s R))))) =
      ((F.toricBoundary.comap (j c)).support :
        Set (Spec (CommRingCat.of (MvPolynomial s R)))) := by
    have hi (r : F.Ray) : (F.rayIdeal r).comap (j c) =
        Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
          (Ideal.span {F.rayEquation c r}) := F.rayIdeal_on_chart c r
    have hb : F.toricBoundary.comap (j c) =
        Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
          (Ideal.span {boundaryEquation (R := R) (s := s)}) := F.toricBoundary_on_chart c
    simp only [hi, hb, specIdeal_support, PrimeSpectrum.zeroLocus_span]
    change (⋃ r : F.Ray, PrimeSpectrum.zeroLocus {F.rayEquation c r}) =
      PrimeSpectrum.zeroLocus {boundaryEquation (R := R) (s := s)}
    ext y
    simp only [Set.mem_iUnion, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
      SetLike.mem_coe, boundaryEquation, Ideal.IsPrime.prod_mem_iff, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨r, h⟩
      by_cases hcr : ∃ i, F.basis c i = r.val
      · obtain ⟨i, hi⟩ := hcr
        exact ⟨i, (F.rayEquation_eq c r i hi) ▸ h⟩
      · rw [F.rayEquation_absent c r (by simpa only [not_exists] using hcr)] at h
        exact (y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)).elim
    · rintro ⟨i, hi⟩
      exact ⟨F.rayOf c i, (F.rayEquation_present c i).symm ▸ hi⟩
  ext x
  obtain ⟨c, y, rfl⟩ := F.schemeGlueData.ι_jointly_surjective x
  have h := hc c
  simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
    ← Set.preimage_iUnion] at h
  exact (congrArg (fun Z : Set (Spec (CommRingCat.of (MvPolynomial s R))) => y ∈ Z) h).to_iff

theorem toricLogBoundary_isEmpty [IsEmpty s] : IsEmpty F.toricLogBoundary.J := by
  refine ⟨fun r => ?_⟩
  obtain ⟨⟨c, i⟩, _⟩ := r.property
  exact isEmptyElim i

theorem toricBoundary_support_empty [IsEmpty s] :
    (F.toricBoundary.support : Set F.schemeGlueData.glued) = ∅ := by
  have := F.toricLogBoundary_isEmpty
  rw [← F.toricLogBoundary_support]
  exact Set.iUnion_of_empty _

end Projective.ToricChart.SmoothFan

namespace Projective.ToricChart.SmoothFan
open Projective.CommonResidue
variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> Int)} (F : SmoothFan f)

private def rayLogReindex (c : F.Cone) :
    LogCotangent R (MvPolynomial s R)
      (fun j : Fin (Nat.card F.Ray) => F.rayEquation c ((Finite.equivFin F.Ray).symm j))
        ≃ₗ[MvPolynomial s R] LogCotangent R (MvPolynomial s R) (F.rayEquation c) := by
  let e := Finite.equivFin F.Ray
  let y := F.rayEquation c
  let L : LogCotangent R (MvPolynomial s R) (fun j => y (e.symm j))
      →ₗ[MvPolynomial s R] LogCotangent R (MvPolynomial s R) y :=
    LogCotangent.lift (LogCotangent.d R _ y)
      (fun j => LogCotangent.dlog R _ y (e.symm j))
      (fun j => LogCotangent.relation R _ y (e.symm j))
  let K : LogCotangent R (MvPolynomial s R) y
      →ₗ[MvPolynomial s R] LogCotangent R (MvPolynomial s R) (fun j => y (e.symm j)) :=
    LogCotangent.lift (LogCotangent.d R _ (fun j => y (e.symm j)))
      (fun r => LogCotangent.dlog R _ (fun j => y (e.symm j)) (e r)) (by
        intro r
        simpa only [e.symm_apply_apply] using
          LogCotangent.relation R _ (fun j => y (e.symm j)) (e r))
  apply LinearEquiv.ofLinearMap L K
  · apply LogCotangent.linearMap_ext_d
    · intro a; simp only [LinearMap.comp_apply, LinearMap.id_apply, L, K, LogCotangent.lift_d]
    · intro r; simp only [LinearMap.comp_apply, LinearMap.id_apply, L, K, LogCotangent.lift_dlog, Equiv.symm_apply_apply]
  · apply LogCotangent.linearMap_ext_d
    · intro a; simp only [LinearMap.comp_apply, LinearMap.id_apply, L, K, LogCotangent.lift_d]
    · intro j; simp only [LinearMap.comp_apply, LinearMap.id_apply, L, K, LogCotangent.lift_dlog, Equiv.apply_symm_apply]

private def chartLogValue (c : F.Cone) (r : F.Ray) :
    LogCotangent R (MvPolynomial s R) (fun i : s => X i) :=
  if h : ∃ i, F.rayOf c i = r then
    LogCotangent.dlog R _ (fun i : s => X i) h.choose else 0

private theorem rayOf_injective (c : F.Cone) : Function.Injective (F.rayOf c) := by
  intro i j h
  exact (F.basis c).injective (F.rayOf_eq_iff.mp h)

private theorem chartLogValue_present (c : F.Cone) (i : s) :
    chartLogValue F c (F.rayOf c i) = LogCotangent.dlog R _ (fun i : s => X i) i := by
  have h : ∃ j, F.rayOf c j = F.rayOf c i := ⟨i, rfl⟩
  rw [chartLogValue, dif_pos h, rayOf_injective F c h.choose_spec]

private theorem chartLogValue_relation (c : F.Cone) (r : F.Ray) :
    F.rayEquation c r • chartLogValue F c r =
      LogCotangent.d R (MvPolynomial s R) (fun i : s => X i) (F.rayEquation c r) := by
  by_cases h : ∃ i, F.rayOf c i = r
  · obtain ⟨i, rfl⟩ := h
    rw [F.rayEquation_present, chartLogValue_present]
    exact LogCotangent.relation _ _ _ i
  · have hr : ∀ i, F.basis c i ≠ r.val := by
      intro i hi
      exact h ⟨i, Subtype.ext hi⟩
    rw [F.rayEquation_absent c r hr, chartLogValue, dif_neg h]
    simp

private def chartLogToCoordinates (c : F.Cone) :
    LogCotangent R (MvPolynomial s R) (F.rayEquation c) →ₗ[MvPolynomial s R]
      LogCotangent R (MvPolynomial s R) (fun i : s => X i) :=
  LogCotangent.lift (LogCotangent.d R _ (fun i : s => X i))
    (chartLogValue F c) (chartLogValue_relation F c)

private def chartLogFromCoordinates (c : F.Cone) :
    LogCotangent R (MvPolynomial s R) (fun i : s => X i) →ₗ[MvPolynomial s R]
      LogCotangent R (MvPolynomial s R) (F.rayEquation c) :=
  LogCotangent.lift (LogCotangent.d R _ (F.rayEquation c))
    (fun i => LogCotangent.dlog R _ (F.rayEquation c) (F.rayOf c i)) (by
      intro i
      simpa only [F.rayEquation_present] using
        LogCotangent.relation R (MvPolynomial s R) (F.rayEquation c) (F.rayOf c i))

private theorem chartLog_dlog_absent (c : F.Cone) (r : F.Ray)
    (h : ¬ ∃ i, F.rayOf c i = r) :
    LogCotangent.dlog R (MvPolynomial s R) (F.rayEquation c) r = 0 := by
  have hr : ∀ i, F.basis c i ≠ r.val := fun i hi => h ⟨i, Subtype.ext hi⟩
  have he := LogCotangent.relation R (MvPolynomial s R) (F.rayEquation c) r
  rw [F.rayEquation_absent c r hr] at he
  simpa using he

private def chartLogCoordinatesEquiv (c : F.Cone) :
    LogCotangent R (MvPolynomial s R) (F.rayEquation c) ≃ₗ[MvPolynomial s R]
      LogCotangent R (MvPolynomial s R) (fun i : s => X i) := by
  apply LinearEquiv.ofLinearMap (chartLogToCoordinates F c) (chartLogFromCoordinates F c)
  · apply LogCotangent.linearMap_ext_d
    · intro a
      simp only [LinearMap.comp_apply, LinearMap.id_apply, chartLogToCoordinates,
        chartLogFromCoordinates, LogCotangent.lift_d]
    · intro i
      simp [chartLogToCoordinates, chartLogFromCoordinates, chartLogValue_present]
  · apply LogCotangent.linearMap_ext_d
    · intro a
      simp only [LinearMap.comp_apply, LinearMap.id_apply, chartLogToCoordinates,
        chartLogFromCoordinates, LogCotangent.lift_d]
    · intro r
      by_cases h : ∃ i, F.rayOf c i = r
      · obtain ⟨i, rfl⟩ := h
        simp [chartLogToCoordinates, chartLogFromCoordinates, chartLogValue_present]
      · simp [chartLogToCoordinates, chartLogFromCoordinates, chartLogValue, h,
          chartLog_dlog_absent F c r h]

private def chartLogBasis (c : F.Cone) :
    Module.Basis s (MvPolynomial s R)
      (LogCotangent R (MvPolynomial s R) (F.rayEquation c)) :=
  (logBasis (fun i : s => (X i : MvPolynomial s R))
    (KaehlerDifferential.mvPolynomialBasis R s) (Function.Embedding.refl s) X
    (fun i => KaehlerDifferential.mvPolynomialBasis_apply R s i) (fun _ => rfl)).map
      (chartLogCoordinatesEquiv F c).symm

private theorem chartLogBasis_apply (c : F.Cone) (i : s) :
    chartLogBasis F c i = LogCotangent.dlog R (MvPolynomial s R)
      (F.rayEquation c) (F.rayOf c i) := by
  change (chartLogCoordinatesEquiv F c).symm
      ((logBasis (fun i : s => (X i : MvPolynomial s R))
        (KaehlerDifferential.mvPolynomialBasis R s) (Function.Embedding.refl s) X
        (fun i => KaehlerDifferential.mvPolynomialBasis_apply R s i) (fun _ => rfl))
          ((Function.Embedding.refl s) i)) = _
  rw [logBasis_boundary]
  change chartLogFromCoordinates F c _ = _
  exact LogCotangent.lift_dlog _ _ _ i

open Projective.GeometricCohomology

private def chartRayEquations (c : F.Cone) : Fin (Nat.card F.Ray) -> MvPolynomial s R :=
  fun j => F.rayEquation c ((Finite.equivFin F.Ray).symm j)

private theorem chartRayEquations_ideal (c : F.Cone) (j : Fin (Nat.card F.Ray)) :
    ((flatPullbackBoundary F.toricLogBoundary (F.schemeGlueData.ι c)).component
      ((Finite.equivFin F.Ray).symm j)).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv
          (chartRayEquations F c j)} := by
  change ((F.rayIdeal ((Finite.equivFin F.Ray).symm j)).comap
    (F.schemeGlueData.ι c)).ideal _ = _
  rw [F.rayIdeal_on_chart]
  simp [rayChartIdeal, Projective.IdealGlue.specIdeal, Ideal.map_span,
    Set.image_singleton, chartRayEquations]
  rfl

private theorem chartRayEquations_regular (c : F.Cone) (j : Fin (Nat.card F.Ray)) :
    Function.Injective (fun a => chartRayEquations F c j * a) := by
  have hn : chartRayEquations F c j ≠ 0 := by
    unfold chartRayEquations
    unfold rayEquation
    split_ifs
    · exact X_ne_zero _
    · exact one_ne_zero
  intro a b h
  exact mul_left_cancel₀ hn h

private def chartLogEquiv (c : F.Cone) :
    LogCotangent R (MvPolynomial s R) (chartRayEquations F c)
      ≃ₗ[MvPolynomial s R] LogCotangent R (MvPolynomial s R) (fun i : s => X i) :=
  (rayLogReindex F c).trans (chartLogCoordinatesEquiv F c)

def toricLogAffineIso (c : F.Cone) (q : Nat) :
    (omegaLog F.schemeBase F.toricLogBoundary q).restrict (F.schemeGlueData.ι c) ≅
      tilde (R := CommRingCat.of (MvPolynomial s R))
        (ModuleCat.of (MvPolynomial s R)
          (LogForms R (MvPolynomial s R) (fun i : s => X i) q)) :=
  omegaLog_affineChart F.schemeBase F.toricLogBoundary (MvPolynomial s R)
    (F.schemeGlueData.ι c) (F.chart_schemeBase c) (chartRayEquations F c)
    (chartRayEquations_ideal F c) (chartRayEquations_regular F c) q ≪≫
      (tilde.functor (CommRingCat.of (MvPolynomial s R))).mapIso
        (exteriorEquiv (MvPolynomial s R) (chartLogEquiv F c) q).toModuleIso

end Projective.ToricChart.SmoothFan
