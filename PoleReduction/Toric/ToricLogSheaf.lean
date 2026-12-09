import PoleReduction.Toric.ToricTorusAction
import PoleReduction.DifferentialForms.SheafLogBoundary
import PoleReduction.DifferentialForms.SheafLogForms
import PoleReduction.Toric.ToricLogFrames
import PoleReduction.Toric.ToricLogOverlapRange
import PoleReduction.Toric.ToricLogIsoProjections
import PoleReduction.Toric.ToricLogIsoEndpointTransport
import PoleReduction.Toric.ToricLogAffineDlogTransport
import PoleReduction.Toric.ToricLogAffineGeneratorTransport
import PoleReduction.Toric.ToricLogAffineGlobalTransport
import PoleReduction.Toric.ToricLogSchemeIsoTransport
import PoleReduction.Toric.ToricLogIdentityTypeTc
import PoleReduction.Toric.ToricLogModuleIsoTransport
import PoleReduction.Toric.ToricLogTorusAdjunctionTransport
import PoleReduction.Toric.ToricLogSectionEndpointTransport
import PoleReduction.Toric.ToricLogAffineCombinationTransport
import PoleReduction.Toric.ToricLogCharacterWedgeTransport
import PoleReduction.Toric.ToricLogAffineCoordinateFactorization
import PoleReduction.Toric.ToricLogOverlapGlobalTransport
import PoleReduction.Toric.ToricLogIsoSectionTransport
import PoleReduction.Toric.ToricLogModuleEvaluationTransport
import PoleReduction.Toric.ToricLogSourceInverseTransport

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

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

universe uc ud vc vd

private local instance characterSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

private def characterAdjunctionHomEquiv
    {C : Type uc} {D : Type ud}
    [Category.{vc} C] [Category.{vd} D]
    {L : C ⥤ D} {G : D ⥤ C}
    (adj : L ⊣ G) (M : C) (N : D) :
    (L.obj M ⟶ N) ≃ (M ⟶ G.obj N) :=
  adj.homEquiv M N

private def characterTildePushforwardTopIso
    (A B : CommRingCat.{0}) (phi : A ⟶ B) :
    Scheme.Modules.pushforward (Spec.map phi) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars phi.hom := by
  refine NatIso.ofComponents
    (fun M => LinearEquiv.toModuleIso (show
      ((moduleSpecΓFunctor (R := A)).obj
        ((Scheme.Modules.pushforward (Spec.map phi)).obj M)) ≃ₗ[A]
      ((ModuleCat.restrictScalars phi.hom).obj
        ((moduleSpecΓFunctor (R := B)).obj M)) from
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := ?_ })) ?_
  · intro r x
    change
      (Spec.map phi).appTop ((Scheme.ΓSpecIso A).inv r) •
          (show M.val.obj (Opposite.op ⊤) from x) =
        (Scheme.ΓSpecIso B).inv (phi r) •
          (show M.val.obj (Opposite.op ⊤) from x)
    exact congrArg
      (fun z => z • (show M.val.obj (Opposite.op ⊤) from x))
      (congrArg (fun f => f r)
        (Scheme.ΓSpecIso_inv_naturality phi)).symm
  · intro M N f
    rfl

private def characterTildePullbackIso
    (A B : CommRingCat.{0}) (phi : A ⟶ B) (M : ModuleCat A) :
    (Scheme.Modules.pullback (Spec.map phi)).obj (tilde M) ≅
      tilde ((ModuleCat.extendScalars phi.hom).obj M) := by
  let adj1 :=
    (tilde.adjunction (R := A)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map phi))
  let adj2 :=
    (ModuleCat.extendRestrictScalarsAdj phi.hom).comp
      (tilde.adjunction (R := B))
  exact
    (Adjunction.leftAdjointUniq
      (adj1.ofNatIsoRight
        (characterTildePushforwardTopIso A B phi))
      adj2).app M

private def characterTildeAlgebraPullbackIso
    (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (M : ModuleCat A) :
    (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
        (tilde (R := CommRingCat.of A) M) ≅
      tilde (R := CommRingCat.of B)
        (ModuleCat.of B (B ⊗[A] M)) := by
  let OB :=
    (ModuleCat.restrictScalars (algebraMap A B)).obj
      (ModuleCat.of B B)
  letI : IsScalarTower A B OB :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e : OB ≃ₗ[B] B := LinearEquiv.refl B B
  exact
    characterTildePullbackIso
        (CommRingCat.of A) (CommRingCat.of B)
        (CommRingCat.ofHom (algebraMap A B)) M ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (TensorProduct.AlgebraTensorModule.congr
          e (LinearEquiv.refl A M)).toModuleIso

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → Int)}
  (F : SmoothFan f)

def characterExteriorModule (q : Nat) : ModuleCat R :=
  ModuleCat.of R (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))

def characterExteriorSource (q : Nat) :
    F.schemeGlueData.glued.Modules :=
  (Scheme.Modules.pullback F.schemeBase).obj
    (tilde (R := CommRingCat.of R)
      (characterExteriorModule (R := R) (s := s) q))

def characterExteriorSourceAdjunction :
    tilde.functor (CommRingCat.of R) ⋙
        Scheme.Modules.pullback F.schemeBase ⊣
      Scheme.Modules.pushforward F.schemeBase ⋙
        moduleSpecΓFunctor (R := CommRingCat.of R) :=
  (tilde.adjunction (R := CommRingCat.of R)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction F.schemeBase)

def characterExteriorSourceHomEquiv
    (q : Nat) (N : F.schemeGlueData.glued.Modules) :
    (characterExteriorSource F q ⟶ N) ≃
      (characterExteriorModule (R := R) (s := s) q ⟶
        (moduleSpecΓFunctor (R := CommRingCat.of R)).obj
          ((Scheme.Modules.pushforward F.schemeBase).obj N)) :=
  characterAdjunctionHomEquiv
    (characterExteriorSourceAdjunction F)
    (characterExteriorModule (R := R) (s := s) q) N

def characterExteriorSourceGenerator (q : Nat) :
    characterExteriorModule (R := R) (s := s) q ⟶
      (moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        ((Scheme.Modules.pushforward F.schemeBase).obj
          (characterExteriorSource F q)) :=
  (characterExteriorSourceAdjunction F).unit.app
    (characterExteriorModule (R := R) (s := s) q)

theorem characterExteriorSourceHomEquiv_postcompose_generator
    (q : Nat) (N : F.schemeGlueData.glued.Modules)
    (a : characterExteriorSource F q ⟶ N) :
    characterExteriorSourceHomEquiv F q N a =
      characterExteriorSourceGenerator F q ≫
        (moduleSpecΓFunctor (R := CommRingCat.of R)).map
          ((Scheme.Modules.pushforward F.schemeBase).map a) :=
  rfl

theorem characterExteriorSourceHomEquiv_id (q : Nat) :
    characterExteriorSourceHomEquiv F q
        (characterExteriorSource F q) (𝟙 _) =
      characterExteriorSourceGenerator F q :=
  (characterExteriorSourceAdjunction F).homEquiv_id
    (characterExteriorModule (R := R) (s := s) q)

theorem characterExteriorSourceHomEquiv_postcompose
    (q : Nat) (N P : F.schemeGlueData.glued.Modules)
    (a : characterExteriorSource F q ⟶ N) (b : N ⟶ P) :
    characterExteriorSourceHomEquiv F q P (a ≫ b) =
      characterExteriorSourceHomEquiv F q N a ≫
        (moduleSpecΓFunctor (R := CommRingCat.of R)).map
          ((Scheme.Modules.pushforward F.schemeBase).map b) := by
  change
    characterExteriorSourceGenerator F q ≫
      (moduleSpecΓFunctor (R := CommRingCat.of R)).map
        ((Scheme.Modules.pushforward F.schemeBase).map (a ≫ b)) =
      (characterExteriorSourceGenerator F q ≫
        (moduleSpecΓFunctor (R := CommRingCat.of R)).map
          ((Scheme.Modules.pushforward F.schemeBase).map a)) ≫
        (moduleSpecΓFunctor (R := CommRingCat.of R)).map
          ((Scheme.Modules.pushforward F.schemeBase).map b)
  simp only [Functor.map_comp, Category.assoc]

def characterExteriorSourceDesc
    (q : Nat) (N : F.schemeGlueData.glued.Modules)
    (h : characterExteriorModule (R := R) (s := s) q ⟶
      (moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        ((Scheme.Modules.pushforward F.schemeBase).obj N)) :
    characterExteriorSource F q ⟶ N :=
  (characterExteriorSourceHomEquiv F q N).symm h

theorem characterExteriorSourceDesc_spec
    (q : Nat) (N : F.schemeGlueData.glued.Modules)
    (h : characterExteriorModule (R := R) (s := s) q ⟶
      (moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        ((Scheme.Modules.pushforward F.schemeBase).obj N)) :
    characterExteriorSourceHomEquiv F q N
      (characterExteriorSourceDesc F q N h) = h :=
  (characterExteriorSourceHomEquiv F q N).apply_symm_apply h

theorem characterExteriorSourceDesc_homEquiv
    (q : Nat) (N : F.schemeGlueData.glued.Modules)
    (a : characterExteriorSource F q ⟶ N) :
    characterExteriorSourceDesc F q N
      (characterExteriorSourceHomEquiv F q N a) = a :=
  (characterExteriorSourceHomEquiv F q N).symm_apply_apply a

theorem characterExteriorSource_hom_ext
    (q : Nat) (N : F.schemeGlueData.glued.Modules)
    (a b : characterExteriorSource F q ⟶ N)
    (h : characterExteriorSourceHomEquiv F q N a =
      characterExteriorSourceHomEquiv F q N b) :
    a = b :=
  (characterExteriorSourceHomEquiv F q N).injective h

def characterExteriorSourceRestrictIso
    {Y : Scheme} (j : Y ⟶ F.schemeGlueData.glued)
    [IsOpenImmersion j] (q : Nat) :
    (characterExteriorSource F q).restrict j ≅
      (Scheme.Modules.pullback (j ≫ F.schemeBase)).obj
        (tilde (R := CommRingCat.of R)
          (characterExteriorModule (R := R) (s := s) q)) :=
  (Scheme.Modules.restrictFunctorIsoPullback j).app
      (characterExteriorSource F q) ≪≫
    (Scheme.Modules.pullbackComp j F.schemeBase).app
      (tilde (R := CommRingCat.of R)
        (characterExteriorModule (R := R) (s := s) q))

def characterExteriorSourceAffineChartIso
    (A : Type) [CommRing A] [Algebra R A]
    (j : Spec (CommRingCat.of A) ⟶ F.schemeGlueData.glued)
    [IsOpenImmersion j]
    (hp : j ≫ F.schemeBase =
      Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q : Nat) :
    (characterExteriorSource F q).restrict j ≅
      tilde (R := CommRingCat.of A)
        (ModuleCat.of A
          (A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ))))) :=
  characterExteriorSourceRestrictIso F j q ≪≫
    (Scheme.Modules.pullbackCongr hp).app
      (tilde (R := CommRingCat.of R)
        (characterExteriorModule (R := R) (s := s) q)) ≪≫
    characterTildeAlgebraPullbackIso R A
      (characterExteriorModule (R := R) (s := s) q)

def characterExteriorSourceOnChartIso
    (c : F.Cone) (q : Nat) :
    (characterExteriorSource F q).restrict
        (F.schemeGlueData.ι c) ≅
      tilde (R := CommRingCat.of (MvPolynomial s R))
        (ModuleCat.of (MvPolynomial s R)
          ((MvPolynomial s R) ⊗[R]
            (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ))))) :=
  characterExteriorSourceAffineChartIso F
    (MvPolynomial s R) (F.schemeGlueData.ι c)
    (F.chart_schemeBase c) q

end

end Projective.ToricChart.SmoothFan

namespace Projective.ToricChart.SmoothFan

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MvPolynomial
open Projective.GeometricCohomology
open scoped BigOperators

noncomputable section

private local instance characterLocalSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → Int)} (F : SmoothFan f)

theorem schemeGlueData_f_eq_spec_algebraMap (c d : F.Cone) :
    F.schemeGlueData.f c d =
      Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial s R)
          (Localization.Away (F.overlapElement c d)))) :=
  rfl

theorem schemeGlueData_t_eq_spec_overlapHom (c d : F.Cone) :
    F.schemeGlueData.t c d =
      Spec.map (CommRingCat.ofHom (F.overlapHom c d).toRingHom) :=
  rfl

theorem overlapHom_actual_glue_condition (c d : F.Cone) :
    Spec.map (CommRingCat.ofHom (F.overlapHom c d).toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (MvPolynomial s R)
            (Localization.Away (F.overlapElement d c)))) ≫
        F.schemeGlueData.ι d =
      Spec.map (CommRingCat.ofHom
          (algebraMap (MvPolynomial s R)
            (Localization.Away (F.overlapElement c d)))) ≫
        F.schemeGlueData.ι c := by
  change F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c ≫
      F.schemeGlueData.ι d =
    F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c
  exact F.schemeGlueData.glue_condition c d

theorem overlapHom_actual_pullback (c d : F.Cone) :
    IsPullback
      (F.schemeGlueData.f c d)
      (Spec.map (CommRingCat.ofHom (F.overlapHom c d).toRingHom) ≫
        F.schemeGlueData.f d c)
      (F.schemeGlueData.ι c) (F.schemeGlueData.ι d) := by
  change IsPullback (F.schemeGlueData.f c d)
    (F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c)
    (F.schemeGlueData.ι c) (F.schemeGlueData.ι d)
  exact IsPullback.of_isLimit (F.schemeGlueData.vPullbackConeIsLimit c d)

theorem overlapHom_actual_appTop (c d : F.Cone) :
    (Scheme.ΓSpecIso
        (CommRingCat.of (Localization.Away (F.overlapElement d c)))).inv ≫
      (F.schemeGlueData.t c d).appTop ≫
      (Scheme.ΓSpecIso
        (CommRingCat.of (Localization.Away (F.overlapElement c d)))).hom =
      CommRingCat.ofHom (F.overlapHom c d).toRingHom := by
  rw [F.schemeGlueData_t_eq_spec_overlapHom,
    ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

def characterChartOpen (c : F.Cone) : F.schemeGlueData.glued.affineOpens :=
  ⟨(F.schemeGlueData.ι c) ''ᵁ (⊤ : (F.schemeGlueData.U c).Opens),
    (isAffineOpen_top (F.schemeGlueData.U c)).image_of_isOpenImmersion
      (F.schemeGlueData.ι c)⟩

def characterRayFrame (c : F.Cone) (r : F.Ray) :
    LogFrame F.toricLogBoundary (F.characterChartOpen c).1 := by
  let j : Spec (CommRingCat.of (MvPolynomial s R)) ⟶ F.schemeGlueData.glued :=
    F.schemeGlueData.ι c
  let U := F.characterChartOpen c
  let e := (j.appIso ⊤).symm.commRingCatIsoToRingEquiv
  let a :=
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).symm.commRingCatIsoToRingEquiv
  let g := F.rayEquation c r
  refine
    { label := (Finite.equivFin F.Ray) r
      domain := U
      equation := e (a g)
      ideal := ?_
      regular := ?_
      contains := le_rfl }
  · change (F.rayIdeal ((Finite.equivFin F.Ray).symm
      ((Finite.equivFin F.Ray) r))).ideal U = Ideal.span {e (a g)}
    rw [Equiv.symm_apply_apply]
    have ht : (F.rayChartIdeal c r).ideal ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.span {a g} := by
      simp [rayChartIdeal, Projective.IdealGlue.specIdeal, a, g,
        Ideal.map_span, Iso.commRingCatIsoToRingEquiv]
      rfl
    have h := congrArg (Ideal.map e.toRingHom)
      (congrArg (fun I : (F.schemeGlueData.U c).IdealSheafData =>
        I.ideal ⟨⊤, isAffineOpen_top _⟩) (F.rayIdeal_on_chart c r))
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, ht] at h
    change Ideal.map e.toRingHom (Ideal.comap e.toRingHom ((F.rayIdeal r).ideal U)) =
      Ideal.map e.toRingHom (Ideal.span {a g}) at h
    rw [Ideal.map_comap_of_surjective e.toRingHom e.surjective,
      Ideal.map_span, Set.image_singleton] at h
    exact h
  · intro b b' h
    apply (a.trans e).symm.injective
    have h' := congrArg (a.trans e).symm h
    have hg : (a.trans e).symm (e (a g)) = g :=
      (a.trans e).symm_apply_apply g
    simp only [map_mul, hg] at h'
    exact mul_left_cancel₀ (F.rayEquation_ne_zero c r) h'

theorem characterRayFrame_label (c : F.Cone) (r : F.Ray) :
    (F.characterRayFrame c r).label = (Finite.equivFin F.Ray) r :=
  rfl

theorem characterRayFrame_value (c : F.Cone) (r : F.Ray) :
    (F.characterRayFrame c r).value =
      ((F.schemeGlueData.ι c).appIso ⊤).inv
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv
          (F.rayEquation c r)) := by
  unfold LogFrame.value characterRayFrame
  change F.schemeGlueData.glued.presheaf.map
    (𝟙 (op (F.characterChartOpen c).1)) _ = _
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem characterRayFrame_present_value (c : F.Cone) (i : s) :
    (F.characterRayFrame c (F.rayOf c i)).value =
      ((F.schemeGlueData.ι c).appIso ⊤).inv
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv (X i)) := by
  rw [F.characterRayFrame_value, F.rayEquation_present]

theorem characterRayFrame_absent_value (c : F.Cone) (r : F.Ray)
    (h : ∀ i, F.basis c i ≠ r.val) :
    (F.characterRayFrame c r).value = 1 := by
  rw [F.characterRayFrame_value, F.rayEquation_absent c r h]
  simp only [map_one]

def characterChartSection (c : F.Cone) (u : s → ℤ) :
    (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj
      (op (F.characterChartOpen c).1) :=
  ∑ i, dotProduct u (F.basis c i) •
    logCotangentDlog F.schemeBase F.toricLogBoundary
      (op (F.characterChartOpen c).1)
      (F.characterRayFrame c (F.rayOf c i))

theorem characterChartSection_add (c : F.Cone) (u v : s → ℤ) :
    F.characterChartSection c (u + v) =
      F.characterChartSection c u + F.characterChartSection c v := by
  simp only [characterChartSection, dotProduct, Pi.add_apply,
    add_mul, Finset.sum_add_distrib, add_smul]

theorem characterChartSection_zero (c : F.Cone) :
    F.characterChartSection c 0 = 0 := by
  simp [characterChartSection, dotProduct]

def characterChartLinear (c : F.Cone) :
    (s → ℤ) →ₗ[ℤ]
      (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj
        (op (F.characterChartOpen c).1) where
  toFun := F.characterChartSection c
  map_add' := F.characterChartSection_add c
  map_smul' z u := by
    have hp (i : s) :
        dotProduct (z • u) (F.basis c i) =
          z * dotProduct u (F.basis c i) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_assoc]
    simp only [characterChartSection, hp, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem characterChartSection_restrict
    (c : F.Cone) (u : s → ℤ)
    {V : F.schemeGlueData.glued.Opens}
    (h : V ≤ (F.characterChartOpen c).1) :
    (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map
        (homOfLE h).op (F.characterChartSection c u) =
      ∑ i, dotProduct u (F.basis c i) •
        logCotangentDlog F.schemeBase F.toricLogBoundary (op V)
          ((F.characterRayFrame c (F.rayOf c i)).restrict h) := by
  simp only [characterChartSection, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun z => dotProduct u (F.basis c i) • z)
    ((logCotangentDerivation F.schemeBase F.toricLogBoundary).natural
      (homOfLE h).op (F.characterRayFrame c (F.rayOf c i)))

theorem characterChartSection_empty [IsEmpty s]
    (c : F.Cone) (u : s → ℤ) :
    F.characterChartSection c u = 0 := by
  simp [characterChartSection]

def characterChartWedge (c : F.Cone) (q : Nat) (u : Fin q → s → ℤ) :
    (omegaLog F.schemeBase F.toricLogBoundary q).val.obj
      (op (F.characterChartOpen c).1) :=
  sheafExteriorSection (logCotangentSheaf F.schemeBase F.toricLogBoundary)
    q (op (F.characterChartOpen c).1)
    (fun k => F.characterChartSection c (u k))

theorem characterChartWedge_zero (c : F.Cone) (u : Fin 0 → s → ℤ) :
    (omegaLog_zero F.schemeBase F.toricLogBoundary).hom.val.app
        (op (F.characterChartOpen c).1) (F.characterChartWedge c 0 u) =
      (1 : F.schemeGlueData.glued.presheaf.obj (op (F.characterChartOpen c).1)) :=
  sheafExteriorZeroIso_section
    (logCotangentSheaf F.schemeBase F.toricLogBoundary)
    (op (F.characterChartOpen c).1) _

theorem characterChartWedge_one (c : F.Cone) (u : Fin 1 → s → ℤ) :
    (omegaLogOneIso F.schemeBase F.toricLogBoundary).hom.val.app
        (op (F.characterChartOpen c).1) (F.characterChartWedge c 1 u) =
      F.characterChartSection c (u 0) :=
  sheafExteriorOneIso_section
    (logCotangentSheaf F.schemeBase F.toricLogBoundary)
    (op (F.characterChartOpen c).1) _

end

end Projective.ToricChart.SmoothFan

namespace Projective.CommonResidue.LogCotangent

noncomputable section

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {I J : Type*} (y : I → A)

theorem dlog_eq_inverse_smul (i : I) (hi : IsUnit (y i)) :
    dlog R A y i = Ring.inverse (y i) • d R A y (y i) := by
  calc
    dlog R A y i = Ring.inverse (y i) • (y i • dlog R A y i) := by
      rw [smul_smul, Ring.inverse_mul_cancel _ hi, one_smul]
    _ = _ := by rw [relation]

private def retainedLabelValue (e : J ↪ I) (i : I) :
    LogCotangent R A (fun j => y (e j)) := by
  classical
  exact if h : ∃ j, e j = i then
    dlog R A (fun j => y (e j)) h.choose
  else Ring.inverse (y i) • d R A (fun j => y (e j)) (y i)

private theorem retainedLabelValue_present (e : J ↪ I) (j : J) :
    retainedLabelValue R A y e (e j) = dlog R A (fun j => y (e j)) j := by
  classical
  have h : ∃ k, e k = e j := ⟨j, rfl⟩
  rw [retainedLabelValue, dif_pos h, e.injective h.choose_spec]

private theorem retainedLabelValue_relation (e : J ↪ I)
    (hu : ∀ i, i ∉ Set.range e → IsUnit (y i)) (i : I) :
    y i • retainedLabelValue R A y e i =
      d R A (fun j => y (e j)) (y i) := by
  classical
  by_cases h : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := h
    rw [retainedLabelValue_present]
    exact relation R A (fun j => y (e j)) j
  · rw [retainedLabelValue, dif_neg h, smul_smul,
      Ring.mul_inverse_cancel _ (hu i h), one_smul]

private def removeUnitLabelsMap (e : J ↪ I)
    (hu : ∀ i, i ∉ Set.range e → IsUnit (y i)) :
    LogCotangent R A y →ₗ[A] LogCotangent R A (fun j => y (e j)) :=
  lift (d R A (fun j => y (e j))) (retainedLabelValue R A y e)
    (retainedLabelValue_relation R A y e hu)

private def includeLabelsMap (e : J ↪ I) :
    LogCotangent R A (fun j => y (e j)) →ₗ[A] LogCotangent R A y :=
  lift (d R A y) (fun j => dlog R A y (e j))
    (fun j => relation R A y (e j))

def removeUnitLabelsEquiv (e : J ↪ I)
    (hu : ∀ i, i ∉ Set.range e → IsUnit (y i)) :
    LogCotangent R A y ≃ₗ[A] LogCotangent R A (fun j => y (e j)) := by
  classical
  apply LinearEquiv.ofLinearMap (removeUnitLabelsMap R A y e hu)
    (includeLabelsMap R A y e)
  · apply linearMap_ext_d
    · intro a
      simp only [LinearMap.comp_apply, LinearMap.id_apply,
        removeUnitLabelsMap, includeLabelsMap, lift_d]
    · intro j
      simp only [LinearMap.comp_apply, LinearMap.id_apply,
        removeUnitLabelsMap, includeLabelsMap, lift_dlog, retainedLabelValue_present]
  · apply linearMap_ext_d
    · intro a
      simp only [LinearMap.comp_apply, LinearMap.id_apply,
        removeUnitLabelsMap, includeLabelsMap, lift_d]
    · intro i
      by_cases h : ∃ j, e j = i
      · obtain ⟨j, rfl⟩ := h
        simp only [LinearMap.comp_apply, LinearMap.id_apply,
          removeUnitLabelsMap, includeLabelsMap, lift_dlog, retainedLabelValue_present]
      · simp only [LinearMap.comp_apply, LinearMap.id_apply,
          removeUnitLabelsMap, includeLabelsMap, lift_dlog,
          retainedLabelValue, dif_neg h, map_smul, lift_d]
        exact (dlog_eq_inverse_smul R A y i (hu i h)).symm

theorem removeUnitLabelsEquiv_d (e : J ↪ I)
    (hu : ∀ i, i ∉ Set.range e → IsUnit (y i)) (a : A) :
    removeUnitLabelsEquiv R A y e hu (d R A y a) =
      d R A (fun j => y (e j)) a := by
  change removeUnitLabelsMap R A y e hu (d R A y a) = _
  exact lift_d _ _ _ a

theorem removeUnitLabelsEquiv_dlog (e : J ↪ I)
    (hu : ∀ i, i ∉ Set.range e → IsUnit (y i)) (j : J) :
    removeUnitLabelsEquiv R A y e hu (dlog R A y (e j)) =
      dlog R A (fun j => y (e j)) j := by
  classical
  change removeUnitLabelsMap R A y e hu (dlog R A y (e j)) = _
  rw [removeUnitLabelsMap, lift_dlog, retainedLabelValue_present]

theorem removeUnitLabelsEquiv_dlog_omitted (e : J ↪ I)
    (hu : ∀ i, i ∉ Set.range e → IsUnit (y i))
    (i : I) (hi : i ∉ Set.range e) :
    removeUnitLabelsEquiv R A y e hu (dlog R A y i) =
      Ring.inverse (y i) • d R A (fun j => y (e j)) (y i) := by
  classical
  change removeUnitLabelsMap R A y e hu (dlog R A y i) = _
  rw [removeUnitLabelsMap, lift_dlog, retainedLabelValue, dif_neg (show ¬ ∃ j, e j = i from hi)]

def removeUnitLabelsFormsEquiv (e : J ↪ I)
    (hu : ∀ i, i ∉ Set.range e → IsUnit (y i)) (q : ℕ) :
    LogForms R A y q ≃ₗ[A] LogForms R A (fun j => y (e j)) q :=
  exteriorEquiv A (removeUnitLabelsEquiv R A y e hu) q

theorem removeUnitLabelsFormsEquiv_ιMulti (e : J ↪ I)
    (hu : ∀ i, i ∉ Set.range e → IsUnit (y i)) (q : ℕ)
    (v : Fin q → LogCotangent R A y) :
    removeUnitLabelsFormsEquiv R A y e hu q (exteriorPower.ιMulti A q v) =
      exteriorPower.ιMulti A q
        (fun i => removeUnitLabelsEquiv R A y e hu (v i)) :=
  exteriorPower.map_apply_ιMulti _ _

end

end Projective.CommonResidue.LogCotangent

namespace Projective.ToricChart

open scoped BigOperators

private theorem inverse_coe_unit {A : Type*} [CommRing A] (v : Aˣ) :
    Ring.inverse (v : A) = (↑v⁻¹ : A) := by
  calc
    Ring.inverse (v : A) = Ring.inverse (v : A) * ((v : A) * (↑v⁻¹ : A)) := by
      rw [Units.mul_inv, mul_one]
    _ = (↑v⁻¹ : A) := by
      rw [← mul_assoc, Ring.inverse_mul_cancel _ v.isUnit, one_mul]

private theorem unit_signed_power {A : Type*} [CommRing A]
    (v : Aˣ) (m : ℤ) :
    (if 0 ≤ m then (v : A) ^ m.toNat else Ring.inverse (v : A) ^ m.natAbs) =
      ((v ^ m : Aˣ) : A) := by
  cases m with
  | ofNat n => simp
  | negSucc n => simp [inverse_coe_unit]

theorem laurentMonomial_units {A ι : Type*} [CommRing A] [Fintype ι]
    (v : ι → Aˣ) (e : ι → ℤ) :
    laurentMonomial (fun i => (v i : A)) e = ((∏ i, v i ^ e i : Aˣ) : A) := by
  classical
  unfold laurentMonomial
  simp_rw [unit_signed_power]
  simp

theorem derivation_unit_laurent_log
    {R A M ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [Fintype ι]
    (D : Derivation R A M) (v : ι → Aˣ) (e : ι → ℤ) :
    Ring.inverse (laurentMonomial (fun i => (v i : A)) e) •
        D (laurentMonomial (fun i => (v i : A)) e) =
      ∑ i, (e i : A) • ((↑(v i)⁻¹ : A) • D (v i : A)) := by
  have hd (i : ι) : D (v i : A) =
      (v i : A) • ((↑(v i)⁻¹ : A) • D (v i : A)) := by
    rw [smul_smul, Units.mul_inv, one_smul]
  have hp := derivation_laurent_product D (fun i => (v i : A))
    (fun i => (↑(v i)⁻¹ : A) • D (v i : A)) e hd
    (fun i _ => (v i).isUnit)
  change D (laurentMonomial (fun i => (v i : A)) e) =
    laurentMonomial (fun i => (v i : A)) e •
      ∑ i, (e i : A) • ((↑(v i)⁻¹ : A) • D (v i : A)) at hp
  rw [hp, smul_smul, Ring.inverse_mul_cancel _
    (isUnit_laurentMonomial (fun i => (v i : A)) e
      (fun i _ => (v i).isUnit)), one_smul]

end Projective.ToricChart

namespace Projective.CommonResidue.LogCotangent

open scoped BigOperators

noncomputable section

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {I : Type*} [Fintype I] (y y' : I → A)
  (v : I → Aˣ) (hy : ∀ i, y' i = (v i : A) * y i)

theorem unitChangeEquiv_corrected_sum (a : I → A) :
    unitChangeEquiv R A y v hy
      ((∑ i, a i • dlog R A y' i) -
        ∑ i, a i • ((↑(v i)⁻¹ : A) • d R A y' (v i : A))) =
    ∑ i, a i • dlog R A y i := by
  simp only [map_sub, map_sum, map_smul, unitChangeEquiv_dlog,
    unitChangeEquiv_d, smul_add, Finset.sum_add_distrib, add_sub_cancel_right]

theorem unitChangeEquiv_corrected_laurent (e : I → ℤ) :
    unitChangeEquiv R A y v hy
      ((∑ i, (e i : A) • dlog R A y' i) -
        Ring.inverse (Projective.ToricChart.laurentMonomial (fun i => (v i : A)) e) •
          d R A y'
            (Projective.ToricChart.laurentMonomial (fun i => (v i : A)) e)) =
      ∑ i, (e i : A) • dlog R A y i := by
  rw [Projective.ToricChart.derivation_unit_laurent_log]
  exact unitChangeEquiv_corrected_sum R A y y' v hy (fun i => (e i : A))

theorem unitChangeEquiv_corrected_product (e : I → ℤ) :
    unitChangeEquiv R A y v hy
      ((∑ i, (e i : A) • dlog R A y' i) -
        (↑((∏ i, v i ^ e i)⁻¹) : A) •
          d R A y' (↑(∏ i, v i ^ e i) : A)) =
      ∑ i, (e i : A) • dlog R A y i := by
  simpa only [Projective.ToricChart.laurentMonomial_units,
    Projective.ToricChart.inverse_coe_unit] using
      unitChangeEquiv_corrected_laurent R A y y' v hy e

theorem unitChangeEquiv_corrected_wedge (q : ℕ) (e : Fin q → I → ℤ) :
    exteriorEquiv A (unitChangeEquiv R A y v hy) q
      (exteriorPower.ιMulti A q (fun k =>
        (∑ i, (e k i : A) • dlog R A y' i) -
          (↑((∏ i, v i ^ e k i)⁻¹) : A) •
            d R A y' (↑(∏ i, v i ^ e k i) : A))) =
      exteriorPower.ιMulti A q (fun k =>
        ∑ i, (e k i : A) • dlog R A y i) := by
  change exteriorPower.map q (unitChangeEquiv R A y v hy).toLinearMap
    (exteriorPower.ιMulti A q _) = _
  rw [exteriorPower.map_apply_ιMulti]
  congr 1
  funext k
  exact unitChangeEquiv_corrected_product R A y y' v hy (e k)

end

end Projective.CommonResidue.LogCotangent

namespace Projective.ToricChart

open Projective.CommonResidue MvPolynomial
open scoped BigOperators

noncomputable section

variable {R : Type} [CommRing R]
  {s : Type} [Fintype s] [LinearOrder s]

theorem characterLog_eq_sum_basis (J : Finset s) (g : MvPolynomial s R)
    (hu : ∀ i ∉ J,
      IsUnit (algebraMap (MvPolynomial s R) (Localization.Away g) (X i)))
    (b : Module.Basis s ℤ (s → ℤ)) (u : s → ℤ) :
    characterLog J g b u =
      ∑ i, (u i : Localization.Away g) • characterBasis J g hu b i := by
  rw [characterLog]
  simp only [characterBasis_eq_sum, coordinateLogBasis_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_smul]
  congr 1
  simp only [dotProduct, Int.cast_sum, Int.cast_mul]

theorem characterFormsEquiv_basis_vector
    (J : Finset s) (g : MvPolynomial s R)
    (hu : ∀ i ∉ J,
      IsUnit (algebraMap (MvPolynomial s R) (Localization.Away g) (X i)))
    (b : Module.Basis s ℤ (s → ℤ)) (q : ℕ) (S : Set.powersetCard s q) :
    characterFormsEquiv J g hu b q
      ((characterBasis J g hu b).exteriorPower q S) = Finsupp.single S 1 := by
  exact ((characterBasis J g hu b).exteriorPower q).repr_self S

end

end Projective.ToricChart

namespace Projective.ToricChart.SmoothFan

open Projective.CommonResidue MvPolynomial
open scoped BigOperators

noncomputable section

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [LinearOrder s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

theorem overlapHom_boundaryMultiple (c d : F.Cone)
    (j : F.commonRays d c) :
    IsBoundaryMultiple
      (chartBoundary (F.commonRays c d) (F.overlapElement c d))
      (F.overlapHom c d
        (chartBoundary (F.commonRays d c) (F.overlapElement d c) j)) := by
  obtain ⟨i, hi⟩ := F.mem_commonRays.mp j.property
  have hi' : i ∈ F.commonRays c d :=
    F.mem_commonRays.mpr ⟨j.val, hi.symm⟩
  obtain ⟨v, hv⟩ := F.transitionPoint_common c d (F.overlapPoint c d)
    (F.isUnit_overlapPoint c d) i j.val hi.symm
  refine Or.inr ⟨⟨i, hi'⟩, v, ?_⟩
  exact (F.overlapHom_X c d j.val).trans hv

theorem overlapHom_negative_isUnit (c d : F.Cone) (j i : s)
    (hneg : (F.basis d).repr (F.basis c i) j < 0) :
    IsUnit (F.overlapPoint c d i) := by
  apply F.isUnit_overlapPoint c d i
  intro hi
  obtain ⟨k, hk⟩ := F.mem_commonRays.mp hi
  have hnonneg : 0 ≤ (F.basis d).repr (F.basis c i) j := by
    rw [← hk, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> omega
  exact (not_lt_of_ge hnonneg) hneg

theorem overlap_characterFormsEquiv_pullback (c d : F.Cone) (q : ℕ)
    (w : LogForms R (Localization.Away (F.overlapElement d c))
      (chartBoundary (F.commonRays d c) (F.overlapElement d c)) q) :
    characterFormsEquiv (F.commonRays c d) (F.overlapElement c d)
      (F.isUnit_overlapPoint c d) (F.basis c) q
      (logPullback
        (chartBoundary (F.commonRays d c) (F.overlapElement d c))
        (chartBoundary (F.commonRays c d) (F.overlapElement c d))
        (F.overlapHom c d) (F.overlapHom_boundaryMultiple c d) q w) =
    Finsupp.mapRange (F.overlapHom c d) (map_zero (F.overlapHom c d))
      (characterFormsEquiv (F.commonRays d c) (F.overlapElement d c)
        (F.isUnit_overlapPoint d c) (F.basis d) q w) := by
  exact characterFormsEquiv_pullback
    (F.commonRays d c) (F.commonRays c d)
    (F.overlapElement d c) (F.overlapElement c d)
    (F.isUnit_overlapPoint d c) (F.isUnit_overlapPoint c d)
    (F.basis d) (F.basis c) (F.overlapHom c d)
    (F.overlapHom_boundaryMultiple c d)
    (fun j => by
      simpa only [transitionPoint, transitionExponent] using
        F.overlapHom_X c d j)
    (F.overlapHom_negative_isUnit c d) q w

end

end Projective.ToricChart.SmoothFan

/- ROUND 1 RESPONSE SOURCE CLAIMS. No additions below have been elaborated,
compiled, kernel checked, or accepted. Original prefix above is reproduced as
provided. This response artifact has not been applied to the held repository. -/

/- ===== Response source block 01: source_normalizations_claim.txt ===== -/

/-
Static source claim only: not elaborated or kernel checked in this session.

Insert in the same allocated ToricLogSheaf.lean source, after the canonical
source block in attachment 044.  The three characterTilde* constructions are
the existing proposed owned helpers in that block, not imported private APIs.
No accepted file is changed by this text.
-/

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

noncomputable section

private local instance characterNormalizedSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

private theorem characterTildePullbackIso_unit_top
    (A B : CommRingCat.{0}) (phi : A ⟶ B)
    (M : ModuleCat A) (m : M) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map phi)).homEquiv _ _
      (characterTildePullbackIso A B phi M).hom).val.app (op ⊤)
        ((tilde.isoTop M).hom m) =
      (tilde.isoTop ((ModuleCat.extendScalars phi.hom).obj M)).hom
        ((ModuleCat.extendRestrictScalarsAdj phi.hom).unit.app M m) := by
  let adj1 := (tilde.adjunction (R := A)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map phi))
  let adj2 := (ModuleCat.extendRestrictScalarsAdj phi.hom).comp
    (tilde.adjunction (R := B))
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (adj1.ofNatIsoRight (characterTildePushforwardTopIso A B phi)) adj2 M
  exact congrArg (fun f => f m) h

set_option backward.isDefEq.respectTransparency false in
private theorem characterTildeAlgebraPullbackIso_unit_top
    (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (M : ModuleCat A) (m : M) :
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).homEquiv _ _
      (characterTildeAlgebraPullbackIso A B M).hom).val.app (op ⊤)
        ((tilde.isoTop (R := CommRingCat.of A) M).hom m) =
      (tilde.isoTop (R := CommRingCat.of B)
        (ModuleCat.of B (B ⊗[A] M))).hom ((1 : B) ⊗ₜ[A] m) := by
  let phi := CommRingCat.ofHom (algebraMap A B)
  let OB := (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)
  letI : IsScalarTower A B OB :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e : OB ≃ₗ[B] B := LinearEquiv.refl B B
  let f : (ModuleCat.extendScalars phi.hom).obj M ⟶
      ModuleCat.of B (B ⊗[A] M) :=
    (TensorProduct.AlgebraTensorModule.congr e
      (LinearEquiv.refl A M)).toModuleIso.hom
  have hf : (characterTildeAlgebraPullbackIso A B M).hom =
      (characterTildePullbackIso (CommRingCat.of A) (CommRingCat.of B)
        phi M).hom ≫ tilde.map f := rfl
  rw [hf, Adjunction.homEquiv_naturality_right]
  change (tilde.map f).val.app (op ⊤)
    (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map phi)).homEquiv _ _
      (characterTildePullbackIso (CommRingCat.of A) (CommRingCat.of B)
        phi M).hom).val.app (op ⊤)
          ((tilde.isoTop (R := CommRingCat.of A) M).hom m)) = _
  rw [characterTildePullbackIso_unit_top
    (CommRingCat.of A) (CommRingCat.of B) phi M m]
  exact ConcreteCategory.congr_hom (tilde.toOpen_map_app f ⊤) _

private theorem characterPullbackComp_adjoint_top
    {X Y Z : Scheme} (e : X ⟶ Y) (f : Y ⟶ Z)
    (M : Z.Modules) (P : X.Modules)
    (c : (Scheme.Modules.pullback (e ≫ f)).obj M ⟶ P)
    (m : M.val.obj (op ⊤)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction e).homEquiv _ _
      ((Scheme.Modules.pullbackComp e f).hom.app M ≫ c)).val.app (op ⊤)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app
          (op ⊤) m) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (e ≫ f)).homEquiv _ _
        c).val.app (op ⊤) m := by
  have hc : (Scheme.Modules.pullbackComp e f).inv.app M ≫
      (Scheme.Modules.pullback e).map (𝟙 ((Scheme.Modules.pullback f).obj M)) ≫
      (Scheme.Modules.pullbackComp e f).hom.app M ≫ c = c := by
    have hi : (Scheme.Modules.pullback e).map
        (𝟙 ((Scheme.Modules.pullback f).obj M)) =
        𝟙 ((Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback e).obj M) :=
      (Scheme.Modules.pullback e).map_id _
    exact (congrArg (fun z => (Scheme.Modules.pullbackComp e f).inv.app M ≫
      z ≫ (Scheme.Modules.pullbackComp e f).hom.app M ≫ c) hi).trans
      ((congrArg (fun z => (Scheme.Modules.pullbackComp e f).inv.app M ≫ z)
        (Category.id_comp ((Scheme.Modules.pullbackComp e f).hom.app M ≫ c))).trans
          (Iso.inv_hom_id_app_assoc (Scheme.Modules.pullbackComp e f) M c))
  have h := Projective.GeometricCohomology.logAdjoint_pullbackComp e f M
    ((Scheme.Modules.pullback f).obj M) P (𝟙 _)
    ((Scheme.Modules.pullbackComp e f).hom.app M ≫ c)
  have h' := (congrArg
    ((Scheme.Modules.pullbackPushforwardAdjunction (e ≫ f)).homEquiv M P) hc).symm.trans h
  rw [Adjunction.homEquiv_id] at h'
  exact (congrArg (fun z => z.val.app (op ⊤) m) h').symm

private theorem characterRestrictToPullback_adjoint
    {X Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (N : Y.Modules)
    (a : (Scheme.Modules.pullback j).obj M ⟶ N) :
    (Scheme.Modules.restrictAdjunction j).homEquiv _ _
      ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app M ≫ a) =
      (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _ a := by
  rw [Adjunction.homEquiv_naturality_right]
  rw [show (Scheme.Modules.restrictAdjunction j).homEquiv _ _
      ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app M) =
      (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M from
        Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ _]
  rfl

private theorem characterPullbackCongr_adjoint_top
    {X Y : Scheme} {f k : X ⟶ Y} (h : f = k)
    (M : Y.Modules) (N : X.Modules)
    (a : (Scheme.Modules.pullback k).obj M ⟶ N)
    (m : M.val.obj (op ⊤)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      ((Scheme.Modules.pullbackCongr h).hom.app M ≫ a)).val.app (op ⊤) m =
      ((Scheme.Modules.pullbackPushforwardAdjunction k).homEquiv _ _
        a).val.app (op ⊤) m := by
  subst k
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp]

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → Int)} (F : SmoothFan f)

theorem characterExteriorSourceAffineChartIso_generator
    (A : Type) [CommRing A] [Algebra R A]
    (j : Spec (CommRingCat.of A) ⟶ F.schemeGlueData.glued)
    [IsOpenImmersion j]
    (hp : j ≫ F.schemeBase =
      Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q : Nat) (m : characterExteriorModule (R := R) (s := s) q) :
    (characterExteriorSourceAffineChartIso F A j hp q).hom.val.app (op ⊤)
      ((characterExteriorSource F q).val.map
        (homOfLE (show j ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens) ≤
          (⊤ : F.schemeGlueData.glued.Opens) from le_top)).op
            (characterExteriorSourceGenerator F q m)) =
      (tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))).hom
          ((1 : A) ⊗ₜ[R] m) := by
  let M := characterExteriorModule (R := R) (s := s) q
  let P := tilde (R := CommRingCat.of R) M
  let Q := tilde (R := CommRingCat.of A) (ModuleCat.of A (A ⊗[R] M))
  let c : (Scheme.Modules.pullback (j ≫ F.schemeBase)).obj P ⟶ Q :=
    (Scheme.Modules.pullbackCongr hp).hom.app P ≫
      (characterTildeAlgebraPullbackIso R A M).hom
  let n : (Scheme.Modules.pullback j).obj
      ((Scheme.Modules.pullback F.schemeBase).obj P) ⟶ Q :=
    (Scheme.Modules.pullbackComp j F.schemeBase).hom.app P ≫ c
  have ha : (characterExteriorSourceAffineChartIso F A j hp q).hom =
      (Scheme.Modules.restrictFunctorIsoPullback j).hom.app
        ((Scheme.Modules.pullback F.schemeBase).obj P) ≫ n := by
    simp only [characterExteriorSourceAffineChartIso,
      characterExteriorSourceRestrictIso, Iso.trans_hom, Category.assoc] <;> rfl
  change ((Scheme.Modules.restrictAdjunction j).homEquiv
    ((Scheme.Modules.pullback F.schemeBase).obj P) Q
    (characterExteriorSourceAffineChartIso F A j hp q).hom).val.app (op ⊤)
      (characterExteriorSourceGenerator F q m) = _
  rw [ha, characterRestrictToPullback_adjoint]
  change ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
      ((Scheme.Modules.pullbackComp j F.schemeBase).hom.app P ≫ c)).val.app
      (op ⊤) (((Scheme.Modules.pullbackPushforwardAdjunction F.schemeBase).unit.app
        P).val.app (op ⊤) ((tilde.isoTop (R := CommRingCat.of R) M).hom m)) = _
  rw [characterPullbackComp_adjoint_top]
  change ((Scheme.Modules.pullbackPushforwardAdjunction (j ≫ F.schemeBase)).homEquiv
    _ _ ((Scheme.Modules.pullbackCongr hp).hom.app P ≫
      (characterTildeAlgebraPullbackIso R A M).hom)).val.app (op ⊤)
        ((tilde.isoTop (R := CommRingCat.of R) M).hom m) = _
  rw [characterPullbackCongr_adjoint_top]
  exact characterTildeAlgebraPullbackIso_unit_top R A M m

theorem characterExteriorSourceOnChartIso_generator
    (c : F.Cone) (q : Nat)
    (m : characterExteriorModule (R := R) (s := s) q) :
    (characterExteriorSourceOnChartIso F c q).hom.val.app (op ⊤)
      ((characterExteriorSource F q).val.map
        (homOfLE (show (F.schemeGlueData.ι c) ''ᵁ
          (⊤ : (F.schemeGlueData.U c).Opens) ≤
            (⊤ : F.schemeGlueData.glued.Opens) from le_top)).op
              (characterExteriorSourceGenerator F q m)) =
      (tilde.isoTop (R := CommRingCat.of (MvPolynomial s R))
        (ModuleCat.of (MvPolynomial s R)
          ((MvPolynomial s R) ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))).hom
          ((1 : MvPolynomial s R) ⊗ₜ[R] m) :=
  characterExteriorSourceAffineChartIso_generator F (MvPolynomial s R)
    (F.schemeGlueData.ι c) (F.chart_schemeBase c) q m

end

end Projective.ToricChart.SmoothFan


/- ===== Response source block 02: character_coefficient_claim.txt ===== -/

/-
Static source claim, not elaborated or kernel checked in this session.
Intended as additions in the original ToricLogSheaf.lean import context.
The all-degree algebraic map has the literal twice-extended character source.
No additional basis, isomorphism, or naturality premise is supplied.
-/

namespace Projective.ToricChart

open CategoryTheory CommonResidue MvPolynomial
open scoped BigOperators TensorProduct

noncomputable section

private def characterTensorFinsuppEquiv
    (K A : Type) [CommRing K] [CommRing A] [Algebra K A]
    {I N : Type} [AddCommGroup N] [Module K N]
    (e : N ≃ₗ[K] (I →₀ K)) :
    A ⊗[K] N ≃ₗ[A] (I →₀ A) :=
  (TensorProduct.AlgebraTensorModule.congr
    (LinearEquiv.refl A A) e).trans
      (IsBaseChange.finsuppPow I (IsBaseChange.linearMap K A)).equiv

private theorem characterTensorFinsuppEquiv_tmul_apply
    (K A : Type) [CommRing K] [CommRing A] [Algebra K A]
    {I N : Type} [AddCommGroup N] [Module K N]
    (e : N ≃ₗ[K] (I →₀ K)) (a : A) (n : N) (i : I) :
    characterTensorFinsuppEquiv K A e (a ⊗ₜ[K] n) i =
      a * algebraMap K A (e n i) := by
  change (IsBaseChange.finsuppPow I (IsBaseChange.linearMap K A)).equiv
    (a ⊗ₜ[K] e n) i = _
  simpa only [Finsupp.smul_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
    Algebra.linearMap_apply, smul_eq_mul] using
    congrArg (fun z : I →₀ A => z i)
      (IsBaseChange.equiv_tmul
        (IsBaseChange.finsuppPow I (IsBaseChange.linearMap K A)) a (e n))

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
  {σ : Type} [Fintype σ] [LinearOrder σ]

/-- Coordinates on the actual two-stage scalar extension of the integral
character exterior power. -/
def characterSourceCoordinates (q : Nat) :
    A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (σ → ℤ))) ≃ₗ[A]
      (Set.powersetCard σ q →₀ A) :=
  characterTensorFinsuppEquiv R A
    (characterTensorFinsuppEquiv ℤ R
      ((Pi.basisFun ℤ σ).exteriorPower q).repr)

theorem characterSourceCoordinates_tmul_tmul_apply
    (q : Nat) (a : A) (r : R) (w : ⋀[ℤ]^q (σ → ℤ))
    (S : Set.powersetCard σ q) :
    characterSourceCoordinates R A q (a ⊗ₜ[R] (r ⊗ₜ[ℤ] w)) S =
      (a * algebraMap R A r) * algebraMap ℤ A
        (((Pi.basisFun ℤ σ).exteriorPower q).repr w S) := by
  rw [characterSourceCoordinates,
    characterTensorFinsuppEquiv_tmul_apply,
    characterTensorFinsuppEquiv_tmul_apply,
    map_mul, ← IsScalarTower.algebraMap_apply ℤ R A, mul_assoc]

theorem characterSourceCoordinates_basis
    (q : Nat) (a : A) (r : R) (S : Set.powersetCard σ q) :
    characterSourceCoordinates R A q
      (a ⊗ₜ[R] (r ⊗ₜ[ℤ] ((Pi.basisFun ℤ σ).exteriorPower q S))) =
      Finsupp.single S (a * algebraMap R A r) := by
  apply Finsupp.ext
  intro T
  rw [characterSourceCoordinates_tmul_tmul_apply, Module.Basis.repr_self]
  by_cases h : S = T
  · subst T
    simp
  · simp [Finsupp.single_apply, h, Ne.symm h]

variable {R A}

theorem characterBasis_repr_characterLog
    (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J,
      IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (b : Module.Basis σ ℤ (σ → ℤ)) (u : σ → ℤ) (i : σ) :
    (characterBasis J g hunit b).repr (characterLog J g b u) i =
      (u i : Localization.Away g) := by
  simp [characterLog_eq_sum_basis J g hunit b u,
    Finsupp.single_apply]

/-- The affine character isomorphism with the unchanged integral exterior source. -/
def characterCoefficientEquiv
    (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J,
      IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (b : Module.Basis σ ℤ (σ → ℤ)) (q : Nat) :
    (Localization.Away g) ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (σ → ℤ))) ≃ₗ[
      Localization.Away g] LogForms R (Localization.Away g) (chartBoundary J g) q :=
  (characterSourceCoordinates R (Localization.Away g) q).trans
    (characterFormsEquiv J g hunit b q).symm

theorem characterCoefficientEquiv_coordinates
    (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J,
      IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (b : Module.Basis σ ℤ (σ → ℤ)) (q : Nat)
    (z : (Localization.Away g) ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (σ → ℤ)))) :
    characterFormsEquiv J g hunit b q
      (characterCoefficientEquiv J g hunit b q z) =
      characterSourceCoordinates R (Localization.Away g) q z :=
  (characterFormsEquiv J g hunit b q).apply_symm_apply _

/-- The isomorphism sends each decomposable character generator to the specified
character logarithmic wedge, with both coefficient scalars retained. -/
theorem characterCoefficientEquiv_tmul_tmul_ιMulti
    (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J,
      IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (b : Module.Basis σ ℤ (σ → ℤ)) (q : Nat)
    (a : Localization.Away g) (r : R) (u : Fin q → (σ → ℤ)) :
    characterCoefficientEquiv J g hunit b q
      (a ⊗ₜ[R] (r ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u)) =
      (a * algebraMap R (Localization.Away g) r) •
        exteriorPower.ιMulti (Localization.Away g) q
          (fun i => characterLog J g b (u i)) := by
  apply (characterFormsEquiv J g hunit b q).injective
  rw [characterCoefficientEquiv_coordinates, map_smul]
  apply Finsupp.ext
  intro S
  rw [characterSourceCoordinates_tmul_tmul_apply]
  change _ =
    (a * algebraMap R (Localization.Away g) r) *
      ((characterBasis J g hunit b).exteriorPower q).repr
        (exteriorPower.ιMulti (Localization.Away g) q
          (fun i => characterLog J g b (u i))) S
  congr 1
  simp only [exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, Module.Basis.coord_apply,
    characterBasis_repr_characterLog, eq_intCast]
  exact (Int.castRingHom (Localization.Away g)).map_det _

theorem characterCoefficientEquiv_basis_coordinates
    (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J,
      IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (b : Module.Basis σ ℤ (σ → ℤ)) (q : Nat)
    (a : Localization.Away g) (r : R) (S : Set.powersetCard σ q) :
    characterFormsEquiv J g hunit b q
      (characterCoefficientEquiv J g hunit b q
        (a ⊗ₜ[R] (r ⊗ₜ[ℤ] ((Pi.basisFun ℤ σ).exteriorPower q S)))) =
      Finsupp.single S (a * algebraMap R (Localization.Away g) r) := by
  rw [characterCoefficientEquiv_coordinates]
  exact characterSourceCoordinates_basis R (Localization.Away g) q a r S

theorem characterCoefficientEquiv_one_basis_coordinates
    (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J,
      IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (b : Module.Basis σ ℤ (σ → ℤ)) (q : Nat)
    (S : Set.powersetCard σ q) :
    characterFormsEquiv J g hunit b q
      (characterCoefficientEquiv J g hunit b q
        ((1 : Localization.Away g) ⊗ₜ[R]
          ((1 : R) ⊗ₜ[ℤ] ((Pi.basisFun ℤ σ).exteriorPower q S)))) =
      Finsupp.single S 1 := by
  simpa only [map_one, mul_one] using
    characterCoefficientEquiv_basis_coordinates J g hunit b q 1 1 S

section GeneralBasis

variable {N : Type} [AddCommGroup N] [Module A N]

def characterBasisCombination (c : Module.Basis σ A N) (u : σ → ℤ) : N :=
  ∑ i, (u i : A) • c i

theorem characterBasisCombination_repr
    (c : Module.Basis σ A N) (u : σ → ℤ) (i : σ) :
    c.repr (characterBasisCombination c u) i = (u i : A) := by
  simp [characterBasisCombination, Finsupp.single_apply]

def characterBasisExteriorEquiv
    (R : Type) [CommRing R] [Algebra R A]
    (c : Module.Basis σ A N) (q : Nat) :
    A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (σ → ℤ))) ≃ₗ[A] (⋀[A]^q N) :=
  (characterSourceCoordinates R A q).trans (c.exteriorPower q).repr.symm

theorem characterBasisExteriorEquiv_coordinates
    (R : Type) [CommRing R] [Algebra R A]
    (c : Module.Basis σ A N) (q : Nat)
    (z : A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (σ → ℤ)))) :
    (c.exteriorPower q).repr (characterBasisExteriorEquiv R c q z) =
      characterSourceCoordinates R A q z :=
  (c.exteriorPower q).repr.apply_symm_apply _

theorem characterBasisExteriorEquiv_tmul_tmul_ιMulti
    (R : Type) [CommRing R] [Algebra R A]
    (c : Module.Basis σ A N) (q : Nat)
    (a : A) (r : R) (u : Fin q → σ → ℤ) :
    characterBasisExteriorEquiv R c q
      (a ⊗ₜ[R] (r ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u)) =
      (a * algebraMap R A r) • exteriorPower.ιMulti A q
        (fun i => characterBasisCombination c (u i)) := by
  apply (c.exteriorPower q).repr.injective
  rw [characterBasisExteriorEquiv_coordinates, map_smul]
  apply Finsupp.ext
  intro S
  rw [characterSourceCoordinates_tmul_tmul_apply]
  change (a * algebraMap R A r) * algebraMap ℤ A
      (((Pi.basisFun ℤ σ).exteriorPower q).repr (exteriorPower.ιMulti ℤ q u) S) =
    (a * algebraMap R A r) * (c.exteriorPower q).repr
      (exteriorPower.ιMulti A q (fun i => characterBasisCombination c (u i))) S
  congr 1
  simp only [exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, Module.Basis.coord_apply,
    characterBasisCombination_repr]
  change algebraMap ℤ A
      (Matrix.of (fun i j : Fin q =>
        u i (Set.powersetCard.ofFinEmbEquiv.symm S j))).det =
    (Matrix.of (fun i j : Fin q =>
      algebraMap ℤ A (u i (Set.powersetCard.ofFinEmbEquiv.symm S j)))).det
  exact (algebraMap ℤ A).map_det _

end GeneralBasis

def characterPolynomialCoordinateBasis :
    Module.Basis σ (MvPolynomial σ R)
      (LogCotangent R (MvPolynomial σ R) (fun i : σ => X i)) :=
  logBasis (fun i : σ => (X i : MvPolynomial σ R))
    (KaehlerDifferential.mvPolynomialBasis R σ) (Function.Embedding.refl σ) X
    (fun i => KaehlerDifferential.mvPolynomialBasis_apply R σ i) (fun _ => rfl)

theorem characterPolynomialCoordinateBasis_apply (i : σ) :
    characterPolynomialCoordinateBasis (R := R) i =
      LogCotangent.dlog R (MvPolynomial σ R) (fun i : σ => X i) i :=
  logBasis_boundary _ _ _ _ _ _ i

def characterPolynomialBasis (b : Module.Basis σ ℤ (σ → ℤ)) :
    Module.Basis σ (MvPolynomial σ R)
      (LogCotangent R (MvPolynomial σ R) (fun i : σ => X i)) :=
  characterChange characterPolynomialCoordinateBasis b

def characterPolynomialLog (b : Module.Basis σ ℤ (σ → ℤ)) (u : σ → ℤ) :
    LogCotangent R (MvPolynomial σ R) (fun i : σ => X i) :=
  ∑ i, dotProduct u (b i) •
    LogCotangent.dlog R (MvPolynomial σ R) (fun i : σ => X i) i

private theorem characterBasisCombination_change
    {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
    (c : Module.Basis σ A N) (b : Module.Basis σ ℤ (σ → ℤ)) (u : σ → ℤ) :
    characterBasisCombination (characterChange c b) u =
      ∑ j, ((dotProduct u (b j) : ℤ) : A) • c j := by
  -- Annotate the integer dot product before casting, so expected types cannot change its ring.
  unfold characterBasisCombination
  have hrow (i : σ) :
      (u i : A) • characterChange c b i =
        ∑ j, ((u i : A) * (b j i : A)) • c j := by
    rw [characterChange_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact smul_smul (u i : A) (b j i : A) (c j)
  calc
    _ = ∑ i, ∑ j, ((u i : A) * (b j i : A)) • c j :=
      Finset.sum_congr rfl (fun i _ => hrow i)
    _ = ∑ j, ∑ i, ((u i : A) * (b j i : A)) • c j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_smul]
      congr 1
      simp only [dotProduct, Int.cast_sum, Int.cast_mul]

theorem characterPolynomialBasisCombination
    (b : Module.Basis σ ℤ (σ → ℤ)) (u : σ → ℤ) :
    characterBasisCombination (characterPolynomialBasis (R := R) b) u =
      characterPolynomialLog b u := by
  -- Unchecked: only the polynomial basis abbreviation is unfolded here.
  have h := characterBasisCombination_change
    (characterPolynomialCoordinateBasis (R := R)) b u
  refine h.trans ?_
  change (∑ j, ((dotProduct u (b j) : ℤ) : MvPolynomial σ R) •
    characterPolynomialCoordinateBasis (R := R) j) =
      ∑ j, dotProduct u (b j) •
        LogCotangent.dlog R (MvPolynomial σ R) (fun i : σ => X i) j
  apply Finset.sum_congr rfl
  intro j hj
  rw [characterPolynomialCoordinateBasis_apply]
  exact Int.cast_smul_eq_zsmul (MvPolynomial σ R) (dotProduct u (b j)) _

def characterPolynomialCoefficientEquiv
    (b : Module.Basis σ ℤ (σ → ℤ)) (q : Nat) :
    (MvPolynomial σ R) ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (σ → ℤ))) ≃ₗ[MvPolynomial σ R]
      LogForms R (MvPolynomial σ R) (fun i : σ => X i) q :=
  characterBasisExteriorEquiv R (characterPolynomialBasis b) q

theorem characterPolynomialCoefficientEquiv_tmul_tmul_ιMulti
    (b : Module.Basis σ ℤ (σ → ℤ)) (q : Nat)
    (a : MvPolynomial σ R) (r : R) (u : Fin q → σ → ℤ) :
    characterPolynomialCoefficientEquiv b q
      (a ⊗ₜ[R] (r ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u)) =
      (a * algebraMap R (MvPolynomial σ R) r) •
        exteriorPower.ιMulti (MvPolynomial σ R) q
          (fun i => characterPolynomialLog b (u i)) := by
  change characterBasisExteriorEquiv R (characterPolynomialBasis b) q _ = _
  rw [characterBasisExteriorEquiv_tmul_tmul_ιMulti]
  simp only [characterPolynomialBasisCombination]

theorem characterPolynomialCoefficientEquiv_basis_coordinates
    (b : Module.Basis σ ℤ (σ → ℤ)) (q : Nat)
    (a : MvPolynomial σ R) (r : R) (S : Set.powersetCard σ q) :
    ((characterPolynomialBasis (R := R) b).exteriorPower q).repr
      (characterPolynomialCoefficientEquiv b q
        (a ⊗ₜ[R] (r ⊗ₜ[ℤ] ((Pi.basisFun ℤ σ).exteriorPower q S)))) =
      Finsupp.single S (a * algebraMap R (MvPolynomial σ R) r) := by
  change ((characterPolynomialBasis (R := R) b).exteriorPower q).repr
    (characterBasisExteriorEquiv R (characterPolynomialBasis b) q _) = _
  rw [characterBasisExteriorEquiv_coordinates]
  exact characterSourceCoordinates_basis R (MvPolynomial σ R) q a r S

end

end Projective.ToricChart


/- ===== Response source block 03: intrinsic_unit_claim.txt ===== -/

/-
Static source claim for the original allocated ToricLogSheaf.lean context.
This text has not been elaborated or kernel checked in this session.
It adds intrinsic signed-unit identities; it does not define a global character map.
The generic block depends only on the original four imports.
-/

namespace Projective.GeometricCohomology

open CategoryTheory AlgebraicGeometry Opposite
open scoped BigOperators

noncomputable section

universe v

private local instance characterUnitSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R))
  (B : LabelledCartierBoundary.{0, v} X)

/-- Ordinary logarithmic differentiation of units, valued in the actual intrinsic
cotangent sheaf.  Multiplicative notation on the target packages additivity. -/
def logCotangentUnitDlogHom (U : X.Opensᵒᵖ) :
    (X.presheaf.obj U)ˣ →*
      Multiplicative ((logCotangentSheaf pX B).val.obj U) where
  toFun u := Multiplicative.ofAdd
    ((↑u⁻¹ : X.presheaf.obj U) • logCotangentD pX B U (u : X.presheaf.obj U))
  map_one' := by
    change (↑(1 : (X.presheaf.obj U)ˣ)⁻¹ : X.presheaf.obj U) •
      (logCotangentDerivation pX B).ordinary.d
        (1 : X.presheaf.obj U) = 0
    simp only [inv_one, Units.val_one, one_smul,
      PresheafOfModulesOfCommRing.Derivation.d_one]
  map_mul' u z := by
    change (↑(u * z)⁻¹ : X.presheaf.obj U) •
        (logCotangentDerivation pX B).ordinary.d
          ((u * z : (X.presheaf.obj U)ˣ) : X.presheaf.obj U) =
      (↑u⁻¹ : X.presheaf.obj U) •
          (logCotangentDerivation pX B).ordinary.d (u : X.presheaf.obj U) +
        (↑z⁻¹ : X.presheaf.obj U) •
          (logCotangentDerivation pX B).ordinary.d (z : X.presheaf.obj U)
    have h1 : (↑(u * z)⁻¹ : X.presheaf.obj U) * ↑u = ↑z⁻¹ := by
      change ((↑z⁻¹ : X.presheaf.obj U) * ↑u⁻¹) * ↑u = ↑z⁻¹
      rw [mul_assoc, Units.inv_mul, mul_one]
    have h2 : (↑(u * z)⁻¹ : X.presheaf.obj U) * ↑z = ↑u⁻¹ := by
      change ((↑z⁻¹ : X.presheaf.obj U) * ↑u⁻¹) * ↑z = ↑u⁻¹
      calc
        _ = (↑u⁻¹ : X.presheaf.obj U) * (↑z⁻¹ * ↑z) := by ring
        _ = _ := by simp
    simp only [Units.val_mul,
      (logCotangentDerivation pX B).ordinary.d_mul,
      smul_add, smul_smul, h1, h2, add_comm]

theorem logCotangentUnitDlog_zpow (U : X.Opensᵒᵖ)
    (u : (X.presheaf.obj U)ˣ) (n : ℤ) :
    (↑(u ^ n)⁻¹ : X.presheaf.obj U) •
        logCotangentD pX B U (↑(u ^ n) : X.presheaf.obj U) =
      n • ((↑u⁻¹ : X.presheaf.obj U) •
        logCotangentD pX B U (u : X.presheaf.obj U)) := by
  exact congrArg Multiplicative.toAdd
    (map_zpow (logCotangentUnitDlogHom pX B U) u n)

/-- The signed product rule is valid over every coefficient characteristic. -/
theorem logCotangentUnitDlog_signedProduct
    {I : Type*} [Fintype I] (U : X.Opensᵒᵖ)
    (w : I → (X.presheaf.obj U)ˣ) (e : I → ℤ) :
    (↑(∏ i, w i ^ e i)⁻¹ : X.presheaf.obj U) •
        logCotangentD pX B U (↑(∏ i, w i ^ e i) : X.presheaf.obj U) =
      ∑ i, e i • ((↑(w i)⁻¹ : X.presheaf.obj U) •
        logCotangentD pX B U (w i : X.presheaf.obj U)) := by
  classical
  have h (t : Finset I) :
      (↑(∏ i ∈ t, w i ^ e i)⁻¹ : X.presheaf.obj U) •
          logCotangentD pX B U (↑(∏ i ∈ t, w i ^ e i) : X.presheaf.obj U) =
        ∑ i ∈ t, e i • ((↑(w i)⁻¹ : X.presheaf.obj U) •
          logCotangentD pX B U (w i : X.presheaf.obj U)) := by
    induction t using Finset.induction_on with
    | empty =>
        have h0 := congrArg Multiplicative.toAdd
          (logCotangentUnitDlogHom pX B U).map_one
        change (↑(1 : (X.presheaf.obj U)ˣ)⁻¹ : X.presheaf.obj U) •
          logCotangentD pX B U (1 : X.presheaf.obj U) = 0 at h0
        simpa only [Finset.prod_empty, Finset.sum_empty, Units.val_one] using h0
    | @insert i t hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi]
        have hm := congrArg Multiplicative.toAdd
          ((logCotangentUnitDlogHom pX B U).map_mul
            (w i ^ e i) (∏ j ∈ t, w j ^ e j))
        change (↑((w i ^ e i) * ∏ j ∈ t, w j ^ e j)⁻¹ : X.presheaf.obj U) •
            logCotangentD pX B U
              (↑((w i ^ e i) * ∏ j ∈ t, w j ^ e j) : X.presheaf.obj U) =
          (↑(w i ^ e i)⁻¹ : X.presheaf.obj U) •
              logCotangentD pX B U (↑(w i ^ e i) : X.presheaf.obj U) +
            (↑(∏ j ∈ t, w j ^ e j)⁻¹ : X.presheaf.obj U) •
              logCotangentD pX B U (↑(∏ j ∈ t, w j ^ e j) : X.presheaf.obj U) at hm
        rw [hm, logCotangentUnitDlog_zpow, ih]
  exact h Finset.univ

/-- The actual intrinsic frame relation gives the full signed unit correction. -/
theorem logCotangentDlog_weighted_unitChange
    {I : Type*} [Fintype I] (U : X.Opensᵒᵖ)
    (t g : I → LogFrame B U.unop)
    (w : I → (X.presheaf.obj U)ˣ)
    (hl : ∀ i, (g i).label = (t i).label)
    (hv : ∀ i, (g i).value = (w i : X.presheaf.obj U) * (t i).value)
    (e : I → ℤ) :
    (∑ i, e i • logCotangentDlog pX B U (t i)) =
      (∑ i, e i • logCotangentDlog pX B U (g i)) -
        (↑(∏ i, w i ^ e i)⁻¹ : X.presheaf.obj U) •
          logCotangentD pX B U (↑(∏ i, w i ^ e i) : X.presheaf.obj U) := by
  have hg (i : I) : logCotangentDlog pX B U (g i) =
      logCotangentDlog pX B U (t i) +
        (↑(w i)⁻¹ : X.presheaf.obj U) •
          logCotangentD pX B U (w i : X.presheaf.obj U) :=
    (logCotangentDerivation pX B).unitChange U (g i) (t i)
      (hl i) (w i) (hv i)
  rw [logCotangentUnitDlog_signedProduct]
  simp only [hg, smul_add, Finset.sum_add_distrib, add_sub_cancel_right]

/-- The signed intrinsic frame correction also holds for every exterior degree. -/
theorem omegaLog_weighted_unitChange
    {I : Type*} [Fintype I] (U : X.Opensᵒᵖ)
    (t g : I → LogFrame B U.unop)
    (w : I → (X.presheaf.obj U)ˣ)
    (hl : ∀ i, (g i).label = (t i).label)
    (hv : ∀ i, (g i).value = (w i : X.presheaf.obj U) * (t i).value)
    (q : Nat) (e : Fin q → I → ℤ) :
    sheafExteriorSection (logCotangentSheaf pX B) q U
        (fun k => ∑ i, e k i • logCotangentDlog pX B U (t i)) =
      sheafExteriorSection (logCotangentSheaf pX B) q U
        (fun k => (∑ i, e k i • logCotangentDlog pX B U (g i)) -
          (↑(∏ i, w i ^ e k i)⁻¹ : X.presheaf.obj U) •
            logCotangentD pX B U (↑(∏ i, w i ^ e k i) : X.presheaf.obj U)) := by
  congr 1
  funext k
  exact logCotangentDlog_weighted_unitChange pX B U t g w hl hv (e k)

end

end Projective.GeometricCohomology


/- ===== Response source block 04: intrinsic_affine_transport_claim.txt ===== -/

/-
STATIC CODE CLAIM. Not compiled or kernel checked in this session.
Intended as additions to the original owned ToricLogSheaf.lean, after its
unchanged prefix. This file does not modify or expose an imported private API.

This is a generic intrinsic affine transport bridge. Its geometric input is
the equality of actual comapped boundary ideals; its algebraic regularity
conditions must still be discharged in a toric specialization. It does not
state or prove characterChartSection_overlap.
-/

namespace Projective.GeometricCohomology

open CategoryTheory AlgebraicGeometry Opposite
open Projective.CommonResidue

noncomputable section

universe v w

private local instance toricTransportSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

private theorem toricSpecMap_over
    {R A V : Type} [CommRing R] [CommRing A] [CommRing V]
    [Algebra R A] [Algebra R V] (ψ : A →ₐ[R] V) :
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap R V)) := by
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact ψ.commutes r

private theorem toricSpecMap_top
    {A V : Type} [CommRing A] [CommRing V] (ψ : A →+* V) (a : A) :
    (Spec.map (CommRingCat.ofHom ψ)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) =
      (Scheme.ΓSpecIso (CommRingCat.of V)).inv (ψ a) := by
  exact (congrArg (fun k => k a)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ))).symm

section AffineCotangentTransport

variable (R A V : Type) [CommRing R] [CommRing A] [CommRing V]
  [Algebra R A] [Algebra R V]
  (B : LabelledCartierBoundary.{0, v} (Spec (CommRingCat.of A)))
  (C : LabelledCartierBoundary.{0, w} (Spec (CommRingCat.of V)))
  (ψ : A →ₐ[R] V) (k : B.J → C.J)
  (hC : ∀ j, (C.component (k j)).val =
    (B.component j).val.comap (Spec.map (CommRingCat.ofHom ψ.toRingHom)))
  (y : Fin (Nat.card B.J) → A)
  (z : Fin (Nat.card C.J) → V)
  (hy : ∀ j, (B.component ((Finite.equivFin B.J).symm j)).val.ideal
    ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y j)})
  (hr : ∀ j, Function.Injective (fun a => y j * a))
  (hz : ∀ j, (C.component ((Finite.equivFin C.J).symm j)).val.ideal
    ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of V)).inv (z j)})
  (hs : ∀ j, Function.Injective (fun a => z j * a))

local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pV" => Spec.map (CommRingCat.ofHom (algebraMap R V))
local notation "jψ" => Spec.map (CommRingCat.ofHom ψ.toRingHom)

/-- The actual intrinsic pullback, transported through the two affine
presentations on global sections. No algebraic pullback map is used to define it. -/
def intrinsicAffineCotangentTransport :
    LogCotangent R A y →ₛₗ[ψ.toRingHom] LogCotangent R V z where
  toFun m := logCotangentAffineSections R V C z hz hs
    ((logCotangentPushforwardTo pA B jψ pV (toricSpecMap_over ψ) C k hC).val.app
      (op ⊤) ((logCotangentAffineSections R A B y hy hr).symm m))
  map_add' m n := by simp only [map_add]
  map_smul' a m := by
    rw [map_smul]
    change logCotangentAffineSections R V C z hz hs
      ((logCotangentPushforwardTo pA B jψ pV (toricSpecMap_over ψ) C k hC).val.app
        (op ⊤) ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
          (show (logCotangentSheaf pA B).val.obj (op ⊤) from
            (logCotangentAffineSections R A B y hy hr).symm m))) = _
    rw [map_smul]
    change logCotangentAffineSections R V C z hz hs
      ((jψ).appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) •
        (show (logCotangentSheaf pV C).val.obj (op ⊤) from
          (logCotangentPushforwardTo pA B jψ pV (toricSpecMap_over ψ) C k hC).val.app
            (op ⊤) ((logCotangentAffineSections R A B y hy hr).symm m))) = _
    rw [toricSpecMap_top]
    exact (logCotangentAffineSections R V C z hz hs).map_smul (ψ a) _

/-- The ordinary differential formula is inherited from the intrinsic sheaf map. -/
theorem intrinsicAffineCotangentTransport_d (a : A) :
    intrinsicAffineCotangentTransport R A V B C ψ k hC y z hy hr hz hs
        (LogCotangent.d R A y a) = LogCotangent.d R V z (ψ a) := by
  have ha : (logCotangentAffineSections R A B y hy hr).symm
      (LogCotangent.d R A y a) =
    logCotangentD pA B (op ⊤) ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) := by
    apply (logCotangentAffineSections R A B y hy hr).injective
    rw [LinearEquiv.apply_symm_apply, logCotangentAffineSections_d]
  change logCotangentAffineSections R V C z hz hs
    ((logCotangentPushforwardTo pA B jψ pV (toricSpecMap_over ψ) C k hC).val.app
      (op ⊤) ((logCotangentAffineSections R A B y hy hr).symm _)) = _
  rw [ha, logCotangentPushforwardTo_d]
  change logCotangentAffineSections R V C z hz hs
    (logCotangentD pV C (op ⊤)
      ((jψ).appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a))) = _
  rw [toricSpecMap_top, logCotangentAffineSections_d]
  rfl

private theorem logCotangent_semilinear_ext_d
    {R A V : Type} [CommRing R] [CommRing A] [CommRing V]
    [Algebra R A] [Algebra R V] {I J : Type*}
    (y : I → A) (z : J → V) (ψ : A →ₐ[R] V)
    (L K : LogCotangent R A y →ₛₗ[ψ.toRingHom] LogCotangent R V z)
    (hd : ∀ a, L (LogCotangent.d R A y a) = K (LogCotangent.d R A y a))
    (hl : ∀ a, L (LogCotangent.dlog R A y a) = K (LogCotangent.dlog R A y a)) :
    L = K := by
  letI : Module A (LogCotangent R V z) := Module.compHom _ ψ.toRingHom
  letI : IsScalarTower R A (LogCotangent R V z) :=
    IsScalarTower.of_algebraMap_smul (fun r m => by
      change ψ (algebraMap R A r) • m = r • m
      rw [ψ.commutes, algebraMap_smul])
  let L' : LogCotangent R A y →ₗ[A] LogCotangent R V z :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := L.map_smulₛₗ }
  let K' : LogCotangent R A y →ₗ[A] LogCotangent R V z :=
    { toFun := K
      map_add' := K.map_add
      map_smul' := K.map_smulₛₗ }
  have h : L' = K' := LogCotangent.linearMap_ext_d L' K' hd hl
  exact DFunLike.ext _ _ (fun m => LinearMap.congr_fun h m)

/-- The transported intrinsic cotangent pullback is the algebraic logarithmic
pullback. Boundary regularity is used only to identify the two symbols from
their shared intrinsic equation. -/
theorem intrinsicAffineCotangentTransport_eq_logCotangentPullback
    (hb : ∀ i, IsBoundaryMultiple z (ψ (y i)))
    (hreg : ∀ i, IsSMulRegular (LogCotangent R V z) (z i))
    (m : LogCotangent R A y) :
    intrinsicAffineCotangentTransport R A V B C ψ k hC y z hy hr hz hs m =
      CommonResidue.logCotangentPullback y z ψ hb m := by
  let L := intrinsicAffineCotangentTransport R A V B C ψ k hC y z hy hr hz hs
  let K : LogCotangent R A y →ₛₗ[ψ.toRingHom] LogCotangent R V z :=
    { toFun := CommonResidue.logCotangentPullback y z ψ hb
      map_add' := (CommonResidue.logCotangentPullback y z ψ hb).map_add
      map_smul' := logCotangentPullback_smul y z ψ hb }
  have he : L = K := by
    apply logCotangent_semilinear_ext_d y z ψ
    · intro a
      exact (intrinsicAffineCotangentTransport_d R A V B C ψ k hC y z hy hr hz hs a).trans
        (logCotangentPullback_d y z ψ hb a).symm
    · intro i
      apply isSMulRegular_boundaryMultiple z hreg (ψ (y i)) (hb i)
      change ψ.toRingHom (y i) • L (LogCotangent.dlog R A y i) =
        ψ.toRingHom (y i) • K (LogCotangent.dlog R A y i)
      calc
        ψ.toRingHom (y i) • L (LogCotangent.dlog R A y i) =
            L (y i • LogCotangent.dlog R A y i) :=
          (L.map_smulₛₗ (y i) (LogCotangent.dlog R A y i)).symm
        _ = L (LogCotangent.d R A y (y i)) :=
          congrArg L (LogCotangent.relation R A y i)
        _ = K (LogCotangent.d R A y (y i)) :=
          (intrinsicAffineCotangentTransport_d R A V B C ψ k hC y z hy hr hz hs
            (y i)).trans (logCotangentPullback_d y z ψ hb (y i)).symm
        _ = K (y i • LogCotangent.dlog R A y i) :=
          congrArg K (LogCotangent.relation R A y i).symm
        _ = ψ.toRingHom (y i) • K (LogCotangent.dlog R A y i) :=
          K.map_smulₛₗ (y i) (LogCotangent.dlog R A y i)
  exact LinearMap.congr_fun he m

/-- The actual all-degree intrinsic pushforward on affine global sections. -/
def intrinsicAffineFormsTransport (q : Nat) :
    LogForms R A y q →ₛₗ[ψ.toRingHom] LogForms R V z q where
  toFun m := omegaLogAffineSections R V C z hz hs q
    ((omegaLogPushforwardTo pA B jψ pV (toricSpecMap_over ψ) C k hC q).val.app
      (op ⊤) ((omegaLogAffineSections R A B y hy hr q).symm m))
  map_add' m n := by simp only [map_add]
  map_smul' a m := by
    rw [map_smul]
    change omegaLogAffineSections R V C z hz hs q
      ((omegaLogPushforwardTo pA B jψ pV (toricSpecMap_over ψ) C k hC q).val.app
        (op ⊤) ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
          (show (omegaLog pA B q).val.obj (op ⊤) from
            (omegaLogAffineSections R A B y hy hr q).symm m))) = _
    rw [map_smul]
    change omegaLogAffineSections R V C z hz hs q
      ((jψ).appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) •
        (show (omegaLog pV C q).val.obj (op ⊤) from
          (omegaLogPushforwardTo pA B jψ pV (toricSpecMap_over ψ) C k hC q).val.app
            (op ⊤) ((omegaLogAffineSections R A B y hy hr q).symm m))) = _
    rw [toricSpecMap_top]
    exact (omegaLogAffineSections R V C z hz hs q).map_smul (ψ a) _

end AffineCotangentTransport

section AffineExteriorSections

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
  (B : LabelledCartierBoundary.{0, v} (Spec (CommRingCat.of A)))
  (y : Fin (Nat.card B.J) → A)
  (hy : ∀ j, (B.component ((Finite.equivFin B.J).symm j)).val.ideal
    ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y j)})
  (hr : ∀ j, Function.Injective (fun a => y j * a))

local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))

/-- The accepted affine presentation identifies an exterior product of actual
sections with the exterior product of their cotangent coordinates. -/
theorem omegaLogAffineSections_ιMulti (q : Nat)
    (m : Fin q → LogCotangent R A y) :
    omegaLogAffineSections R A B y hy hr q
      (sheafExteriorSection (logCotangentSheaf pA B) q (op ⊤)
        (fun i => (logCotangentAffineSections R A B y hy hr).symm (m i))) =
      exteriorPower.ιMulti A q m := by
  change (tilde.isoTop (R := CommRingCat.of A)
    (ModuleCat.of A (LogForms R A y q))).inv
      ((omegaLog_affine R A B y hy hr q).hom.val.app (op ⊤)
        (sheafExteriorSection (logCotangentSheaf pA B) q (op ⊤)
          (fun i => (logCotangentAffineIso R A B y hy hr).inv.val.app (op ⊤)
            (tilde.toOpen (R := CommRingCat.of A)
              (ModuleCat.of A (LogCotangent R A y)) ⊤ (m i))))) = _
  rw [omegaLog_affine_generator]
  exact (tilde.isoTop (R := CommRingCat.of A)
    (ModuleCat.of A (LogForms R A y q))).toLinearEquiv.symm_apply_apply _

theorem omegaLogAffineSections_symm_ιMulti (q : Nat)
    (m : Fin q → LogCotangent R A y) :
    (omegaLogAffineSections R A B y hy hr q).symm (exteriorPower.ιMulti A q m) =
      sheafExteriorSection (logCotangentSheaf pA B) q (op ⊤)
        (fun i => (logCotangentAffineSections R A B y hy hr).symm (m i)) := by
  apply (omegaLogAffineSections R A B y hy hr q).injective
  rw [LinearEquiv.apply_symm_apply, omegaLogAffineSections_ιMulti]

theorem omegaLogAffineSections_section (q : Nat)
    (m : Fin q → (logCotangentSheaf pA B).val.obj (op ⊤)) :
    omegaLogAffineSections R A B y hy hr q
        (sheafExteriorSection (logCotangentSheaf pA B) q (op ⊤) m) =
      exteriorPower.ιMulti A q
        (fun i => logCotangentAffineSections R A B y hy hr (m i)) := by
  simpa only [LinearEquiv.symm_apply_apply] using
    omegaLogAffineSections_ιMulti R A B y hy hr q
      (fun i => logCotangentAffineSections R A B y hy hr (m i))

end AffineExteriorSections

section AffineExteriorTransport

variable (R A V : Type) [CommRing R] [CommRing A] [CommRing V]
  [Algebra R A] [Algebra R V]
  (B : LabelledCartierBoundary.{0, v} (Spec (CommRingCat.of A)))
  (C : LabelledCartierBoundary.{0, w} (Spec (CommRingCat.of V)))
  (ψ : A →ₐ[R] V) (k : B.J → C.J)
  (hC : ∀ j, (C.component (k j)).val =
    (B.component j).val.comap (Spec.map (CommRingCat.ofHom ψ.toRingHom)))
  (y : Fin (Nat.card B.J) → A)
  (z : Fin (Nat.card C.J) → V)
  (hy : ∀ j, (B.component ((Finite.equivFin B.J).symm j)).val.ideal
    ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y j)})
  (hr : ∀ j, Function.Injective (fun a => y j * a))
  (hz : ∀ j, (C.component ((Finite.equivFin C.J).symm j)).val.ideal
    ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of V)).inv (z j)})
  (hs : ∀ j, Function.Injective (fun a => z j * a))

local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pV" => Spec.map (CommRingCat.ofHom (algebraMap R V))
local notation "jψ" => Spec.map (CommRingCat.ofHom ψ.toRingHom)

theorem intrinsicAffineFormsTransport_ιMulti (q : Nat)
    (m : Fin q → LogCotangent R A y) :
    intrinsicAffineFormsTransport R A V B C ψ k hC y z hy hr hz hs q
        (exteriorPower.ιMulti A q m) =
      exteriorPower.ιMulti V q
        (fun i => intrinsicAffineCotangentTransport R A V B C ψ k hC y z hy hr hz hs
          (m i)) := by
  change omegaLogAffineSections R V C z hz hs q
    ((omegaLogPushforwardTo pA B jψ pV (toricSpecMap_over ψ) C k hC q).val.app
      (op ⊤) ((omegaLogAffineSections R A B y hy hr q).symm _)) = _
  rw [omegaLogAffineSections_symm_ιMulti]
  change omegaLogAffineSections R V C z hz hs q
    ((sheafExteriorPushforward jψ
      (logCotangentPushforwardTo pA B jψ pV (toricSpecMap_over ψ) C k hC) q).val.app
        (op ⊤) _) = _
  rw [sheafExteriorPushforward_section]
  exact omegaLogAffineSections_section R V C z hz hs q _

/-- The full intrinsic exterior pullback is the algebraic logarithmic pullback,
in every degree, once both are expressed in the accepted affine presentations. -/
theorem intrinsicAffineFormsTransport_eq_logPullback
    (hb : ∀ i, IsBoundaryMultiple z (ψ (y i)))
    (hreg : ∀ i, IsSMulRegular (LogCotangent R V z) (z i))
    (q : Nat) (m : LogForms R A y q) :
    intrinsicAffineFormsTransport R A V B C ψ k hC y z hy hr hz hs q m =
      logPullback y z ψ hb q m := by
  letI : Module A (LogForms R V z q) := Module.compHom _ ψ.toRingHom
  let L : LogForms R A y q →ₗ[A] LogForms R V z q :=
    { toFun := intrinsicAffineFormsTransport R A V B C ψ k hC y z hy hr hz hs q
      map_add' := (intrinsicAffineFormsTransport R A V B C ψ k hC y z hy hr hz hs q).map_add
      map_smul' := (intrinsicAffineFormsTransport R A V B C ψ k hC y z hy hr hz hs q).map_smulₛₗ }
  let K : LogForms R A y q →ₗ[A] LogForms R V z q :=
    { toFun := logPullback y z ψ hb q
      map_add' := (logPullback y z ψ hb q).map_add
      map_smul' := logPullback_smul y z ψ hb q }
  have h : L = K := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro a
    change intrinsicAffineFormsTransport R A V B C ψ k hC y z hy hr hz hs q
      (exteriorPower.ιMulti A q a) = logPullback y z ψ hb q (exteriorPower.ιMulti A q a)
    rw [intrinsicAffineFormsTransport_ιMulti, logPullback_ιMulti]
    congr 1
    funext i
    exact intrinsicAffineCotangentTransport_eq_logCotangentPullback
      R A V B C ψ k hC y z hy hr hz hs hb hreg (a i)
  exact LinearMap.congr_fun h m

end AffineExteriorTransport

end

end Projective.GeometricCohomology


/- ===== Response source block 05: overlap_open_claim.txt ===== -/

/- Static, uncompiled source addition in the same original ToricLogSheaf.lean
context as the corrected characterChartOpen definition. -/

namespace Projective.ToricChart.SmoothFan

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → Int)} (F : SmoothFan f)

theorem characterOverlap_range (c d : F.Cone) :
    Set.range (F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c) =
      Set.range (F.schemeGlueData.ι c) ∩ Set.range (F.schemeGlueData.ι d) := by
  exact Projective.ToricLogOverlapRange.range_overlap
    (F.schemeGlueData.ι c) (F.schemeGlueData.ι d)
    (F.schemeOverlapIso c d) (F.schemeGlueData.f c d)
    (F.schemeOverlapIso_fst c d)

theorem characterOverlapOpen_eq (c d : F.Cone) :
    (F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c) ''ᵁ
        (⊤ : (F.schemeGlueData.V (c, d)).Opens) =
      (F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1 := by
  ext x
  constructor
  · rintro ⟨z, _, hzx⟩
    have hx : x ∈ Set.range (F.schemeGlueData.ι c) ∩
        Set.range (F.schemeGlueData.ι d) := by
      rw [← F.characterOverlap_range c d]
      exact ⟨z, hzx⟩
    obtain ⟨⟨zc, hzc⟩, ⟨zd, hzd⟩⟩ := hx
    exact ⟨⟨zc, trivial, hzc⟩, ⟨zd, trivial, hzd⟩⟩
  · rintro ⟨⟨zc, _, hzc⟩, ⟨zd, _, hzd⟩⟩
    have hx : x ∈ Set.range (F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c) := by
      rw [F.characterOverlap_range c d]
      exact ⟨⟨zc, hzc⟩, ⟨zd, hzd⟩⟩
    obtain ⟨z, hzx⟩ := hx
    exact ⟨z, trivial, hzx⟩

theorem characterOverlap_preimage_chart (c d : F.Cone) :
    (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      (F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c) ⁻¹ᵁ
        (F.characterChartOpen c).1 := by
  intro z hz
  exact ⟨F.schemeGlueData.f c d z, trivial, rfl⟩

private theorem characterAppLE_image_top
    {Y X : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (h : (⊤ : Y.Opens) ≤ j ⁻¹ᵁ (j ''ᵁ (⊤ : Y.Opens))) :
    j.appLE (j ''ᵁ (⊤ : Y.Opens)) ⊤ h = (j.appIso ⊤).hom := by
  apply (cancel_mono (j.appIso ⊤).inv).1
  rw [Iso.hom_inv_id]
  simpa using j.appLE_appIso_inv h

private theorem characterAppLE_comp_frame
    {X Y Z : Scheme} (i : Y ⟶ X) [IsOpenImmersion i] (k : Z ⟶ Y)
    (a : Γ(Y, ⊤))
    (hcomp : (⊤ : Z.Opens) ≤ (k ≫ i) ⁻¹ᵁ (i ''ᵁ (⊤ : Y.Opens))) :
    (k ≫ i).appLE (i ''ᵁ (⊤ : Y.Opens)) ⊤ hcomp
        ((i.appIso ⊤).inv a) = k.appTop a := by
  have hi : (⊤ : Y.Opens) ≤ i ⁻¹ᵁ (i ''ᵁ (⊤ : Y.Opens)) := by
    intro z hz
    exact ⟨z, trivial, rfl⟩
  have hk : (⊤ : Z.Opens) ≤ k ⁻¹ᵁ (⊤ : Y.Opens) := by
    intro z hz
    trivial
  have hc := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE k i (i ''ᵁ (⊤ : Y.Opens)) ⊤ ⊤ hi hk)
    ((i.appIso ⊤).inv a)
  change k.appLE ⊤ ⊤ hk (i.appLE (i ''ᵁ (⊤ : Y.Opens)) ⊤ hi
      ((i.appIso ⊤).inv a)) =
    (k ≫ i).appLE (i ''ᵁ (⊤ : Y.Opens)) ⊤ hcomp
      ((i.appIso ⊤).inv a) at hc
  have hid : i.appLE (i ''ᵁ (⊤ : Y.Opens)) ⊤ hi
      ((i.appIso ⊤).inv a) = a := by
    rw [characterAppLE_image_top i hi]
    exact ConcreteCategory.congr_hom (Iso.inv_hom_id (i.appIso ⊤)) a
  have hkapp : k.appLE (⊤ : Y.Opens) ⊤ hk = k.appTop := k.appLE_eq_app
  exact hc.symm.trans ((congrArg (fun b => k.appLE ⊤ ⊤ hk b) hid).trans
    (ConcreteCategory.congr_hom hkapp a))

/-- Restricting the actual chart frame along the actual overlap inclusion has
the localized ray equation.  The statement retains every ray label. -/
theorem characterOverlap_appLE_frame (c d : F.Cone) (r : F.Ray) :
    (F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c).appLE
        (F.characterChartOpen c).1 ⊤ (F.characterOverlap_preimage_chart c d)
          (F.characterRayFrame c r).value =
      (Scheme.ΓSpecIso
        (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv
          (algebraMap (MvPolynomial s R)
            (Localization.Away (F.overlapElement c d)) (F.rayEquation c r)) := by
  let i : Spec (CommRingCat.of (MvPolynomial s R)) ⟶ F.schemeGlueData.glued :=
    F.schemeGlueData.ι c
  let k : Spec (CommRingCat.of (Localization.Away (F.overlapElement c d))) ⟶
      Spec (CommRingCat.of (MvPolynomial s R)) := F.schemeGlueData.f c d
  let a : Γ(Spec (CommRingCat.of (MvPolynomial s R)), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv (F.rayEquation c r)
  have hcomp :
      (⊤ : (Spec (CommRingCat.of (Localization.Away (F.overlapElement c d)))).Opens) ≤
      (k ≫ i) ⁻¹ᵁ (i ''ᵁ (⊤ : (Spec (CommRingCat.of (MvPolynomial s R))).Opens)) :=
    F.characterOverlap_preimage_chart c d
  have hframe : (F.characterRayFrame c r).value = (i.appIso ⊤).inv a :=
    F.characterRayFrame_value c r
  have hframe' := congrArg
    (fun v : Γ(F.schemeGlueData.glued,
        i ''ᵁ (⊤ : (Spec (CommRingCat.of (MvPolynomial s R))).Opens)) =>
      (k ≫ i).appLE (i ''ᵁ (⊤ : (Spec (CommRingCat.of (MvPolynomial s R))).Opens))
        ⊤ hcomp v) hframe
  have hnat : k.appTop a =
      (Scheme.ΓSpecIso
        (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv
          (algebraMap (MvPolynomial s R)
            (Localization.Away (F.overlapElement c d)) (F.rayEquation c r)) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap (MvPolynomial s R)
        (Localization.Away (F.overlapElement c d))))) (F.rayEquation c r)).symm
  exact hframe'.trans ((characterAppLE_comp_frame i k a hcomp).trans hnat)

theorem characterOverlap_appLE_coordinate (c d : F.Cone) (i : s) :
    (F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c).appLE
        (F.characterChartOpen c).1 ⊤ (F.characterOverlap_preimage_chart c d)
          (F.characterRayFrame c (F.rayOf c i)).value =
      (Scheme.ΓSpecIso
        (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv
          (F.overlapPoint c d i) := by
  rw [F.characterOverlap_appLE_frame, F.rayEquation_present]

theorem characterOverlap_preimage_otherChart (c d : F.Cone) :
    (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      (F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c) ⁻¹ᵁ
        (F.characterChartOpen d).1 := by
  intro z hz
  refine ⟨(F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c) z, trivial, ?_⟩
  exact congrArg (fun k : F.schemeGlueData.V (c, d) ⟶ F.schemeGlueData.glued => k z)
    (F.schemeGlueData.glue_condition c d)

private theorem characterAppLE_congr
    {Y X : Scheme} {i j : Y ⟶ X} (h : i = j)
    (U : X.Opens) (V : Y.Opens)
    (hi : V ≤ i ⁻¹ᵁ U) (hj : V ≤ j ⁻¹ᵁ U) :
    i.appLE U V hi = j.appLE U V hj := by
  subst j
  rfl

/-- The other chart's actual frame has the actual overlapHom image as its
equation on the common affine scheme.  This is a statement about scheme
restriction, before any logarithmic algebraic pullback is applied. -/
theorem characterOverlap_appLE_otherFrame (c d : F.Cone) (r : F.Ray) :
    (F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c).appLE
        (F.characterChartOpen d).1 ⊤ (F.characterOverlap_preimage_otherChart c d)
          (F.characterRayFrame d r).value =
      (Scheme.ΓSpecIso
        (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv
          (F.overlapHom c d
            (algebraMap (MvPolynomial s R)
              (Localization.Away (F.overlapElement d c)) (F.rayEquation d r))) := by
  let t := F.schemeGlueData.t c d
  let k := F.schemeGlueData.f d c ≫ F.schemeGlueData.ι d
  have ht : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      t ⁻¹ᵁ (⊤ : (F.schemeGlueData.V (d, c)).Opens) := by
    intro z hz
    trivial
  have hc := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE t k (F.characterChartOpen d).1 ⊤ ⊤
      (F.characterOverlap_preimage_chart d c) ht)
    (F.characterRayFrame d r).value
  have hj : t ≫ k = F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c :=
    F.schemeGlueData.glue_condition c d
  have htk : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      (t ≫ k) ⁻¹ᵁ (F.characterChartOpen d).1 := by
    rw [hj]
    exact F.characterOverlap_preimage_otherChart c d
  change t.appTop (k.appLE (F.characterChartOpen d).1 ⊤
      (F.characterOverlap_preimage_chart d c) (F.characterRayFrame d r).value) =
    (t ≫ k).appLE (F.characterChartOpen d).1 ⊤ htk
      (F.characterRayFrame d r).value at hc
  rw [characterAppLE_congr hj (F.characterChartOpen d).1 ⊤ htk
    (F.characterOverlap_preimage_otherChart c d)] at hc
  rw [← hc, F.characterOverlap_appLE_frame d c r]
  exact (congrArg (fun a => a (algebraMap (MvPolynomial s R)
    (Localization.Away (F.overlapElement d c)) (F.rayEquation d r)))
    (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (F.overlapHom c d).toRingHom))).symm

theorem characterOverlap_appLE_otherCoordinate (c d : F.Cone) (i : s) :
    (F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c).appLE
        (F.characterChartOpen d).1 ⊤ (F.characterOverlap_preimage_otherChart c d)
          (F.characterRayFrame d (F.rayOf d i)).value =
      (Scheme.ΓSpecIso
        (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv
          (F.overlapHom c d (F.overlapPoint d c i)) := by
  rw [F.characterOverlap_appLE_otherFrame, F.rayEquation_present]

end Projective.ToricChart.SmoothFan


/- ===== Response source block 06: intrinsic_chart_normalizations_claim.txt ===== -/

/-
Static code claim only; no Lean invocation was performed.

The first namespace block only uses public accepted APIs.  The second is
intended as additions in the original owned ToricLogSheaf.lean module, after
the corrected characterRayFrame and characterChartSection helpers.  Its
references to chartRayEquations and its two proof lemmas are references to
private declarations already owned by that unchanged module, not imported
private declarations.
-/

namespace Projective.GeometricCohomology

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe v

/-- Evaluate an inverse identity before inserting any affine-chart isomorphism. -/
theorem characterModuleIso_inv_hom_app {X : Scheme} {M N : X.Modules}
    (e : M ≅ N) (U : X.Opensᵒᵖ) (z : N.val.obj U) :
    e.hom.val.app U (e.inv.val.app U z) = z := by
  have h := congrArg (fun a : N ⟶ N => a.val.app U) e.inv_hom_id
  exact ConcreteCategory.congr_hom h z

/-- Evaluate the other inverse identity without unfolding a concrete isomorphism. -/
theorem characterModuleIso_hom_inv_app {X : Scheme} {M N : X.Modules}
    (e : M ≅ N) (U : X.Opensᵒᵖ) (z : M.val.obj U) :
    e.inv.val.app U (e.hom.val.app U z) = z := by
  have h := congrArg (fun a : M ⟶ M => a.val.app U) e.hom_inv_id
  exact ConcreteCategory.congr_hom h z

/-- Componentwise composition with the module sheaves kept abstract. -/
theorem characterModuleHom_comp_app {X : Scheme} {M N P : X.Modules}
    (a : M ⟶ N) (b : N ⟶ P) (U : X.Opensᵒᵖ) (z : M.val.obj U) :
    (a ≫ b).val.app U z = b.val.app U (a.val.app U z) := rfl

/-- The component isomorphism for restriction is the identity on underlying elements. -/
theorem characterRestrictAppIso_inv_apply
    {X Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (U : Y.Opens) (m : M.val.obj (op (j ''ᵁ U))) :
    ((M.restrictAppIso j U).inv m : (M.restrict j).val.obj (op U)) =
      (show (M.restrict j).val.obj (op U) from m) := rfl

/-- Naturality of the top-section presentation, before specializing its modules. -/
theorem characterTildeMap_top_coordinates
    {A : Type} [CommRing A] {M N : ModuleCat A} (a : M ⟶ N) (m : M) :
    (tilde.map (R := CommRingCat.of A) a).val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of A) M).hom m) =
      (tilde.isoTop (R := CommRingCat.of A) N).hom (a m) :=
  ConcreteCategory.congr_hom
    (tilde.toOpen_map_app (R := CommRingCat.of A) a ⊤) m

/-- The restriction comparison on an exterior section, with the underlying
restriction carrier normalized while the module sheaves are still abstract. -/
theorem characterOmegaLogRestrictIso_section
    {R : Type} [CommRing R] {X Y : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
    (j : Y ⟶ X) [IsOpenImmersion j] (q : Nat) (U : Y.Opens)
    (w : Fin q → (logCotangentSheaf pX B).val.obj (op (j ''ᵁ U))) :
    (omegaLogRestrictIso pX B j q).hom.val.app (op U)
      (sheafExteriorSection (logCotangentSheaf pX B) q (op (j ''ᵁ U)) w) =
      sheafExteriorSection (logCotangentSheaf (j ≫ pX)
        (flatPullbackBoundary B j)) q (op U)
          (fun a => (logCotangentRestrictIso pX B j).hom.val.app (op U) (w a)) := by
  -- Unchecked: the generic restriction-carrier lemma is the only cast normalization here.
  simpa only [characterRestrictAppIso_inv_apply] using
    omegaLogRestrictIso_section pX B j q U w

/-- Additivity of a map out of a tilde sheaf is established before the map is
specialized to a large affine comparison. -/
theorem characterModuleHom_tilde_sum_zsmul
    {A : Type} [CommRing A] {M : ModuleCat A}
    {N : (Spec (CommRingCat.of A)).Modules}
    (b : tilde (R := CommRingCat.of A) M ⟶ N)
    {ι : Type*} [Fintype ι] (a : ι → ℤ) (w : ι → M) :
    b.val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of A) M).hom (∑ i, a i • w i)) =
      ∑ i, a i • b.val.app (op ⊤)
        ((tilde.isoTop (R := CommRingCat.of A) M).hom (w i)) := by
  -- Unchecked: the two component maps use only their additive-map instances.
  simp only [map_sum, map_zsmul]

private theorem characterAddHom_sum_zsmul
    {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    (g : M →+ N) (a : ι → ℤ) (v : ι → M) :
    g (∑ i, a i • v i) = ∑ i, a i • g (v i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => map_zsmul g (a i) (v i))

theorem logCotangent_eqToIso_inv_dlog
    {R : Type} [CommRing R] {X : Scheme}
    (B : LabelledCartierBoundary.{0, v} X)
    {p p' : X ⟶ Spec (CommRingCat.of R)} (h : p = p')
    (U : X.Opensᵒᵖ) (t : LogFrame B U.unop) :
    (eqToIso (congrArg (fun p => logCotangentSheaf p B) h)).inv.val.app U
        (logCotangentDlog p' B U t) = logCotangentDlog p B U t := by
  cases h
  rfl

theorem omegaLog_eqToIso_hom_section
    {R : Type} [CommRing R] {X : Scheme}
    (B : LabelledCartierBoundary.{0, v} X)
    {p p' : X ⟶ Spec (CommRingCat.of R)} (h : p = p')
    (q : Nat) (U : X.Opensᵒᵖ)
    (w : Fin q → (logCotangentSheaf p B).val.obj U) :
    (eqToIso (congrArg (fun p => omegaLog p B q) h)).hom.val.app U
        (sheafExteriorSection (logCotangentSheaf p B) q U w) =
      sheafExteriorSection (logCotangentSheaf p' B) q U
        (fun k =>
          (eqToIso (congrArg (fun p => logCotangentSheaf p B) h)).hom.val.app U (w k)) := by
  cases h
  rfl

section AffineFrame

variable (A : Type) [CommRing A]
  (B : LabelledCartierBoundary.{0, v} (Spec (CommRingCat.of A)))
  (y : Fin (Nat.card B.J) → A)
  (hy : ∀ a, (B.component ((Finite.equivFin B.J).symm a)).val.ideal
    ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a)})
  (hr : ∀ a, Function.Injective (fun z => y a * z))

theorem logCotangentAffineFrame_label_value (a : Fin (Nat.card B.J)) :
    (logCotangentAffineFrame A B y hy hr a).label = a := by
  change (Finite.equivFin B.J) ((Finite.equivFin B.J).symm a) = a
  exact (Finite.equivFin B.J).apply_symm_apply a

theorem logCotangentAffineFrame_equation_value (a : Fin (Nat.card B.J)) :
    (logCotangentAffineFrame A B y hy hr a).value =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a) := by
  change (Spec (CommRingCat.of A)).presheaf.map
      (homOfLE (le_rfl : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ⊤)).op
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv
        (y ((Finite.equivFin B.J) ((Finite.equivFin B.J).symm a)))) = _
  have hi :
      (homOfLE (le_rfl : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ⊤)).op =
        𝟙 (op (⊤ : (Spec (CommRingCat.of A)).Opens)) := Subsingleton.elim _ _
  rw [hi, CategoryTheory.Functor.map_id]
  change (Scheme.ΓSpecIso (CommRingCat.of A)).inv
    (y ((Finite.equivFin B.J) ((Finite.equivFin B.J).symm a))) = _
  rw [Equiv.apply_symm_apply]

end AffineFrame

section AffineInverse

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
  (B : LabelledCartierBoundary.{0, v} (Spec (CommRingCat.of A)))
  (y : Fin (Nat.card B.J) → A)
  (hy : ∀ a, (B.component ((Finite.equivFin B.J).symm a)).val.ideal
    ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a)})
  (hr : ∀ a, Function.Injective (fun z => y a * z))

theorem logCotangentAffineIso_inv_top_dlog (a : Fin (Nat.card B.J)) :
    (logCotangentAffineIso R A B y hy hr).inv.val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (Projective.CommonResidue.LogCotangent R A y))).hom
          (Projective.CommonResidue.LogCotangent.dlog R A y a)) =
      logCotangentDlog (Spec.map (CommRingCat.ofHom (algebraMap R A))) B (op ⊤)
        (logCotangentAffineFrame A B y hy hr a) := by
  have h := congrArg (logCotangentAffineSections R A B y hy hr).symm
    (logCotangentAffineSections_dlog R A B y hy hr a)
  rw [LinearEquiv.symm_apply_apply] at h
  exact h.symm

end AffineInverse

section AffineChartInverse

variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (A : Type) [CommRing A] [Algebra R A]
  (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
  (hp : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
  (y : Fin (Nat.card B.J) → A)
  (hy : ∀ a, ((flatPullbackBoundary B j).component
    ((Finite.equivFin B.J).symm a)).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a)})
  (hr : ∀ a, Function.Injective (fun z => y a * z))

set_option backward.isDefEq.respectTransparency true in
/-- Expose only the inverse factors of the affine-chart comparison. -/
theorem characterLogCotangentAffineChart_inv :
    (logCotangentAffineChart pX B A j hp y hy hr).inv =
      (logCotangentAffineIso R A (flatPullbackBoundary B j) y hy hr).inv ≫
        (eqToIso (congrArg
          (fun p => logCotangentSheaf p (flatPullbackBoundary B j)) hp)).inv ≫
          (logCotangentRestrictIso pX B j).inv := by
  have hR :
      (logCotangentAffineIso R A (flatPullbackBoundary B j) y hy hr).inv ≫
        (eqToIso (congrArg
          (fun p => logCotangentSheaf p (flatPullbackBoundary B j)) hp)).inv ≫
        (logCotangentRestrictIso pX B j).inv =
      @Iso.inv _ _
        (logCotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A)))
          (flatPullbackBoundary B j))
        (tilde (R := CommRingCat.of A)
          (ModuleCat.of A (Projective.CommonResidue.LogCotangent R A y)))
        (logCotangentAffineIso R A (flatPullbackBoundary B j) y hy hr) ≫
        (eqToIso (congrArg
          (fun p => logCotangentSheaf p (flatPullbackBoundary B j)) hp)).inv ≫
        (logCotangentRestrictIso pX B j).inv := by
    apply eq_of_heq
    refine Projective.ToricLogIsoEndpointTransport.comp_heq
      (C := (Spec (CommRingCat.of A)).Modules) _ _ _ _ rfl rfl rfl ?_ ?_
    · refine Projective.ToricLogIsoEndpointTransport.inv_heq _ _ rfl rfl ?_
      exact HEq.rfl
    · refine Projective.ToricLogIsoEndpointTransport.comp_heq
        (C := (Spec (CommRingCat.of A)).Modules) _ _ _ _ rfl rfl rfl ?_ ?_
      · refine Projective.ToricLogIsoEndpointTransport.inv_heq _ _ rfl rfl ?_
        exact HEq.rfl
      · exact HEq.rfl
  have hpub : (logCotangentAffineChart pX B A j hp y hy hr).inv =
        @Iso.inv _ _
          (logCotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A)))
            (flatPullbackBoundary B j))
          (tilde (R := CommRingCat.of A)
            (ModuleCat.of A (Projective.CommonResidue.LogCotangent R A y)))
          (logCotangentAffineIso R A (flatPullbackBoundary B j) y hy hr) ≫
        (eqToIso (congrArg
          (fun p => logCotangentSheaf p (flatPullbackBoundary B j)) hp)).inv ≫
        (logCotangentRestrictIso pX B j).inv :=
      Projective.ToricLogIsoProjections.inv_of_eq_trans_three
        (logCotangentAffineChart pX B A j hp y hy hr)
        (logCotangentRestrictIso pX B j)
        (eqToIso (congrArg
          (fun p => logCotangentSheaf p (flatPullbackBoundary B j)) hp))
        (logCotangentAffineIso R A (flatPullbackBoundary B j) y hy hr) rfl
  set_option backward.isDefEq.respectTransparency false in
    exact hpub.trans hR.symm

set_option backward.isDefEq.respectTransparency true in
/-- Expose only the forward factors of the affine exterior comparison. -/
theorem characterOmegaLogAffineChart_hom (q : Nat) :
    (omegaLog_affineChart pX B A j hp y hy hr q).hom =
      (omegaLogRestrictIso pX B j q).hom ≫
        (eqToIso (congrArg
          (fun p => omegaLog p (flatPullbackBoundary B j) q) hp)).hom ≫
            (omegaLog_affine R A (flatPullbackBoundary B j) y hy hr q).hom := by
  exact Projective.ToricLogIsoProjections.hom_of_eq_trans_three
    (omegaLog_affineChart pX B A j hp y hy hr q)
    (omegaLogRestrictIso pX B j q)
    (eqToIso (congrArg
      (fun p => omegaLog p (flatPullbackBoundary B j) q) hp))
    (omegaLog_affine R A (flatPullbackBoundary B j) y hy hr q) rfl

set_option backward.isDefEq.respectTransparency true in
theorem logCotangentAffineChart_inv_top_dlog (a : Fin (Nat.card B.J)) :
    (logCotangentAffineChart pX B A j hp y hy hr).inv.val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (Projective.CommonResidue.LogCotangent R A y))).hom
          (Projective.CommonResidue.LogCotangent.dlog R A y a)) =
      logCotangentDlog pX B (op (j ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens)))
        ((logCotangentAffineFrame A (flatPullbackBoundary B j) y hy hr a).imageOpen B j) := by
  exact Projective.ToricLogAffineDlogTransport.affineChart_inv_dlog_transport
    pX B A j hp y hy hr
    (logCotangentRestrictIso pX B j)
    (eqToIso (congrArg
      (fun p => logCotangentSheaf p (flatPullbackBoundary B j)) hp))
    (logCotangentRestrictIso_inv_dlog pX B j)
    (logCotangent_eqToIso_inv_dlog (R := R) (X := Spec (CommRingCat.of A))
      (p := j ≫ pX) (p' := Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (flatPullbackBoundary B j) hp)
    (logCotangentAffineIso R A (flatPullbackBoundary B j) y hy hr)
    (logCotangentAffineIso_inv_top_dlog R A (flatPullbackBoundary B j) y hy hr)
    (logCotangentAffineChart pX B A j hp y hy hr) rfl a

theorem omegaLog_affineChart_top_generator (q : Nat)
    (w : Fin q → Projective.CommonResidue.LogCotangent R A y) :
    (omegaLog_affineChart pX B A j hp y hy hr q).hom.val.app (op ⊤)
      (sheafExteriorSection (logCotangentSheaf pX B) q
        (op (j ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens)))
        (fun k => (logCotangentAffineChart pX B A j hp y hy hr).inv.val.app (op ⊤)
          ((tilde.isoTop (R := CommRingCat.of A)
            (ModuleCat.of A (Projective.CommonResidue.LogCotangent R A y))).hom (w k)))) =
      (tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (Projective.CommonResidue.LogForms R A y q))).hom
          (exteriorPower.ιMulti A q w) := by
  set_option backward.isDefEq.respectTransparency true in
    exact Projective.ToricLogAffineGeneratorTransport.affineChart_generator_transport
      pX B A j hp y hy hr q w
      (logCotangentRestrictIso pX B j)
      (omegaLogRestrictIso pX B j q)
      (eqToIso (congrArg
        (fun p => logCotangentSheaf p (flatPullbackBoundary B j)) hp))
      (eqToIso (congrArg
        (fun p => omegaLog p (flatPullbackBoundary B j) q) hp))
      (characterOmegaLogRestrictIso_section pX B j q)
      (omegaLog_eqToIso_hom_section (R := R) (X := Spec (CommRingCat.of A))
        (p := j ≫ pX) (p' := Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (flatPullbackBoundary B j) hp q)
      (logCotangentAffineIso R A (flatPullbackBoundary B j) y hy hr)
      (omegaLog_affine R A (flatPullbackBoundary B j) y hy hr q)
      (Projective.ToricLogAffineGeneratorTransport.affine_top_generator
        R A (flatPullbackBoundary B j) y hy hr q w)
      (logCotangentAffineChart pX B A j hp y hy hr)
      (omegaLog_affineChart pX B A j hp y hy hr q) rfl rfl

end AffineChartInverse

end

end Projective.GeometricCohomology

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry Opposite MvPolynomial
open Projective.GeometricCohomology Projective.CommonResidue
open scoped BigOperators

noncomputable section

private local instance toricCharacterNormalizationSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

theorem characterRayFrame_affine_image_dlog (c : F.Cone) (r : F.Ray) :
    logCotangentDlog F.schemeBase F.toricLogBoundary (op (F.characterChartOpen c).1)
      ((logCotangentAffineFrame (MvPolynomial s R)
        (flatPullbackBoundary F.toricLogBoundary (F.schemeGlueData.ι c))
        (chartRayEquations F c) (chartRayEquations_ideal F c)
        (chartRayEquations_regular F c) ((Finite.equivFin F.Ray) r)).imageOpen
          F.toricLogBoundary (F.schemeGlueData.ι c)) =
      logCotangentDlog F.schemeBase F.toricLogBoundary (op (F.characterChartOpen c).1)
        (F.characterRayFrame c r) := by
  apply logCotangentDlog_congr
  · change (logCotangentAffineFrame (MvPolynomial s R)
      (flatPullbackBoundary F.toricLogBoundary (F.schemeGlueData.ι c))
      (chartRayEquations F c) (chartRayEquations_ideal F c)
      (chartRayEquations_regular F c) ((Finite.equivFin F.Ray) r)).label =
        (Finite.equivFin F.Ray) r
    exact logCotangentAffineFrame_label_value _ _ _ _ _ _
  · rw [LogFrame.imageOpen_value, logCotangentAffineFrame_equation_value,
      F.characterRayFrame_value]
    congr 2
    change F.rayEquation c
      ((Finite.equivFin F.Ray).symm ((Finite.equivFin F.Ray) r)) = F.rayEquation c r
    rw [Equiv.symm_apply_apply]

theorem characterRayAffineChart_inv_dlog (c : F.Cone) (r : F.Ray) :
    (logCotangentAffineChart F.schemeBase F.toricLogBoundary (MvPolynomial s R)
      (F.schemeGlueData.ι c) (F.chart_schemeBase c) (chartRayEquations F c)
      (chartRayEquations_ideal F c) (chartRayEquations_regular F c)).inv.val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of (MvPolynomial s R))
        (ModuleCat.of (MvPolynomial s R)
          (LogCotangent R (MvPolynomial s R) (chartRayEquations F c)))).hom
            (LogCotangent.dlog R (MvPolynomial s R) (chartRayEquations F c)
              ((Finite.equivFin F.Ray) r))) =
      logCotangentDlog F.schemeBase F.toricLogBoundary (op (F.characterChartOpen c).1)
        (F.characterRayFrame c r) := by
  -- Keep the native chart expression while transporting the common logarithmic module.
  have h := logCotangentAffineChart_inv_top_dlog F.schemeBase F.toricLogBoundary
    (MvPolynomial s R) (F.schemeGlueData.ι c) (F.chart_schemeBase c)
    (chartRayEquations F c) (chartRayEquations_ideal F c)
    (chartRayEquations_regular F c) ((Finite.equivFin F.Ray) r)
  have hF := F.characterRayFrame_affine_image_dlog c r
  have hT := h.trans hF
  let φ :=
    (logCotangentAffineChart F.schemeBase F.toricLogBoundary (MvPolynomial s R)
      (F.schemeGlueData.ι c) (F.chart_schemeBase c) (chartRayEquations F c)
      (chartRayEquations_ideal F c) (chartRayEquations_regular F c)).inv.val.app (op ⊤)
  set_option backward.isDefEq.respectTransparency true in
    have hTop := Projective.ToricLogModuleIsoTransport.tilde_isoTop_logCotangent_dlog_hom_apply_heq
      R (MvPolynomial s R)
      (alg := @AddMonoidAlgebra.algebra R R (s →₀ ℕ) CommRing.toCommSemiring
        CommSemiring.toSemiring (Algebra.id R) Finsupp.instAddMonoid)
      (I := Fin (Nat.card F.toricLogBoundary.J))
      (chartRayEquations F c)
      (ModuleCat.of (MvPolynomial s R)
        (LogCotangent R (MvPolynomial s R) (chartRayEquations F c))) rfl
      (LogCotangent.dlog R (MvPolynomial s R) (chartRayEquations F c)
        ((Finite.equivFin F.Ray) r))
      ((Finite.equivFin F.Ray) r) HEq.rfl
    have hInput := eq_of_heq hTop
    have hOut := congrArg (fun z => φ z) hInput
    exact hOut.trans hT

def characterChartAlgebraicFull (c : F.Cone) (u : s → ℤ) :
    LogCotangent R (MvPolynomial s R) (chartRayEquations F c) :=
  ∑ i, dotProduct u (F.basis c i) •
    LogCotangent.dlog R (MvPolynomial s R) (chartRayEquations F c)
      ((Finite.equivFin F.Ray) (F.rayOf c i))

theorem characterChartSection_affine_inv (c : F.Cone) (u : s → ℤ) :
    (logCotangentAffineChart F.schemeBase F.toricLogBoundary (MvPolynomial s R)
      (F.schemeGlueData.ι c) (F.chart_schemeBase c) (chartRayEquations F c)
      (chartRayEquations_ideal F c) (chartRayEquations_regular F c)).inv.val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of (MvPolynomial s R))
        (ModuleCat.of (MvPolynomial s R)
          (LogCotangent R (MvPolynomial s R) (chartRayEquations F c)))).hom
            (F.characterChartAlgebraicFull c u)) =
      F.characterChartSection c u := by
  have hNative (r : F.Ray) := F.characterRayAffineChart_inv_dlog c r
  generalize
    (logCotangentAffineChart F.schemeBase F.toricLogBoundary (MvPolynomial s R)
      (F.schemeGlueData.ι c) (F.chart_schemeBase c) (chartRayEquations F c)
      (chartRayEquations_ideal F c) (chartRayEquations_regular F c)).inv.val.app (op ⊤) = φ
      at hNative ⊢
  set_option backward.isDefEq.respectTransparency true in
    have hRay (r : F.Ray) := by
      have hTop := Projective.ToricLogModuleIsoTransport.tilde_isoTop_logCotangent_dlog_hom_apply_heq
        R (MvPolynomial s R)
        (alg := @AddMonoidAlgebra.algebra R R (s →₀ ℕ) CommRing.toCommSemiring
          CommSemiring.toSemiring (Algebra.id R) Finsupp.instAddMonoid)
        (I := Fin (Nat.card F.toricLogBoundary.J)) (chartRayEquations F c)
        (ModuleCat.of (MvPolynomial s R)
          (LogCotangent R (MvPolynomial s R) (chartRayEquations F c))) rfl
        (LogCotangent.dlog R (MvPolynomial s R) (chartRayEquations F c)
          ((Finite.equivFin F.Ray) r))
        ((Finite.equivFin F.Ray) r) HEq.rfl
      have hInput := eq_of_heq hTop
      have hOut := congrArg (fun z => φ z) hInput
      exact hOut.symm.trans (hNative r)
    have hSum := Projective.ToricLogAffineCombinationTransport.inverse_combination_reindex
      R (MvPolynomial s R)
      (alg := @AddMonoidAlgebra.algebra R R (s →₀ ℕ) CommRing.toCommSemiring
        CommSemiring.toSemiring (Algebra.id R) Finsupp.instAddMonoid)
      (X := F.schemeGlueData.glued) (F.schemeGlueData.ι c)
      (hj := F.schemeGlueData.ι_isOpenImmersion c)
      (logCotangentSheaf F.schemeBase F.toricLogBoundary)
      (I := Fin (Nat.card F.toricLogBoundary.J)) (chartRayEquations F c) φ
      (L := F.Ray) (Finite.equivFin F.Ray)
      (fun r => logCotangentDlog F.schemeBase F.toricLogBoundary
        (op (F.characterChartOpen c).1) (F.characterRayFrame c r))
      (fun r => hRay r)
      (fun i => dotProduct u (F.basis c i)) (F.rayOf c)
      (F.characterChartAlgebraicFull c u) rfl
    have hTop := Projective.ToricLogModuleIsoTransport.tilde_isoTop_logCotangent_hom_apply_heq
      R (MvPolynomial s R)
      (alg := @AddMonoidAlgebra.algebra R R (s →₀ ℕ) CommRing.toCommSemiring
        CommSemiring.toSemiring (Algebra.id R) Finsupp.instAddMonoid)
      (I := Fin (Nat.card F.toricLogBoundary.J)) (chartRayEquations F c)
      (ModuleCat.of (MvPolynomial s R)
        (LogCotangent R (MvPolynomial s R) (chartRayEquations F c))) rfl
      (F.characterChartAlgebraicFull c u) (F.characterChartAlgebraicFull c u) HEq.rfl
    have hInput := eq_of_heq hTop
    have hOut := congrArg (fun z => φ z) hInput
    exact hOut.trans (eq_of_heq hSum)

theorem characterChartSection_affine_hom (c : F.Cone) (u : s → ℤ) :
    (logCotangentAffineChart F.schemeBase F.toricLogBoundary (MvPolynomial s R)
      (F.schemeGlueData.ι c) (F.chart_schemeBase c) (chartRayEquations F c)
      (chartRayEquations_ideal F c) (chartRayEquations_regular F c)).hom.val.app (op ⊤)
        (F.characterChartSection c u) =
      (tilde.isoTop (R := CommRingCat.of (MvPolynomial s R))
        (ModuleCat.of (MvPolynomial s R)
          (LogCotangent R (MvPolynomial s R) (chartRayEquations F c)))).hom
            (F.characterChartAlgebraicFull c u) := by
  -- Unchecked: rewriting the section first must leave the abstract Iso cancellation visible.
  rw [← F.characterChartSection_affine_inv c u, characterModuleIso_inv_hom_app]

theorem characterChartWedge_affine_full (c : F.Cone) (q : Nat)
    (u : Fin q → s → ℤ) :
    (omegaLog_affineChart F.schemeBase F.toricLogBoundary (MvPolynomial s R)
      (F.schemeGlueData.ι c) (F.chart_schemeBase c) (chartRayEquations F c)
      (chartRayEquations_ideal F c) (chartRayEquations_regular F c) q).hom.val.app (op ⊤)
        (F.characterChartWedge c q u) =
      (tilde.isoTop (R := CommRingCat.of (MvPolynomial s R))
        (ModuleCat.of (MvPolynomial s R)
          (LogForms R (MvPolynomial s R) (chartRayEquations F c) q))).hom
            (exteriorPower.ιMulti (MvPolynomial s R) q
              (fun k => F.characterChartAlgebraicFull c (u k))) := by
  have hNative (a : s → ℤ) := F.characterChartSection_affine_inv c a
  have hGen := omegaLog_affineChart_top_generator F.schemeBase F.toricLogBoundary
    (MvPolynomial s R) (F.schemeGlueData.ι c) (F.chart_schemeBase c)
    (chartRayEquations F c) (chartRayEquations_ideal F c)
    (chartRayEquations_regular F c) q
  generalize
    (logCotangentAffineChart F.schemeBase F.toricLogBoundary (MvPolynomial s R)
      (F.schemeGlueData.ι c) (F.chart_schemeBase c) (chartRayEquations F c)
      (chartRayEquations_ideal F c) (chartRayEquations_regular F c)).inv.val.app (op ⊤) = φ
      at hNative hGen
  generalize
    (omegaLog_affineChart F.schemeBase F.toricLogBoundary (MvPolynomial s R)
      (F.schemeGlueData.ι c) (F.chart_schemeBase c) (chartRayEquations F c)
      (chartRayEquations_ideal F c) (chartRayEquations_regular F c) q).hom.val.app (op ⊤) = ψ
      at hGen ⊢
  set_option backward.isDefEq.respectTransparency true in
    have hCharacter (a : s → ℤ) := by
      have hTop := Projective.ToricLogModuleIsoTransport.tilde_isoTop_logCotangent_hom_apply_heq
        R (MvPolynomial s R)
        (alg := @AddMonoidAlgebra.algebra R R (s →₀ ℕ) CommRing.toCommSemiring
          CommSemiring.toSemiring (Algebra.id R) Finsupp.instAddMonoid)
        (I := Fin (Nat.card F.toricLogBoundary.J)) (chartRayEquations F c)
        (ModuleCat.of (MvPolynomial s R)
          (LogCotangent R (MvPolynomial s R) (chartRayEquations F c))) rfl
        (F.characterChartAlgebraicFull c a) (F.characterChartAlgebraicFull c a) HEq.rfl
      have hInput := eq_of_heq hTop
      have hOut := congrArg (fun z => φ z) hInput
      exact hOut.symm.trans (hNative a)
    have hh := Projective.ToricLogCharacterWedgeTransport.wedge_family
      F.schemeBase F.toricLogBoundary (MvPolynomial s R)
      (alg := @AddMonoidAlgebra.algebra R R (s →₀ ℕ) CommRing.toCommSemiring
        CommSemiring.toSemiring (Algebra.id R) Finsupp.instAddMonoid)
      (F.schemeGlueData.ι c) (hj := F.schemeGlueData.ι_isOpenImmersion c)
      (chartRayEquations F c) q φ ψ hGen
      (F.characterChartAlgebraicFull c) (F.characterChartSection c)
      (fun a => hCharacter a) u (F.characterChartWedge c q u) rfl
    have hTop :=
      Projective.ToricLogCharacterWedgeTransport.tilde_isoTop_logForms_generator_hom_apply_heq
        R (MvPolynomial s R)
        (alg := @AddMonoidAlgebra.algebra R R (s →₀ ℕ) CommRing.toCommSemiring
          CommSemiring.toSemiring (Algebra.id R) Finsupp.instAddMonoid)
        (I := Fin (Nat.card F.toricLogBoundary.J)) (chartRayEquations F c) q
        (ModuleCat.of (MvPolynomial s R)
          (LogForms R (MvPolynomial s R) (chartRayEquations F c) q)) rfl
        (exteriorPower.ιMulti (MvPolynomial s R) q
          (fun k => F.characterChartAlgebraicFull c (u k)))
        (fun k => F.characterChartAlgebraicFull c (u k)) HEq.rfl
    exact hh.trans (eq_of_heq hTop).symm

theorem chartLogEquiv_dlog_present (c : F.Cone) (i : s) :
    chartLogEquiv F c
      (LogCotangent.dlog R (MvPolynomial s R) (chartRayEquations F c)
        ((Finite.equivFin F.Ray) (F.rayOf c i))) =
      LogCotangent.dlog R (MvPolynomial s R) (fun i : s => X i) i := by
  -- Unchecked: both presentation lifts are evaluated with explicit source equations.
  let e := Finite.equivFin F.Ray
  let y := F.rayEquation c
  let δ := LogCotangent.d R (MvPolynomial s R) y
  let n := fun j : Fin (Nat.card F.Ray) => LogCotangent.dlog R (MvPolynomial s R) y (e.symm j)
  let h := fun j : Fin (Nat.card F.Ray) => LogCotangent.relation R (MvPolynomial s R) y (e.symm j)
  have h₁ : (rayLogReindex F c)
      (LogCotangent.dlog R (MvPolynomial s R) (chartRayEquations F c)
        (e (F.rayOf c i))) = LogCotangent.dlog R (MvPolynomial s R) y (F.rayOf c i) := by
    have hl := LogCotangent.lift_dlog (y := fun j => y (e.symm j)) δ n h (e (F.rayOf c i))
    have hi := congrArg (LogCotangent.dlog R (MvPolynomial s R) y)
      (e.symm_apply_apply (F.rayOf c i))
    exact hl.trans hi
  have h₂ : chartLogToCoordinates F c
      (LogCotangent.dlog R (MvPolynomial s R) y (F.rayOf c i)) =
      LogCotangent.dlog R (MvPolynomial s R) (fun i : s => X i) i := by
    have hl := LogCotangent.lift_dlog
      (LogCotangent.d R (MvPolynomial s R) (fun i : s => X i))
      (chartLogValue F c) (chartLogValue_relation F c) (F.rayOf c i)
    exact hl.trans (chartLogValue_present F c i)
  exact (congrArg (chartLogToCoordinates F c) h₁).trans h₂

def characterChartAlgebraic (c : F.Cone) (u : s → ℤ) :
    LogCotangent R (MvPolynomial s R) (fun i : s => X i) :=
  ∑ i, dotProduct u (F.basis c i) •
    LogCotangent.dlog R (MvPolynomial s R) (fun i : s => X i) i

theorem chartLogEquiv_characterChartAlgebraicFull (c : F.Cone) (u : s → ℤ) :
    chartLogEquiv F c (F.characterChartAlgebraicFull c u) =
      F.characterChartAlgebraic c u := by
  simp only [characterChartAlgebraicFull, map_sum, map_zsmul,
    F.chartLogEquiv_dlog_present, characterChartAlgebraic]

/-- The toric affine comparison is the accepted affine comparison followed by
the algebraic change from all ray labels to the coordinate labels. -/
theorem characterToricLogAffineIso_hom (c : F.Cone) (q : Nat) :
    (F.toricLogAffineIso c q).hom =
      (omegaLog_affineChart F.schemeBase F.toricLogBoundary (MvPolynomial s R)
        (F.schemeGlueData.ι c) (F.chart_schemeBase c) (chartRayEquations F c)
        (chartRayEquations_ideal F c) (chartRayEquations_regular F c) q).hom ≫
          tilde.map (R := CommRingCat.of (MvPolynomial s R))
            (exteriorEquiv (MvPolynomial s R) (chartLogEquiv F c) q).toModuleIso.hom := by
  letI : @IsOpenImmersion (Spec (CommRingCat.of (MvPolynomial s R)))
      F.schemeGlueData.glued (F.schemeGlueData.ι c) := by infer_instance
  set_option backward.isDefEq.respectTransparency true in
    have hEE := Projective.ToricLogIsoProjections.hom_of_eq_trans_mapIso
      (tilde.functor (CommRingCat.of (MvPolynomial s R)))
      (F.toricLogAffineIso c q)
      (omegaLog_affineChart F.schemeBase F.toricLogBoundary (MvPolynomial s R)
        (F.schemeGlueData.ι c) (F.chart_schemeBase c) (chartRayEquations F c)
        (chartRayEquations_ideal F c) (chartRayEquations_regular F c) q)
      (exteriorEquiv (MvPolynomial s R) (chartLogEquiv F c) q).toModuleIso rfl
      (tilde.map (R := CommRingCat.of (MvPolynomial s R))
        (exteriorEquiv (MvPolynomial s R) (chartLogEquiv F c) q).toModuleIso.hom)
      (tilde.functor_map _ _)


  apply eq_of_heq
  refine HEq.trans ?_ (HEq.trans (heq_of_eq hEE) ?_)
  · set_option backward.isDefEq.respectTransparency true in
      refine Projective.ToricLogSchemeIsoTransport.iso_hom_heq rfl
        HEq.rfl HEq.rfl _ _ ?_
      exact HEq.rfl
  · set_option backward.isDefEq.respectTransparency true in
      refine Projective.ToricLogSchemeIsoTransport.comp_heq rfl
        HEq.rfl HEq.rfl HEq.rfl _ _ _ _ ?_ ?_
      · refine Projective.ToricLogSchemeIsoTransport.iso_hom_heq rfl
          HEq.rfl HEq.rfl _ _ ?_
        exact HEq.rfl
      · exact HEq.rfl

theorem toricLogAffineIso_characterChartWedge (c : F.Cone) (q : Nat)
    (u : Fin q → s → ℤ) :
    (F.toricLogAffineIso c q).hom.val.app (op ⊤) (F.characterChartWedge c q u) =
      (tilde.isoTop (R := CommRingCat.of (MvPolynomial s R))
        (ModuleCat.of (MvPolynomial s R)
          (LogForms R (MvPolynomial s R) (fun i : s => X i) q))).hom
            (exteriorPower.ιMulti (MvPolynomial s R) q
              (fun k => F.characterChartAlgebraic c (u k))) := by
  let M := (fun (K : Type) [CommRing K] [algK : Algebra R K]
      {I : Type} (y : I → K) => ModuleCat.of K (LogForms R K y q))
    (MvPolynomial s R) (algK := @AddMonoidAlgebra.algebra R R (s →₀ ℕ) CommRing.toCommSemiring
      CommSemiring.toSemiring (Algebra.id R) Finsupp.instAddMonoid)
    (I := Fin (Nat.card F.toricLogBoundary.J)) (chartRayEquations F c)
  let N : ModuleCat (MvPolynomial s R) := ModuleCat.of (MvPolynomial s R)
    (LogForms R (MvPolynomial s R) (fun i : s => X i) q)
  let k : M ⟶ N := (exteriorEquiv (MvPolynomial s R) (chartLogEquiv F c) q).toModuleIso.hom
  let he : (F.toricLogAffineIso c q).hom =
      (omegaLog_affineChart F.schemeBase F.toricLogBoundary (MvPolynomial s R)
        (F.schemeGlueData.ι c) (F.chart_schemeBase c) (chartRayEquations F c)
        (chartRayEquations_ideal F c) (chartRayEquations_regular F c) q).hom ≫
          tilde.map (R := CommRingCat.of (MvPolynomial s R)) k := by
    refine (F.characterToricLogAffineIso_hom c q).trans ?_
    set_option backward.isDefEq.respectTransparency true in
      apply eq_of_heq
      refine Projective.ToricLogIsoEndpointTransport.comp_heq
        (C := (Spec (CommRingCat.of (MvPolynomial s R))).Modules) _ _ _ _ rfl rfl rfl ?_ ?_
      · refine Projective.ToricLogIsoEndpointTransport.hom_heq _ _ rfl rfl ?_
        exact HEq.rfl
      · exact HEq.rfl
  let ha := F.characterChartWedge_affine_full c q u
  set_option backward.isDefEq.respectTransparency true in
    let hTop :=
      Projective.ToricLogCharacterWedgeTransport.tilde_isoTop_logForms_generator_hom_apply_heq
        R (MvPolynomial s R)
        (alg := @AddMonoidAlgebra.algebra R R (s →₀ ℕ) CommRing.toCommSemiring
          CommSemiring.toSemiring (Algebra.id R) Finsupp.instAddMonoid)
        (I := Fin (Nat.card F.toricLogBoundary.J)) (chartRayEquations F c) q
        (ModuleCat.of (MvPolynomial s R)
          (LogForms R (MvPolynomial s R) (chartRayEquations F c) q)) rfl
        (exteriorPower.ιMulti (MvPolynomial s R) q
          (fun k => F.characterChartAlgebraicFull c (u k)))
        (fun k => F.characterChartAlgebraicFull c (u k)) HEq.rfl
  let haCanonical := ha.trans (eq_of_heq hTop)
  let hv : k
      (exteriorPower.ιMulti (MvPolynomial s R) q
        (fun k => F.characterChartAlgebraicFull c (u k))) =
      exteriorPower.ιMulti (MvPolynomial s R) q (fun k => F.characterChartAlgebraic c (u k)) := by
    change exteriorPower.map q (chartLogEquiv F c).toLinearMap
      (exteriorPower.ιMulti (MvPolynomial s R) q
        (fun k => F.characterChartAlgebraicFull c (u k))) = _
    exact
      (exteriorPower.map_apply_ιMulti (n := q) (chartLogEquiv F c).toLinearMap
        (fun k => F.characterChartAlgebraicFull c (u k))).trans
          (congrArg (exteriorPower.ιMulti (MvPolynomial s R) q)
            (funext (fun k => F.chartLogEquiv_characterChartAlgebraicFull c (u k))))
  set_option backward.isDefEq.respectTransparency true in
    let p0 := Projective.ToricLogOverlapGlobalTransport.coordinates_logForms_of_factorization
      R (MvPolynomial s R)
      (alg := @AddMonoidAlgebra.algebra R R (s →₀ ℕ) CommRing.toCommSemiring
        CommSemiring.toSemiring (Algebra.id R) Finsupp.instAddMonoid)
      (I := Fin (Nat.card F.toricLogBoundary.J)) (chartRayEquations F c) q
      (P := (omegaLog F.schemeBase F.toricLogBoundary q).restrict
        (X := Spec (CommRingCat.of (MvPolynomial s R))) (F.schemeGlueData.ι c)) (N := N)
    let p1 := p0 (F.toricLogAffineIso c q)
    let p2 := p1
      (omegaLog_affineChart F.schemeBase F.toricLogBoundary (MvPolynomial s R)
        (F.schemeGlueData.ι c) (F.chart_schemeBase c) (chartRayEquations F c)
        (chartRayEquations_ideal F c) (chartRayEquations_regular F c) q).hom
    let p3 := p2 k
    let p4 := p3 he
    let p5 := p4 (F.characterChartWedge c q u)
    let p6 := p5
      (exteriorPower.ιMulti (MvPolynomial s R) q (fun k => F.characterChartAlgebraicFull c (u k)))
    let p7 := p6
      (exteriorPower.ιMulti (MvPolynomial s R) q (fun k => F.characterChartAlgebraic c (u k)))
    let p8 := p7 haCanonical
    let p9 := p8 hv
    apply eq_of_heq
    refine HEq.trans ?_ (heq_of_eq p9)
    refine Projective.ToricLogIsoSectionTransport.iso_hom_app_apply_heq_scheme
      (X := F.schemeGlueData.U c) (X' := Spec (CommRingCat.of (MvPolynomial s R)))
      (M := @Scheme.Modules.restrict (F.schemeGlueData.U c) F.schemeGlueData.glued
        (omegaLog F.schemeBase F.toricLogBoundary q) (F.schemeGlueData.ι c)
        (F.schemeGlueData.ι_isOpenImmersion c))
      (N := tilde (R := CommRingCat.of (MvPolynomial s R))
        (ModuleCat.of (MvPolynomial s R)
          (LogForms R (MvPolynomial s R) (fun i : s => X i) q)))
      (M' := @Scheme.Modules.restrict (Spec (CommRingCat.of (MvPolynomial s R)))
        F.schemeGlueData.glued (omegaLog F.schemeBase F.toricLogBoundary q)
        (F.schemeGlueData.ι c) (F.schemeGlueData.ι_isOpenImmersion c))
      (N' := tilde (R := CommRingCat.of (MvPolynomial s R)) N)
      (F.toricLogAffineIso c q) (F.toricLogAffineIso c q)
      rfl HEq.rfl HEq.rfl HEq.rfl
      (@op (@TopologicalSpace.Opens (F.schemeGlueData.U c).carrier
        (TopCat.str (F.schemeGlueData.U c).carrier)) ⊤)
      (@op (@TopologicalSpace.Opens (Spec (CommRingCat.of (MvPolynomial s R))).carrier
        (TopCat.str (Spec (CommRingCat.of (MvPolynomial s R))).carrier)) ⊤)
      HEq.rfl (F.characterChartWedge c q u) (F.characterChartWedge c q u) HEq.rfl

end

end Projective.ToricChart.SmoothFan


/- ===== Response source block 07: intrinsic_unit_frame_square_claim.txt ===== -/

/-
Static source claim only; no Lean execution has occurred.
Uses public accepted affine presentations and unitChangeEquiv, plus the
affine-frame label/value normalizations in intrinsic_chart_normalizations_claim.txt.
The changed equations, their ideal identities, and their regularity are derived.
-/

namespace Projective.GeometricCohomology

open CategoryTheory AlgebraicGeometry Opposite
open Projective.CommonResidue

noncomputable section

universe v

private local instance characterUnitSquareSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
  (B : LabelledCartierBoundary.{0, v} (Spec (CommRingCat.of A)))
  (y : Fin (Nat.card B.J) → A)
  (hy : ∀ i, (B.component ((Finite.equivFin B.J).symm i)).val.ideal
    ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y i)})
  (hr : ∀ i, Function.Injective (fun z => y i * z))

def affineUnitEquations (w : Fin (Nat.card B.J) → Aˣ) :
    Fin (Nat.card B.J) → A :=
  fun i => (w i : A) * y i

include hy in theorem affineUnitEquations_ideal (w : Fin (Nat.card B.J) → Aˣ)
    (i : Fin (Nat.card B.J)) :
    (B.component ((Finite.equivFin B.J).symm i)).val.ideal
      ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv
          (affineUnitEquations A B y w i)} := by
  rw [hy i, affineUnitEquations, map_mul,
    Ideal.span_singleton_mul_left_unit
      ((w i).isUnit.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)]

include hr in theorem affineUnitEquations_regular (w : Fin (Nat.card B.J) → Aˣ)
    (i : Fin (Nat.card B.J)) :
    Function.Injective (fun z => affineUnitEquations A B y w i * z) := by
  intro a b h
  apply hr i
  have h' := congrArg (fun z : A => (↑(w i)⁻¹ : A) * z) h
  simpa only [affineUnitEquations, ← mul_assoc, Units.inv_mul, one_mul] using h'

private theorem characterAffineSections_symm_d (a : A) :
    (logCotangentAffineSections R A B y hy hr).symm
      (LogCotangent.d R A y a) =
      logCotangentD (Spec.map (CommRingCat.ofHom (algebraMap R A))) B (op ⊤)
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) := by
  apply (logCotangentAffineSections R A B y hy hr).injective
  rw [LinearEquiv.apply_symm_apply, logCotangentAffineSections_d]

private theorem characterAffineSections_symm_dlog (i : Fin (Nat.card B.J)) :
    (logCotangentAffineSections R A B y hy hr).symm
      (LogCotangent.dlog R A y i) =
      logCotangentDlog (Spec.map (CommRingCat.ofHom (algebraMap R A))) B (op ⊤)
        (logCotangentAffineFrame A B y hy hr i) := by
  apply (logCotangentAffineSections R A B y hy hr).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (logCotangentAffineSections_dlog R A B y hy hr i).symm

theorem logCotangentAffineSections_symm_unitChange
    (w : Fin (Nat.card B.J) → Aˣ) :
    (logCotangentAffineSections R A B y hy hr).symm.toLinearMap.comp
        (LogCotangent.unitChangeEquiv (y' := affineUnitEquations A B y w) R A y w (fun _ => rfl)).toLinearMap =
      (logCotangentAffineSections R A B (affineUnitEquations A B y w)
        (affineUnitEquations_ideal A B y hy w)
        (affineUnitEquations_regular A B y hr w)).symm.toLinearMap := by
  -- Unchecked: these are the scalar actions used by the accepted affine section functor.
  let M := (moduleSpecΓFunctor (R := CommRingCat.of A)).obj
    (logCotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A))) B)
  letI : Module R M := Module.compHom _ (algebraMap R A)
  letI : IsScalarTower R A M := IsScalarTower.of_compHom R A M
  apply LogCotangent.linearMap_ext_d
  · intro a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LogCotangent.unitChangeEquiv_d]
    rw [characterAffineSections_symm_d, characterAffineSections_symm_d]
  · intro i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LogCotangent.unitChangeEquiv_dlog, map_add, map_smul]
    rw [characterAffineSections_symm_dlog, characterAffineSections_symm_d,
      characterAffineSections_symm_dlog]
    let t := logCotangentAffineFrame A B y hy hr i
    let t' := logCotangentAffineFrame A B (affineUnitEquations A B y w)
      (affineUnitEquations_ideal A B y hy w)
      (affineUnitEquations_regular A B y hr w) i
    let u : ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤))ˣ :=
      Units.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.toMonoidHom (w i)
    have hl : t'.label = t.label := by
      simp only [t', t, logCotangentAffineFrame_label_value]
    have hv : t'.value = (u : (Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) *
        t.value := by
      rw [logCotangentAffineFrame_equation_value,
        logCotangentAffineFrame_equation_value]
      change (Scheme.ΓSpecIso (CommRingCat.of A)).inv ((w i : A) * y i) =
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv (w i : A) *
          (Scheme.ΓSpecIso (CommRingCat.of A)).inv (y i)
      exact map_mul _ _ _
    have h := (logCotangentDerivation
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) B).unitChange
        (op ⊤) t' t hl u hv
    exact h.symm

theorem logCotangentAffineIso_unitChange_inv
    (w : Fin (Nat.card B.J) → Aˣ) :
    tilde.map (R := CommRingCat.of A)
        (LogCotangent.unitChangeEquiv (y' := affineUnitEquations A B y w) R A y w (fun _ => rfl)).toModuleIso.hom ≫
      (logCotangentAffineIso R A B y hy hr).inv =
    (logCotangentAffineIso R A B (affineUnitEquations A B y w)
      (affineUnitEquations_ideal A B y hy w)
      (affineUnitEquations_regular A B y hr w)).inv := by
  let e := LogCotangent.unitChangeEquiv (y' := affineUnitEquations A B y w) R A y w (fun _ => rfl)
  apply (tilde.adjunction (R := CommRingCat.of A)).homEquiv _ _ |>.injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (logCotangentAffineIso R A B y hy hr).inv.val.app (op ⊤)
    ((tilde.map (R := CommRingCat.of A) e.toModuleIso.hom).val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (LogCotangent R A (affineUnitEquations A B y w)))).hom z)) =
    (logCotangentAffineIso R A B (affineUnitEquations A B y w)
      (affineUnitEquations_ideal A B y hy w)
      (affineUnitEquations_regular A B y hr w)).inv.val.app (op ⊤)
        ((tilde.isoTop (R := CommRingCat.of A)
          (ModuleCat.of A (LogCotangent R A (affineUnitEquations A B y w)))).hom z)
  rw [show (tilde.map (R := CommRingCat.of A) e.toModuleIso.hom).val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (LogCotangent R A (affineUnitEquations A B y w)))).hom z) =
      (tilde.isoTop (R := CommRingCat.of A) (ModuleCat.of A (LogCotangent R A y))).hom
        (e z) from ConcreteCategory.congr_hom
          (tilde.toOpen_map_app (R := CommRingCat.of A) e.toModuleIso.hom ⊤) z]
  exact LinearMap.congr_fun (logCotangentAffineSections_symm_unitChange R A B y hy hr w) z

theorem logCotangentAffineIso_unitChange
    (w : Fin (Nat.card B.J) → Aˣ) :
    (logCotangentAffineIso R A B (affineUnitEquations A B y w)
      (affineUnitEquations_ideal A B y hy w)
      (affineUnitEquations_regular A B y hr w)).hom ≫
        tilde.map (R := CommRingCat.of A)
          (LogCotangent.unitChangeEquiv (y' := affineUnitEquations A B y w) R A y w (fun _ => rfl)).toModuleIso.hom =
      (logCotangentAffineIso R A B y hy hr).hom := by
  apply (cancel_mono (logCotangentAffineIso R A B y hy hr).inv).mp
  rw [Category.assoc, logCotangentAffineIso_unitChange_inv,
    Iso.hom_inv_id, Iso.hom_inv_id]

theorem omegaLog_affine_unitChange (w : Fin (Nat.card B.J) → Aˣ) (q : Nat) :
    (omegaLog_affine R A B (affineUnitEquations A B y w)
      (affineUnitEquations_ideal A B y hy w)
      (affineUnitEquations_regular A B y hr w) q).hom ≫
        tilde.map (R := CommRingCat.of A)
          (exteriorEquiv A (LogCotangent.unitChangeEquiv (y' := affineUnitEquations A B y w) R A y w
            (fun _ => rfl)) q).toModuleIso.hom =
      (omegaLog_affine R A B y hy hr q).hom := by
  -- Unchecked: naturality is instantiated at the exact ModuleCat map before it is composed.
  let M := ModuleCat.of A (LogCotangent R A (affineUnitEquations A B y w))
  let N := ModuleCat.of A (LogCotangent R A y)
  let e := LogCotangent.unitChangeEquiv (y' := affineUnitEquations A B y w) R A y w (fun _ => rfl)
  let a : M ⟶ N := e.toModuleIso.hom
  let eNew := logCotangentAffineIso R A B (affineUnitEquations A B y w)
    (affineUnitEquations_ideal A B y hy w) (affineUnitEquations_regular A B y hr w)
  let eOld := logCotangentAffineIso R A B y hy hr
  let b := tilde.map (R := CommRingCat.of A) a
  let bq := tilde.map (R := CommRingCat.of A)
    (ModuleCat.ofHom (exteriorPower.map q a.hom))
  let tM := (sheafExteriorTildeIso M q).hom
  let tN := (sheafExteriorTildeIso N q).hom
  have hn : sheafExteriorMap b q ≫ tN = tM ≫ bq :=
    sheafExteriorTildeIso_natural a q
  have hu : eNew.hom ≫ b = eOld.hom :=
    logCotangentAffineIso_unitChange R A B y hy hr w
  have hcomp := sheafExteriorMap_comp eNew.hom b q
  change (sheafExteriorMap eNew.hom q ≫ tM) ≫ bq =
    sheafExteriorMap eOld.hom q ≫ tN
  calc
    _ = sheafExteriorMap eNew.hom q ≫ (tM ≫ bq) := Category.assoc _ _ _
    _ = sheafExteriorMap eNew.hom q ≫ (sheafExteriorMap b q ≫ tN) :=
      congrArg (fun k => sheafExteriorMap eNew.hom q ≫ k) hn.symm
    _ = (sheafExteriorMap eNew.hom q ≫ sheafExteriorMap b q) ≫ tN :=
      (Category.assoc _ _ _).symm
    _ = sheafExteriorMap (eNew.hom ≫ b) q ≫ tN :=
      congrArg (fun k => k ≫ tN) hcomp.symm
    _ = _ := congrArg (fun k => sheafExteriorMap k q ≫ tN) hu

end

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

open CategoryTheory AlgebraicGeometry Opposite
open Projective.CommonResidue

noncomputable section

universe v

variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (A : Type) [CommRing A] [Algebra R A]
  (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
  (hp : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
  (y : Fin (Nat.card B.J) → A)
  (hy : ∀ i, ((flatPullbackBoundary B j).component
    ((Finite.equivFin B.J).symm i)).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y i)})
  (hr : ∀ i, Function.Injective (fun z => y i * z))

theorem omegaLog_affineChart_unitChange
    (w : Fin (Nat.card B.J) → Aˣ) (q : Nat) :
    (omegaLog_affineChart pX B A j hp
      (affineUnitEquations A (flatPullbackBoundary B j) y w)
      (affineUnitEquations_ideal A (flatPullbackBoundary B j) y hy w)
      (affineUnitEquations_regular A (flatPullbackBoundary B j) y hr w) q).hom ≫
        tilde.map (R := CommRingCat.of A)
          (exteriorEquiv A
            (LogCotangent.unitChangeEquiv
              (y' := affineUnitEquations A (flatPullbackBoundary B j) y w)
              R A y w (fun _ => rfl)) q).toModuleIso.hom =
      (omegaLog_affineChart pX B A j hp y hy hr q).hom := by
  simp only [omegaLog_affineChart, Iso.trans_hom, Category.assoc]
  rw [omegaLog_affine_unitChange]

end

end Projective.GeometricCohomology

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry MvPolynomial
open Projective.GeometricCohomology Projective.CommonResidue

noncomputable section

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

/-- Changing every actual ray frame, including the absent ray labels, preserves
the owned affine toric comparison after the accepted unit-change map. -/
theorem toricLogAffineIso_unitChange (c : F.Cone)
    (w : Fin (Nat.card F.Ray) → (MvPolynomial s R)ˣ) (q : Nat) :
    (omegaLog_affineChart F.schemeBase F.toricLogBoundary (MvPolynomial s R)
      (F.schemeGlueData.ι c) (F.chart_schemeBase c)
      (affineUnitEquations (MvPolynomial s R)
        (flatPullbackBoundary F.toricLogBoundary (F.schemeGlueData.ι c))
        (chartRayEquations F c) w)
      (affineUnitEquations_ideal (MvPolynomial s R)
        (flatPullbackBoundary F.toricLogBoundary (F.schemeGlueData.ι c))
        (chartRayEquations F c) (chartRayEquations_ideal F c) w)
      (affineUnitEquations_regular (MvPolynomial s R)
        (flatPullbackBoundary F.toricLogBoundary (F.schemeGlueData.ι c))
        (chartRayEquations F c) (chartRayEquations_regular F c) w) q).hom ≫
      tilde.map (R := CommRingCat.of (MvPolynomial s R))
        (exteriorEquiv (MvPolynomial s R)
          (LogCotangent.unitChangeEquiv
            (y' := affineUnitEquations (MvPolynomial s R)
              (flatPullbackBoundary F.toricLogBoundary (F.schemeGlueData.ι c))
              (chartRayEquations F c) w)
            R (MvPolynomial s R) (chartRayEquations F c) w (fun _ => rfl)) q).toModuleIso.hom ≫
        tilde.map (R := CommRingCat.of (MvPolynomial s R))
          (exteriorEquiv (MvPolynomial s R) (chartLogEquiv F c) q).toModuleIso.hom =
      (F.toricLogAffineIso c q).hom := by
  -- Unchecked: associativity is rewritten before specializing the accepted frame-change square.
  rw [← Category.assoc, omegaLog_affineChart_unitChange]
  exact (F.characterToricLogAffineIso_hom c q).symm

end

end Projective.ToricChart.SmoothFan


/- ===== Response source block 08: intrinsic_overlap_presentations_claim.txt ===== -/

/-
STATIC CODE CLAIM; not compiled or kernel checked.
Intended in the original owned ToricLogSheaf.lean after the unchanged original
prefix, the corrected unit-label helper, and intrinsic_affine_transport_claim.
The imported private tilde constructions are neither named nor modified.
-/

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry Opposite MvPolynomial
open Projective.CommonResidue Projective.GeometricCohomology

noncomputable section

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

/-- The actual overlap immersion into the glued scheme. -/
def characterOverlapInclusion (c d : F.Cone) :
    Spec (CommRingCat.of (Localization.Away (F.overlapElement c d))) ⟶
      F.schemeGlueData.glued :=
  F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c

instance characterOverlapInclusion_isOpenImmersion (c d : F.Cone) :
    IsOpenImmersion (F.characterOverlapInclusion c d) := by
  dsimp [characterOverlapInclusion]
  infer_instance

/-- Every original ray label is retained in the intrinsic boundary. -/
def characterOverlapBoundary (c d : F.Cone) :
    LabelledCartierBoundary.{0, 0}
      (Spec (CommRingCat.of (Localization.Away (F.overlapElement c d)))) :=
  flatPullbackBoundary F.toricLogBoundary (F.characterOverlapInclusion c d)

/-- The full ray equations on the actual localization. -/
def characterOverlapEquations (c d : F.Cone) :
    Fin (Nat.card F.Ray) → Localization.Away (F.overlapElement c d) :=
  fun j => algebraMap (MvPolynomial s R) _ (chartRayEquations F c j)

theorem characterOverlap_schemeBase (c d : F.Cone) :
    F.characterOverlapInclusion c d ≫ F.schemeBase =
      Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away (F.overlapElement c d)))) := by
  rw [characterOverlapInclusion, Category.assoc, F.chart_schemeBase]
  change Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial s R) (Localization.Away (F.overlapElement c d)))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial s R))) = _
  rw [← Spec.map_comp]
  congr 1





theorem characterOverlapEquations_ideal (c d : F.Cone) (j : Fin (Nat.card F.Ray)) :
    ((F.characterOverlapBoundary c d).component
      ((Finite.equivFin F.Ray).symm j)).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso
        (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv
          (F.characterOverlapEquations c d j)} := by
  change ((F.rayIdeal ((Finite.equivFin F.Ray).symm j)).comap
    (F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c)).ideal _ = _
  rw [Scheme.IdealSheafData.comap_comp, F.rayIdeal_on_chart]
  change ((Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
    (Ideal.span {F.rayEquation c ((Finite.equivFin F.Ray).symm j)})).comap
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial s R)
        (Localization.Away (F.overlapElement c d)))))).ideal _ = _
  rw [Projective.IdealGlue.comap_specIdeal, Ideal.map_span, Set.image_singleton]
  simp [Projective.IdealGlue.specIdeal, Ideal.map_span, Set.image_singleton,
    characterOverlapEquations, chartRayEquations] <;> rfl

theorem characterOverlapEquations_regular (c d : F.Cone) (j : Fin (Nat.card F.Ray)) :
    Function.Injective (fun a => F.characterOverlapEquations c d j * a) := by
  let r : F.Ray := (Finite.equivFin F.Ray).symm j
  change Function.Injective (fun a =>
    algebraMap (MvPolynomial s R) (Localization.Away (F.overlapElement c d))
      (F.rayEquation c r) * a)
  by_cases h : ∃ i, F.basis c i = r.val
  · obtain ⟨i, hi⟩ := h
    rw [F.rayEquation_eq c r i hi]
    exact (Projective.ToricChart.localized_X_isRegular (F.overlapElement c d) i).1
  · rw [F.rayEquation_absent c r (by simpa only [not_exists] using h), map_one]
    -- Unchecked: after the equation-one rewrite, the injectivity goal is literal multiplication.
    intro a b hab
    exact (one_mul a).symm.trans (hab.trans (one_mul b))

/-- A retained common ray is sent to its unchanged original finite label. -/
def characterOverlapLabel (c d : F.Cone) :
    (F.commonRays c d) ↪ Fin (Nat.card F.Ray) where
  toFun i := (Finite.equivFin F.Ray) (F.rayOf c i.val)
  inj' i j h := by
    apply Subtype.ext
    exact rayOf_injective F c ((Finite.equivFin F.Ray).injective h)

theorem characterOverlapEquations_retained (c d : F.Cone) :
    (fun i => F.characterOverlapEquations c d (F.characterOverlapLabel c d i)) =
      Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d) := by
  funext i
  change algebraMap (MvPolynomial s R) (Localization.Away (F.overlapElement c d))
      (F.rayEquation c ((Finite.equivFin F.Ray).symm
        ((Finite.equivFin F.Ray) (F.rayOf c i.val)))) =
    algebraMap (MvPolynomial s R) (Localization.Away (F.overlapElement c d)) (X i.val)
  rw [Equiv.symm_apply_apply, F.rayEquation_present]

/-- The discarded labels have unit equations on this actual overlap. -/
theorem characterOverlapEquations_units (c d : F.Cone)
    (j : Fin (Nat.card F.Ray)) (hj : j ∉ Set.range (F.characterOverlapLabel c d)) :
    IsUnit (F.characterOverlapEquations c d j) := by
  let r : F.Ray := (Finite.equivFin F.Ray).symm j
  change IsUnit (algebraMap (MvPolynomial s R)
    (Localization.Away (F.overlapElement c d)) (F.rayEquation c r))
  by_cases h : ∃ i, F.basis c i = r.val
  · obtain ⟨i, hi⟩ := h
    have hi' : i ∉ F.commonRays c d := by
      intro hic
      apply hj
      refine ⟨⟨i, hic⟩, ?_⟩
      change (Finite.equivFin F.Ray) (F.rayOf c i) = j
      have hir : F.rayOf c i = r := Subtype.ext hi
      rw [hir]
      exact (Finite.equivFin F.Ray).apply_symm_apply j
    rw [F.rayEquation_eq c r i hi]
    exact F.isUnit_overlapPoint c d i hi'
  · rw [F.rayEquation_absent c r (by simpa only [not_exists] using h), map_one]
    exact isUnit_one

/-- Unit labels are removed only through the logarithmic quotient relation. -/
def characterOverlapLogEquiv (c d : F.Cone) :
    LogCotangent R (Localization.Away (F.overlapElement c d))
      (F.characterOverlapEquations c d) ≃ₗ[Localization.Away (F.overlapElement c d)]
    LogCotangent R (Localization.Away (F.overlapElement c d))
      (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d)) :=
  (LogCotangent.removeUnitLabelsEquiv R (Localization.Away (F.overlapElement c d))
    (F.characterOverlapEquations c d) (F.characterOverlapLabel c d)
    (F.characterOverlapEquations_units c d)).trans
      (LogCotangent.boundaryEquiv R (Localization.Away (F.overlapElement c d))
        (fun i => F.characterOverlapEquations c d (F.characterOverlapLabel c d i))
        (F.characterOverlapEquations_retained c d))

theorem characterOverlapLogEquiv_d (c d : F.Cone)
    (a : Localization.Away (F.overlapElement c d)) :
    F.characterOverlapLogEquiv c d
      (LogCotangent.d R _ (F.characterOverlapEquations c d) a) =
      LogCotangent.d R _
        (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d)) a := by
  simp only [characterOverlapLogEquiv, LinearEquiv.trans_apply,
    LogCotangent.removeUnitLabelsEquiv_d, LogCotangent.boundaryEquiv_d]

theorem characterOverlapLogEquiv_dlog (c d : F.Cone) (i : F.commonRays c d) :
    F.characterOverlapLogEquiv c d
      (LogCotangent.dlog R _ (F.characterOverlapEquations c d)
        (F.characterOverlapLabel c d i)) =
      LogCotangent.dlog R _
        (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d)) i := by
  simp only [characterOverlapLogEquiv, LinearEquiv.trans_apply,
    LogCotangent.removeUnitLabelsEquiv_dlog, LogCotangent.boundaryEquiv_dlog]

theorem characterOverlapLogEquiv_dlog_unit (c d : F.Cone)
    (j : Fin (Nat.card F.Ray)) (hj : j ∉ Set.range (F.characterOverlapLabel c d)) :
    F.characterOverlapLogEquiv c d
      (LogCotangent.dlog R _ (F.characterOverlapEquations c d) j) =
      Ring.inverse (F.characterOverlapEquations c d j) •
        LogCotangent.d R _
          (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d))
          (F.characterOverlapEquations c d j) := by
  simp only [characterOverlapLogEquiv, LinearEquiv.trans_apply,
    LogCotangent.removeUnitLabelsEquiv_dlog_omitted _ _ _ _ _ j hj,
    map_smul, LogCotangent.boundaryEquiv_d]

theorem characterOverlapEquations_isSMulRegular (c d : F.Cone) (j : Fin (Nat.card F.Ray)) :
    IsSMulRegular (LogCotangent R (Localization.Away (F.overlapElement c d))
      (F.characterOverlapEquations c d)) (F.characterOverlapEquations c d j) := by
  let b := (logCoordinateBasis R (Localization.Away (F.overlapElement c d))
    (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d))
    (F.overlapElement c d) (Function.Embedding.subtype _) (fun _ => rfl)).map
      (F.characterOverlapLogEquiv c d).symm
  apply Projective.ToricChart.basis_isSMulRegular b
  refine ⟨F.characterOverlapEquations_regular c d j, ?_⟩
  -- Unchecked: `intro` unfolds IsRightRegular without rewriting its function type.
  intro a b hab
  apply F.characterOverlapEquations_regular c d j
  exact (mul_comm _ a).trans (hab.trans (mul_comm b _))

/-- The actual scheme chart change preserves each original ray component. -/
theorem characterOverlapBoundary_comap (c d : F.Cone) (r : F.Ray) :
    ((F.characterOverlapBoundary c d).component r).val =
      ((F.characterOverlapBoundary d c).component r).val.comap
        (Spec.map (CommRingCat.ofHom (F.overlapHom c d).toRingHom)) := by
  change (F.rayIdeal r).comap (F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c) =
    ((F.rayIdeal r).comap (F.schemeGlueData.f d c ≫ F.schemeGlueData.ι d)).comap
      (F.schemeGlueData.t c d)
  rw [← Scheme.IdealSheafData.comap_comp]
  congr 1
  exact (F.schemeGlueData.glue_condition c d).symm

theorem characterOverlapEquations_boundaryMultiple (c d : F.Cone)
    (j : Fin (Nat.card F.Ray)) :
    IsBoundaryMultiple (F.characterOverlapEquations c d)
      (F.overlapHom c d (F.characterOverlapEquations d c j)) := by
  let r : F.Ray := (Finite.equivFin F.Ray).symm j
  change IsBoundaryMultiple (F.characterOverlapEquations c d)
    (F.overlapHom c d (algebraMap (MvPolynomial s R) _ (F.rayEquation d r)))
  by_cases hd : ∃ i, F.basis d i = r.val
  · obtain ⟨i, hi⟩ := hd
    rw [F.rayEquation_eq d r i hi, F.overlapHom_X]
    by_cases hc : ∃ l, F.basis c l = r.val
    · obtain ⟨l, hl⟩ := hc
      obtain ⟨v, hv⟩ := F.transitionPoint_common c d (F.overlapPoint c d)
        (F.isUnit_overlapPoint c d) l i (hi.trans hl.symm)
      refine Or.inr ⟨j, v, ?_⟩
      change F.transitionPoint c d (F.overlapPoint c d) i =
        (v : Localization.Away (F.overlapElement c d)) *
          algebraMap (MvPolynomial s R) _ (F.rayEquation c r)
      rw [F.rayEquation_eq c r l hl]
      exact hv
    · apply Or.inl
      apply F.isUnit_transitionPoint c d _ (F.isUnit_overlapPoint c d) i
      intro hic
      obtain ⟨l, hl⟩ := F.mem_commonRays.mp hic
      exact hc ⟨l, hl.trans hi⟩
  · rw [F.rayEquation_absent d r (by simpa only [not_exists] using hd), map_one, map_one]
    exact Or.inl isUnit_one

/-- Actual intrinsic cotangent sections on the overlap, in logarithmic coordinates. -/
def characterOverlapSections (c d : F.Cone) :
    (moduleSpecΓFunctor
      (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))).obj
        (logCotangentSheaf
          (Spec.map (CommRingCat.ofHom
            (algebraMap R (Localization.Away (F.overlapElement c d)))))
          (F.characterOverlapBoundary c d)) ≃ₗ[Localization.Away (F.overlapElement c d)]
      LogCotangent R (Localization.Away (F.overlapElement c d))
        (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d)) :=
  (logCotangentAffineSections R (Localization.Away (F.overlapElement c d))
    (F.characterOverlapBoundary c d) (F.characterOverlapEquations c d)
    (F.characterOverlapEquations_ideal c d) (F.characterOverlapEquations_regular c d)).trans
      (F.characterOverlapLogEquiv c d)

toric_normalize_identity_types in
/-- The actual affine scheme map, before discarding any unit label. -/
def characterOverlapIntrinsicTransport (c d : F.Cone) :
    LogCotangent R (Localization.Away (F.overlapElement d c))
      (F.characterOverlapEquations d c) →ₛₗ[(F.overlapHom c d).toRingHom]
    LogCotangent R (Localization.Away (F.overlapElement c d))
      (F.characterOverlapEquations c d) :=
  intrinsicAffineCotangentTransport R
    (Localization.Away (F.overlapElement d c)) (Localization.Away (F.overlapElement c d))
    (F.characterOverlapBoundary d c) (F.characterOverlapBoundary c d)
    (F.overlapHom c d) id (F.characterOverlapBoundary_comap c d)
    (F.characterOverlapEquations d c) (F.characterOverlapEquations c d)
    (F.characterOverlapEquations_ideal d c) (F.characterOverlapEquations_regular d c)
    (F.characterOverlapEquations_ideal c d) (F.characterOverlapEquations_regular c d)

theorem characterOverlapIntrinsicTransport_eq (c d : F.Cone)
    (m : LogCotangent R (Localization.Away (F.overlapElement d c))
      (F.characterOverlapEquations d c)) :
    F.characterOverlapIntrinsicTransport c d m =
      CommonResidue.logCotangentPullback
        (F.characterOverlapEquations d c) (F.characterOverlapEquations c d)
        (F.overlapHom c d) (F.characterOverlapEquations_boundaryMultiple c d) m :=
  intrinsicAffineCotangentTransport_eq_logCotangentPullback R
    (Localization.Away (F.overlapElement d c)) (Localization.Away (F.overlapElement c d))
    (F.characterOverlapBoundary d c) (F.characterOverlapBoundary c d)
    (F.overlapHom c d) (id : F.Ray → F.Ray) (F.characterOverlapBoundary_comap c d)
    (F.characterOverlapEquations d c) (F.characterOverlapEquations c d)
    (F.characterOverlapEquations_ideal d c) (F.characterOverlapEquations_regular d c)
    (F.characterOverlapEquations_ideal c d) (F.characterOverlapEquations_regular c d)
    (F.characterOverlapEquations_boundaryMultiple c d)
    (F.characterOverlapEquations_isSMulRegular c d) m

theorem characterOverlapIntrinsicTransport_d (c d : F.Cone)
    (a : Localization.Away (F.overlapElement d c)) :
    F.characterOverlapIntrinsicTransport c d
      (LogCotangent.d R _ (F.characterOverlapEquations d c) a) =
      LogCotangent.d R _ (F.characterOverlapEquations c d) (F.overlapHom c d a) := by
  rw [F.characterOverlapIntrinsicTransport_eq, logCotangentPullback_d]

/-- Intrinsic transport conjugated by the proved unit-label eliminations. -/
def characterOverlapCoordinateTransport (c d : F.Cone) :
    LogCotangent R (Localization.Away (F.overlapElement d c))
      (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c))
        →ₛₗ[(F.overlapHom c d).toRingHom]
    LogCotangent R (Localization.Away (F.overlapElement c d))
      (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d)) where
  toFun m := F.characterOverlapLogEquiv c d
    (F.characterOverlapIntrinsicTransport c d ((F.characterOverlapLogEquiv d c).symm m))
  map_add' m n := by simp only [map_add]
  map_smul' a m := by
    simp only [map_smul, (F.characterOverlapIntrinsicTransport c d).map_smulₛₗ]

theorem characterOverlapCoordinateTransport_d (c d : F.Cone)
    (a : Localization.Away (F.overlapElement d c)) :
    F.characterOverlapCoordinateTransport c d
      (LogCotangent.d R _
        (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c)) a) =
      LogCotangent.d R _
        (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d))
        (F.overlapHom c d a) := by
  have ha : (F.characterOverlapLogEquiv d c).symm
      (LogCotangent.d R _
        (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c)) a) =
      LogCotangent.d R _ (F.characterOverlapEquations d c) a := by
    apply (F.characterOverlapLogEquiv d c).injective
    rw [LinearEquiv.apply_symm_apply, F.characterOverlapLogEquiv_d]
  change F.characterOverlapLogEquiv c d
    (F.characterOverlapIntrinsicTransport c d ((F.characterOverlapLogEquiv d c).symm _)) = _
  rw [ha, F.characterOverlapIntrinsicTransport_d, F.characterOverlapLogEquiv_d]

end

end Projective.ToricChart.SmoothFan


/- ===== Response source block 09: intrinsic_character_overlap_claim.txt ===== -/

/-
STATIC CODE CLAIM; not compiled. This addition uses the actual affine overlap
boundary and the actual intrinsic pushforward. It depends on the complete
owned helper blocks, intrinsic_overlap_presentations_claim, and
overlap_open_claim. No arbitrary sheaf comparison or naturality premise is
introduced. The final theorem below is still a statement on intrinsic affine
overlap sections; its conversion to equality of restrictions on the actual
intersection open is a separate final step.
-/

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry Opposite MvPolynomial
open Projective.CommonResidue Projective.GeometricCohomology
open scoped BigOperators

noncomputable section

private local instance characterOverlapSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

/-- The actual intrinsic pullback from the glued scheme to its overlap. -/
def characterOverlapPushforward (c d : F.Cone) :
    logCotangentSheaf F.schemeBase F.toricLogBoundary ⟶
      (Scheme.Modules.pushforward (F.characterOverlapInclusion c d)).obj
        (logCotangentSheaf
          (Spec.map (CommRingCat.ofHom
            (algebraMap R (Localization.Away (F.overlapElement c d)))))
          (F.characterOverlapBoundary c d)) :=
  logCotangentPushforwardTo F.schemeBase F.toricLogBoundary
    (F.characterOverlapInclusion c d)
    (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away (F.overlapElement c d)))))
    (F.characterOverlap_schemeBase c d) (F.characterOverlapBoundary c d) id (fun _ => rfl)

/-- Restrict the intrinsic pullback to the whole affine overlap. -/
def characterOverlapSection (c d : F.Cone) (U : F.schemeGlueData.glued.Opens)
    (h : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      F.characterOverlapInclusion c d ⁻¹ᵁ U)
    (m : (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj (op U)) :
    (logCotangentSheaf
      (Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away (F.overlapElement c d)))))
      (F.characterOverlapBoundary c d)).val.obj (op ⊤) :=
  (logCotangentSheaf
    (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away (F.overlapElement c d)))))
    (F.characterOverlapBoundary c d)).val.map (homOfLE h).op
      ((F.characterOverlapPushforward c d).val.app (op U) m)

/-- The same actual section, in the proved localized logarithmic coordinates. -/
def characterOverlapCoordinates (c d : F.Cone) (U : F.schemeGlueData.glued.Opens)
    (h : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      F.characterOverlapInclusion c d ⁻¹ᵁ U)
    (m : (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj (op U)) :
    LogCotangent R (Localization.Away (F.overlapElement c d))
      (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d)) :=
  F.characterOverlapSections c d (F.characterOverlapSection c d U h m)

theorem characterOverlapSections_d (c d : F.Cone)
    (a : Localization.Away (F.overlapElement c d)) :
    F.characterOverlapSections c d
      (logCotangentD
        (Spec.map (CommRingCat.ofHom
          (algebraMap R (Localization.Away (F.overlapElement c d)))))
        (F.characterOverlapBoundary c d) (op ⊤)
        ((Scheme.ΓSpecIso
          (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv a)) =
      LogCotangent.d R _
        (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d)) a := by
  -- Unchecked: the affine section type is kept bundled until this final application.
  let e := logCotangentAffineSections R
    (Localization.Away (F.overlapElement c d))
    (F.characterOverlapBoundary c d) (F.characterOverlapEquations c d)
    (F.characterOverlapEquations_ideal c d) (F.characterOverlapEquations_regular c d)
  have hd := logCotangentAffineSections_d R
    (Localization.Away (F.overlapElement c d))
    (F.characterOverlapBoundary c d) (F.characterOverlapEquations c d)
    (F.characterOverlapEquations_ideal c d) (F.characterOverlapEquations_regular c d) a
  have he := congrArg (F.characterOverlapLogEquiv c d) hd
  exact he.trans (F.characterOverlapLogEquiv_d c d a)

/-- The normalization of an actual pulled-back frame is forced by its
intrinsic frame relation. No boundary label is discarded before this relation. -/
theorem characterOverlapCoordinates_frame (c d : F.Cone)
    (U : F.schemeGlueData.glued.Opens) (t : LogFrame F.toricLogBoundary U)
    (h : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      F.characterOverlapInclusion c d ⁻¹ᵁ U)
    (a : Localization.Away (F.overlapElement c d))
    (ha : IsBoundaryMultiple
      (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d)) a)
    (hv : (F.characterOverlapInclusion c d).appLE U ⊤ h t.value =
      (Scheme.ΓSpecIso
        (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv a) :
    F.characterOverlapCoordinates c d U h
      (logCotangentDlog F.schemeBase F.toricLogBoundary (op U) t) =
      boundarySymbol
        (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d)) a := by
  let p := Spec.map (CommRingCat.ofHom
    (algebraMap R (Localization.Away (F.overlapElement c d))))
  let t' := t.pullbackTo F.schemeBase F.toricLogBoundary
    (F.characterOverlapInclusion c d) (F.characterOverlapBoundary c d)
    id (fun _ => rfl) ⟨⊤, isAffineOpen_top _⟩ h
  have ht : t'.value =
      (Scheme.ΓSpecIso
        (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv a := by
    exact (LogFrame.pullbackTo_value F.schemeBase F.toricLogBoundary
      (F.characterOverlapInclusion c d) (F.characterOverlapBoundary c d)
      id (fun _ => rfl) t ⟨⊤, isAffineOpen_top _⟩ h).trans hv
  have hpull := logCotangentPushforwardTo_dlog_affine F.schemeBase F.toricLogBoundary
    (F.characterOverlapInclusion c d) p (F.characterOverlap_schemeBase c d)
    (F.characterOverlapBoundary c d) id (fun _ => rfl) (op U) t
      ⟨⊤, isAffineOpen_top _⟩ h
  change F.characterOverlapSections c d
    (F.characterOverlapSection c d U h
      (logCotangentDlog F.schemeBase F.toricLogBoundary (op U) t)) = _
  change F.characterOverlapSection c d U h
      (logCotangentDlog F.schemeBase F.toricLogBoundary (op U) t) =
    logCotangentDlog p (F.characterOverlapBoundary c d) (op ⊤) t' at hpull
  rw [hpull]
  apply boundarySymbol_unique _
    (Projective.ToricChart.chartBoundary_isSMulRegular (F.commonRays c d) (F.overlapElement c d))
    a ha
  have hrel := (logCotangentDerivation p (F.characterOverlapBoundary c d)).boundary (op ⊤) t'
  change t'.value • logCotangentDlog p (F.characterOverlapBoundary c d) (op ⊤) t' =
    logCotangentD p (F.characterOverlapBoundary c d) (op ⊤) t'.value at hrel
  rw [ht] at hrel
  have he := congrArg (F.characterOverlapSections c d) hrel
  -- Unchecked: this ascription selects the A-module on affine global sections.
  have hs := (F.characterOverlapSections c d).map_smul a
    (show (moduleSpecΓFunctor
        (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))).obj
        (logCotangentSheaf p (F.characterOverlapBoundary c d)) from
      logCotangentDlog p (F.characterOverlapBoundary c d) (op ⊤) t')
  change F.characterOverlapSections c d
      ((Scheme.ΓSpecIso
        (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv a •
        (show (logCotangentSheaf p (F.characterOverlapBoundary c d)).val.obj (op ⊤) from
          logCotangentDlog p (F.characterOverlapBoundary c d) (op ⊤) t')) =
    a • F.characterOverlapSections c d
      (logCotangentDlog p (F.characterOverlapBoundary c d) (op ⊤) t') at hs
  exact hs.symm.trans (he.trans (F.characterOverlapSections_d c d a))

end

section OrderedCoordinates

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [LinearOrder s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

theorem characterOverlapCoordinate_boundaryMultiple (c d : F.Cone) (i : s) :
    IsBoundaryMultiple
      (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d))
      (F.overlapPoint c d i) := by
  by_cases hi : i ∈ F.commonRays c d
  · exact Or.inr ⟨⟨i, hi⟩, 1, by simp⟩
  · exact Or.inl (F.isUnit_overlapPoint c d i hi)

theorem characterOverlapOtherCoordinate_boundaryMultiple (c d : F.Cone) (i : s) :
    IsBoundaryMultiple
      (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d))
      (F.overlapHom c d (F.overlapPoint d c i)) := by
  by_cases hi : i ∈ F.commonRays d c
  · exact F.overlapHom_boundaryMultiple c d ⟨i, hi⟩
  · apply Or.inl
    rw [F.overlapHom_X]
    exact F.isUnit_transitionPoint c d _ (F.isUnit_overlapPoint c d) i hi

theorem characterOverlapCoordinates_coordinate (c d : F.Cone) (i : s) :
    F.characterOverlapCoordinates c d (F.characterChartOpen c).1
      (F.characterOverlap_preimage_chart c d)
      (logCotangentDlog F.schemeBase F.toricLogBoundary (op (F.characterChartOpen c).1)
        (F.characterRayFrame c (F.rayOf c i))) =
      Projective.ToricChart.coordinateLog (F.commonRays c d) (F.overlapElement c d) i := by
  rw [F.characterOverlapCoordinates_frame c d (F.characterChartOpen c).1
    (F.characterRayFrame c (F.rayOf c i)) (F.characterOverlap_preimage_chart c d)
    (F.overlapPoint c d i) (F.characterOverlapCoordinate_boundaryMultiple c d i)
    (F.characterOverlap_appLE_coordinate c d i)]
  symm
  apply boundarySymbol_unique _
    (Projective.ToricChart.chartBoundary_isSMulRegular (F.commonRays c d) (F.overlapElement c d))
    _ (F.characterOverlapCoordinate_boundaryMultiple c d i)
  exact Projective.ToricChart.coordinateLog_relation
    (F.commonRays c d) (F.overlapElement c d) (F.isUnit_overlapPoint c d) i

theorem characterOverlapCoordinates_otherCoordinate (c d : F.Cone) (i : s) :
    F.characterOverlapCoordinates c d (F.characterChartOpen d).1
      (F.characterOverlap_preimage_otherChart c d)
      (logCotangentDlog F.schemeBase F.toricLogBoundary (op (F.characterChartOpen d).1)
        (F.characterRayFrame d (F.rayOf d i))) =
      ∑ j, ((F.basis d).repr (F.basis c j) i : Localization.Away (F.overlapElement c d)) •
        Projective.ToricChart.coordinateLog (F.commonRays c d) (F.overlapElement c d) j := by
  rw [F.characterOverlapCoordinates_frame c d (F.characterChartOpen d).1
    (F.characterRayFrame d (F.rayOf d i)) (F.characterOverlap_preimage_otherChart c d)
    (F.overlapHom c d (F.overlapPoint d c i))
    (F.characterOverlapOtherCoordinate_boundaryMultiple c d i)
    (F.characterOverlap_appLE_otherCoordinate c d i)]
  symm
  apply boundarySymbol_unique _
    (Projective.ToricChart.chartBoundary_isSMulRegular (F.commonRays c d) (F.overlapElement c d))
    _ (F.characterOverlapOtherCoordinate_boundaryMultiple c d i)
  rw [F.overlapHom_X]
  change Projective.ToricChart.laurentMonomial (F.overlapPoint c d)
      (fun j => (F.basis d).repr (F.basis c j) i) • _ =
    LogCotangent.d R _
      (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d))
      (Projective.ToricChart.laurentMonomial (F.overlapPoint c d)
        (fun j => (F.basis d).repr (F.basis c j) i))
  exact (Projective.ToricChart.d_laurentMonomial
    (F.commonRays c d) (F.overlapElement c d) (F.isUnit_overlapPoint c d)
    (fun j => (F.basis d).repr (F.basis c j) i)
    (F.overlapHom_negative_isUnit c d i)).symm

private theorem characterPairing_basis_sum (c d : F.Cone) (u : s → ℤ) (j : s) :
    ∑ i, dotProduct u (F.basis d i) * (F.basis d).repr (F.basis c j) i =
      dotProduct u (F.basis c j) := by
  have h := congrArg (fun v : s → ℤ => dotProduct u v)
    ((F.basis d).sum_repr (F.basis c j))
  calc
    _ = ∑ k, ∑ i, u k * ((F.basis d).repr (F.basis c j) i * F.basis d i k) := by
      simp only [dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      simpa only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum] using h

theorem characterOverlapCoordinates_chartSection (c d : F.Cone) (u : s → ℤ) :
    F.characterOverlapCoordinates c d (F.characterChartOpen c).1
      (F.characterOverlap_preimage_chart c d) (F.characterChartSection c u) =
      Projective.ToricChart.characterLog
        (F.commonRays c d) (F.overlapElement c d) (F.basis c) u := by
  change F.characterOverlapSections c d
    (F.characterOverlapSection c d (F.characterChartOpen c).1
      (F.characterOverlap_preimage_chart c d)
      (∑ i, dotProduct u (F.basis c i) •
        logCotangentDlog F.schemeBase F.toricLogBoundary (op (F.characterChartOpen c).1)
          (F.characterRayFrame c (F.rayOf c i)))) = _
  simp only [characterOverlapSection, map_sum, map_zsmul]
  change (∑ i, dotProduct u (F.basis c i) •
    F.characterOverlapCoordinates c d (F.characterChartOpen c).1
      (F.characterOverlap_preimage_chart c d)
      (logCotangentDlog F.schemeBase F.toricLogBoundary (op (F.characterChartOpen c).1)
        (F.characterRayFrame c (F.rayOf c i)))) = _
  simp only [F.characterOverlapCoordinates_coordinate,
    Projective.ToricChart.characterLog, Int.cast_smul_eq_zsmul]

theorem characterOverlapCoordinates_otherChartSection (c d : F.Cone) (u : s → ℤ) :
    F.characterOverlapCoordinates c d (F.characterChartOpen d).1
      (F.characterOverlap_preimage_otherChart c d) (F.characterChartSection d u) =
      Projective.ToricChart.characterLog
        (F.commonRays c d) (F.overlapElement c d) (F.basis c) u := by
  change F.characterOverlapSections c d
    (F.characterOverlapSection c d (F.characterChartOpen d).1
      (F.characterOverlap_preimage_otherChart c d)
      (∑ i, dotProduct u (F.basis d i) •
        logCotangentDlog F.schemeBase F.toricLogBoundary (op (F.characterChartOpen d).1)
          (F.characterRayFrame d (F.rayOf d i)))) = _
  simp only [characterOverlapSection, map_sum, map_zsmul]
  change (∑ i, dotProduct u (F.basis d i) •
    F.characterOverlapCoordinates c d (F.characterChartOpen d).1
      (F.characterOverlap_preimage_otherChart c d)
      (logCotangentDlog F.schemeBase F.toricLogBoundary (op (F.characterChartOpen d).1)
        (F.characterRayFrame d (F.rayOf d i)))) = _
  simp only [F.characterOverlapCoordinates_otherCoordinate]
  have hz (n : ℤ)
      (m : LogCotangent R (Localization.Away (F.overlapElement c d))
        (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d))) :
      n • m = (n : Localization.Away (F.overlapElement c d)) • m := by
    rw [Int.cast_smul_eq_zsmul]
  simp only [hz, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_smul]
  congr 1
  have h := congrArg (fun n : ℤ => (n : Localization.Away (F.overlapElement c d)))
    (characterPairing_basis_sum F c d u j)
  simpa only [Int.cast_sum, Int.cast_mul] using h

/-- Agreement of the actual intrinsic affine pullbacks of the two regular
local character sections. -/
theorem characterChartSection_overlap_intrinsic (c d : F.Cone) (u : s → ℤ) :
    F.characterOverlapSection c d (F.characterChartOpen c).1
      (F.characterOverlap_preimage_chart c d) (F.characterChartSection c u) =
    F.characterOverlapSection c d (F.characterChartOpen d).1
      (F.characterOverlap_preimage_otherChart c d) (F.characterChartSection d u) := by
  apply (F.characterOverlapSections c d).injective
  exact (F.characterOverlapCoordinates_chartSection c d u).trans
    (F.characterOverlapCoordinates_otherChartSection c d u).symm

end OrderedCoordinates

end Projective.ToricChart.SmoothFan


/- ===== Response source block 10: intrinsic_open_transport_claim.txt ===== -/

/- Static, uncompiled additions. The derived injectivity below uses the
accepted logCotangentPullbackTo_isIso proof; no IsIso premise is supplied. -/

namespace Projective.GeometricCohomology

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe v w

private local instance characterRestrictionSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

theorem characterRestrictAdjunction_section
    {X Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (N : Y.Modules) (b : M.restrict j ⟶ N)
    (U : X.Opens) (V : Y.Opens) (h : V ≤ j ⁻¹ᵁ U)
    (m : M.val.obj (op U)) :
    b.val.app (op V)
        (M.val.map (homOfLE ((j.image_mono h).trans (j.image_preimage_le U))).op m) =
      N.val.map (homOfLE h).op
        (((Scheme.Modules.restrictAdjunction j).homEquiv _ _ b).val.app (op U) m) := by
  change b.val.app (op V)
      (M.val.map (homOfLE ((j.image_mono h).trans (j.image_preimage_le U))).op m) =
    N.val.map (homOfLE h).op
      (b.val.app (op (j ⁻¹ᵁ U))
        (M.val.map (homOfLE (j.image_preimage_le U)).op m))
  rw [← PresheafOfModules.naturality_apply b.val (homOfLE h).op]
  change b.val.app (op V)
      (M.val.map (homOfLE ((j.image_mono h).trans (j.image_preimage_le U))).op m) =
    b.val.app (op V)
      (M.val.map (j.opensFunctor.map (homOfLE h)).op
        (M.val.map (homOfLE (j.image_preimage_le U)).op m))
  congr 1
  rw [← PresheafOfModules.map_comp_apply]
  congr 1


/-- Transport equality of two restrictions across an equality of their target opens. -/
private theorem characterRestriction_eq_of_eq
    {X : Scheme} (M : X.Modules) {U V W W' : X.Opens}
    (e : W = W') (hU : W ≤ U) (hV : W ≤ V)
    (hU' : W' ≤ U) (hV' : W' ≤ V)
    (x : M.val.obj (op U)) (y : M.val.obj (op V))
    (h : M.val.map (homOfLE hU).op x = M.val.map (homOfLE hV).op y) :
    M.val.map (homOfLE hU').op x = M.val.map (homOfLE hV').op y := by
  subst W'
  exact h

/-- Equality after the actual intrinsic pullback along an open immersion
detects equality of the original sections on its image. -/
theorem logCotangentOpen_eq_of_pullback
    {R : Type} [CommRing R] {X Y : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R))
    (B : LabelledCartierBoundary.{0, v} X)
    (j : Y ⟶ X) [IsOpenImmersion j]
    (pY : Y ⟶ Spec (CommRingCat.of R)) (hp : j ≫ pX = pY)
    (C : LabelledCartierBoundary.{0, w} Y) (e : B.J ≃ C.J)
    (hC : ∀ a, (C.component (e a)).val = (B.component a).val.comap j)
    (U V : X.Opens)
    (hU : (⊤ : Y.Opens) ≤ j ⁻¹ᵁ U)
    (hV : (⊤ : Y.Opens) ≤ j ⁻¹ᵁ V)
    (x : (logCotangentSheaf pX B).val.obj (op U))
    (y : (logCotangentSheaf pX B).val.obj (op V))
    (h : (logCotangentSheaf pY C).val.map (homOfLE hU).op
        ((logCotangentPushforwardTo pX B j pY hp C e hC).val.app (op U) x) =
      (logCotangentSheaf pY C).val.map (homOfLE hV).op
        ((logCotangentPushforwardTo pX B j pY hp C e hC).val.app (op V) y)) :
    (logCotangentSheaf pX B).val.map
        (homOfLE ((j.image_mono hU).trans (j.image_preimage_le U))).op x =
      (logCotangentSheaf pX B).val.map
        (homOfLE ((j.image_mono hV).trans (j.image_preimage_le V))).op y := by
  let M := logCotangentSheaf pX B
  let N := logCotangentSheaf pY C
  let phi := logCotangentPushforwardTo pX B j pY hp C e hC
  let a : (Scheme.Modules.pullback j).obj M ⟶ N :=
    ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm phi
  haveI : IsIso a := logCotangentPullbackTo_isIso pX B j pY hp C e hC
  let b : M.restrict j ⟶ N :=
    (Scheme.Modules.restrictFunctorIsoPullback j).hom.app M ≫ a
  haveI : IsIso b := by dsimp [b]; infer_instance
  have hb : (Scheme.Modules.restrictAdjunction j).homEquiv _ _ b = phi := by
    change (Scheme.Modules.restrictAdjunction j).homEquiv _ _
      ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app M ≫ a) = phi
    rw [Adjunction.homEquiv_naturality_right]
    rw [show (Scheme.Modules.restrictAdjunction j).homEquiv _ _
        ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app M) =
        (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M from
      Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ _]
    change (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _ a = phi
    exact ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).apply_symm_apply phi
  apply (ConcreteCategory.bijective_of_isIso (b.app ⊤)).injective
  change b.val.app (op ⊤)
      (M.val.map (homOfLE ((j.image_mono hU).trans (j.image_preimage_le U))).op x) =
    b.val.app (op ⊤)
      (M.val.map (homOfLE ((j.image_mono hV).trans (j.image_preimage_le V))).op y)
  rw [characterRestrictAdjunction_section j M N b U ⊤ hU x,
    characterRestrictAdjunction_section j M N b V ⊤ hV y, hb]
  exact h

end

end Projective.GeometricCohomology


/- ===== Response source block 11: character_overlap_final_claim.txt ===== -/

/- Static, uncompiled addition after the actual affine overlap constructions
and logCotangentOpen_eq_of_pullback.  No overlap premise is introduced. -/

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology

noncomputable section

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [ds : DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

/-- The actual regular local character sections agree on the actual
intersection of the affine chart images. -/
theorem characterChartSection_overlap (c d : F.Cone) (u : s → ℤ) :
    (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map
        (homOfLE (inf_le_left :
          (F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1 ≤
            (F.characterChartOpen c).1)).op
        (F.characterChartSection c u) =
      (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map
        (homOfLE (inf_le_right :
          (F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1 ≤
            (F.characterChartOpen d).1)).op
        (F.characterChartSection d u) := by
  classical
  let o : LinearOrder s := linearOrderOfSTO WellOrderingRel
  letI : LinearOrder s :=
    { o with
      toDecidableEq := ds
      compare := fun a b => compareOfLessAndEq a b
      compare_eq_compareOfLessAndEq := by intros; rfl }
  have h := F.characterChartSection_overlap_intrinsic c d u
  have h' := logCotangentOpen_eq_of_pullback
    F.schemeBase F.toricLogBoundary (F.characterOverlapInclusion c d)
    (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away (F.overlapElement c d)))))
    (F.characterOverlap_schemeBase c d) (F.characterOverlapBoundary c d)
    (Equiv.refl F.Ray) (fun _ => rfl)
    (F.characterChartOpen c).1 (F.characterChartOpen d).1
    (F.characterOverlap_preimage_chart c d)
    (F.characterOverlap_preimage_otherChart c d)
    (F.characterChartSection c u) (F.characterChartSection d u)
    (by
      change F.characterOverlapSection c d (F.characterChartOpen c).1
          (F.characterOverlap_preimage_chart c d) (F.characterChartSection c u) =
        F.characterOverlapSection c d (F.characterChartOpen d).1
          (F.characterOverlap_preimage_otherChart c d) (F.characterChartSection d u)
      exact h)
  have hopen : (F.characterOverlapInclusion c d) ''ᵁ ⊤ =
      (F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1 :=
    F.characterOverlapOpen_eq c d
  -- Unchecked: transport is performed at abstract opens to avoid a dependent simp rewrite.
  exact characterRestriction_eq_of_eq
    (logCotangentSheaf F.schemeBase F.toricLogBoundary) hopen _ _
    inf_le_left inf_le_right (F.characterChartSection c u) (F.characterChartSection d u) h'

end

end Projective.ToricChart.SmoothFan


/- ===== Response source block 12: intrinsic_overlap_forms_claim.txt ===== -/

/-
STATIC CODE CLAIM; not compiled. This follows intrinsic_affine_transport_claim
and intrinsic_overlap_presentations_claim in the original owned source. It
identifies the actual intrinsic overlap map with algebraic logarithmic
pullback before invoking characterFormsEquiv_pullback.
-/

namespace Projective.GeometricCohomology

open CategoryTheory AlgebraicGeometry Opposite
open Projective.CommonResidue

noncomputable section

/-- Small generator equation used before specializing an exterior equivalence. -/
private theorem characterExteriorEquiv_generator
    {A : Type*} [CommRing A] {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) (q : Nat) (v : Fin q → M) :
    exteriorEquiv A e q (exteriorPower.ιMulti A q v) =
      exteriorPower.ιMulti A q (fun i => e (v i)) := by
  change exteriorPower.map q e.toLinearMap (exteriorPower.ιMulti A q v) = _
  rw [exteriorPower.map_apply_ιMulti]
  rfl

private theorem characterExteriorEquiv_symm_generator
    {A : Type*} [CommRing A] {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) (q : Nat) (v : Fin q → N) :
    (exteriorEquiv A e q).symm (exteriorPower.ιMulti A q v) =
      exteriorPower.ιMulti A q (fun i => e.symm (v i)) := by
  change exteriorPower.map q e.symm.toLinearMap (exteriorPower.ιMulti A q v) = _
  rw [exteriorPower.map_apply_ιMulti]
  rfl

/-- Semilinear exterior maps are determined by decomposable wedges. -/
private theorem characterExteriorSemilinear_ext
    {A B : Type*} [CommRing A] [CommRing B]
    {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module B N] (ψ : A →+* B) (q : Nat)
    (L K : (⋀[A]^q M) →ₛₗ[ψ] N)
    (h : ∀ v : Fin q → M,
      L (exteriorPower.ιMulti A q v) = K (exteriorPower.ιMulti A q v)) : L = K := by
  letI : Module A N := Module.compHom N ψ
  let L' : (⋀[A]^q M) →ₗ[A] N :=
    { toFun := L, map_add' := L.map_add, map_smul' := L.map_smulₛₗ }
  let K' : (⋀[A]^q M) →ₗ[A] N :=
    { toFun := K, map_add' := K.map_add, map_smul' := K.map_smulₛₗ }
  have h' : L' = K' := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    exact h v
  exact DFunLike.ext _ _ (fun m => LinearMap.congr_fun h' m)

end

end Projective.GeometricCohomology

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry Opposite MvPolynomial
open Projective.CommonResidue Projective.GeometricCohomology

noncomputable section

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [LinearOrder s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

theorem characterOverlapCoordinateTransport_eq (c d : F.Cone)
    (m : LogCotangent R (Localization.Away (F.overlapElement d c))
      (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c))) :
    F.characterOverlapCoordinateTransport c d m =
      CommonResidue.logCotangentPullback
        (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c))
        (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d))
        (F.overlapHom c d) (F.overlapHom_boundaryMultiple c d) m := by
  -- Unchecked: the algebraic pullback witness is passed explicitly in each generator equation.
  let L := F.characterOverlapCoordinateTransport c d
  let K : LogCotangent R (Localization.Away (F.overlapElement d c))
      (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c))
        →ₛₗ[(F.overlapHom c d).toRingHom]
      LogCotangent R (Localization.Away (F.overlapElement c d))
        (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d)) :=
    { toFun := CommonResidue.logCotangentPullback
        (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c))
        (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d))
        (F.overlapHom c d) (F.overlapHom_boundaryMultiple c d)
      map_add' := (CommonResidue.logCotangentPullback _ _ _ _).map_add
      map_smul' := logCotangentPullback_smul _ _ _ _ }
  have h : L = K := by
    apply Projective.GeometricCohomology.logCotangent_semilinear_ext_d _ _ (F.overlapHom c d)
    · intro a
      exact (F.characterOverlapCoordinateTransport_d c d a).trans
        (logCotangentPullback_d
          (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c))
          (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d))
          (F.overlapHom c d) (F.overlapHom_boundaryMultiple c d) a).symm
    · intro i
      let A := Localization.Away (F.overlapElement d c)
      let y : F.commonRays d c → A :=
        Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c)
      apply Projective.ToricChart.boundaryMultiple_isSMulRegular
        (F.commonRays c d) (F.overlapElement c d) _ (F.overlapHom_boundaryMultiple c d i)
      change (F.overlapHom c d).toRingHom (y i) • L (LogCotangent.dlog R A y i) =
        (F.overlapHom c d).toRingHom (y i) • K (LogCotangent.dlog R A y i)
      calc
        (F.overlapHom c d).toRingHom (y i) • L (LogCotangent.dlog R A y i) =
            L (y i • LogCotangent.dlog R A y i) :=
          (L.map_smulₛₗ (y i) (LogCotangent.dlog R A y i)).symm
        _ = L (LogCotangent.d R A y (y i)) :=
          congrArg L (LogCotangent.relation R A y i)
        _ = K (LogCotangent.d R A y (y i)) :=
          (F.characterOverlapCoordinateTransport_d c d (y i)).trans
            (logCotangentPullback_d
              (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c))
              (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d))
              (F.overlapHom c d) (F.overlapHom_boundaryMultiple c d) (y i)).symm
        _ = K (y i • LogCotangent.dlog R A y i) :=
          congrArg K (LogCotangent.relation R A y i).symm
        _ = (F.overlapHom c d).toRingHom (y i) • K (LogCotangent.dlog R A y i) :=
          K.map_smulₛₗ (y i) (LogCotangent.dlog R A y i)
  exact LinearMap.congr_fun h m

toric_normalize_identity_types in
/-- The full-label all-degree map is defined from the actual intrinsic
omegaLogPushforwardTo. -/
def characterOverlapIntrinsicFormsTransport (c d : F.Cone) (q : Nat) :
    LogForms R (Localization.Away (F.overlapElement d c))
      (F.characterOverlapEquations d c) q →ₛₗ[(F.overlapHom c d).toRingHom]
    LogForms R (Localization.Away (F.overlapElement c d))
      (F.characterOverlapEquations c d) q :=
  intrinsicAffineFormsTransport R
    (Localization.Away (F.overlapElement d c)) (Localization.Away (F.overlapElement c d))
    (F.characterOverlapBoundary d c) (F.characterOverlapBoundary c d)
    (F.overlapHom c d) id (F.characterOverlapBoundary_comap c d)
    (F.characterOverlapEquations d c) (F.characterOverlapEquations c d)
    (F.characterOverlapEquations_ideal d c) (F.characterOverlapEquations_regular d c)
    (F.characterOverlapEquations_ideal c d) (F.characterOverlapEquations_regular c d) q

theorem characterOverlapIntrinsicFormsTransport_ιMulti (c d : F.Cone) (q : Nat)
    (m : Fin q → LogCotangent R (Localization.Away (F.overlapElement d c))
      (F.characterOverlapEquations d c)) :
    F.characterOverlapIntrinsicFormsTransport c d q
      (exteriorPower.ιMulti (Localization.Away (F.overlapElement d c)) q m) =
      exteriorPower.ιMulti (Localization.Away (F.overlapElement c d)) q
        (fun i => F.characterOverlapIntrinsicTransport c d (m i)) :=
  intrinsicAffineFormsTransport_ιMulti R
    (Localization.Away (F.overlapElement d c)) (Localization.Away (F.overlapElement c d))
    (F.characterOverlapBoundary d c) (F.characterOverlapBoundary c d)
    (F.overlapHom c d) (id : F.Ray → F.Ray) (F.characterOverlapBoundary_comap c d)
    (F.characterOverlapEquations d c) (F.characterOverlapEquations c d)
    (F.characterOverlapEquations_ideal d c) (F.characterOverlapEquations_regular d c)
    (F.characterOverlapEquations_ideal c d) (F.characterOverlapEquations_regular c d) q m

/-- The actual intrinsic map in common-ray coordinates, obtained only after
the retained full-label affine presentation and its proved unit relations. -/
def characterOverlapFormsTransport (c d : F.Cone) (q : Nat) :
    LogForms R (Localization.Away (F.overlapElement d c))
      (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c)) q
        →ₛₗ[(F.overlapHom c d).toRingHom]
    LogForms R (Localization.Away (F.overlapElement c d))
      (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d)) q where
  toFun m := exteriorEquiv (Localization.Away (F.overlapElement c d))
    (F.characterOverlapLogEquiv c d) q
    (F.characterOverlapIntrinsicFormsTransport c d q
      ((exteriorEquiv (Localization.Away (F.overlapElement d c))
        (F.characterOverlapLogEquiv d c) q).symm m))
  map_add' m n := by simp only [map_add]
  map_smul' a m := by
    simp only [map_smul, (F.characterOverlapIntrinsicFormsTransport c d q).map_smulₛₗ]

theorem characterOverlapFormsTransport_ιMulti (c d : F.Cone) (q : Nat)
    (m : Fin q → LogCotangent R (Localization.Away (F.overlapElement d c))
      (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c))) :
    F.characterOverlapFormsTransport c d q
      (exteriorPower.ιMulti (Localization.Away (F.overlapElement d c)) q m) =
      exteriorPower.ιMulti (Localization.Away (F.overlapElement c d)) q
        (fun i => F.characterOverlapCoordinateTransport c d (m i)) := by
  -- Unchecked: only the final function equality unfolds the coordinate transport.
  let eA := F.characterOverlapLogEquiv d c
  let eV := F.characterOverlapLogEquiv c d
  let kA := exteriorEquiv (Localization.Away (F.overlapElement d c)) eA q
  let kV := exteriorEquiv (Localization.Away (F.overlapElement c d)) eV q
  let T := F.characterOverlapIntrinsicFormsTransport c d q
  have hA := characterExteriorEquiv_symm_generator eA q m
  have hT := F.characterOverlapIntrinsicFormsTransport_ιMulti c d q
    (fun i => eA.symm (m i))
  have hV := characterExteriorEquiv_generator eV q
    (fun i => F.characterOverlapIntrinsicTransport c d (eA.symm (m i)))
  have h1 := congrArg (fun x => kV (T x)) hA
  have h2 := congrArg kV hT
  change kV (T (kA.symm
      (exteriorPower.ιMulti (Localization.Away (F.overlapElement d c)) q m))) = _
  exact h1.trans (h2.trans hV)

/-- The required all-degree intrinsic-to-algebraic comparison on the actual
change-of-chart ring map. -/
theorem characterOverlapFormsTransport_eq (c d : F.Cone) (q : Nat)
    (m : LogForms R (Localization.Away (F.overlapElement d c))
      (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c)) q) :
    F.characterOverlapFormsTransport c d q m =
      logPullback
        (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c))
        (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d))
        (F.overlapHom c d) (F.overlapHom_boundaryMultiple c d) q m := by
  -- Unchecked: the small semilinear extensionality lemma avoids changing scalar instances here.
  let A := Localization.Away (F.overlapElement d c)
  let V := Localization.Away (F.overlapElement c d)
  let y := Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c)
  let z := Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d)
  let ψ := F.overlapHom c d
  let hb := F.overlapHom_boundaryMultiple c d
  let L := F.characterOverlapFormsTransport c d q
  let K : LogForms R A y q →ₛₗ[ψ.toRingHom] LogForms R V z q :=
    { toFun := logPullback y z ψ hb q
      map_add' := (logPullback y z ψ hb q).map_add
      map_smul' := logPullback_smul y z ψ hb q }
  have h : L = K := by
    apply characterExteriorSemilinear_ext ψ.toRingHom q
    intro v
    have hL := F.characterOverlapFormsTransport_ιMulti c d q v
    have hK := logPullback_ιMulti y z ψ hb q v
    have hv : (fun i => F.characterOverlapCoordinateTransport c d (v i)) =
        (fun i => logCotangentPullback y z ψ hb (v i)) := by
      funext i
      exact F.characterOverlapCoordinateTransport_eq c d (v i)
    have hW := congrArg (exteriorPower.ιMulti V q) hv
    exact hL.trans (hW.trans hK.symm)
  exact LinearMap.congr_fun h m

/-- Only after the intrinsic comparison is established is the algebraic
character-coordinate naturality theorem applied. -/
theorem characterOverlapFormsTransport_coordinates (c d : F.Cone) (q : Nat)
    (m : LogForms R (Localization.Away (F.overlapElement d c))
      (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c)) q) :
    Projective.ToricChart.characterFormsEquiv
      (F.commonRays c d) (F.overlapElement c d)
      (F.isUnit_overlapPoint c d) (F.basis c) q
      (F.characterOverlapFormsTransport c d q m) =
      Finsupp.mapRange (F.overlapHom c d) (map_zero (F.overlapHom c d))
        (Projective.ToricChart.characterFormsEquiv
          (F.commonRays d c) (F.overlapElement d c)
          (F.isUnit_overlapPoint d c) (F.basis d) q m) := by
  rw [F.characterOverlapFormsTransport_eq]
  exact F.overlap_characterFormsEquiv_pullback c d q m

theorem characterOverlapFormsTransport_basis_vector (c d : F.Cone) (q : Nat)
    (S : Set.powersetCard s q) :
    Projective.ToricChart.characterFormsEquiv
      (F.commonRays c d) (F.overlapElement c d)
      (F.isUnit_overlapPoint c d) (F.basis c) q
      (F.characterOverlapFormsTransport c d q
        ((Projective.ToricChart.characterBasis
          (F.commonRays d c) (F.overlapElement d c)
          (F.isUnit_overlapPoint d c) (F.basis d)).exteriorPower q S)) =
      Finsupp.single S 1 := by
  rw [F.characterOverlapFormsTransport_coordinates,
    Projective.ToricChart.characterFormsEquiv_basis_vector]
  simp

end

end Projective.ToricChart.SmoothFan


/- ===== Response source block 13: global_gluing_dependent_claim.txt ===== -/

/-
STATIC CODE CLAIM — NOT ELABORATED OR KERNEL CHECKED.

This block is designed to follow the corrected canonical-source helpers and
characterChartSection helpers in the owned source, and the actual overlap
proof in character_overlap_final_claim.txt.  The preceding theorem has header:

theorem characterChartSection_overlap (c d : F.Cone) (u : s → ℤ) :
    (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map
        (homOfLE (inf_le_left :
          (F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1 ≤
            (F.characterChartOpen c).1)).op
        (F.characterChartSection c u) =
      (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map
        (homOfLE (inf_le_right :
          (F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1 ≤
            (F.characterChartOpen d).1)).op
        (F.characterChartSection d u)

No axiom or hypothesis for this theorem is introduced below.  The actual
overlap proof is a preceding code claim, not an extra premise.  No declaration
in this block has been compiled.  The original source is untouched.
-/

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology
open scoped TensorProduct BigOperators

noncomputable section

private local instance characterGlobalSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

theorem characterChartOpen_cover :
    (⊤ : F.schemeGlueData.glued.Opens) ≤
      ⨆ c : F.Cone, (F.characterChartOpen c).1 := by
  intro x hx
  obtain ⟨c, y, rfl⟩ := F.schemeGlueData.ι_jointly_surjective x
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨c, ⟨y, trivial, rfl⟩⟩

private theorem characterGlobalSection_exists (u : s → ℤ) :
    ∃ z : (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj (op ⊤),
      ∀ c : F.Cone,
        (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map
          (homOfLE (le_top : (F.characterChartOpen c).1 ≤ ⊤)).op z =
            F.characterChartSection c u := by
  let G := (baseLinear F.schemeBase).obj
    (logCotangentSheaf F.schemeBase F.toricLogBoundary)
  -- Unchecked: the two explicit `change`s use the section carriers of `baseLinear`.
  let t : ∀ c : F.Cone, G.obj.obj (op (F.characterChartOpen c).1) :=
    fun c => F.characterChartSection c u
  have ht (c d : F.Cone) :
      G.obj.map (TopologicalSpace.Opens.infLELeft
        (F.characterChartOpen c).1 (F.characterChartOpen d).1).op (t c) =
      G.obj.map (TopologicalSpace.Opens.infLERight
        (F.characterChartOpen c).1 (F.characterChartOpen d).1).op (t d) := by
    change (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map
        (homOfLE (inf_le_left :
          (F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1 ≤
            (F.characterChartOpen c).1)).op (F.characterChartSection c u) =
      (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map
        (homOfLE (inf_le_right :
          (F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1 ≤
            (F.characterChartOpen d).1)).op (F.characterChartSection d u)
    exact F.characterChartSection_overlap c d u
  have h := G.existsUnique_gluing'
    (fun c : F.Cone => (F.characterChartOpen c).1) ⊤
    (fun c => homOfLE (le_top : (F.characterChartOpen c).1 ≤ ⊤))
    F.characterChartOpen_cover t ht
  obtain ⟨z, hz, _⟩ := h
  refine ⟨z, ?_⟩
  intro c
  change G.obj.map (homOfLE (le_top : (F.characterChartOpen c).1 ≤ ⊤)).op z = t c
  exact hz c

def characterGlobalSection (u : s → ℤ) :
    (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj (op ⊤) :=
  (F.characterGlobalSection_exists u).choose

theorem characterGlobalSection_on_chart (u : s → ℤ) (c : F.Cone) :
    (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map
      (homOfLE (le_top : (F.characterChartOpen c).1 ≤ ⊤)).op
        (F.characterGlobalSection u) = F.characterChartSection c u :=
  (F.characterGlobalSection_exists u).choose_spec c

private theorem characterGlobalSections_ext
    (a b : (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj (op ⊤))
    (h : ∀ c : F.Cone,
      (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map
          (homOfLE (le_top : (F.characterChartOpen c).1 ≤ ⊤)).op a =
        (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map
          (homOfLE (le_top : (F.characterChartOpen c).1 ≤ ⊤)).op b) :
    a = b := by
  let G := (baseLinear F.schemeBase).obj
    (logCotangentSheaf F.schemeBase F.toricLogBoundary)
  exact G.eq_of_locally_eq'
    (fun c : F.Cone => (F.characterChartOpen c).1) ⊤
    (fun c => homOfLE (le_top : (F.characterChartOpen c).1 ≤ ⊤))
    F.characterChartOpen_cover a b h

theorem characterGlobalSection_add (u v : s → ℤ) :
    F.characterGlobalSection (u + v) =
      F.characterGlobalSection u + F.characterGlobalSection v := by
  apply F.characterGlobalSections_ext
  intro c
  rw [map_add, F.characterGlobalSection_on_chart,
    F.characterGlobalSection_on_chart, F.characterGlobalSection_on_chart,
    F.characterChartSection_add]

theorem characterGlobalSection_zsmul (z : ℤ) (u : s → ℤ) :
    F.characterGlobalSection (z • u) = z • F.characterGlobalSection u := by
  apply F.characterGlobalSections_ext
  intro c
  rw [map_zsmul, F.characterGlobalSection_on_chart, F.characterGlobalSection_on_chart]
  exact (F.characterChartLinear c).map_smul z u

def characterGlobalLinear : (s → ℤ) →ₗ[ℤ]
    (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj (op ⊤) where
  toFun := F.characterGlobalSection
  map_add' := F.characterGlobalSection_add
  map_smul' := F.characterGlobalSection_zsmul

def characterSection (U : F.schemeGlueData.glued.Opensᵒᵖ) (u : s → ℤ) :
    (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj U :=
  (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map
    (homOfLE (le_top : U.unop ≤ ⊤)).op (F.characterGlobalSection u)

theorem characterSection_restrict
    {U V : F.schemeGlueData.glued.Opensᵒᵖ} (i : U ⟶ V) (u : s → ℤ) :
    (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map i
        (F.characterSection U u) = F.characterSection V u := by
  unfold characterSection
  rw [← PresheafOfModules.map_comp_apply]
  congr 1


def characterWedge (q : Nat) (U : F.schemeGlueData.glued.Opensᵒᵖ)
    (u : Fin q → s → ℤ) : (omegaLog F.schemeBase F.toricLogBoundary q).val.obj U :=
  sheafExteriorSection (logCotangentSheaf F.schemeBase F.toricLogBoundary)
    q U (fun i => F.characterSection U (u i))

theorem characterWedge_restrict (q : Nat)
    {U V : F.schemeGlueData.glued.Opensᵒᵖ} (i : U ⟶ V) (u : Fin q → s → ℤ) :
    (omegaLog F.schemeBase F.toricLogBoundary q).val.map i
        (F.characterWedge q U u) = F.characterWedge q V u := by
  -- Unchecked: only the definitional abbreviation `omegaLog` is exposed here.
  let L := logCotangentSheaf F.schemeBase F.toricLogBoundary
  change (sheafExterior L q).val.map i
      (sheafExteriorSection L q U (fun k => F.characterSection U (u k))) =
    sheafExteriorSection L q V (fun k => F.characterSection V (u k))
  have hr := sheafExteriorSection_restrict L q i
    (fun k => F.characterSection U (u k))
  have hv : (fun k => L.val.map i (F.characterSection U (u k))) =
      (fun k => F.characterSection V (u k)) := by
    funext k
    exact F.characterSection_restrict i (u k)
  exact hr.trans (congrArg (sheafExteriorSection L q V) hv)

def characterGlobalWedge (q : Nat) (u : Fin q → s → ℤ) :
    (omegaLog F.schemeBase F.toricLogBoundary q).val.obj (op ⊤) :=
  sheafExteriorSection (logCotangentSheaf F.schemeBase F.toricLogBoundary)
    q (op ⊤) (fun i => F.characterGlobalSection (u i))

theorem characterGlobalWedge_on_chart
    (q : Nat) (u : Fin q → s → ℤ) (c : F.Cone) :
    (omegaLog F.schemeBase F.toricLogBoundary q).val.map
      (homOfLE (le_top : (F.characterChartOpen c).1 ≤ ⊤)).op
        (F.characterGlobalWedge q u) = F.characterChartWedge c q u := by
  -- Unchecked: chart-section carriers are identified before applying restriction.
  let L := logCotangentSheaf F.schemeBase F.toricLogBoundary
  let V := op (F.characterChartOpen c).1
  let i : op (⊤ : F.schemeGlueData.glued.Opens) ⟶ V :=
    (homOfLE (le_top : (F.characterChartOpen c).1 ≤ ⊤)).op
  change (sheafExterior L q).val.map i
      (sheafExteriorSection L q (op ⊤) (fun k => F.characterGlobalSection (u k))) =
    sheafExteriorSection L q V (fun k => F.characterChartSection c (u k))
  have hr := sheafExteriorSection_restrict L q i
    (fun k => F.characterGlobalSection (u k))
  have hv : (fun k => L.val.map i (F.characterGlobalSection (u k))) =
      (fun k => F.characterChartSection c (u k)) := by
    funext k
    exact F.characterGlobalSection_on_chart (u k) c
  exact hr.trans (congrArg (sheafExteriorSection L q V) hv)

theorem characterGlobalWedge_restrict (q : Nat)
    (U : F.schemeGlueData.glued.Opensᵒᵖ) (u : Fin q → s → ℤ) :
    (omegaLog F.schemeBase F.toricLogBoundary q).val.map
      (homOfLE (le_top : U.unop ≤ ⊤)).op (F.characterGlobalWedge q u) =
        F.characterWedge q U u := by
  -- Unchecked: the result uses the defining restriction in `characterSection`.
  exact sheafExteriorSection_restrict
    (logCotangentSheaf F.schemeBase F.toricLogBoundary) q
    (homOfLE (le_top : U.unop ≤ ⊤)).op
    (fun k => F.characterGlobalSection (u k))

def characterExteriorSection (q : Nat) (U : F.schemeGlueData.glued.Opensᵒᵖ)
    (w : ⋀[ℤ]^q (s → ℤ)) : (F.characterExteriorSource q).val.obj U :=
  (F.characterExteriorSource q).val.map
    (homOfLE (le_top : U.unop ≤ ⊤)).op
      (F.characterExteriorSourceGenerator q ((1 : R) ⊗ₜ[ℤ] w))

theorem characterExteriorSection_restrict (q : Nat)
    {U V : F.schemeGlueData.glued.Opensᵒᵖ} (i : U ⟶ V)
    (w : ⋀[ℤ]^q (s → ℤ)) :
    (F.characterExteriorSource q).val.map i (F.characterExteriorSection q U w) =
      F.characterExteriorSection q V w := by
  unfold characterExteriorSection
  rw [← PresheafOfModules.map_comp_apply]
  congr 1


private def characterGlobalForms (q : Nat) : ModuleCat R :=
  (moduleSpecΓFunctor (R := CommRingCat.of R)).obj
    ((Scheme.Modules.pushforward F.schemeBase).obj
      (omegaLog F.schemeBase F.toricLogBoundary q))

def characterGlobalAlternating (q : Nat) :
    (s → ℤ) [⋀^Fin q]→ₗ[ℤ] characterGlobalForms F q := by
  let a :=
    (sheafExteriorAlternatingEquiv
      (logCotangentSheaf F.schemeBase F.toricLogBoundary)
      (omegaLog F.schemeBase F.toricLogBoundary q) q (𝟙 _)).1 (op ⊤)
  let aZ :
      ((logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj (op ⊤))
        [⋀^Fin q]→ₗ[ℤ] characterGlobalForms F q :=
    { toMultilinearMap := a.toMultilinearMap.restrictScalars ℤ
      map_eq_zero_of_eq' := a.map_eq_zero_of_eq }
  exact aZ.compLinearMap F.characterGlobalLinear

theorem characterGlobalAlternating_apply (q : Nat) (u : Fin q → s → ℤ) :
    F.characterGlobalAlternating q u = F.characterGlobalWedge q u :=
  rfl

def characterGlobalExterior (q : Nat) :
    (⋀[ℤ]^q (s → ℤ)) →ₗ[ℤ] characterGlobalForms F q :=
  exteriorPower.alternatingMapLinearEquiv (F.characterGlobalAlternating q)

theorem characterGlobalExterior_ιMulti (q : Nat) (u : Fin q → s → ℤ) :
    F.characterGlobalExterior q (exteriorPower.ιMulti ℤ q u) =
      F.characterGlobalWedge q u :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

def characterCoefficientMap (q : Nat) :
    characterExteriorModule (R := R) (s := s) q ⟶ characterGlobalForms F q := by
  -- Unchecked: the explicit bundled module prevents section-scalar instance unfolding.
  let N : ModuleCat R := characterGlobalForms F q
  letI : Module R N := N.isModule
  let g : (⋀[ℤ]^q (s → ℤ)) →ₗ[ℤ] N := F.characterGlobalExterior q
  let h : R →ₗ[R] ((⋀[ℤ]^q (s → ℤ)) →ₗ[ℤ] N) :=
    LinearMap.toSpanSingleton R ((⋀[ℤ]^q (s → ℤ)) →ₗ[ℤ] N) g
  exact (ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.lift h) :
    ModuleCat.of R _ ⟶ ModuleCat.of R N)

theorem characterCoefficientMap_tmul_ιMulti
    (q : Nat) (r : R) (u : Fin q → s → ℤ) :
    F.characterCoefficientMap q (r ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u) =
      r • (show characterGlobalForms F q from F.characterGlobalWedge q u) := by
  -- Unchecked: tensor evaluation is definitional with the bundled module instance above.
  change r • F.characterGlobalExterior q (exteriorPower.ιMulti ℤ q u) = _
  rw [F.characterGlobalExterior_ιMulti]

def characterLogMap (q : Nat) :
    F.characterExteriorSource q ⟶ omegaLog F.schemeBase F.toricLogBoundary q :=
  F.characterExteriorSourceDesc q (omegaLog F.schemeBase F.toricLogBoundary q)
    (F.characterCoefficientMap q)

theorem characterLogMap_adjoint (q : Nat) :
    F.characterExteriorSourceHomEquiv q (omegaLog F.schemeBase F.toricLogBoundary q)
      (F.characterLogMap q) = F.characterCoefficientMap q :=
  F.characterExteriorSourceDesc_spec q _ _

theorem characterLogMap_global_generator
    (q : Nat) (r : R) (u : Fin q → s → ℤ) :
    (F.characterLogMap q).val.app (op ⊤)
        (F.characterExteriorSourceGenerator q
          (r ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u)) =
      r • (show characterGlobalForms F q from F.characterGlobalWedge q u) := by
  have h := congrArg
    (fun h : characterExteriorModule (R := R) (s := s) q ⟶ characterGlobalForms F q =>
      h (r ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u))
    (F.characterLogMap_adjoint q)
  exact h.trans (F.characterCoefficientMap_tmul_ιMulti q r u)

theorem characterLogMap_decomposable (q : Nat)
    (U : F.schemeGlueData.glued.Opensᵒᵖ)
    (b : F.schemeGlueData.glued.presheaf.obj U) (u : Fin q → s → ℤ) :
    (F.characterLogMap q).val.app U
      (b • F.characterExteriorSection q U (exteriorPower.ιMulti ℤ q u)) =
        b • F.characterWedge q U u := by
  rw [map_smul]
  unfold characterExteriorSection
  rw [PresheafOfModules.naturality_apply, F.characterLogMap_global_generator, one_smul,
    F.characterGlobalWedge_restrict]

end

end Projective.ToricChart.SmoothFan


/- ===== Response source block 14: global_wedge_overlap_coordinates_claim.txt ===== -/

/-
STATIC CODE CLAIM, uncompiled. This block follows the actual-overlap lemmas
and global character construction. Every coordinate below is that of the
actual global character wedge, transported through the original intrinsic
omegaLog constructor and the actual overlap immersion.
-/

namespace Projective.GeometricCohomology

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

/-- A top-section application with the preimage-of-top conversion checked once. -/
def characterPushforwardTopApp {X Y : Scheme} (g : Y ⟶ X)
    {M : X.Modules} {N : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward g).obj N)
    (m : M.val.obj (op ⊤)) : N.val.obj (op ⊤) :=
  a.val.app (op ⊤) m

/-- Restricting a pushforward section is independent of the intermediate open. -/
theorem characterPushforward_section_restrict
    {X Y : Scheme} (g : Y ⟶ X) {M : X.Modules} {N : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward g).obj N)
    {U V : X.Opens} (i : V ≤ U) (W : Y.Opens)
    (hU : W ≤ g ⁻¹ᵁ U) (hV : W ≤ g ⁻¹ᵁ V) (m : M.val.obj (op U)) :
    N.val.map (homOfLE hV).op
        (a.val.app (op V) (M.val.map (homOfLE i).op m)) =
      N.val.map (homOfLE hU).op (a.val.app (op U) m) := by
  have hn := PresheafOfModules.naturality_apply a.val (homOfLE i).op m
  have hr := congrArg (N.val.map (homOfLE hV).op) hn
  change N.val.map (homOfLE hV).op
      (a.val.app (op V) (M.val.map (homOfLE i).op m)) =
    N.val.map (homOfLE hV).op
      (N.val.map ((TopologicalSpace.Opens.map g.base).map (homOfLE i)).op
        (a.val.app (op U) m)) at hr
  let f := ((TopologicalSpace.Opens.map g.base).map (homOfLE i)).op
  let k := (homOfLE hV).op
  have hc := PresheafOfModules.map_comp_apply N.val f k (a.val.app (op U) m)
  have he : f ≫ k = (homOfLE hU).op := Subsingleton.elim _ _
  exact hr.trans (hc.symm.trans (PresheafOfModules.congr_map_apply N.val he _))

/-- Exterior pushforward followed by open restriction on a decomposable section. -/
theorem characterExteriorPushforward_restrict_section
    {X Y : Scheme} (g : Y ⟶ X) {M : X.Modules} {N : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward g).obj N) (q : Nat)
    (U : X.Opens) (V : Y.Opens) (h : V ≤ g ⁻¹ᵁ U)
    (v : Fin q → M.val.obj (op U)) :
    (sheafExterior N q).val.map (homOfLE h).op
        ((sheafExteriorPushforward g a q).val.app (op U)
          (sheafExteriorSection M q (op U) v)) =
      sheafExteriorSection N q (op V)
        (fun k => N.val.map (homOfLE h).op (a.val.app (op U) (v k))) := by
  -- Unchecked: these two accepted section laws are applied at abstract sheaves.
  rw [sheafExteriorPushforward_section, sheafExteriorSection_restrict]

/-- Top-section form of the accepted pushforward composition law. -/
theorem characterPushforwardTopApp_comp_local
    {X Y Z : Scheme.{0}} (i : Y ⟶ X) (g : Z ⟶ Y)
    {M : X.Modules} {N : Y.Modules} {P : Z.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward i).obj N)
    (b : N ⟶ (Scheme.Modules.pushforward g).obj P)
    (U : X.Opens) (hY : (⊤ : Y.Opens) ≤ i ⁻¹ᵁ U)
    (hZ : (⊤ : Z.Opens) ≤ (g ≫ i) ⁻¹ᵁ U) (m : M.val.obj (op U)) :
    characterPushforwardTopApp g b
        (N.val.map (homOfLE hY).op (a.val.app (op U) m)) =
      P.val.map (homOfLE hZ).op
        ((a ≫ (Scheme.Modules.pushforward i).map b ≫
          (Scheme.Modules.pushforwardComp g i).hom.app P).val.app (op U) m) := by
  have ht : (⊤ : Z.Opens) ≤ g ⁻¹ᵁ (⊤ : Y.Opens) := le_rfl
  have h := logPushforward_comp_local i g a b (op U) m ⊤ hY ⊤ ht hZ
  change P.val.map (homOfLE hZ).op
      ((a ≫ (Scheme.Modules.pushforward i).map b ≫
        (Scheme.Modules.pushforwardComp g i).hom.app P).val.app (op U) m) =
    P.val.map (𝟙 (op ⊤))
      (characterPushforwardTopApp g b
        (N.val.map (homOfLE hY).op (a.val.app (op U) m))) at h
  rw [PresheafOfModules.map_id] at h
  exact h.symm

end

end Projective.GeometricCohomology

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry Opposite MvPolynomial
open Projective.CommonResidue Projective.GeometricCohomology

noncomputable section

private local instance characterOverlapFormsSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

/-- The actual intrinsic all-degree pullback restricted to the whole overlap. -/
def characterOverlapFormsSection (c d : F.Cone) (q : Nat)
    (U : F.schemeGlueData.glued.Opens)
    (h : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      F.characterOverlapInclusion c d ⁻¹ᵁ U)
    (m : (omegaLog F.schemeBase F.toricLogBoundary q).val.obj (op U)) :
    (omegaLog
      (Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away (F.overlapElement c d)))))
      (F.characterOverlapBoundary c d) q).val.obj (op ⊤) :=
  (omegaLog
    (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away (F.overlapElement c d)))))
    (F.characterOverlapBoundary c d) q).val.map (homOfLE h).op
      ((omegaLogPushforwardTo F.schemeBase F.toricLogBoundary
        (F.characterOverlapInclusion c d)
        (Spec.map (CommRingCat.ofHom
          (algebraMap R (Localization.Away (F.overlapElement c d)))))
        (F.characterOverlap_schemeBase c d) (F.characterOverlapBoundary c d)
        id (fun _ => rfl) q).val.app (op U) m)

/-- Actual pulled-back forms, in the common-ray coordinate presentation. -/
def characterOverlapFormsCoordinates (c d : F.Cone) (q : Nat)
    (U : F.schemeGlueData.glued.Opens)
    (h : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      F.characterOverlapInclusion c d ⁻¹ᵁ U)
    (m : (omegaLog F.schemeBase F.toricLogBoundary q).val.obj (op U)) :
    LogForms R (Localization.Away (F.overlapElement c d))
      (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d)) q :=
  exteriorEquiv (Localization.Away (F.overlapElement c d))
    (F.characterOverlapLogEquiv c d) q
      (omegaLogAffineSections R (Localization.Away (F.overlapElement c d))
        (F.characterOverlapBoundary c d) (F.characterOverlapEquations c d)
        (F.characterOverlapEquations_ideal c d) (F.characterOverlapEquations_regular c d) q
        (F.characterOverlapFormsSection c d q U h m))

theorem characterOverlapFormsCoordinates_wedge (c d : F.Cone) (q : Nat)
    (U : F.schemeGlueData.glued.Opens)
    (h : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      F.characterOverlapInclusion c d ⁻¹ᵁ U)
    (m : Fin q → (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj (op U)) :
    F.characterOverlapFormsCoordinates c d q U h
      (sheafExteriorSection (logCotangentSheaf F.schemeBase F.toricLogBoundary) q (op U) m) =
      exteriorPower.ιMulti (Localization.Away (F.overlapElement c d)) q
        (fun i => F.characterOverlapCoordinates c d U h (m i)) := by
  -- Unchecked: the two affine presentations are applied only after the generic section law.
  let A := Localization.Away (F.overlapElement c d)
  let p := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let B := F.characterOverlapBoundary c d
  let M := logCotangentSheaf F.schemeBase F.toricLogBoundary
  let N := logCotangentSheaf p B
  let j := F.characterOverlapInclusion c d
  let a := F.characterOverlapPushforward c d
  let e := omegaLogAffineSections R A B (F.characterOverlapEquations c d)
    (F.characterOverlapEquations_ideal c d) (F.characterOverlapEquations_regular c d) q
  let l := logCotangentAffineSections R A B (F.characterOverlapEquations c d)
    (F.characterOverlapEquations_ideal c d) (F.characterOverlapEquations_regular c d)
  let k := exteriorEquiv A (F.characterOverlapLogEquiv c d) q
  have hsection := characterExteriorPushforward_restrict_section j a q U ⊤ h m
  have hcoords := omegaLogAffineSections_section R A B (F.characterOverlapEquations c d)
    (F.characterOverlapEquations_ideal c d) (F.characterOverlapEquations_regular c d) q
    (fun i => N.val.map (homOfLE h).op (a.val.app (op U) (m i)))
  have hwedge := characterExteriorEquiv_generator (F.characterOverlapLogEquiv c d) q
    (fun i => l (N.val.map (homOfLE h).op (a.val.app (op U) (m i))))
  have h1 := congrArg (fun x => k (e x)) hsection
  have h2 := congrArg k hcoords
  exact h1.trans (h2.trans hwedge)

/-- The actual overlap map commutes with restriction in the original sheaf. -/
theorem characterOverlapFormsCoordinates_restrict (c d : F.Cone) (q : Nat)
    {U V : F.schemeGlueData.glued.Opens} (i : V ≤ U)
    (hU : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      F.characterOverlapInclusion c d ⁻¹ᵁ U)
    (hV : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      F.characterOverlapInclusion c d ⁻¹ᵁ V)
    (m : (omegaLog F.schemeBase F.toricLogBoundary q).val.obj (op U)) :
    F.characterOverlapFormsCoordinates c d q V hV
      ((omegaLog F.schemeBase F.toricLogBoundary q).val.map (homOfLE i).op m) =
      F.characterOverlapFormsCoordinates c d q U hU m := by
  -- Unchecked: the generic naturality lemma names the pushforward restriction map explicitly.
  let A := Localization.Away (F.overlapElement c d)
  let p := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let B := F.characterOverlapBoundary c d
  let N := omegaLog p B q
  let j := F.characterOverlapInclusion c d
  let a := omegaLogPushforwardTo F.schemeBase F.toricLogBoundary j p
    (F.characterOverlap_schemeBase c d) B id (fun _ => rfl) q
  let e := omegaLogAffineSections R A B (F.characterOverlapEquations c d)
    (F.characterOverlapEquations_ideal c d) (F.characterOverlapEquations_regular c d) q
  let k := exteriorEquiv A (F.characterOverlapLogEquiv c d) q
  have h := characterPushforward_section_restrict j a i ⊤ hU hV m
  exact congrArg (fun x => k (e x)) h

end

section OrderedGlobalCoordinates

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [LinearOrder s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

theorem characterChartWedge_overlap_coordinates (c d : F.Cone) (q : Nat)
    (u : Fin q → s → ℤ) :
    F.characterOverlapFormsCoordinates c d q (F.characterChartOpen c).1
      (F.characterOverlap_preimage_chart c d) (F.characterChartWedge c q u) =
      exteriorPower.ιMulti (Localization.Away (F.overlapElement c d)) q
        (fun i => Projective.ToricChart.characterLog
          (F.commonRays c d) (F.overlapElement c d) (F.basis c) (u i)) := by
  rw [characterChartWedge, F.characterOverlapFormsCoordinates_wedge]
  simp only [F.characterOverlapCoordinates_chartSection]

theorem characterOtherChartWedge_overlap_coordinates (c d : F.Cone) (q : Nat)
    (u : Fin q → s → ℤ) :
    F.characterOverlapFormsCoordinates c d q (F.characterChartOpen d).1
      (F.characterOverlap_preimage_otherChart c d) (F.characterChartWedge d q u) =
      exteriorPower.ιMulti (Localization.Away (F.overlapElement c d)) q
        (fun i => Projective.ToricChart.characterLog
          (F.commonRays c d) (F.overlapElement c d) (F.basis c) (u i)) := by
  rw [characterChartWedge, F.characterOverlapFormsCoordinates_wedge]
  simp only [F.characterOverlapCoordinates_otherChartSection]

/-- The actual global decomposable character wedge, not an independent
algebraic basis vector, has the prescribed local exterior expression. -/
theorem characterGlobalWedge_overlap_coordinates (c d : F.Cone) (q : Nat)
    (u : Fin q → s → ℤ) :
    F.characterOverlapFormsCoordinates c d q ⊤ (by intro x hx; trivial)
      (F.characterGlobalWedge q u) =
      exteriorPower.ιMulti (Localization.Away (F.overlapElement c d)) q
        (fun i => Projective.ToricChart.characterLog
          (F.commonRays c d) (F.overlapElement c d) (F.basis c) (u i)) := by
  have h := F.characterOverlapFormsCoordinates_restrict c d q
    (le_top : (F.characterChartOpen c).1 ≤ ⊤)
    (by intro x hx; trivial) (F.characterOverlap_preimage_chart c d)
    (F.characterGlobalWedge q u)
  rw [F.characterGlobalWedge_on_chart] at h
  exact h.symm.trans (F.characterChartWedge_overlap_coordinates c d q u)

/-- The global character wedge indexed by S has the literal coordinate
vector Finsupp.single S 1 in the actual intrinsic affine presentation. -/
theorem characterGlobalWedge_overlap_basis_vector (c d : F.Cone) (q : Nat)
    (S : Set.powersetCard s q) :
    Projective.ToricChart.characterFormsEquiv
      (F.commonRays c d) (F.overlapElement c d)
      (F.isUnit_overlapPoint c d) (F.basis c) q
      (F.characterOverlapFormsCoordinates c d q ⊤ (by intro x hx; trivial)
        (F.characterGlobalWedge q
          (fun i => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm S i) 1))) =
      Finsupp.single S 1 := by
  rw [F.characterGlobalWedge_overlap_coordinates]
  have h : exteriorPower.ιMulti (Localization.Away (F.overlapElement c d)) q
      (fun i => Projective.ToricChart.characterLog
        (F.commonRays c d) (F.overlapElement c d) (F.basis c)
        (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm S i) 1)) =
      (Projective.ToricChart.characterBasis
        (F.commonRays c d) (F.overlapElement c d)
        (F.isUnit_overlapPoint c d) (F.basis c)).exteriorPower q S := by
    -- Unchecked: this uses the pinned basis_apply normalization before pointwise comparison.
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    apply congrArg (exteriorPower.ιMulti (Localization.Away (F.overlapElement c d)) q)
    funext i
    exact (Projective.ToricChart.characterBasis_apply
      (F.commonRays c d) (F.overlapElement c d)
      (F.isUnit_overlapPoint c d) (F.basis c)
      (Set.powersetCard.ofFinEmbEquiv.symm S i)).symm
  rw [h]
  exact Projective.ToricChart.characterFormsEquiv_basis_vector
    (F.commonRays c d) (F.overlapElement c d)
    (F.isUnit_overlapPoint c d) (F.basis c) q S

/-- Both actual intrinsic presentations of the same global character wedge
have the same literal single-coordinate vector. -/
theorem characterGlobalWedge_overlap_basis_vectors (c d : F.Cone) (q : Nat)
    (S : Set.powersetCard s q) :
    (Projective.ToricChart.characterFormsEquiv
      (F.commonRays c d) (F.overlapElement c d)
      (F.isUnit_overlapPoint c d) (F.basis c) q
      (F.characterOverlapFormsCoordinates c d q ⊤ (by intro x hx; trivial)
        (F.characterGlobalWedge q
          (fun i => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm S i) 1))) =
      Finsupp.single S 1) ∧
    (Projective.ToricChart.characterFormsEquiv
      (F.commonRays d c) (F.overlapElement d c)
      (F.isUnit_overlapPoint d c) (F.basis d) q
      (F.characterOverlapFormsCoordinates d c q ⊤ (by intro x hx; trivial)
        (F.characterGlobalWedge q
          (fun i => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm S i) 1))) =
      Finsupp.single S 1) :=
  ⟨F.characterGlobalWedge_overlap_basis_vector c d q S,
    F.characterGlobalWedge_overlap_basis_vector d c q S⟩

/-- Actual intrinsic chart change sends that global wedge to its other
presentation. This uses the proved intrinsic logPullback comparison first. -/
theorem characterGlobalWedge_overlap_basis_transport (c d : F.Cone) (q : Nat)
    (S : Set.powersetCard s q) :
    F.characterOverlapFormsTransport c d q
      (F.characterOverlapFormsCoordinates d c q ⊤ (by intro x hx; trivial)
        (F.characterGlobalWedge q
          (fun i => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm S i) 1))) =
      F.characterOverlapFormsCoordinates c d q ⊤ (by intro x hx; trivial)
        (F.characterGlobalWedge q
          (fun i => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm S i) 1)) := by
  apply (Projective.ToricChart.characterFormsEquiv
    (F.commonRays c d) (F.overlapElement c d)
    (F.isUnit_overlapPoint c d) (F.basis c) q).injective
  rw [F.characterOverlapFormsTransport_coordinates,
    F.characterGlobalWedge_overlap_basis_vector, F.characterGlobalWedge_overlap_basis_vector]
  simp

end OrderedGlobalCoordinates

end Projective.ToricChart.SmoothFan


/- ===== Response source block 15: character_overlap_restriction_coherence_claim.txt ===== -/

/-
STATIC SOURCE CLAIM; not compiled or kernel checked.

This follows the actual overlap presentations, intrinsic transport, and
global_wedge_overlap_coordinates blocks in the same original owned source.
It proves compatibility for every actual intrinsic section on the overlap,
not merely for the distinguished global character wedges. The proof uses
the accepted intrinsic composition theorem and the actual scheme glue law.
-/

namespace Projective.GeometricCohomology

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe v w

theorem logCotangentPushforwardTo_congr_local
    {R : Type} [CommRing R] {X Y : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
    {i i' : Y ⟶ X} (hi : i = i')
    (pY : Y ⟶ Spec (CommRingCat.of R))
    (hp : i ≫ pX = pY) (hp' : i' ≫ pX = pY)
    (C : LabelledCartierBoundary.{0, w} Y) (k : B.J → C.J)
    (hC : ∀ a, (C.component (k a)).val = (B.component a).val.comap i)
    (hC' : ∀ a, (C.component (k a)).val = (B.component a).val.comap i')
    (U : X.Opens) (V : Y.Opens) (hV : V ≤ i ⁻¹ᵁ U) (hV' : V ≤ i' ⁻¹ᵁ U)
    (m : (logCotangentSheaf pX B).val.obj (op U)) :
    (logCotangentSheaf pY C).val.map (homOfLE hV).op
        ((logCotangentPushforwardTo pX B i pY hp C k hC).val.app (op U) m) =
      (logCotangentSheaf pY C).val.map (homOfLE hV').op
        ((logCotangentPushforwardTo pX B i' pY hp' C k hC').val.app (op U) m) := by
  subst i'
  rfl

theorem omegaLogPushforwardTo_congr_local
    {R : Type} [CommRing R] {X Y : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
    {i i' : Y ⟶ X} (hi : i = i')
    (pY : Y ⟶ Spec (CommRingCat.of R))
    (hp : i ≫ pX = pY) (hp' : i' ≫ pX = pY)
    (C : LabelledCartierBoundary.{0, w} Y) (k : B.J → C.J)
    (hC : ∀ a, (C.component (k a)).val = (B.component a).val.comap i)
    (hC' : ∀ a, (C.component (k a)).val = (B.component a).val.comap i')
    (q : Nat) (U : X.Opens) (V : Y.Opens)
    (hV : V ≤ i ⁻¹ᵁ U) (hV' : V ≤ i' ⁻¹ᵁ U)
    (m : (omegaLog pX B q).val.obj (op U)) :
    (omegaLog pY C q).val.map (homOfLE hV).op
        ((omegaLogPushforwardTo pX B i pY hp C k hC q).val.app (op U) m) =
      (omegaLog pY C q).val.map (homOfLE hV').op
        ((omegaLogPushforwardTo pX B i' pY hp' C k hC' q).val.app (op U) m) := by
  subst i'
  rfl

section CharacterAffineTransportSections

variable (R A V : Type) [CommRing R] [CommRing A] [CommRing V]
  [Algebra R A] [Algebra R V]
  (B : LabelledCartierBoundary.{0, v} (Spec (CommRingCat.of A)))
  (C : LabelledCartierBoundary.{0, w} (Spec (CommRingCat.of V)))
  (ψ : A →ₐ[R] V) (k : B.J → C.J)
  (hC : ∀ j, (C.component (k j)).val =
    (B.component j).val.comap (Spec.map (CommRingCat.ofHom ψ.toRingHom)))
  (y : Fin (Nat.card B.J) → A) (z : Fin (Nat.card C.J) → V)
  (hy : ∀ j, (B.component ((Finite.equivFin B.J).symm j)).val.ideal
    ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y j)})
  (hr : ∀ j, Function.Injective (fun a => y j * a))
  (hz : ∀ j, (C.component ((Finite.equivFin C.J).symm j)).val.ideal
    ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of V)).inv (z j)})
  (hs : ∀ j, Function.Injective (fun a => z j * a))

local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pV" => Spec.map (CommRingCat.ofHom (algebraMap R V))
local notation "jψ" => Spec.map (CommRingCat.ofHom ψ.toRingHom)

/-- The affine transport cancels its source presentation before applying the sheaf map. -/
theorem characterIntrinsicCotangentTransport_sections
    (m : (logCotangentSheaf pA B).val.obj (op ⊤)) :
    intrinsicAffineCotangentTransport R A V B C ψ k hC y z hy hr hz hs
        (logCotangentAffineSections R A B y hy hr m) =
      logCotangentAffineSections R V C z hz hs
        (characterPushforwardTopApp jψ
          (logCotangentPushforwardTo pA B jψ pV (toricSpecMap_over ψ) C k hC) m) := by
  -- Unchecked: only the bundled affine-global-sections coercion is reduced here.
  let e := logCotangentAffineSections R A B y hy hr
  let d := logCotangentAffineSections R V C z hz hs
  let a := logCotangentPushforwardTo pA B jψ pV (toricSpecMap_over ψ) C k hC
  change d (characterPushforwardTopApp jψ a (e.symm (e m))) =
    d (characterPushforwardTopApp jψ a m)
  exact congrArg (fun x => d (characterPushforwardTopApp jψ a x)) (e.symm_apply_apply m)

/-- The same cancellation for all exterior degrees. -/
theorem characterIntrinsicFormsTransport_sections (q : Nat)
    (m : (omegaLog pA B q).val.obj (op ⊤)) :
    intrinsicAffineFormsTransport R A V B C ψ k hC y z hy hr hz hs q
        (omegaLogAffineSections R A B y hy hr q m) =
      omegaLogAffineSections R V C z hz hs q
        (characterPushforwardTopApp jψ
          (omegaLogPushforwardTo pA B jψ pV (toricSpecMap_over ψ) C k hC q) m) := by
  -- Unchecked: only the bundled affine-global-sections coercion is reduced here.
  let e := omegaLogAffineSections R A B y hy hr q
  let d := omegaLogAffineSections R V C z hz hs q
  let a := omegaLogPushforwardTo pA B jψ pV (toricSpecMap_over ψ) C k hC q
  change d (characterPushforwardTopApp jψ a (e.symm (e m))) =
    d (characterPushforwardTopApp jψ a m)
  exact congrArg (fun x => d (characterPushforwardTopApp jψ a x)) (e.symm_apply_apply m)

end CharacterAffineTransportSections

end

end Projective.GeometricCohomology

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry Opposite MvPolynomial
open Projective.CommonResidue Projective.GeometricCohomology

noncomputable section

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

theorem characterOverlapTransition_schemeBase (c d : F.Cone) :
    Spec.map (CommRingCat.ofHom (F.overlapHom c d).toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap R (Localization.Away (F.overlapElement d c)))) =
      Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away (F.overlapElement c d)))) := by
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact (F.overlapHom c d).commutes r

theorem characterOverlapTransition_glue (c d : F.Cone) :
    Spec.map (CommRingCat.ofHom (F.overlapHom c d).toRingHom) ≫
        F.characterOverlapInclusion d c = F.characterOverlapInclusion c d :=
  F.schemeGlueData.glue_condition c d

theorem characterOverlap_preimage_intersection (c d : F.Cone) :
    (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      F.characterOverlapInclusion c d ⁻¹ᵁ
        ((F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1) := by
  intro z hz
  exact ⟨F.characterOverlap_preimage_chart c d hz,
    F.characterOverlap_preimage_otherChart c d hz⟩

toric_normalize_identity_types in
/-- The literal intrinsic transition on top cotangent sections.
The transparent top-application helper checks preimage-of-top conversion at abstract schemes. -/
def characterOverlapCotangentTransitionTop (c d : F.Cone)
    (m : (logCotangentSheaf
      (Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away (F.overlapElement d c)))))
      (F.characterOverlapBoundary d c)).val.obj (op ⊤)) :
    (logCotangentSheaf
      (Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away (F.overlapElement c d)))))
      (F.characterOverlapBoundary c d)).val.obj (op ⊤) :=
  characterPushforwardTopApp
    (Spec.map (CommRingCat.ofHom (F.overlapHom c d).toRingHom))
    (logCotangentPushforwardTo
      (Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away (F.overlapElement d c)))))
      (F.characterOverlapBoundary d c)
      (Spec.map (CommRingCat.ofHom (F.overlapHom c d).toRingHom))
      (Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away (F.overlapElement c d)))))
      (F.characterOverlapTransition_schemeBase c d)
      (F.characterOverlapBoundary c d) id (F.characterOverlapBoundary_comap c d)) m

toric_normalize_identity_types in
/-- The literal intrinsic transition on top sections in every exterior degree. -/
def characterOverlapFormsTransitionTop (c d : F.Cone) (q : Nat)
    (m : (omegaLog
      (Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away (F.overlapElement d c)))))
      (F.characterOverlapBoundary d c) q).val.obj (op ⊤)) :
    (omegaLog
      (Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away (F.overlapElement c d)))))
      (F.characterOverlapBoundary c d) q).val.obj (op ⊤) :=
  characterPushforwardTopApp
    (Spec.map (CommRingCat.ofHom (F.overlapHom c d).toRingHom))
    (omegaLogPushforwardTo
      (Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away (F.overlapElement d c)))))
      (F.characterOverlapBoundary d c)
      (Spec.map (CommRingCat.ofHom (F.overlapHom c d).toRingHom))
      (Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away (F.overlapElement c d)))))
      (F.characterOverlapTransition_schemeBase c d)
      (F.characterOverlapBoundary c d) id (F.characterOverlapBoundary_comap c d) q) m

/-- The two successive actual intrinsic cotangent restrictions agree with
the direct restriction from the glued scheme, on an arbitrary section. -/
theorem characterOverlapSection_change (c d : F.Cone)
    (U : F.schemeGlueData.glued.Opens)
    (hcd : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      F.characterOverlapInclusion c d ⁻¹ᵁ U)
    (hdc : (⊤ : (F.schemeGlueData.V (d, c)).Opens) ≤
      F.characterOverlapInclusion d c ⁻¹ᵁ U)
    (m : (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj (op U)) :
    F.characterOverlapCotangentTransitionTop c d
        (F.characterOverlapSection d c U hdc m) =
      F.characterOverlapSection c d U hcd m := by
  -- The transparent TransitionTop name abbreviates exactly the original application.
  -- Unchecked: the remaining specialization uses proof irrelevance for the base triangles.
  let i := F.characterOverlapInclusion d c
  let j := F.characterOverlapInclusion c d
  let g := Spec.map (CommRingCat.ofHom (F.overlapHom c d).toRingHom)
  let pY := Spec.map (CommRingCat.ofHom
    (algebraMap R (Localization.Away (F.overlapElement d c))))
  let pZ := Spec.map (CommRingCat.ofHom
    (algebraMap R (Localization.Away (F.overlapElement c d))))
  let C := F.characterOverlapBoundary d c
  let E := F.characterOverlapBoundary c d
  let P := logCotangentSheaf pZ E
  have hj : g ≫ i = j := F.characterOverlapTransition_glue c d
  have hp : (g ≫ i) ≫ F.schemeBase = pZ :=
    (congrArg (fun a => a ≫ F.schemeBase) hj).trans
      (F.characterOverlap_schemeBase c d)
  have hE : ∀ r : F.Ray,
      (E.component r).val = (F.toricLogBoundary.component r).val.comap (g ≫ i) := by
    intro r
    rw [hj]
    rfl
  let a := logCotangentPushforwardTo F.schemeBase F.toricLogBoundary i pY
    (F.characterOverlap_schemeBase d c) C id (fun _ => rfl)
  let b := logCotangentPushforwardTo pY C g pZ
    (F.characterOverlapTransition_schemeBase c d) E (id : F.Ray → F.Ray) (F.characterOverlapBoundary_comap c d)
  have hab : a ≫ (Scheme.Modules.pushforward i).map b ≫
      (Scheme.Modules.pushforwardComp g i).hom.app P =
        logCotangentPushforwardTo F.schemeBase F.toricLogBoundary (g ≫ i) pZ hp
          E id hE :=
    logCotangentPushforwardTo_comp F.schemeBase F.toricLogBoundary i pY
      (F.characterOverlap_schemeBase d c) C id (fun _ => rfl) g pZ
      (F.characterOverlapTransition_schemeBase c d) E (id : F.Ray → F.Ray)
      (F.characterOverlapBoundary_comap c d) hp hE
  have hU : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤ (g ≫ i) ⁻¹ᵁ U := by
    rw [hj]
    exact hcd
  have hlocal := characterPushforwardTopApp_comp_local i g a b U hdc hU m
  have hcomp := congrArg
    (fun t : logCotangentSheaf F.schemeBase F.toricLogBoundary ⟶
        (Scheme.Modules.pushforward (g ≫ i)).obj P =>
      P.val.map (homOfLE hU).op (t.val.app (op U) m)) hab
  have heq := logCotangentPushforwardTo_congr_local F.schemeBase F.toricLogBoundary
    hj pZ hp (F.characterOverlap_schemeBase c d) E id hE (fun _ => rfl)
      U ⊤ hU hcd m
  exact hlocal.trans (hcomp.trans heq)

/-- The same intrinsic restriction coherence holds in every exterior degree
for every section, before passing to the logarithmic affine coordinates. -/
theorem characterOverlapFormsSection_change (c d : F.Cone) (q : Nat)
    (U : F.schemeGlueData.glued.Opens)
    (hcd : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      F.characterOverlapInclusion c d ⁻¹ᵁ U)
    (hdc : (⊤ : (F.schemeGlueData.V (d, c)).Opens) ≤
      F.characterOverlapInclusion d c ⁻¹ᵁ U)
    (m : (omegaLog F.schemeBase F.toricLogBoundary q).val.obj (op U)) :
    F.characterOverlapFormsTransitionTop c d q
        (F.characterOverlapFormsSection d c q U hdc m) =
      F.characterOverlapFormsSection c d q U hcd m := by
  -- The transparent TransitionTop name abbreviates exactly the original application.
  -- Unchecked: the remaining specialization uses proof irrelevance for the base triangles.
  let i := F.characterOverlapInclusion d c
  let j := F.characterOverlapInclusion c d
  let g := Spec.map (CommRingCat.ofHom (F.overlapHom c d).toRingHom)
  let pY := Spec.map (CommRingCat.ofHom
    (algebraMap R (Localization.Away (F.overlapElement d c))))
  let pZ := Spec.map (CommRingCat.ofHom
    (algebraMap R (Localization.Away (F.overlapElement c d))))
  let C := F.characterOverlapBoundary d c
  let E := F.characterOverlapBoundary c d
  let P := omegaLog pZ E q
  have hj : g ≫ i = j := F.characterOverlapTransition_glue c d
  have hp : (g ≫ i) ≫ F.schemeBase = pZ :=
    (congrArg (fun a => a ≫ F.schemeBase) hj).trans
      (F.characterOverlap_schemeBase c d)
  have hE : ∀ r : F.Ray,
      (E.component r).val = (F.toricLogBoundary.component r).val.comap (g ≫ i) := by
    intro r
    rw [hj]
    rfl
  let a := omegaLogPushforwardTo F.schemeBase F.toricLogBoundary i pY
    (F.characterOverlap_schemeBase d c) C id (fun _ => rfl) q
  let b := omegaLogPushforwardTo pY C g pZ
    (F.characterOverlapTransition_schemeBase c d) E (id : F.Ray → F.Ray) (F.characterOverlapBoundary_comap c d) q
  have hab : a ≫ (Scheme.Modules.pushforward i).map b ≫
      (Scheme.Modules.pushforwardComp g i).hom.app P =
        omegaLogPushforwardTo F.schemeBase F.toricLogBoundary (g ≫ i) pZ hp
          E id hE q :=
    omegaLogPushforwardTo_comp F.schemeBase F.toricLogBoundary i pY
      (F.characterOverlap_schemeBase d c) C id (fun _ => rfl) g pZ
      (F.characterOverlapTransition_schemeBase c d) E (id : F.Ray → F.Ray)
      (F.characterOverlapBoundary_comap c d) hp hE q
  have hU : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤ (g ≫ i) ⁻¹ᵁ U := by
    rw [hj]
    exact hcd
  have hlocal := characterPushforwardTopApp_comp_local i g a b U hdc hU m
  have hcomp := congrArg
    (fun t : omegaLog F.schemeBase F.toricLogBoundary q ⟶
        (Scheme.Modules.pushforward (g ≫ i)).obj P =>
      P.val.map (homOfLE hU).op (t.val.app (op U) m)) hab
  have heq := omegaLogPushforwardTo_congr_local F.schemeBase F.toricLogBoundary
    hj pZ hp (F.characterOverlap_schemeBase c d) E id hE (fun _ => rfl)
      q U ⊤ hU hcd m
  exact hlocal.trans (hcomp.trans heq)

end

section OrderedActualSections

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [LinearOrder s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

/-- The two actual degree-one affine presentations of an arbitrary intrinsic
section are related by the already proved intrinsic coordinate transport. -/
theorem characterOverlapCoordinates_transport (c d : F.Cone)
    (U : F.schemeGlueData.glued.Opens)
    (hcd : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      F.characterOverlapInclusion c d ⁻¹ᵁ U)
    (hdc : (⊤ : (F.schemeGlueData.V (d, c)).Opens) ≤
      F.characterOverlapInclusion d c ⁻¹ᵁ U)
    (m : (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj (op U)) :
    F.characterOverlapCoordinateTransport c d
        (F.characterOverlapCoordinates d c U hdc m) =
      F.characterOverlapCoordinates c d U hcd m := by
  -- Unchecked: the final equality only unfolds the named coordinate conjugations.
  let A := Localization.Away (F.overlapElement d c)
  let V := Localization.Away (F.overlapElement c d)
  let eA := logCotangentAffineSections R A (F.characterOverlapBoundary d c)
    (F.characterOverlapEquations d c) (F.characterOverlapEquations_ideal d c)
    (F.characterOverlapEquations_regular d c)
  let eV := logCotangentAffineSections R V (F.characterOverlapBoundary c d)
    (F.characterOverlapEquations c d) (F.characterOverlapEquations_ideal c d)
    (F.characterOverlapEquations_regular c d)
  let kA := F.characterOverlapLogEquiv d c
  let kV := F.characterOverlapLogEquiv c d
  let z := F.characterOverlapSection d c U hdc m
  have hcancel := kA.symm_apply_apply (eA z)
  have h1 := congrArg (fun x => kV (F.characterOverlapIntrinsicTransport c d x)) hcancel
  have hsection := characterIntrinsicCotangentTransport_sections R A V
    (F.characterOverlapBoundary d c) (F.characterOverlapBoundary c d)
    (F.overlapHom c d) (id : F.Ray → F.Ray) (F.characterOverlapBoundary_comap c d)
    (F.characterOverlapEquations d c) (F.characterOverlapEquations c d)
    (F.characterOverlapEquations_ideal d c) (F.characterOverlapEquations_regular d c)
    (F.characterOverlapEquations_ideal c d) (F.characterOverlapEquations_regular c d) z
  have h2 := congrArg kV hsection
  have h3 := congrArg (fun x => kV (eV x))
    (F.characterOverlapSection_change c d U hcd hdc m)
  exact h1.trans (h2.trans h3)

/-- Thus the degree-one actual sheaf restriction is precisely the accepted
algebraic logarithmic pullback on every intrinsic section. -/
theorem characterOverlapCoordinates_logCotangentPullback (c d : F.Cone)
    (U : F.schemeGlueData.glued.Opens)
    (hcd : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      F.characterOverlapInclusion c d ⁻¹ᵁ U)
    (hdc : (⊤ : (F.schemeGlueData.V (d, c)).Opens) ≤
      F.characterOverlapInclusion d c ⁻¹ᵁ U)
    (m : (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj (op U)) :
    Projective.CommonResidue.logCotangentPullback
      (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c))
      (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d))
      (F.overlapHom c d) (F.overlapHom_boundaryMultiple c d)
        (F.characterOverlapCoordinates d c U hdc m) =
      F.characterOverlapCoordinates c d U hcd m := by
  rw [← F.characterOverlapCoordinateTransport_eq]
  exact F.characterOverlapCoordinates_transport c d U hcd hdc m

private theorem characterOverlapIntrinsicFormsTransport_sections
    (c d : F.Cone) (q : Nat)
    (m : (omegaLog
      (Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away (F.overlapElement d c)))))
      (F.characterOverlapBoundary d c) q).val.obj (op ⊤)) :
    F.characterOverlapIntrinsicFormsTransport c d q
      (omegaLogAffineSections R (Localization.Away (F.overlapElement d c))
        (F.characterOverlapBoundary d c) (F.characterOverlapEquations d c)
        (F.characterOverlapEquations_ideal d c)
        (F.characterOverlapEquations_regular d c) q m) =
      omegaLogAffineSections R (Localization.Away (F.overlapElement c d))
        (F.characterOverlapBoundary c d) (F.characterOverlapEquations c d)
        (F.characterOverlapEquations_ideal c d)
        (F.characterOverlapEquations_regular c d) q
        (F.characterOverlapFormsTransitionTop c d q m) := by
  -- Unchecked: the two scheme-base proofs are identified by proof irrelevance.
  simpa only [characterOverlapIntrinsicFormsTransport,
    characterOverlapFormsTransitionTop] using
    (characterIntrinsicFormsTransport_sections R
      (Localization.Away (F.overlapElement d c))
      (Localization.Away (F.overlapElement c d))
      (F.characterOverlapBoundary d c) (F.characterOverlapBoundary c d)
      (F.overlapHom c d) (id : F.Ray → F.Ray) (F.characterOverlapBoundary_comap c d)
      (F.characterOverlapEquations d c) (F.characterOverlapEquations c d)
      (F.characterOverlapEquations_ideal d c)
      (F.characterOverlapEquations_regular d c)
      (F.characterOverlapEquations_ideal c d)
      (F.characterOverlapEquations_regular c d) q m)

/-- Every actual exterior-form section has compatible intrinsic affine
presentations across the actual overlap morphism. -/
theorem characterOverlapFormsCoordinates_transport (c d : F.Cone) (q : Nat)
    (U : F.schemeGlueData.glued.Opens)
    (hcd : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      F.characterOverlapInclusion c d ⁻¹ᵁ U)
    (hdc : (⊤ : (F.schemeGlueData.V (d, c)).Opens) ≤
      F.characterOverlapInclusion d c ⁻¹ᵁ U)
    (m : (omegaLog F.schemeBase F.toricLogBoundary q).val.obj (op U)) :
    F.characterOverlapFormsTransport c d q
        (F.characterOverlapFormsCoordinates d c q U hdc m) =
      F.characterOverlapFormsCoordinates c d q U hcd m := by
  let A := Localization.Away (F.overlapElement d c)
  let V := Localization.Away (F.overlapElement c d)
  let eA := omegaLogAffineSections R A (F.characterOverlapBoundary d c)
    (F.characterOverlapEquations d c) (F.characterOverlapEquations_ideal d c)
    (F.characterOverlapEquations_regular d c) q
  let eV := omegaLogAffineSections R V (F.characterOverlapBoundary c d)
    (F.characterOverlapEquations c d) (F.characterOverlapEquations_ideal c d)
    (F.characterOverlapEquations_regular c d) q
  let kA := exteriorEquiv A (F.characterOverlapLogEquiv d c) q
  let kV := exteriorEquiv V (F.characterOverlapLogEquiv c d) q
  let z := F.characterOverlapFormsSection d c q U hdc m
  have hcancel := kA.symm_apply_apply (eA z)
  have h1 := congrArg
    (fun x => kV (F.characterOverlapIntrinsicFormsTransport c d q x)) hcancel
  have h2 := congrArg kV (F.characterOverlapIntrinsicFormsTransport_sections c d q z)
  have h3 := congrArg (fun x => kV (eV x))
    (F.characterOverlapFormsSection_change c d q U hcd hdc m)
  have hcoordA : F.characterOverlapFormsCoordinates d c q U hdc m =
      kA (eA z) := rfl
  have hcoordV : F.characterOverlapFormsCoordinates c d q U hcd m =
      kV (eV (F.characterOverlapFormsSection c d q U hcd m)) := rfl
  have htransport (n : LogForms R A
      (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c)) q) :
      F.characterOverlapFormsTransport c d q n =
        kV (F.characterOverlapIntrinsicFormsTransport c d q (kA.symm n)) := rfl
  exact (congrArg (F.characterOverlapFormsTransport c d q) hcoordA).trans
    ((htransport (kA (eA z))).trans (h1.trans (h2.trans (h3.trans hcoordV.symm))))


theorem characterOverlapFormsCoordinates_logPullback (c d : F.Cone) (q : Nat)
    (U : F.schemeGlueData.glued.Opens)
    (hcd : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      F.characterOverlapInclusion c d ⁻¹ᵁ U)
    (hdc : (⊤ : (F.schemeGlueData.V (d, c)).Opens) ≤
      F.characterOverlapInclusion d c ⁻¹ᵁ U)
    (m : (omegaLog F.schemeBase F.toricLogBoundary q).val.obj (op U)) :
    logPullback
      (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c))
      (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d))
      (F.overlapHom c d) (F.overlapHom_boundaryMultiple c d) q
        (F.characterOverlapFormsCoordinates d c q U hdc m) =
      F.characterOverlapFormsCoordinates c d q U hcd m := by
  rw [← F.characterOverlapFormsTransport_eq]
  exact F.characterOverlapFormsCoordinates_transport c d q U hcd hdc m

/-- The requested change-of-chart square for every actual intrinsic form.
The algebraic character pullback theorem is used only after identifying the
actual sheaf restrictions with the intrinsic and algebraic pullback maps. -/
theorem characterOverlapFormsCoordinates_character (c d : F.Cone) (q : Nat)
    (U : F.schemeGlueData.glued.Opens)
    (hcd : (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤
      F.characterOverlapInclusion c d ⁻¹ᵁ U)
    (hdc : (⊤ : (F.schemeGlueData.V (d, c)).Opens) ≤
      F.characterOverlapInclusion d c ⁻¹ᵁ U)
    (m : (omegaLog F.schemeBase F.toricLogBoundary q).val.obj (op U)) :
    characterFormsEquiv (F.commonRays c d) (F.overlapElement c d)
      (F.isUnit_overlapPoint c d) (F.basis c) q
        (F.characterOverlapFormsCoordinates c d q U hcd m) =
      Finsupp.mapRange (F.overlapHom c d) (map_zero (F.overlapHom c d))
        (characterFormsEquiv (F.commonRays d c) (F.overlapElement d c)
          (F.isUnit_overlapPoint d c) (F.basis d) q
            (F.characterOverlapFormsCoordinates d c q U hdc m)) := by
  rw [← F.characterOverlapFormsCoordinates_transport c d q U hcd hdc m]
  exact F.characterOverlapFormsTransport_coordinates c d q _

/-- In particular, on the literal intersection of the two chart images the
full change-of-chart square has no auxiliary open-containment hypothesis. -/
theorem characterOverlapFormsCoordinates_intersection (c d : F.Cone) (q : Nat)
    (m : (omegaLog F.schemeBase F.toricLogBoundary q).val.obj
      (op ((F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1))) :
    characterFormsEquiv (F.commonRays c d) (F.overlapElement c d)
      (F.isUnit_overlapPoint c d) (F.basis c) q
        (F.characterOverlapFormsCoordinates c d q
          ((F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1)
          (F.characterOverlap_preimage_intersection c d) m) =
      Finsupp.mapRange (F.overlapHom c d) (map_zero (F.overlapHom c d))
        (characterFormsEquiv (F.commonRays d c) (F.overlapElement d c)
          (F.isUnit_overlapPoint d c) (F.basis d) q
            (F.characterOverlapFormsCoordinates d c q
              ((F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1)
              (by simpa only [inf_comm] using F.characterOverlap_preimage_intersection d c) m)) :=
  F.characterOverlapFormsCoordinates_character c d q _ _ _ m

end OrderedActualSections

end Projective.ToricChart.SmoothFan


/- ===== Response source block 16: global_character_isiso_dependent_claim.txt ===== -/

/-
Internal static work product; not compiled or kernel checked.

Depends on the preceding global gluing code claim, including its actual
`characterChartSection_overlap` proof, both source normalizations,
the polynomial algebraic coefficient equivalence, and the actual target
normalization `toricLogAffineIso_characterChartWedge`.  No hypothesis or axiom
for any of these facts is added here.  All referenced proofs are supplied in
preceding static source claims; no standalone compilation is claimed.
-/

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.CommonResidue
open scoped TensorProduct BigOperators

noncomputable section

private local instance characterIsIsoSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

private theorem characterSourceTilde_hom_ext
    (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    {s : Type} [Fintype s] [LinearOrder s] (q : Nat)
    {N : (Spec (CommRingCat.of A)).Modules}
    (a b : tilde (R := CommRingCat.of A)
      (ModuleCat.of A (A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ))))) ⟶ N)
    (h : ∀ S : Set.powersetCard s q,
      a.val.app (op ⊤)
        ((tilde.isoTop (R := CommRingCat.of A)
          (ModuleCat.of A (A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))).hom
            ((1 : A) ⊗ₜ[R]
              ((1 : R) ⊗ₜ[ℤ] ((Pi.basisFun ℤ s).exteriorPower q S)))) =
        b.val.app (op ⊤)
          ((tilde.isoTop (R := CommRingCat.of A)
            (ModuleCat.of A (A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))).hom
              ((1 : A) ⊗ₜ[R]
                ((1 : R) ⊗ₜ[ℤ] ((Pi.basisFun ℤ s).exteriorPower q S))))) :
    a = b := by
  let M : ModuleCat A := ModuleCat.of A
    (A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ))))
  let e := characterSourceCoordinates R A (σ := s) q
  let L := ((tilde.adjunction (R := CommRingCat.of A)).homEquiv M N a).hom
  let K := ((tilde.adjunction (R := CommRingCat.of A)).homEquiv M N b).hom
  have hc : L.comp e.symm.toLinearMap = K.comp e.symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro S r
    have heS : e ((1 : A) ⊗ₜ[R]
        ((1 : R) ⊗ₜ[ℤ] ((Pi.basisFun ℤ s).exteriorPower q S))) =
        Finsupp.single S 1 := by
      simpa only [map_one, mul_one] using
        characterSourceCoordinates_basis R A q 1 1 S
    have ht : e.symm (Finsupp.single S r) =
        r • ((1 : A) ⊗ₜ[R]
          ((1 : R) ⊗ₜ[ℤ] ((Pi.basisFun ℤ s).exteriorPower q S))) := by
      apply e.injective
      rw [e.apply_symm_apply, map_smul, heS]
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
    change L (e.symm (Finsupp.single S r)) = K (e.symm (Finsupp.single S r))
    rw [ht, map_smul, map_smul]
    exact congrArg
      (fun z : (moduleSpecΓFunctor (R := CommRingCat.of A)).obj N => r • z) (h S)
  apply (tilde.adjunction (R := CommRingCat.of A)).homEquiv M N |>.injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  -- Unchecked: expose the two linear maps before cancelling their coordinate equivalence.
  change L z = K z
  have hz := LinearMap.congr_fun hc (e z)
  change L (e.symm (e z)) = K (e.symm (e z)) at hz
  have hez : e.symm (e z) = z := e.symm_apply_apply z
  rw [hez] at hz
  exact hz

private theorem characterSourceTilde_square
    (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    {s : Type} [Fintype s] [LinearOrder s] (q : Nat)
    {P Q : (Spec (CommRingCat.of A)).Modules} {N : ModuleCat A}
    (e : P ≅ tilde (R := CommRingCat.of A)
      (ModuleCat.of A (A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ))))))
    (g : P ⟶ Q) (t : Q ⟶ tilde (R := CommRingCat.of A) N)
    (k : ModuleCat.of A (A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))) ⟶ N)
    (h : ∀ S : Set.powersetCard s q,
      t.val.app (op ⊤) (g.val.app (op ⊤)
        (e.inv.val.app (op ⊤)
          ((tilde.isoTop (R := CommRingCat.of A)
            (ModuleCat.of A (A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))).hom
              ((1 : A) ⊗ₜ[R]
                ((1 : R) ⊗ₜ[ℤ] ((Pi.basisFun ℤ s).exteriorPower q S)))))) =
      (tilde.isoTop (R := CommRingCat.of A) N).hom
        (k ((1 : A) ⊗ₜ[R]
          ((1 : R) ⊗ₜ[ℤ] ((Pi.basisFun ℤ s).exteriorPower q S))))) :
    g ≫ t = e.hom ≫ tilde.map (R := CommRingCat.of A) k := by
  -- Unchecked: the abstract component lemmas avoid reducing either concrete chart isomorphism.
  apply (cancel_epi e.inv).mp
  have hc : e.inv ≫ (g ≫ t) = tilde.map (R := CommRingCat.of A) k := by
    apply characterSourceTilde_hom_ext R A q
    intro S
    let M : ModuleCat A := ModuleCat.of A (A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ))))
    let z : M := (1 : A) ⊗ₜ[R]
      ((1 : R) ⊗ₜ[ℤ] ((Pi.basisFun ℤ s).exteriorPower q S))
    let zt := (tilde.isoTop (R := CommRingCat.of A) M).hom z
    have hn := ConcreteCategory.congr_hom
      (tilde.toOpen_map_app (R := CommRingCat.of A) k ⊤) z
    have hl := characterModuleHom_comp_app e.inv (g ≫ t) (op ⊤) zt
    have hm := characterModuleHom_comp_app g t (op ⊤) (e.inv.val.app (op ⊤) zt)
    exact hl.trans (hm.trans ((h S).trans hn.symm))
  exact hc.trans (e.inv_hom_id_assoc (tilde.map (R := CommRingCat.of A) k)).symm

private theorem characterSourceTilde_square_decomposable
    (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    {s : Type} [Fintype s] [LinearOrder s] (q : Nat)
    {P Q : (Spec (CommRingCat.of A)).Modules} {N : ModuleCat A}
    (e : P ≅ tilde (R := CommRingCat.of A)
      (ModuleCat.of A (A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ))))))
    (g : P ⟶ Q) (t : Q ⟶ tilde (R := CommRingCat.of A) N)
    (k : ModuleCat.of A (A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))) ⟶ N)
    (h : ∀ u : Fin q → s → ℤ,
      t.val.app (op ⊤) (g.val.app (op ⊤)
        (e.inv.val.app (op ⊤)
          ((tilde.isoTop (R := CommRingCat.of A)
            (ModuleCat.of A (A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))).hom
              ((1 : A) ⊗ₜ[R]
                ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u))))) =
      (tilde.isoTop (R := CommRingCat.of A) N).hom
        (k ((1 : A) ⊗ₜ[R]
          ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u)))) :
    g ≫ t = e.hom ≫ tilde.map (R := CommRingCat.of A) k := by
  -- Unchecked: `simpa only [hS]` should retain the local `u` without reducing the section maps.
  refine characterSourceTilde_square R A q e g t k ?_
  intro S
  let u : Fin q → s → ℤ :=
    fun i => (Pi.basisFun ℤ s) (Set.powersetCard.ofFinEmbEquiv.symm S i)
  have hS : (Pi.basisFun ℤ s).exteriorPower q S =
      exteriorPower.ιMulti ℤ q u := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    rfl
  simpa only [hS] using h u

private theorem characterTilde_square_apply
    {A : Type} [CommRing A] {M N : ModuleCat A}
    {P Q : (Spec (CommRingCat.of A)).Modules}
    (e : P ≅ tilde (R := CommRingCat.of A) M)
    (g : P ⟶ Q) (t : Q ⟶ tilde (R := CommRingCat.of A) N)
    (k : M ⟶ N)
    (hs : g ≫ t = e.hom ≫ tilde.map (R := CommRingCat.of A) k) (m : M) :
    t.val.app (op ⊤) (g.val.app (op ⊤)
      (e.inv.val.app (op ⊤) ((tilde.isoTop (R := CommRingCat.of A) M).hom m))) =
      (tilde.isoTop (R := CommRingCat.of A) N).hom (k m) := by
  -- Unchecked: component evaluation is performed before substituting the affine presentations.
  let z := (tilde.isoTop (R := CommRingCat.of A) M).hom m
  let x := e.inv.val.app (op ⊤) z
  have ht := congrArg
    (fun h : P ⟶ tilde (R := CommRingCat.of A) N => h.val.app (op ⊤) x) hs
  have hl := characterModuleHom_comp_app g t (op ⊤) x
  have hr := characterModuleHom_comp_app e.hom
    (tilde.map (R := CommRingCat.of A) k) (op ⊤) x
  have hc := characterModuleIso_inv_hom_app e (op ⊤) z
  have hn := ConcreteCategory.congr_hom
    (tilde.toOpen_map_app (R := CommRingCat.of A) k ⊤) m
  exact hl.symm.trans (ht.trans (hr.trans
    ((congrArg ((tilde.map (R := CommRingCat.of A) k).val.app (op ⊤)) hc).trans hn)))

private theorem characterRestrictMap_global
    {X Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    {M N : X.Modules} (a : M ⟶ N) (U : Y.Opens) (m : M.val.obj (op ⊤)) :
    ((Scheme.Modules.restrictFunctor j).map a).val.app (op U)
        (M.val.map (homOfLE (le_top : j ''ᵁ U ≤ ⊤)).op m) =
      N.val.map (homOfLE (le_top : j ''ᵁ U ≤ ⊤)).op (a.val.app (op ⊤) m) := by
  -- Unchecked: restriction uses the image-open section carrier of the accepted functor.
  change a.val.app (op (j ''ᵁ U))
      (M.val.map (homOfLE (le_top : j ''ᵁ U ≤ ⊤)).op m) = _
  exact PresheafOfModules.naturality_apply a.val
    (homOfLE (le_top : j ''ᵁ U ≤ ⊤)).op m

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [ds : DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

theorem characterExteriorSourceOnChartIso_inv_generator
    (c : F.Cone) (q : Nat)
    (m : characterExteriorModule (R := R) (s := s) q) :
    (F.characterExteriorSourceOnChartIso c q).inv.val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of (MvPolynomial s R))
        (ModuleCat.of (MvPolynomial s R)
          ((MvPolynomial s R) ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))).hom
            ((1 : MvPolynomial s R) ⊗ₜ[R] m)) =
      (F.characterExteriorSource q).val.map
        (homOfLE (le_top : (F.characterChartOpen c).1 ≤ ⊤)).op
          (F.characterExteriorSourceGenerator q m) := by
  rw [← F.characterExteriorSourceOnChartIso_generator c q m]
  exact ConcreteCategory.congr_hom
    (congrArg (fun k => k.val.app (op ⊤))
      (F.characterExteriorSourceOnChartIso c q).hom_inv_id) _

theorem characterLogMap_onChart_generator (c : F.Cone) (q : Nat)
    (u : Fin q → s → ℤ) :
    ((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
      (F.characterLogMap q)).val.app (op ⊤)
        ((F.characterExteriorSourceOnChartIso c q).inv.val.app (op ⊤)
          ((tilde.isoTop (R := CommRingCat.of (MvPolynomial s R))
            (ModuleCat.of (MvPolynomial s R)
              ((MvPolynomial s R) ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))).hom
                ((1 : MvPolynomial s R) ⊗ₜ[R]
                  ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u)))) =
      F.characterChartWedge c q u := by
  rw [F.characterExteriorSourceOnChartIso_inv_generator]
  change (F.characterLogMap q).val.app (op (F.characterChartOpen c).1)
    ((F.characterExteriorSource q).val.map
      (homOfLE (le_top : (F.characterChartOpen c).1 ≤ ⊤)).op
        (F.characterExteriorSourceGenerator q
          ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u))) = _
  rw [PresheafOfModules.naturality_apply, F.characterLogMap_global_generator,
    one_smul, F.characterGlobalWedge_on_chart]

section OrderedCharts

variable [LinearOrder s]

private theorem characterChartCoefficient_one (c : F.Cone) (q : Nat)
    (u : Fin q → s → ℤ) :
    (characterPolynomialCoefficientEquiv (R := R) (F.basis c) q).toModuleIso.hom
        ((1 : MvPolynomial s R) ⊗ₜ[R]
          ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u)) =
      exteriorPower.ιMulti (MvPolynomial s R) q
        (fun i => F.characterChartAlgebraic c (u i)) := by
  change characterPolynomialCoefficientEquiv (R := R) (F.basis c) q
      ((1 : MvPolynomial s R) ⊗ₜ[R]
        ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u)) = _
  simpa only [map_one, mul_one, one_smul, characterPolynomialLog,
    characterChartAlgebraic] using
    (characterPolynomialCoefficientEquiv_tmul_tmul_ιMulti
      (R := R) (F.basis c) q (1 : MvPolynomial s R) (1 : R) u)

private theorem characterLogMap_onChart_coefficient (c : F.Cone) (q : Nat)
    (u : Fin q → s → ℤ) :
    (F.toricLogAffineIso c q).hom.val.app (op ⊤)
      (((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
        (F.characterLogMap q)).val.app (op ⊤)
          ((F.characterExteriorSourceOnChartIso c q).inv.val.app (op ⊤)
            ((tilde.isoTop (R := CommRingCat.of (MvPolynomial s R))
              (ModuleCat.of (MvPolynomial s R)
                ((MvPolynomial s R) ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))).hom
                  ((1 : MvPolynomial s R) ⊗ₜ[R]
                    ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u))))) =
      (tilde.isoTop (R := CommRingCat.of (MvPolynomial s R))
        (ModuleCat.of (MvPolynomial s R)
          (LogForms R (MvPolynomial s R) (fun i : s => X i) q))).hom
            ((characterPolynomialCoefficientEquiv
              (R := R) (F.basis c) q).toModuleIso.hom
                ((1 : MvPolynomial s R) ⊗ₜ[R]
                  ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u))) := by
  -- Unchecked: the named generator laws should match these component applications directly.
  rw [F.characterLogMap_onChart_generator c q u,
    F.toricLogAffineIso_characterChartWedge c q u,
    F.characterChartCoefficient_one c q u]

theorem characterLogMap_chart_square (c : F.Cone) (q : Nat) :
    (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
        (F.characterLogMap q) ≫ (F.toricLogAffineIso c q).hom =
      (F.characterExteriorSourceOnChartIso c q).hom ≫
        tilde.map (R := CommRingCat.of (MvPolynomial s R))
          (characterPolynomialCoefficientEquiv (R := R) (F.basis c) q).toModuleIso.hom := by
  let hSquare := characterSourceTilde_square_decomposable R (MvPolynomial s R) (s := s) q
    (P := (F.characterExteriorSource q).restrict
      (X := Spec (CommRingCat.of (MvPolynomial s R))) (F.schemeGlueData.ι c))
    (Q := (omegaLog F.schemeBase F.toricLogBoundary q).restrict
      (X := Spec (CommRingCat.of (MvPolynomial s R))) (F.schemeGlueData.ι c))
    (N := ModuleCat.of (MvPolynomial s R)
      (LogForms R (MvPolynomial s R) (fun i : s => X i) q))
    (F.characterExteriorSourceOnChartIso c q)
    ((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
      (F.characterLogMap q))
    (F.toricLogAffineIso c q).hom
    (characterPolynomialCoefficientEquiv (R := R) (F.basis c) q).toModuleIso.hom
    (by
      intro u
      have hNative := F.characterLogMap_onChart_coefficient c q u
      set_option backward.isDefEq.respectTransparency true in
        apply eq_of_heq
        refine HEq.trans ?_ (HEq.trans (heq_of_eq hNative) ?_)
        swap
        · apply heq_of_eq
          apply congrArg
            ((tilde.isoTop (R := CommRingCat.of (MvPolynomial s R))
              (ModuleCat.of (MvPolynomial s R)
                (LogForms R (MvPolynomial s R) (fun i : s => X i) q))).hom)
          apply eq_of_heq
          refine Projective.ToricLogModuleEvaluationTransport.hom_apply_heq
            (R := MvPolynomial s R) (R' := MvPolynomial s R)
            (rR' := CommRing.toRing)
            _ _ rfl HEq.rfl HEq.rfl HEq.rfl ?_ _ _ HEq.rfl
          exact HEq.rfl
        · refine Projective.ToricLogIsoSectionTransport.iso_hom_app_apply_heq_scheme
            (X := Spec (CommRingCat.of (MvPolynomial s R))) (X' := F.schemeGlueData.U c)
            (M := @Scheme.Modules.restrict (Spec (CommRingCat.of (MvPolynomial s R)))
              F.schemeGlueData.glued (omegaLog F.schemeBase F.toricLogBoundary q)
              (F.schemeGlueData.ι c) (F.schemeGlueData.ι_isOpenImmersion c))
            (N := tilde (R := CommRingCat.of (MvPolynomial s R))
              (ModuleCat.of (MvPolynomial s R)
                (LogForms R (MvPolynomial s R) (fun i : s => X i) q)))
            (M' := @Scheme.Modules.restrict (F.schemeGlueData.U c) F.schemeGlueData.glued
              (omegaLog F.schemeBase F.toricLogBoundary q) (F.schemeGlueData.ι c)
              (F.schemeGlueData.ι_isOpenImmersion c))
            (N' := tilde (R := CommRingCat.of (MvPolynomial s R))
              (ModuleCat.of (MvPolynomial s R)
                (LogForms R (MvPolynomial s R) (fun i : s => X i) q)))
            (F.toricLogAffineIso c q) (F.toricLogAffineIso c q)
            rfl HEq.rfl HEq.rfl HEq.rfl
            (@op (@TopologicalSpace.Opens (Spec (CommRingCat.of (MvPolynomial s R))).carrier
              (TopCat.str (Spec (CommRingCat.of (MvPolynomial s R))).carrier)) ⊤)
            (@op (@TopologicalSpace.Opens (F.schemeGlueData.U c).carrier
              (TopCat.str (F.schemeGlueData.U c).carrier)) ⊤)
            HEq.rfl _ _ ?_
          refine Projective.ToricLogSectionEndpointTransport.hom_app_apply_heq_scheme
            (X := Spec (CommRingCat.of (MvPolynomial s R))) (X' := F.schemeGlueData.U c)
            (M := @Scheme.Modules.restrict (Spec (CommRingCat.of (MvPolynomial s R)))
              F.schemeGlueData.glued (F.characterExteriorSource q) (F.schemeGlueData.ι c)
              (F.schemeGlueData.ι_isOpenImmersion c))
            (N := @Scheme.Modules.restrict (Spec (CommRingCat.of (MvPolynomial s R)))
              F.schemeGlueData.glued (omegaLog F.schemeBase F.toricLogBoundary q)
              (F.schemeGlueData.ι c) (F.schemeGlueData.ι_isOpenImmersion c))
            (M' := (@Scheme.Modules.restrictFunctor (F.schemeGlueData.U c)
              F.schemeGlueData.glued (F.schemeGlueData.ι c)
              (F.schemeGlueData.ι_isOpenImmersion c)).obj (F.characterExteriorSource q))
            (N' := (@Scheme.Modules.restrictFunctor (F.schemeGlueData.U c)
              F.schemeGlueData.glued (F.schemeGlueData.ι c)
              (F.schemeGlueData.ι_isOpenImmersion c)).obj
                (omegaLog F.schemeBase F.toricLogBoundary q))
            ((@Scheme.Modules.restrictFunctor (Spec (CommRingCat.of (MvPolynomial s R)))
              F.schemeGlueData.glued (F.schemeGlueData.ι c)
              (F.schemeGlueData.ι_isOpenImmersion c)).map (F.characterLogMap q))
            ((@Scheme.Modules.restrictFunctor (F.schemeGlueData.U c)
              F.schemeGlueData.glued (F.schemeGlueData.ι c)
              (F.schemeGlueData.ι_isOpenImmersion c)).map (F.characterLogMap q))
            rfl HEq.rfl HEq.rfl HEq.rfl
            (@op (@TopologicalSpace.Opens (Spec (CommRingCat.of (MvPolynomial s R))).carrier
              (TopCat.str (Spec (CommRingCat.of (MvPolynomial s R))).carrier)) ⊤)
            (@op (@TopologicalSpace.Opens (F.schemeGlueData.U c).carrier
              (TopCat.str (F.schemeGlueData.U c).carrier)) ⊤)
            HEq.rfl _ _ ?_
          refine Projective.ToricLogSourceInverseTransport.iso_inv_app_apply_heq_scheme
            (X := Spec (CommRingCat.of (MvPolynomial s R))) (X' := F.schemeGlueData.U c)
            _ _ rfl HEq.rfl HEq.rfl ?_
            (@op (@TopologicalSpace.Opens (Spec (CommRingCat.of (MvPolynomial s R))).carrier
              (TopCat.str (Spec (CommRingCat.of (MvPolynomial s R))).carrier)) ⊤)
            (@op (@TopologicalSpace.Opens (F.schemeGlueData.U c).carrier
              (TopCat.str (F.schemeGlueData.U c).carrier)) ⊤)
            HEq.rfl _ _ ?_
          · exact HEq.rfl
          · apply HEq.symm
            exact Projective.ToricLogSourceInverseTransport.tilde_isoTop_character_generator_hom_apply_heq
              R (MvPolynomial s R) q _ rfl _ u HEq.rfl)
  exact hSquare


theorem characterLogMap_onChart_isIso (c : F.Cone) (q : Nat) :
    IsIso ((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
      (F.characterLogMap q)) := by
  -- Unchecked: `tilde.map` is exposed as the hom of a functorial image isomorphism.
  let a := (characterPolynomialCoefficientEquiv (R := R) (F.basis c) q).toModuleIso
  haveI : IsIso (tilde.map (R := CommRingCat.of (MvPolynomial s R)) a.hom) := by
    change IsIso (((tilde.functor (CommRingCat.of (MvPolynomial s R))).mapIso a).hom)
    infer_instance
  have h : IsIso
      ((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
        (F.characterLogMap q) ≫ (F.toricLogAffineIso c q).hom) := by
    rw [F.characterLogMap_chart_square]
    infer_instance
  exact (isIso_comp_right_iff _ _).mp h

end OrderedCharts

theorem characterLogMap_isIso (q : Nat) : IsIso (F.characterLogMap q) := by
  classical
  -- Unchecked: the comparison law is rebuilt with the retained decidable equality.
  let o : LinearOrder s := linearOrderOfSTO WellOrderingRel
  letI : LinearOrder s :=
    { o with
      toDecidableEq := ds
      compare := fun a b => compareOfLessAndEq a b
      compare_eq_compareOfLessAndEq := by intros; rfl }
  let X := F.schemeGlueData.glued
  let m := F.characterLogMap q
  have hs : ∀ x : X,
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
        ((Scheme.Modules.toPresheaf X).map m)) := by
    intro x
    obtain ⟨c, y, hy⟩ := F.schemeGlueData.ι_jointly_surjective x
    have : IsIso ((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map m) :=
      F.characterLogMap_onChart_isIso c q
    rw [← hy]
    let e := Scheme.Modules.restrictStalkNatIso (F.schemeGlueData.ι c) y
    have hn := e.hom.naturality m
    have ht : IsIso
        (((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c) ⋙
          Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map m) ≫
            e.hom.app _) := by
      change IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map
        ((Scheme.Modules.toPresheaf _).map
          ((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map m)) ≫ _)
      infer_instance
    rw [hn] at ht
    exact (isIso_comp_left_iff _ _).mp ht
  let a := (SheafOfModules.toSheaf X.ringCatSheaf).map m
  have (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map a.hom) := hs x
  have : IsIso a := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso a
  have ha : IsIso ((sheafToPresheaf
      (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat).map a) :=
    inferInstance
  have : IsIso ((Scheme.Modules.toPresheaf X).map m) := ha
  exact isIso_of_reflects_iso _ (Scheme.Modules.toPresheaf X)

def characterLogIso (q : Nat) :
    F.characterExteriorSource q ≅ omegaLog F.schemeBase F.toricLogBoundary q := by
  haveI := F.characterLogMap_isIso q
  exact asIso (F.characterLogMap q)

theorem characterLogIso_hom (q : Nat) :
    (F.characterLogIso q).hom = F.characterLogMap q := rfl

end

end Projective.ToricChart.SmoothFan


/- ===== Response source block 17: character_exterior_compatibility_claim.txt ===== -/

/-
Static source claim only; no Lean execution has occurred.
Depends on the preceding canonical source and global character constructions.
The isomorphism proof uses the independently constructed characterLogMap_isIso.
No desired comparison or IsIso premise is introduced.
-/

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology
open scoped TensorProduct BigOperators

noncomputable section

private local instance characterExteriorCompatibilitySectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

theorem characterExteriorSource_hom_ext_generators (q : Nat)
    {N : F.schemeGlueData.glued.Modules}
    (a b : F.characterExteriorSource q ⟶ N)
    (h : ∀ u : Fin q → s → ℤ,
      a.val.app (op ⊤) (F.characterExteriorSourceGenerator q
        ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u)) =
      b.val.app (op ⊤) (F.characterExteriorSourceGenerator q
        ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u))) : a = b := by
  let L := (F.characterExteriorSourceHomEquiv q N a).hom
  let K := (F.characterExteriorSourceHomEquiv q N b).hom
  let lt := (L.restrictScalars ℤ).comp
    (TensorProduct.mk ℤ R (⋀[ℤ]^q (s → ℤ)) 1)
  let kt := (K.restrictScalars ℤ).comp
    (TensorProduct.mk ℤ R (⋀[ℤ]^q (s → ℤ)) 1)
  have he : lt = kt := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℤ q (M := s → ℤ))
    rintro z ⟨u, rfl⟩
    exact h u
  apply F.characterExteriorSource_hom_ext q N
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change L z = K z
  induction z using TensorProduct.inductionOn with
  | tmul r w =>
      have ht : (r ⊗ₜ[ℤ] w : R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ))) =
          r • ((1 : R) ⊗ₜ[ℤ] w) := by
        simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ht, map_smul, map_smul]
      exact congrArg (r • ·) (LinearMap.congr_fun he w)
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (· + ·) hx hy

private abbrev characterSourceGlobals (q : Nat) : ModuleCat R :=
  (moduleSpecΓFunctor (R := CommRingCat.of R)).obj
    ((Scheme.Modules.pushforward F.schemeBase).obj (F.characterExteriorSource q))

def characterSourceOneLinear : (s → ℤ) →ₗ[ℤ] characterSourceGlobals F 1 :=
  ((F.characterExteriorSourceGenerator 1).hom.restrictScalars ℤ).comp
    ((TensorProduct.mk ℤ R (⋀[ℤ]^1 (s → ℤ)) 1).comp
      (exteriorPower.oneEquiv ℤ (s → ℤ)).symm.toLinearMap)

theorem characterSourceOneLinear_apply (u : s → ℤ) :
    F.characterSourceOneLinear u =
      F.characterExteriorSourceGenerator 1
        ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ 1 (fun _ => u)) := by
  have hu : (exteriorPower.oneEquiv ℤ (s → ℤ)).symm u =
      exteriorPower.ιMulti ℤ 1 (fun _ => u) := by
    apply (exteriorPower.oneEquiv ℤ (s → ℤ)).injective
    rw [LinearEquiv.apply_symm_apply, exteriorPower.oneEquiv_ιMulti]
  change F.characterExteriorSourceGenerator 1
    ((1 : R) ⊗ₜ[ℤ] (exteriorPower.oneEquiv ℤ (s → ℤ)).symm u) = _
  rw [hu]

private def characterSourceExteriorGlobals (q : Nat) : ModuleCat R :=
  (moduleSpecΓFunctor (R := CommRingCat.of R)).obj
    ((Scheme.Modules.pushforward F.schemeBase).obj
      (sheafExterior (F.characterExteriorSource 1) q))

def characterSourceExteriorAlternating (q : Nat) :
    (s → ℤ) [⋀^Fin q]→ₗ[ℤ] characterSourceExteriorGlobals F q := by
  let a := (sheafExteriorAlternatingEquiv (F.characterExteriorSource 1)
    (sheafExterior (F.characterExteriorSource 1) q) q (𝟙 _)).1 (op ⊤)
  let aZ : (characterSourceGlobals F 1) [⋀^Fin q]→ₗ[ℤ]
      characterSourceExteriorGlobals F q :=
    { toMultilinearMap := a.toMultilinearMap.restrictScalars ℤ
      map_eq_zero_of_eq' := a.map_eq_zero_of_eq }
  exact aZ.compLinearMap F.characterSourceOneLinear

def characterSourceExteriorCoefficient (q : Nat) :
    characterExteriorModule (R := R) (s := s) q ⟶ characterSourceExteriorGlobals F q := by
  -- Unchecked: use the `ModuleCat` scalar structure without unfolding its section carrier.
  let N : ModuleCat R := characterSourceExteriorGlobals F q
  letI : Module R N := N.isModule
  let g : (⋀[ℤ]^q (s → ℤ)) →ₗ[ℤ] N :=
    exteriorPower.alternatingMapLinearEquiv (F.characterSourceExteriorAlternating q)
  let h : R →ₗ[R] ((⋀[ℤ]^q (s → ℤ)) →ₗ[ℤ] N) :=
    LinearMap.toSpanSingleton R ((⋀[ℤ]^q (s → ℤ)) →ₗ[ℤ] N) g
  exact (ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.lift h) :
    ModuleCat.of R _ ⟶ ModuleCat.of R N)

def characterExteriorSourceExterior (q : Nat) :
    F.characterExteriorSource q ⟶ sheafExterior (F.characterExteriorSource 1) q :=
  F.characterExteriorSourceDesc q (sheafExterior (F.characterExteriorSource 1) q)
    (F.characterSourceExteriorCoefficient q)

theorem characterExteriorSourceExterior_generator
    (q : Nat) (u : Fin q → s → ℤ) :
    (F.characterExteriorSourceExterior q).val.app (op ⊤)
      (F.characterExteriorSourceGenerator q
        ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u)) =
      sheafExteriorSection (F.characterExteriorSource 1) q (op ⊤)
        (fun i => F.characterSourceOneLinear (u i)) := by
  -- Unchecked: evaluation of the repaired tensor lift is definitional.
  have h := congrArg
    (fun a : characterExteriorModule (R := R) (s := s) q ⟶
      characterSourceExteriorGlobals F q =>
        a ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u))
    (F.characterExteriorSourceDesc_spec q
      (sheafExterior (F.characterExteriorSource 1) q)
      (F.characterSourceExteriorCoefficient q))
  refine h.trans ?_
  change (1 : R) •
    exteriorPower.alternatingMapLinearEquiv
      (F.characterSourceExteriorAlternating q) (exteriorPower.ιMulti ℤ q u) = _
  simp only [one_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] <;> rfl

theorem characterExteriorSourceExterior_one :
    F.characterExteriorSourceExterior 1 ≫
      (sheafExteriorOneIso (F.characterExteriorSource 1)).hom =
        𝟙 (F.characterExteriorSource 1) := by
  -- Unchecked: the final reflexivity step evaluates the identity sheaf morphism.
  apply F.characterExteriorSource_hom_ext_generators 1
  intro u
  change (sheafExteriorOneIso (F.characterExteriorSource 1)).hom.val.app (op ⊤)
    ((F.characterExteriorSourceExterior 1).val.app (op ⊤)
      (F.characterExteriorSourceGenerator 1
        ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ 1 u))) = _
  rw [F.characterExteriorSourceExterior_generator, sheafExteriorOneIso_section,
    F.characterSourceOneLinear_apply]
  have hu : (fun _ : Fin 1 => u 0) = u :=
    funext fun i => congrArg u (Subsingleton.elim _ _)
  rw [hu]
  rfl

theorem characterExteriorSourceExterior_one_eq_inv :
    F.characterExteriorSourceExterior 1 =
      (sheafExteriorOneIso (F.characterExteriorSource 1)).inv := by
  apply (cancel_mono (sheafExteriorOneIso (F.characterExteriorSource 1)).hom).mp
  rw [F.characterExteriorSourceExterior_one, Iso.inv_hom_id]

theorem characterLogMap_sourceOneLinear (u : s → ℤ) :
    (F.characterLogMap 1).val.app (op ⊤) (F.characterSourceOneLinear u) =
      (omegaLogOneIso F.schemeBase F.toricLogBoundary).inv.val.app (op ⊤)
        (F.characterGlobalSection u) := by
  rw [F.characterSourceOneLinear_apply, F.characterLogMap_global_generator, one_smul]
  let e := omegaLogOneIso F.schemeBase F.toricLogBoundary
  have h : e.hom.val.app (op ⊤) (F.characterGlobalWedge 1 (fun _ => u)) =
      F.characterGlobalSection u :=
    sheafExteriorOneIso_section _ _ _
  have h' := congrArg (e.inv.val.app (op ⊤)) h
  have hi := ConcreteCategory.congr_hom
    (congrArg (fun k => k.val.app (op ⊤)) e.hom_inv_id)
      (F.characterGlobalWedge 1 (fun _ => u))
  exact hi.symm.trans h'

/-- The actual global degree-q character map is the exterior map of degree one. -/
theorem characterLogMap_exterior (q : Nat) :
    F.characterLogMap q ≫ (omegaLog_exterior F.schemeBase F.toricLogBoundary q).hom =
      F.characterExteriorSourceExterior q ≫ sheafExteriorMap (F.characterLogMap 1) q := by
  apply F.characterExteriorSource_hom_ext_generators q
  intro u
  change (omegaLog_exterior F.schemeBase F.toricLogBoundary q).hom.val.app (op ⊤)
      ((F.characterLogMap q).val.app (op ⊤)
        (F.characterExteriorSourceGenerator q
          ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u))) =
    (sheafExteriorMap (F.characterLogMap 1) q).val.app (op ⊤)
      ((F.characterExteriorSourceExterior q).val.app (op ⊤)
        (F.characterExteriorSourceGenerator q
          ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u)))
  rw [F.characterLogMap_global_generator, one_smul,
    F.characterExteriorSourceExterior_generator, sheafExteriorMap_section]
  rw [characterGlobalWedge, omegaLog_exterior_section]
  congr 1
  funext i
  exact (F.characterLogMap_sourceOneLinear (u i)).symm

theorem characterExteriorSourceExterior_isIso (q : Nat) :
    IsIso (F.characterExteriorSourceExterior q) := by
  haveI := F.characterLogMap_isIso 1
  let e := asIso (F.characterLogMap 1)
  haveI : IsIso (sheafExteriorMap (F.characterLogMap 1) q) := by
    refine ⟨⟨sheafExteriorMap e.inv q, ?_, ?_⟩⟩
    · change sheafExteriorMap e.hom q ≫ sheafExteriorMap e.inv q = 𝟙 _
      rw [← sheafExteriorMap_comp, e.hom_inv_id, sheafExteriorMap_id]
    · change sheafExteriorMap e.inv q ≫ sheafExteriorMap e.hom q = 𝟙 _
      rw [← sheafExteriorMap_comp, e.inv_hom_id, sheafExteriorMap_id]
  haveI : IsIso (F.characterExteriorSourceExterior q ≫
      sheafExteriorMap (F.characterLogMap 1) q) := by
    rw [← F.characterLogMap_exterior]
    haveI := F.characterLogMap_isIso q
    infer_instance
  exact IsIso.of_isIso_comp_right _ (sheafExteriorMap (F.characterLogMap 1) q)

def characterExteriorSourceExteriorIso (q : Nat) :
    F.characterExteriorSource q ≅ sheafExterior (F.characterExteriorSource 1) q := by
  haveI := F.characterExteriorSourceExterior_isIso q
  exact asIso (F.characterExteriorSourceExterior q)

def characterExteriorSourceZeroHom :
    F.characterExteriorSource 0 ⟶ SheafOfModules.unit F.schemeGlueData.glued.ringCatSheaf :=
  F.characterExteriorSourceExterior 0 ≫
    (sheafExteriorZeroIso (F.characterExteriorSource 1)).hom

def characterExteriorSourceZeroIso :
    F.characterExteriorSource 0 ≅ SheafOfModules.unit F.schemeGlueData.glued.ringCatSheaf :=
  F.characterExteriorSourceExteriorIso 0 ≪≫
    sheafExteriorZeroIso (F.characterExteriorSource 1)

theorem characterExteriorSourceZeroHom_generator (u : Fin 0 → s → ℤ) :
    F.characterExteriorSourceZeroHom.val.app (op ⊤)
      (F.characterExteriorSourceGenerator 0
        ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ 0 u)) =
      (1 : F.schemeGlueData.glued.presheaf.obj (op ⊤)) := by
  change (sheafExteriorZeroIso (F.characterExteriorSource 1)).hom.val.app (op ⊤)
    ((F.characterExteriorSourceExterior 0).val.app (op ⊤)
      (F.characterExteriorSourceGenerator 0
        ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ 0 u))) = _
  rw [F.characterExteriorSourceExterior_generator, sheafExteriorZeroIso_section]

theorem characterLogMap_zero :
    F.characterLogMap 0 ≫ (omegaLog_zero F.schemeBase F.toricLogBoundary).hom =
      F.characterExteriorSourceZeroHom := by
  apply F.characterExteriorSource_hom_ext_generators 0
  intro u
  change (omegaLog_zero F.schemeBase F.toricLogBoundary).hom.val.app (op ⊤)
    ((F.characterLogMap 0).val.app (op ⊤)
      (F.characterExteriorSourceGenerator 0
        ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ 0 u))) = _
  rw [F.characterLogMap_global_generator, one_smul,
    F.characterExteriorSourceZeroHom_generator]
  exact sheafExteriorZeroIso_section _ _ _

/-- The usual degree-one lattice source, before taking its first exterior power. -/
def characterLatticeSource : F.schemeGlueData.glued.Modules :=
  (Scheme.Modules.pullback F.schemeBase).obj
    (tilde (R := CommRingCat.of R) (ModuleCat.of R (R ⊗[ℤ] (s → ℤ))))

def characterLatticeSourceGenerator :
    ModuleCat.of R (R ⊗[ℤ] (s → ℤ)) ⟶
      (moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        ((Scheme.Modules.pushforward F.schemeBase).obj F.characterLatticeSource) :=
  (F.characterExteriorSourceAdjunction).unit.app
    (ModuleCat.of R (R ⊗[ℤ] (s → ℤ)))

def characterExteriorSourceOneIso :
    F.characterExteriorSource 1 ≅ F.characterLatticeSource :=
  (Scheme.Modules.pullback F.schemeBase).mapIso
    ((tilde.functor (CommRingCat.of R)).mapIso
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R)
        (exteriorPower.oneEquiv ℤ (s → ℤ))).toModuleIso)

theorem characterExteriorSourceOneIso_generator (u : s → ℤ) :
    F.characterExteriorSourceOneIso.hom.val.app (op ⊤)
      (F.characterSourceOneLinear u) =
      F.characterLatticeSourceGenerator ((1 : R) ⊗ₜ[ℤ] u) := by
  let e : (R ⊗[ℤ] (⋀[ℤ]^1 (s → ℤ))) ≃ₗ[R] (R ⊗[ℤ] (s → ℤ)) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R)
      (exteriorPower.oneEquiv ℤ (s → ℤ))
  have hn := congrArg
    (fun a : characterExteriorModule (R := R) (s := s) 1 ⟶
      (moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        ((Scheme.Modules.pushforward F.schemeBase).obj F.characterLatticeSource) =>
      a ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ 1 (fun _ => u)))
    ((F.characterExteriorSourceAdjunction).unit.naturality e.toModuleIso.hom)
  have he : e ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ 1 (fun _ => u)) =
      (1 : R) ⊗ₜ[ℤ] u := by
    change (1 : R) ⊗ₜ[ℤ]
      (exteriorPower.oneEquiv ℤ (s → ℤ)
        (exteriorPower.ιMulti ℤ 1 (fun _ => u))) = _
    rw [exteriorPower.oneEquiv_ιMulti]
  rw [F.characterSourceOneLinear_apply]
  exact hn.symm.trans (congrArg F.characterLatticeSourceGenerator he)

def characterLatticeDlogMap :
    F.characterLatticeSource ⟶ logCotangentSheaf F.schemeBase F.toricLogBoundary :=
  F.characterExteriorSourceOneIso.inv ≫ F.characterLogMap 1 ≫
    (omegaLogOneIso F.schemeBase F.toricLogBoundary).hom

theorem characterLatticeDlogMap_generator (u : s → ℤ) :
    F.characterLatticeDlogMap.val.app (op ⊤)
      (F.characterLatticeSourceGenerator ((1 : R) ⊗ₜ[ℤ] u)) =
      F.characterGlobalSection u := by
  -- Unchecked: all cancellation is done with the abstract component lemmas.
  let e := F.characterExteriorSourceOneIso
  let w := omegaLogOneIso F.schemeBase F.toricLogBoundary
  have hs := characterModuleIso_hom_inv_app e (op ⊤)
    (F.characterSourceOneLinear u)
  have ht := characterModuleIso_inv_hom_app w (op ⊤)
    (F.characterGlobalSection u)
  change w.hom.val.app (op ⊤)
    ((F.characterLogMap 1).val.app (op ⊤)
      (e.inv.val.app (op ⊤)
        (F.characterLatticeSourceGenerator ((1 : R) ⊗ₜ[ℤ] u)))) = _
  have hgen : F.characterLatticeSourceGenerator ((1 : R) ⊗ₜ[ℤ] u) =
      e.hom.val.app (op ⊤) (F.characterSourceOneLinear u) :=
    (F.characterExteriorSourceOneIso_generator u).symm
  rw [hgen, hs]
  exact (congrArg (w.hom.val.app (op ⊤))
    (F.characterLogMap_sourceOneLinear u)).trans ht

theorem characterLogMap_one :
    F.characterLogMap 1 ≫ (omegaLogOneIso F.schemeBase F.toricLogBoundary).hom =
      F.characterExteriorSourceOneIso.hom ≫ F.characterLatticeDlogMap := by
  simp only [characterLatticeDlogMap, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

end

end Projective.ToricChart.SmoothFan


/- ===== Response source block 18: character_open_restriction_claim.txt ===== -/

/-
Static code claim, not elaborated or kernel checked.
Requires the preceding completed global character construction, affine
normalizations and every-degree isomorphism proof.  The source remains the
canonical pullback of the original twice-extended integral exterior module.
-/

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology
open scoped TensorProduct

noncomputable section

private local instance characterOpenSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)
  {Y : Scheme} (j : Y ⟶ F.schemeGlueData.glued) [IsOpenImmersion j]

def characterExteriorSourceOnOpen (q : Nat) : Y.Modules :=
  (Scheme.Modules.pullback (j ≫ F.schemeBase)).obj
    (tilde (R := CommRingCat.of R)
      (characterExteriorModule (R := R) (s := s) q))

def characterExteriorSourceOnOpenGenerator (q : Nat) :
    characterExteriorModule (R := R) (s := s) q ⟶
      (moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        ((Scheme.Modules.pushforward (j ≫ F.schemeBase)).obj
          (F.characterExteriorSourceOnOpen j q)) :=
  ((tilde.adjunction (R := CommRingCat.of R)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (j ≫ F.schemeBase))).unit.app
      (characterExteriorModule (R := R) (s := s) q)

theorem characterExteriorSourceRestrictIso_generator (q : Nat)
    (m : characterExteriorModule (R := R) (s := s) q) :
    (F.characterExteriorSourceRestrictIso j q).hom.val.app (op ⊤)
      ((F.characterExteriorSource q).val.map
        (homOfLE (le_top : j ''ᵁ (⊤ : Y.Opens) ≤ ⊤)).op
          (F.characterExteriorSourceGenerator q m)) =
      F.characterExteriorSourceOnOpenGenerator j q m := by
  -- Unchecked: the two identity equations are transported before section evaluation.
  let M := characterExteriorModule (R := R) (s := s) q
  let P := tilde (R := CommRingCat.of R) M
  change ((Scheme.Modules.restrictAdjunction j).homEquiv _ _
      (F.characterExteriorSourceRestrictIso j q).hom).val.app (op ⊤)
        (F.characterExteriorSourceGenerator q m) = _
  change ((Scheme.Modules.restrictAdjunction j).homEquiv _ _
      ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app
          ((Scheme.Modules.pullback F.schemeBase).obj P) ≫
        (Scheme.Modules.pullbackComp j F.schemeBase).hom.app P)).val.app (op ⊤)
          (F.characterExteriorSourceGenerator q m) = _
  rw [characterRestrictToPullback_adjoint]
  change ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
      ((Scheme.Modules.pullbackComp j F.schemeBase).hom.app P)).val.app (op ⊤)
        (((Scheme.Modules.pullbackPushforwardAdjunction F.schemeBase).unit.app P).val.app
          (op ⊤) ((tilde.isoTop (R := CommRingCat.of R) M).hom m)) =
    ((Scheme.Modules.pullbackPushforwardAdjunction (j ≫ F.schemeBase)).unit.app P).val.app
      (op ⊤) ((tilde.isoTop (R := CommRingCat.of R) M).hom m)
  let Q := (Scheme.Modules.pullback (j ≫ F.schemeBase)).obj P
  let a := (Scheme.Modules.pullbackComp j F.schemeBase).hom.app P
  let t := (tilde.isoTop (R := CommRingCat.of R) M).hom m
  let v := ((Scheme.Modules.pullbackPushforwardAdjunction F.schemeBase).unit.app P).val.app
    (op ⊤) t
  have h := characterPullbackComp_adjoint_top j F.schemeBase P Q (𝟙 Q) t
  have hl := congrArg
    (fun k : (Scheme.Modules.pullback j).obj
        ((Scheme.Modules.pullback F.schemeBase).obj P) ⟶ Q =>
      ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ Q k).val.app
        (op ⊤) v)
    (Category.comp_id a)
  have hr := congrArg
    (fun k : P ⟶ (Scheme.Modules.pushforward (j ≫ F.schemeBase)).obj Q =>
      k.val.app (op ⊤) t)
    ((Scheme.Modules.pullbackPushforwardAdjunction (j ≫ F.schemeBase)).homEquiv_id P)
  exact hl.symm.trans (h.trans hr)

def characterExteriorSectionOnOpen (q : Nat) (U : Y.Opens)
    (w : ⋀[ℤ]^q (s → ℤ)) : (F.characterExteriorSourceOnOpen j q).val.obj (op U) :=
  (F.characterExteriorSourceRestrictIso j q).hom.val.app (op U)
    (((F.characterExteriorSource q).restrictAppIso j U).inv
      (F.characterExteriorSection q (op (j ''ᵁ U)) w))

theorem characterExteriorSectionOnOpen_top (q : Nat) (w : ⋀[ℤ]^q (s → ℤ)) :
    F.characterExteriorSectionOnOpen j q ⊤ w =
      F.characterExteriorSourceOnOpenGenerator j q ((1 : R) ⊗ₜ[ℤ] w) :=
  F.characterExteriorSourceRestrictIso_generator j q _

def characterSectionOnOpen (U : Y.Opens) (u : s → ℤ) :
    (logCotangentSheaf (j ≫ F.schemeBase)
      (flatPullbackBoundary F.toricLogBoundary j)).val.obj (op U) :=
  (logCotangentRestrictIso F.schemeBase F.toricLogBoundary j).hom.val.app (op U)
    (((logCotangentSheaf F.schemeBase F.toricLogBoundary).restrictAppIso j U).inv
      (F.characterSection (op (j ''ᵁ U)) u))

def characterWedgeOnOpen (q : Nat) (U : Y.Opens) (u : Fin q → s → ℤ) :
    (omegaLog (j ≫ F.schemeBase) (flatPullbackBoundary F.toricLogBoundary j) q).val.obj
      (op U) :=
  sheafExteriorSection
    (logCotangentSheaf (j ≫ F.schemeBase) (flatPullbackBoundary F.toricLogBoundary j))
      q (op U) (fun k => F.characterSectionOnOpen j U (u k))

def characterLogMapOnOpen (q : Nat) :
    F.characterExteriorSourceOnOpen j q ⟶
      omegaLog (j ≫ F.schemeBase) (flatPullbackBoundary F.toricLogBoundary j) q :=
  (F.characterExteriorSourceRestrictIso j q).inv ≫
    (Scheme.Modules.restrictFunctor j).map (F.characterLogMap q) ≫
      (omegaLogRestrictIso F.schemeBase F.toricLogBoundary j q).hom

theorem characterLogMap_open_square (q : Nat) :
    (Scheme.Modules.restrictFunctor j).map (F.characterLogMap q) ≫
        (omegaLogRestrictIso F.schemeBase F.toricLogBoundary j q).hom =
      (F.characterExteriorSourceRestrictIso j q).hom ≫ F.characterLogMapOnOpen j q := by
  rw [characterLogMapOnOpen, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

theorem characterLogMapOnOpen_decomposable (q : Nat) (U : Y.Opens)
    (b : Y.presheaf.obj (op U)) (u : Fin q → s → ℤ) :
    (F.characterLogMapOnOpen j q).val.app (op U)
      (b • F.characterExteriorSectionOnOpen j q U (exteriorPower.ιMulti ℤ q u)) =
        b • F.characterWedgeOnOpen j q U u := by
  rw [map_smul]
  congr 1
  let e := F.characterExteriorSourceRestrictIso j q
  have he (z : ((F.characterExteriorSource q).restrict j).val.obj (op U)) :
      e.inv.val.app (op U) (e.hom.val.app (op U) z) = z :=
    ConcreteCategory.congr_hom (congrArg (fun k => k.val.app (op U)) e.hom_inv_id) z
  change (omegaLogRestrictIso F.schemeBase F.toricLogBoundary j q).hom.val.app (op U)
    (((Scheme.Modules.restrictFunctor j).map (F.characterLogMap q)).val.app (op U)
      (e.inv.val.app (op U) (e.hom.val.app (op U)
        (((F.characterExteriorSource q).restrictAppIso j U).inv
          (F.characterExteriorSection q (op (j ''ᵁ U))
            (exteriorPower.ιMulti ℤ q u)))))) = _
  rw [he]
  have hg := F.characterLogMap_decomposable q (op (j ''ᵁ U)) 1 u
  simp only [one_smul] at hg
  change (omegaLogRestrictIso F.schemeBase F.toricLogBoundary j q).hom.val.app (op U)
    (((omegaLog F.schemeBase F.toricLogBoundary q).restrictAppIso j U).inv
      ((F.characterLogMap q).val.app (op (j ''ᵁ U))
        (F.characterExteriorSection q (op (j ''ᵁ U))
          (exteriorPower.ιMulti ℤ q u)))) = _
  rw [hg]
  exact omegaLogRestrictIso_section F.schemeBase F.toricLogBoundary j q U
    (fun k => F.characterSection (op (j ''ᵁ U)) (u k))

theorem characterLogMapOnOpen_isIso (q : Nat) : IsIso (F.characterLogMapOnOpen j q) := by
  haveI := F.characterLogMap_isIso q
  change IsIso ((F.characterExteriorSourceRestrictIso j q).inv ≫
    (Scheme.Modules.restrictFunctor j).map (F.characterLogMap q) ≫
      (omegaLogRestrictIso F.schemeBase F.toricLogBoundary j q).hom)
  infer_instance

end

end Projective.ToricChart.SmoothFan


/- ===== Response source block 19: character_intrinsic_unit_compatibility_claim.txt ===== -/

/- Static, uncompiled addition after the global character construction and
the intrinsic signed-unit identities. -/

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology
open scoped BigOperators

noncomputable section

private local instance characterFrameCompatibilitySectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

theorem characterSection_on_subchart (c : F.Cone) (u : s → ℤ)
    {V : F.schemeGlueData.glued.Opens} (hV : V ≤ (F.characterChartOpen c).1) :
    F.characterSection (op V) u =
      ∑ i, dotProduct u (F.basis c i) •
        logCotangentDlog F.schemeBase F.toricLogBoundary (op V)
          ((F.characterRayFrame c (F.rayOf c i)).restrict hV) := by
  have h : F.characterSection (op V) u =
      (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map (homOfLE hV).op
        (F.characterChartSection c u) := by
    rw [← F.characterGlobalSection_on_chart u c]
    unfold characterSection
    rw [← PresheafOfModules.map_comp_apply]
    congr 1

  exact h.trans (F.characterChartSection_restrict c u hV)

/-- The signed correction for the constructed global character section,
expressed on any open subset of any chart in arbitrary unit-changed frames. -/
theorem characterSection_unitChange (c : F.Cone) (u : s → ℤ)
    {V : F.schemeGlueData.glued.Opens} (hV : V ≤ (F.characterChartOpen c).1)
    (g : s → LogFrame F.toricLogBoundary V)
    (w : s → (F.schemeGlueData.glued.presheaf.obj (op V))ˣ)
    (hl : ∀ i, (g i).label = (Finite.equivFin F.Ray) (F.rayOf c i))
    (hv : ∀ i, (g i).value =
      (w i : F.schemeGlueData.glued.presheaf.obj (op V)) *
        ((F.characterRayFrame c (F.rayOf c i)).restrict hV).value) :
    F.characterSection (op V) u =
      (∑ i, dotProduct u (F.basis c i) •
        logCotangentDlog F.schemeBase F.toricLogBoundary (op V) (g i)) -
      (↑(∏ i, w i ^ dotProduct u (F.basis c i))⁻¹ :
        F.schemeGlueData.glued.presheaf.obj (op V)) •
          logCotangentD F.schemeBase F.toricLogBoundary (op V)
            (↑(∏ i, w i ^ dotProduct u (F.basis c i)) :
              F.schemeGlueData.glued.presheaf.obj (op V)) := by
  rw [F.characterSection_on_subchart c u hV]
  exact logCotangentDlog_weighted_unitChange F.schemeBase F.toricLogBoundary (op V)
    (fun i => (F.characterRayFrame c (F.rayOf c i)).restrict hV) g w hl hv
    (fun i => dotProduct u (F.basis c i))

theorem characterWedge_unitChange (c : F.Cone) (q : Nat) (u : Fin q → s → ℤ)
    {V : F.schemeGlueData.glued.Opens} (hV : V ≤ (F.characterChartOpen c).1)
    (g : s → LogFrame F.toricLogBoundary V)
    (w : s → (F.schemeGlueData.glued.presheaf.obj (op V))ˣ)
    (hl : ∀ i, (g i).label = (Finite.equivFin F.Ray) (F.rayOf c i))
    (hv : ∀ i, (g i).value =
      (w i : F.schemeGlueData.glued.presheaf.obj (op V)) *
        ((F.characterRayFrame c (F.rayOf c i)).restrict hV).value) :
    F.characterWedge q (op V) u =
      sheafExteriorSection
        (logCotangentSheaf F.schemeBase F.toricLogBoundary) q (op V)
        (fun k => (∑ i, dotProduct (u k) (F.basis c i) •
            logCotangentDlog F.schemeBase F.toricLogBoundary (op V) (g i)) -
          (↑(∏ i, w i ^ dotProduct (u k) (F.basis c i))⁻¹ :
            F.schemeGlueData.glued.presheaf.obj (op V)) •
              logCotangentD F.schemeBase F.toricLogBoundary (op V)
                (↑(∏ i, w i ^ dotProduct (u k) (F.basis c i)) :
                  F.schemeGlueData.glued.presheaf.obj (op V))) := by
  unfold characterWedge
  congr 1
  funext k
  exact F.characterSection_unitChange c (u k) hV g w hl hv

end

end Projective.ToricChart.SmoothFan


/- ===== Response source block 20: character_local_compatibility_claim.txt ===== -/

/- Static source claims, not elaborated or kernel checked.
This block follows the global construction, the every-open comparison,
and characterSection_on_subchart. It gives the local frame formula for
every actual open immersion and the public uniqueness statement for gluing.
-/

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology
open scoped BigOperators

noncomputable section

private local instance characterLocalCompatibilitySectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

theorem existsUnique_globalCharacterSection (u : s → ℤ) :
    ∃! z : (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj (op ⊤),
      ∀ c : F.Cone,
        (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map
          (homOfLE (le_top : (F.characterChartOpen c).1 ≤ ⊤)).op z =
            F.characterChartSection c u := by
  refine ⟨F.characterGlobalSection u, F.characterGlobalSection_on_chart u, ?_⟩
  intro z hz
  apply F.characterGlobalSections_ext
  intro c
  exact (hz c).trans (F.characterGlobalSection_on_chart u c).symm

theorem characterGlobalSection_zero : F.characterGlobalSection 0 = 0 :=
  F.characterGlobalLinear.map_zero

theorem characterGlobalSection_empty [IsEmpty s] (u : s → ℤ) :
    F.characterGlobalSection u = 0 := by
  have hu : u = 0 := funext (fun i => isEmptyElim i)
  rw [hu, F.characterGlobalSection_zero]

variable {Y : Scheme} (j : Y ⟶ F.schemeGlueData.glued) [IsOpenImmersion j]

theorem characterOpen_image_subchart (c : F.Cone) (V : Y.Opens)
    (hV : V ≤ j ⁻¹ᵁ (F.characterChartOpen c).1) :
    j ''ᵁ V ≤ (F.characterChartOpen c).1 :=
  (j.image_mono hV).trans (j.image_preimage_le (F.characterChartOpen c).1)

/-- The actual restricted degree-one section, on every affine open above
a chart, is the sum of the actually pulled-back restricted Cartier frames. -/
theorem characterSectionOnOpen_on_chart (c : F.Cone) (u : s → ℤ)
    (V : Y.affineOpens) (hV : V.1 ≤ j ⁻¹ᵁ (F.characterChartOpen c).1) :
    F.characterSectionOnOpen j V.1 u =
      ∑ i, dotProduct u (F.basis c i) •
        logCotangentDlog (j ≫ F.schemeBase)
          (flatPullbackBoundary F.toricLogBoundary j) (op V.1)
          (((F.characterRayFrame c (F.rayOf c i)).restrict
            (F.characterOpen_image_subchart j c V.1 hV)).pullbackAffine
              F.schemeBase j F.toricLogBoundary (fun a => (effectiveCartierData_flatPullback (F.toricLogBoundary.component a) j).property)
              V (j.preimage_image_eq V.1).ge) := by
  change (logCotangentRestrictIso F.schemeBase F.toricLogBoundary j).hom.val.app (op V.1)
    (F.characterSection (op (j ''ᵁ V.1)) u) = _
  rw [F.characterSection_on_subchart c u
    (F.characterOpen_image_subchart j c V.1 hV)]
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i hi
  apply congrArg (fun z => dotProduct u (F.basis c i) • z)
  have h := logCotangentRestrictIso_hom_dlog_affine
    F.schemeBase F.toricLogBoundary j (op V.1)
    ((F.characterRayFrame c (F.rayOf c i)).restrict
      (F.characterOpen_image_subchart j c V.1 hV)) V le_rfl
  change (logCotangentSheaf (j ≫ F.schemeBase)
      (flatPullbackBoundary F.toricLogBoundary j)).val.map (𝟙 (op V.1)) _ = _ at h
  rw [PresheafOfModules.map_id] at h
  exact h

theorem characterWedgeOnOpen_on_chart (c : F.Cone) (q : Nat)
    (u : Fin q → s → ℤ) (V : Y.affineOpens)
    (hV : V.1 ≤ j ⁻¹ᵁ (F.characterChartOpen c).1) :
    F.characterWedgeOnOpen j q V.1 u =
      sheafExteriorSection
        (logCotangentSheaf (j ≫ F.schemeBase)
          (flatPullbackBoundary F.toricLogBoundary j)) q (op V.1)
        (fun k => ∑ i, dotProduct (u k) (F.basis c i) •
          logCotangentDlog (j ≫ F.schemeBase)
            (flatPullbackBoundary F.toricLogBoundary j) (op V.1)
            (((F.characterRayFrame c (F.rayOf c i)).restrict
              (F.characterOpen_image_subchart j c V.1 hV)).pullbackAffine
                F.schemeBase j F.toricLogBoundary (fun a => (effectiveCartierData_flatPullback (F.toricLogBoundary.component a) j).property)
                V (j.preimage_image_eq V.1).ge)) := by
  unfold characterWedgeOnOpen
  congr 1
  funext k
  exact F.characterSectionOnOpen_on_chart j c (u k) V hV

end

end Projective.ToricChart.SmoothFan


/- ===== Response source block 21: character_basechange_claim.txt ===== -/

/- Static source claims, not compiled or kernel checked.
These use the accepted generic base-change constructor on its literal
Cartesian scheme and literal flat-pulled-back labelled boundary.
-/

namespace Projective.GeometricCohomology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe v

variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R))
  (B : LabelledCartierBoundary.{0, v} X)
  (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]

local notation "fS" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => pullback.fst pX fS
local notation "ps" => pullback.snd pX fS
local notation "BS" => flatPullbackBoundary B pr

/-- The accepted actual flat base-change map on an exterior generator. -/
theorem omegaLogBaseChangeHom_adjoint_section (q : Nat) (U : X.Opensᵒᵖ)
    (z : Fin q → (logCotangentSheaf pX B).val.obj U) :
    ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
      (omegaLogBaseChangeHom pX B S q)).val.app U
        (sheafExteriorSection (logCotangentSheaf pX B) q U z) =
      sheafExteriorSection (logCotangentSheaf ps BS) q (op (pr ⁻¹ᵁ U.unop))
        (fun k => ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
          (logCotangentBaseChangeHom pX B S)).val.app U (z k)) := by
  rw [omegaLogBaseChangeHom_adjoint_scalar,
    logCotangentBaseChangeHom_adjoint_scalar]
  exact sheafExteriorPushforward_section pr
    (logCotangentScalarPushforwardTo pX B pr ps pullback.condition BS id
      (fun _ => rfl)) q U z

end

end Projective.GeometricCohomology

namespace Projective.ToricChart.SmoothFan

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology
open scoped TensorProduct BigOperators

noncomputable section

private local instance characterBaseChangeSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)
  (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]

local notation "fS" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => pullback.fst F.schemeBase fS
local notation "ps" => pullback.snd F.schemeBase fS
local notation "BS" => flatPullbackBoundary F.toricLogBoundary pr

/-- Base change of the unchanged canonical character source and of its
constructed intrinsic character map. -/
def characterLogBaseChangeMap (q : Nat) :
    (Scheme.Modules.pullback pr).obj (F.characterExteriorSource q) ⟶
      omegaLog ps BS q :=
  (Scheme.Modules.pullback pr).map (F.characterLogMap q) ≫
    omegaLogBaseChangeHom F.schemeBase F.toricLogBoundary S q

theorem characterLogBaseChangeMap_square (q : Nat) :
    (Scheme.Modules.pullback pr).map (F.characterLogMap q) ≫
        (omegaLog_flatBaseChange F.schemeBase F.toricLogBoundary S q).hom =
      F.characterLogBaseChangeMap S q := rfl

theorem characterLogBaseChangeMap_isIso (q : Nat) :
    IsIso (F.characterLogBaseChangeMap S q) := by
  haveI := F.characterLogMap_isIso q
  haveI := omegaLogBaseChangeHom_isIso F.schemeBase F.toricLogBoundary S q
  dsimp [characterLogBaseChangeMap]
  infer_instance

/-- The base-changed degree-one character is the actual adjoint image. -/
def characterBaseChangeSection (U : F.schemeGlueData.glued.Opensᵒᵖ)
    (u : s → ℤ) : (logCotangentSheaf ps BS).val.obj (op (pr ⁻¹ᵁ U.unop)) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
    (logCotangentBaseChangeHom F.schemeBase F.toricLogBoundary S)).val.app U
      (F.characterSection U u)

/-- The actual Cartesian base-change map has the character generator formula,
including an arbitrary local coefficient and every exterior degree. -/
theorem characterLogBaseChangeMap_decomposable (q : Nat)
    (U : F.schemeGlueData.glued.Opensᵒᵖ)
    (b : F.schemeGlueData.glued.presheaf.obj U) (u : Fin q → s → ℤ) :
    ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
      (F.characterLogBaseChangeMap S q)).val.app U
        (b • F.characterExteriorSection q U (exteriorPower.ιMulti ℤ q u)) =
      (pr).app U.unop b •
        sheafExteriorSection (logCotangentSheaf ps BS) q (op (pr ⁻¹ᵁ U.unop))
          (fun k => F.characterBaseChangeSection S U (u k)) := by
  rw [characterLogBaseChangeMap, Adjunction.homEquiv_naturality_left]
  change ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
    (omegaLogBaseChangeHom F.schemeBase F.toricLogBoundary S q)).val.app U
      ((F.characterLogMap q).val.app U
        (b • F.characterExteriorSection q U (exteriorPower.ιMulti ℤ q u))) = _
  rw [F.characterLogMap_decomposable, map_smul]
  -- Unchecked: this carrier ascription identifies the pushforward's restricted scalar action.
  change (pr).app U.unop b •
      (show (omegaLog ps BS q).val.obj (op (pr ⁻¹ᵁ U.unop)) from
        ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
          (omegaLogBaseChangeHom F.schemeBase F.toricLogBoundary S q)).val.app U
            (F.characterWedge q U u)) = _
  congr 1
  exact omegaLogBaseChangeHom_adjoint_section F.schemeBase F.toricLogBoundary S q U
    (fun k => F.characterSection U (u k))

/-- On every affine open of the pulled-back chart, the actual degree-one map
is the same integer-weighted sum of the actually pulled-back Cartier frames. -/
theorem characterBaseChangeSection_on_chart (c : F.Cone) (u : s → ℤ)
    (V : (pullback F.schemeBase fS).affineOpens)
    (hV : V.1 ≤ pr ⁻¹ᵁ (F.characterChartOpen c).1) :
    (logCotangentSheaf ps BS).val.map (homOfLE hV).op
        (F.characterBaseChangeSection S (op (F.characterChartOpen c).1) u) =
      ∑ i, dotProduct u (F.basis c i) •
        logCotangentDlog ps BS (op V.1)
          ((F.characterRayFrame c (F.rayOf c i)).pullbackTo
            F.schemeBase F.toricLogBoundary pr BS id (fun _ => rfl) V hV) := by
  have hc : F.characterSection (op (F.characterChartOpen c).1) u =
      F.characterChartSection c u := F.characterGlobalSection_on_chart u c
  rw [characterBaseChangeSection, hc, logCotangentBaseChangeHom_adjoint_scalar]
  simp only [characterChartSection, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun a => dotProduct u (F.basis c i) • a)
    (logCotangentScalarPushforwardTo_dlog_affine
      F.schemeBase F.toricLogBoundary pr ps pullback.condition BS id (fun _ => rfl)
      (op (F.characterChartOpen c).1) (F.characterRayFrame c (F.rayOf c i)) V hV)

theorem characterLogBaseChangeMap_exterior (q : Nat) :
    F.characterLogBaseChangeMap S q =
      (Scheme.Modules.pullback pr).map (F.characterLogMap q) ≫
        (sheafExteriorPullbackIso pr
          (logCotangentSheaf F.schemeBase F.toricLogBoundary) q).hom ≫
            sheafExteriorMap
              (logCotangentBaseChangeHom F.schemeBase F.toricLogBoundary S) q := by
  rw [characterLogBaseChangeMap, omegaLogBaseChangeHom_exterior]

end

section FractionField

attribute [local instance] characterBaseChangeSectionModule

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The literal generic-fibre specialization, over the fraction field. -/
def characterLogFractionFieldMap (q : Nat) :
    haveI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
    (Scheme.Modules.pullback
      (pullback.fst F.schemeBase
        (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj
          (F.characterExteriorSource q) ⟶
      omegaLog
        (pullback.snd F.schemeBase
          (Spec.map (CommRingCat.ofHom (algebraMap R K))))
        (flatPullbackBoundary F.toricLogBoundary
          (pullback.fst F.schemeBase
            (Spec.map (CommRingCat.ofHom (algebraMap R K))))) q := by
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  exact F.characterLogBaseChangeMap K q

theorem characterLogFractionFieldMap_square (q : Nat) :
    haveI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
    F.characterLogFractionFieldMap K q =
      (Scheme.Modules.pullback
        (pullback.fst F.schemeBase
          (Spec.map (CommRingCat.ofHom (algebraMap R K))))).map
            (F.characterLogMap q) ≫
        (omegaLog_fractionFieldBaseChange
          F.schemeBase F.toricLogBoundary K q).hom := rfl

theorem characterLogFractionFieldMap_isIso (q : Nat) :
    IsIso (F.characterLogFractionFieldMap K q) := by
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  exact F.characterLogBaseChangeMap_isIso K q

/-- The actual generator formula on the generic fibre is the accepted flat
base-change generator formula at the fraction field, with its flatness proof
constructed from the localization structure. -/
theorem characterLogFractionFieldMap_decomposable (q : Nat)
    (U : F.schemeGlueData.glued.Opensᵒᵖ)
    (b : F.schemeGlueData.glued.presheaf.obj U) (u : Fin q → s → ℤ) :
    haveI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
    let prK := pullback.fst F.schemeBase
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))
    let psK := pullback.snd F.schemeBase
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))
    let BK := flatPullbackBoundary F.toricLogBoundary prK
    ((Scheme.Modules.pullbackPushforwardAdjunction prK).homEquiv _ _
      (F.characterLogFractionFieldMap K q)).val.app U
        (b • F.characterExteriorSection q U (exteriorPower.ιMulti ℤ q u)) =
      prK.app U.unop b •
        sheafExteriorSection (logCotangentSheaf psK BK) q (op (prK ⁻¹ᵁ U.unop))
          (fun k => F.characterBaseChangeSection K U (u k)) := by
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  exact F.characterLogBaseChangeMap_decomposable K q U b u

end FractionField

end Projective.ToricChart.SmoothFan


/- ===== Response source block 22: character_basechange_local_square_claim.txt ===== -/

/-
Static source claim: not elaborated or kernel checked.
The actual Cartesian lift and both projection identities are constructed here.
The comparison below specializes the accepted generic base-change naturality
theorem to an arbitrary actual open immersion and its literal pulled-back
labelled boundary. No naturality or Cartesian-square premise is introduced.
-/

namespace Projective.ToricChart.SmoothFan

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology

noncomputable section

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)
  (S : Type) [CommRing S] [Algebra R S]
  {Y : Scheme} (j : Y ⟶ F.schemeGlueData.glued)

local notation "fS" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "prX" => pullback.fst F.schemeBase fS
local notation "psX" => pullback.snd F.schemeBase fS
local notation "prY" => pullback.fst (j ≫ F.schemeBase) fS
local notation "psY" => pullback.snd (j ≫ F.schemeBase) fS

/-- The actual scheme map obtained by base changing the given open map. -/
def characterBaseChangeOpenMap :
    pullback (j ≫ F.schemeBase) fS ⟶ pullback F.schemeBase fS :=
  pullback.lift (prY ≫ j) psY
    (by rw [Category.assoc]; exact pullback.condition)

theorem characterBaseChangeOpenMap_fst :
    F.characterBaseChangeOpenMap S j ≫ prX = prY ≫ j :=
  pullback.lift_fst _ _ _

theorem characterBaseChangeOpenMap_snd :
    F.characterBaseChangeOpenMap S j ≫ psX = psY :=
  pullback.lift_snd _ _ _

theorem characterBaseChangeOpenMap_isPullback :
    IsPullback (F.characterBaseChangeOpenMap S j) prY prX j := by
  dsimp only [characterBaseChangeOpenMap]
  apply IsPullback.of_right
    (t := (IsPullback.of_hasPullback F.schemeBase fS).flip)
    (s := ?_) (pullback.lift_fst _ _ _)
  rw [pullback.lift_snd]
  exact (IsPullback.of_hasPullback (j ≫ F.schemeBase) fS).flip

instance characterBaseChangeOpenMap_isOpenImmersion [IsOpenImmersion j] :
    IsOpenImmersion (F.characterBaseChangeOpenMap S j) :=
  MorphismProperty.of_isPullback
    (F.characterBaseChangeOpenMap_isPullback S j).flip inferInstance

variable [Module.Flat R S] [IsOpenImmersion j]

local notation "jS" => F.characterBaseChangeOpenMap S j
local notation "C" => flatPullbackBoundary F.toricLogBoundary j
local notation "BS" => flatPullbackBoundary F.toricLogBoundary prX
local notation "CS" => flatPullbackBoundary C prY

/-- Every original ray label is retained on both sides of the Cartesian
open square; equality of its ideals follows from the constructed projection. -/
theorem characterBaseChangeOpenMap_boundary (r : F.Ray) :
    ((CS).component r).val = ((BS).component r).val.comap jS :=
  flatPullbackBoundary_comap_baseChange F.schemeBase F.toricLogBoundary S
    j (j ≫ F.schemeBase) C id (fun _ => rfl) jS
    (F.characterBaseChangeOpenMap_fst S j) r

/-- The accepted logarithmic base-change square, specialized to the actual
open and actual Cartesian map, with no projection equations as inputs. -/
theorem characterOmegaBaseChange_open (q : Nat) :
    (Scheme.Modules.pullbackComp jS prX).inv.app
        (omegaLog F.schemeBase F.toricLogBoundary q) ≫
      (Scheme.Modules.pullback jS).map
        (omegaLogBaseChangeHom F.schemeBase F.toricLogBoundary S q) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction jS).homEquiv _ _).symm
          (omegaLogPushforwardTo psX BS jS psY
            (F.characterBaseChangeOpenMap_snd S j) CS id
            (F.characterBaseChangeOpenMap_boundary S j) q) =
    (Scheme.Modules.pullbackCongr
        (F.characterBaseChangeOpenMap_fst S j)).hom.app
          (omegaLog F.schemeBase F.toricLogBoundary q) ≫
      (Scheme.Modules.pullbackComp prY j).inv.app
        (omegaLog F.schemeBase F.toricLogBoundary q) ≫
        (Scheme.Modules.pullback prY).map
          (((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
            (omegaLogPushforwardTo F.schemeBase F.toricLogBoundary
              j (j ≫ F.schemeBase) rfl C id (fun _ => rfl) q)) ≫
          omegaLogBaseChangeHom (j ≫ F.schemeBase) C S q :=
  omegaLogBaseChangeHom_natural F.schemeBase F.toricLogBoundary S
    j (j ≫ F.schemeBase) rfl C id (fun _ => rfl) jS
    (F.characterBaseChangeOpenMap_fst S j)
    (F.characterBaseChangeOpenMap_snd S j) q

/-- The same literal square with the constructed global character morphism
at its source. This specializes to each cone chart by taking j to be its
actual glued-chart inclusion. -/
theorem characterLogBaseChangeMap_open_square (q : Nat) :
    (Scheme.Modules.pullback (jS ≫ prX)).map (F.characterLogMap q) ≫
      (Scheme.Modules.pullbackComp jS prX).inv.app
        (omegaLog F.schemeBase F.toricLogBoundary q) ≫
        (Scheme.Modules.pullback jS).map
          (omegaLogBaseChangeHom F.schemeBase F.toricLogBoundary S q) ≫
          ((Scheme.Modules.pullbackPushforwardAdjunction jS).homEquiv _ _).symm
            (omegaLogPushforwardTo psX BS jS psY
              (F.characterBaseChangeOpenMap_snd S j) CS id
              (F.characterBaseChangeOpenMap_boundary S j) q) =
    (Scheme.Modules.pullback (jS ≫ prX)).map (F.characterLogMap q) ≫
      (Scheme.Modules.pullbackCongr
          (F.characterBaseChangeOpenMap_fst S j)).hom.app
            (omegaLog F.schemeBase F.toricLogBoundary q) ≫
        (Scheme.Modules.pullbackComp prY j).inv.app
          (omegaLog F.schemeBase F.toricLogBoundary q) ≫
          (Scheme.Modules.pullback prY).map
            (((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
              (omegaLogPushforwardTo F.schemeBase F.toricLogBoundary
                j (j ≫ F.schemeBase) rfl C id (fun _ => rfl) q)) ≫
            omegaLogBaseChangeHom (j ≫ F.schemeBase) C S q := by
  rw [F.characterOmegaBaseChange_open S j q]

end

section Zero

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)
  (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]

local notation "fS" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => pullback.fst F.schemeBase fS
local notation "ps" => pullback.snd F.schemeBase fS
local notation "BS" => flatPullbackBoundary F.toricLogBoundary pr

/-- In degree zero, the constructed character map and accepted flat
base-change map give the actual structure-sheaf pullback comparison. -/
theorem characterLogBaseChangeMap_zero :
    F.characterLogBaseChangeMap S 0 ≫ (omegaLog_zero ps BS).hom =
      (Scheme.Modules.pullback pr).map F.characterExteriorSourceZeroHom ≫
        (sheafUnitPullbackIso pr).hom := by
  rw [characterLogBaseChangeMap, Category.assoc]
  change (Scheme.Modules.pullback pr).map (F.characterLogMap 0) ≫
      ((omegaLog_flatBaseChange F.schemeBase F.toricLogBoundary S 0).hom ≫
        (omegaLog_zero ps BS).hom) = _
  rw [omegaLog_flatBaseChange_zero, ← Category.assoc, ← Functor.map_comp,
    F.characterLogMap_zero]

end Zero

end Projective.ToricChart.SmoothFan


/- ===== Response source block 23: torus_intrinsic_comparison_claim.txt ===== -/

/-
STATIC CODE CLAIM; not compiled. This is an addition in the original owned
ToricLogSheaf.lean, following the corrected unit-label helper. The torus
boundary retains every ray label; its unit relations produce the ordinary
cotangent comparison below.
-/

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry Opposite MvPolynomial
open Projective.CommonResidue Projective.GeometricCohomology
open scoped BigOperators

noncomputable section

private local instance characterTorusSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

private local instance characterTorusSectionAlgebra
    (A : Type) [CommRing A] (U : (Spec (CommRingCat.of A)).Opens) :
    Algebra A ((Spec (CommRingCat.of A)).presheaf.obj (op U)) :=
  inferInstanceAs (Algebra A ((Spec.structureSheaf A).obj.obj (op U)))

private theorem characterTorusAlgebraMap_top (A : Type) [CommRing A] (a : A) :
    algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) a =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv a := by
  change (Spec (CommRingCat.of A)).presheaf.map (𝟙 (op ⊤))
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

local notation "T" => AddMonoidAlgebra R (s → ℤ)

private local instance characterTorusIsAffine : IsAffine F.toricTorus :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of T)))

private local instance characterTorusOpenAlgebra (U : F.toricTorus.Opens) :
    Algebra T (F.toricTorus.presheaf.obj (op U)) :=
  characterTorusSectionAlgebra T U

theorem toricLogBoundary_on_torus (r : F.Ray) :
    ((F.toricLogBoundary.component r).val.comap F.torusImmersion) = ⊤ := by
  let c : F.Cone := (F.complete 0).choose
  change (F.rayIdeal r).comap F.torusImmersion = ⊤
  rw [F.torusImmersion_eq_chart c, Scheme.IdealSheafData.comap_comp,
    F.rayIdeal_on_chart]
  change (Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
    (Ideal.span {F.rayEquation c r})).comap
      (Spec.map (CommRingCat.ofHom (F.chartToLaurent c).toRingHom)) = ⊤
  rw [Projective.IdealGlue.comap_specIdeal, Ideal.map_span, Set.image_singleton]
  have hu : IsUnit (F.chartToLaurent c (F.rayEquation c r)) := by
    by_cases h : ∃ i, F.basis c i = r.val
    · obtain ⟨i, hi⟩ := h
      rw [F.rayEquation_eq c r i hi, F.chartToLaurent_X]
      exact (CHK.latticeUnit R (F.dualCharacter c i)).isUnit
    · rw [F.rayEquation_absent c r (by simpa only [not_exists] using h), map_one]
      exact isUnit_one
  -- Unchecked: the explicit ring-category coercion normalization is definitional.
  change Projective.IdealGlue.specIdeal (A := CommRingCat.of T)
    (Ideal.span {F.chartToLaurent c (F.rayEquation c r)}) = ⊤
  rw [Ideal.span_singleton_eq_top.mpr hu]
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp [Projective.IdealGlue.specIdeal, Ideal.map_top]

def characterTorusBoundary : LabelledCartierBoundary.{0, 0} F.toricTorus :=
  flatPullbackBoundary F.toricLogBoundary F.torusImmersion

def characterTorusEquations : Fin (Nat.card F.Ray) → T := fun _ => 1

theorem characterTorusEquations_ideal (j : Fin (Nat.card F.Ray)) :
    (F.characterTorusBoundary.component ((Finite.equivFin F.Ray).symm j)).val.ideal
      ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of T)).inv (F.characterTorusEquations j)} := by
  change ((F.toricLogBoundary.component ((Finite.equivFin F.Ray).symm j)).val.comap
    F.torusImmersion).ideal _ = _
  rw [F.toricLogBoundary_on_torus]
  simp [characterTorusEquations]

theorem characterTorusEquations_regular (j : Fin (Nat.card F.Ray)) :
    Function.Injective (fun a => F.characterTorusEquations j * a) := by
  intro a b h
  simpa only [characterTorusEquations, one_mul] using h

private def characterTorusEmptyLabel : Fin 0 ↪ Fin (Nat.card F.Ray) where
  toFun := Fin.elim0
  inj' i := Fin.elim0 i

/-- Remove all unit labels by the intrinsic quotient relations, then identify
the empty logarithmic presentation with ordinary differentials. -/
def characterTorusCotangentEquiv :
    LogCotangent R T F.characterTorusEquations ≃ₗ[T] KaehlerDifferential R T :=
  (LogCotangent.removeUnitLabelsEquiv R T F.characterTorusEquations
    (characterTorusEmptyLabel F) (fun _ _ => isUnit_one)).trans
      (LogCotangent.emptyEquiv R T
        (fun i : Fin 0 => F.characterTorusEquations (characterTorusEmptyLabel F i)))

theorem characterTorusCotangentEquiv_d (a : T) :
    F.characterTorusCotangentEquiv (LogCotangent.d R T F.characterTorusEquations a) =
      KaehlerDifferential.D R T a := by
  simp only [characterTorusCotangentEquiv, LinearEquiv.trans_apply,
    LogCotangent.removeUnitLabelsEquiv_d, LogCotangent.emptyEquiv_d]

/-- The actual intrinsic logarithmic cotangent sheaf on the torus is ordinary. -/
def characterTorusCotangentOrdinaryIso :
    logCotangentSheaf F.torusBase F.characterTorusBoundary ≅ cotangentSheaf F.torusBase :=
  logCotangentAffineIso R T F.characterTorusBoundary F.characterTorusEquations
    F.characterTorusEquations_ideal F.characterTorusEquations_regular ≪≫
      (tilde.functor (CommRingCat.of T)).mapIso F.characterTorusCotangentEquiv.toModuleIso ≪≫
        (cotangentAffineIso R T).symm

theorem characterTorusCotangentOrdinaryIso_d (U : F.toricTorus.Opens) (a : T) :
    F.characterTorusCotangentOrdinaryIso.hom.val.app (op U)
      (logCotangentD F.torusBase F.characterTorusBoundary (op U)
        (algebraMap T (F.toricTorus.presheaf.obj (op U)) a)) =
      (cotangentDerivation F.torusBase).d
        (algebraMap T (F.toricTorus.presheaf.obj (op U)) a) := by
  -- Unchecked: the affine API's base map is definitionally F.torusBase.
  let L := ModuleCat.of T (LogCotangent R T F.characterTorusEquations)
  let K := ModuleCat.of T (KaehlerDifferential R T)
  let e := logCotangentAffineIso R T F.characterTorusBoundary F.characterTorusEquations
    F.characterTorusEquations_ideal F.characterTorusEquations_regular
  let aL : L := LogCotangent.d R T F.characterTorusEquations a
  let v : K := KaehlerDifferential.D R T a
  let f : L ⟶ K := F.characterTorusCotangentEquiv.toModuleIso.hom
  let k := cotangentAffineIso R T
  have hd : e.hom.val.app (op U)
      (logCotangentD F.torusBase F.characterTorusBoundary (op U)
        (algebraMap T (F.toricTorus.presheaf.obj (op U)) a)) =
      tilde.toOpen (R := CommRingCat.of T) L U aL :=
    logCotangentAffineIso_hom_d R T F.characterTorusBoundary F.characterTorusEquations
      F.characterTorusEquations_ideal F.characterTorusEquations_regular U a
  have hf : f aL = v := F.characterTorusCotangentEquiv_d a
  have ht : (tilde.map (R := CommRingCat.of T) f).val.app (op U)
      (tilde.toOpen (R := CommRingCat.of T) L U aL) =
      tilde.toOpen (R := CommRingCat.of T) K U v := by
    have h := ConcreteCategory.congr_hom
      (tilde.toOpen_map_app (R := CommRingCat.of T) f U) aL
    exact h.trans (congrArg (tilde.toOpen (R := CommRingCat.of T) K U) hf)
  have hk : k.inv.val.app (op U)
      (tilde.toOpen (R := CommRingCat.of T) K U v) =
      (cotangentDerivation F.torusBase).d
        (algebraMap T (F.toricTorus.presheaf.obj (op U)) a) :=
    cotangentAffineIso_inv_algebraMap R T U a
  change k.inv.val.app (op U)
    ((tilde.map (R := CommRingCat.of T) f).val.app (op U)
      (e.hom.val.app (op U) _)) = _
  exact (congrArg (fun x => k.inv.val.app (op U)
    ((tilde.map (R := CommRingCat.of T) f).val.app (op U) x)) hd).trans
      ((congrArg (k.inv.val.app (op U)) ht).trans hk)

theorem characterTorusCotangentOrdinaryIso_top_d (a : T) :
    F.characterTorusCotangentOrdinaryIso.hom.val.app (op ⊤)
      (logCotangentD F.torusBase F.characterTorusBoundary (op ⊤)
        ((Scheme.ΓSpecIso (CommRingCat.of T)).inv a)) =
      (cotangentDerivation F.torusBase).d
        ((Scheme.ΓSpecIso (CommRingCat.of T)).inv a) := by
  -- Unchecked: only the toricTorus abbreviation is reduced when applying the generic equality.
  have ha : algebraMap T (F.toricTorus.presheaf.obj (op ⊤)) a =
      (Scheme.ΓSpecIso (CommRingCat.of T)).inv a := characterTorusAlgebraMap_top T a
  have h := F.characterTorusCotangentOrdinaryIso_d ⊤ a
  exact (congrArg (fun z : F.toricTorus.presheaf.obj (op ⊤) =>
    F.characterTorusCotangentOrdinaryIso.hom.val.app (op ⊤)
      (logCotangentD F.torusBase F.characterTorusBoundary (op ⊤) z)) ha).symm.trans
    (h.trans (congrArg (cotangentDerivation F.torusBase).d ha))

def characterTorusOrdinaryIso (q : Nat) :
    omegaLog F.torusBase F.characterTorusBoundary q ≅ omega F.torusBase q :=
  sheafExteriorMapIso F.characterTorusCotangentOrdinaryIso q

/-- The literal accepted open-restriction comparison, with the actual base
identity and the proved unit-label elimination on the actual torus. -/
def characterTorusRestrictionIso (q : Nat) :
    (omegaLog F.schemeBase F.toricLogBoundary q).restrict F.torusImmersion ≅
      omega F.torusBase q :=
  omegaLogRestrictIso F.schemeBase F.toricLogBoundary F.torusImmersion q ≪≫
    eqToIso (congrArg
      (fun p => omegaLog p F.characterTorusBoundary q) F.torusImmersion_comp_base) ≪≫
        F.characterTorusOrdinaryIso q

/-- A character is an actual regular unit on the torus. -/
def characterTorusUnit (u : s → ℤ) : (F.toricTorus.presheaf.obj (op ⊤))ˣ :=
  Units.map ((Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom.toMonoidHom) (CHK.latticeUnit R u)

theorem characterTorusUnit_coe (u : s → ℤ) :
    (F.characterTorusUnit u : F.toricTorus.presheaf.obj (op ⊤)) =
      (Scheme.ΓSpecIso (CommRingCat.of T)).inv (AddMonoidAlgebra.single u 1) := rfl

theorem characterTorusUnit_inv_coe (u : s → ℤ) :
    (↑(F.characterTorusUnit u)⁻¹ : F.toricTorus.presheaf.obj (op ⊤)) =
      (Scheme.ΓSpecIso (CommRingCat.of T)).inv (AddMonoidAlgebra.single (-u) 1) := rfl

/-- The signed Laurent expression is the actual torus character. -/
theorem character_laurent_identity (c : F.Cone) (u : s → ℤ) :
    Projective.ToricChart.laurentMonomial (fun i => F.chartToLaurent c (X i))
      (fun i => dotProduct u (F.basis c i)) = AddMonoidAlgebra.single u 1 := by
  simp only [F.chartToLaurent_X]
  rw [Projective.ToricChart.SmoothFan.LocalAlgebraHelpers.laurentMonomial_single,
    F.sum_dotProduct_dualCharacter]

theorem characterTorusUnit_product (c : F.Cone) (u : s → ℤ) :
    (∏ i, F.characterTorusUnit (F.dualCharacter c i) ^ dotProduct u (F.basis c i)) =
      F.characterTorusUnit u := by
  have h : (∏ i, CHK.latticeUnit R (F.dualCharacter c i) ^ dotProduct u (F.basis c i)) =
      CHK.latticeUnit R u := by
    apply Units.ext
    rw [← Projective.ToricChart.laurentMonomial_units]
    change Projective.ToricChart.laurentMonomial
      (fun i => AddMonoidAlgebra.single (F.dualCharacter c i) (1 : R))
      (fun i => dotProduct u (F.basis c i)) = AddMonoidAlgebra.single u 1
    rw [Projective.ToricChart.SmoothFan.LocalAlgebraHelpers.laurentMonomial_single,
      F.sum_dotProduct_dualCharacter]
  have hm := congrArg
    (Units.map ((Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom.toMonoidHom)) h
  simpa only [map_prod, map_zpow, characterTorusUnit] using hm

end

end Projective.ToricChart.SmoothFan


/- ===== Response source block 24: torus_character_normalization_claim.txt ===== -/

/-
STATIC CODE CLAIM; not compiled. This follows torus_intrinsic_comparison_claim,
the actual appLE helpers, the signed intrinsic unit formulas, and the global
character construction. It identifies the actual torus restriction with
ordinary logarithmic differentiation of the actual Laurent character units.
-/

namespace Projective.GeometricCohomology

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe v

/-- Compare the two adjunctions without unfolding a concrete geometric isomorphism. -/
theorem characterRestrictAdjunction_eq_pullback
    {X Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (N : Y.Modules) (b : M.restrict j ⟶ N) :
    (Scheme.Modules.restrictAdjunction j).homEquiv M N b =
      (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv M N
        ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M ≫ b) := by
  let e := Scheme.Modules.restrictFunctorIsoPullback j
  let a := e.inv.app M ≫ b
  have h : (Scheme.Modules.restrictAdjunction j).homEquiv M N (e.hom.app M ≫ a) =
      (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv M N a := by
    rw [Adjunction.homEquiv_naturality_right]
    rw [show (Scheme.Modules.restrictAdjunction j).homEquiv M
        ((Scheme.Modules.pullback j).obj M) (e.hom.app M) =
        (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M from
      Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ _]
    rfl
  have hc : e.hom.app M ≫ a = b := Iso.hom_inv_id_app_assoc e M b
  exact (congrArg ((Scheme.Modules.restrictAdjunction j).homEquiv M N) hc).symm.trans h

/-- The restriction/pullback adjunction on a global section, with abstract modules. -/
theorem characterRestrictPullback_global
    {X Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (N : Y.Modules) (b : M.restrict j ⟶ N)
    (U : Y.Opens) (m : M.val.obj (op ⊤)) :
    b.val.app (op U)
        (M.val.map (homOfLE (le_top : j ''ᵁ U ≤ ⊤)).op m) =
      N.val.map (homOfLE (le_top : U ≤ ⊤)).op
        (((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv M N
          ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M ≫ b)).val.app (op ⊤) m) := by
  have h := characterRestrictAdjunction_section j M N b ⊤ U
    (by intro x hx; trivial) m
  rw [characterRestrictAdjunction_eq_pullback] at h
  exact h

/-- Evaluate a restriction square after changing source and target by isomorphisms. -/
theorem characterRestrictionConjugate_apply
    {X Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (M N : X.Modules) (P Q : Y.Modules)
    (e : M.restrict j ≅ P) (f : N.restrict j ≅ Q) (a : M ⟶ N)
    (U : Y.Opens) (m : M.val.obj (op (j ''ᵁ U))) :
    (e.inv ≫ (Scheme.Modules.restrictFunctor j).map a ≫ f.hom).val.app (op U)
        (e.hom.val.app (op U) ((M.restrictAppIso j U).inv m)) =
      f.hom.val.app (op U)
        ((N.restrictAppIso j U).inv (a.val.app (op (j ''ᵁ U)) m)) := by
  have hc (z : (M.restrict j).val.obj (op U)) :
      e.inv.val.app (op U) (e.hom.val.app (op U) z) = z :=
    ConcreteCategory.congr_hom (congrArg (fun k => k.val.app (op U)) e.hom_inv_id) z
  change f.hom.val.app (op U)
    (((Scheme.Modules.restrictFunctor j).map a).val.app (op U)
      (e.inv.val.app (op U) (e.hom.val.app (op U) ((M.restrictAppIso j U).inv m)))) = _
  rw [hc]
  rfl

theorem omegaLogPushforwardTo_normalizedOpen
    {R : Type} [CommRing R] {X Y : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
    (j : Y ⟶ X) [IsOpenImmersion j]
    (pY : Y ⟶ Spec (CommRingCat.of R)) (hp : j ≫ pX = pY) (q : Nat) :
    omegaLogPushforwardTo pX B j pY hp (flatPullbackBoundary B j) id (fun _ => rfl) q =
      (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
        ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app (omegaLog pX B q) ≫
          (omegaLogRestrictIso pX B j q).hom ≫
            eqToHom (congrArg (fun p => omegaLog p (flatPullbackBoundary B j) q) hp)) := by
  subst hp
  simp only [eqToHom_refl, Category.comp_id]
  exact omegaLogPushforwardTo_open pX B j q

end

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

private local instance characterTorusRepairSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

/-- Restriction of an ordinary unit logarithmic derivative, proved with the
scheme and the target module abstract. -/
theorem characterOrdinaryUnitDlog_restrict
    {R : Type} [CommRing R] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (M : X.Modules)
    (d : PresheafOfModulesOfCommRing.Derivation'
      (R := X.presheaf) M.val (baseScalars pX))
    {U V : X.Opensᵒᵖ} (i : U ⟶ V) (u : (X.presheaf.obj U)ˣ) :
    M.val.map i ((↑u⁻¹ : X.presheaf.obj U) • d.d (u : X.presheaf.obj U)) =
      (↑(Units.map (X.presheaf.map i).hom.toMonoidHom u)⁻¹ : X.presheaf.obj V) •
        d.d (Units.map (X.presheaf.map i).hom.toMonoidHom u : X.presheaf.obj V) := by
  -- Unchecked: the accepted ordinaryUnitValue_natural proof uses this same abstract scalar coercion.
  erw [M.val.map_smul]
  change X.presheaf.map i (↑u⁻¹ : X.presheaf.obj U) •
      M.val.map i (d.d (u : X.presheaf.obj U)) =
    X.presheaf.map i (↑u⁻¹ : X.presheaf.obj U) •
      d.d (X.presheaf.map i (u : X.presheaf.obj U))
  have hd := d.d_map i (u : X.presheaf.obj U)
  change d.d (X.presheaf.map i (u : X.presheaf.obj U)) =
    M.val.map i (d.d (u : X.presheaf.obj U)) at hd
  exact congrArg
    (fun z : M.val.obj V => X.presheaf.map i (↑u⁻¹ : X.presheaf.obj U) • z) hd.symm

/-- The corresponding exterior-section law uses no affine presentation. -/
theorem characterOrdinaryUnitWedge_restrict
    {R : Type} [CommRing R] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat)
    {U V : X.Opensᵒᵖ} (i : U ⟶ V) (u : Fin q → (X.presheaf.obj U)ˣ) :
    (omega pX q).val.map i
      (sheafExteriorSection (cotangentSheaf pX) q U
        (fun k => (↑(u k)⁻¹ : X.presheaf.obj U) •
          (cotangentDerivation pX).d (u k : X.presheaf.obj U))) =
      sheafExteriorSection (cotangentSheaf pX) q V
        (fun k => (↑(Units.map (X.presheaf.map i).hom.toMonoidHom (u k))⁻¹ :
            X.presheaf.obj V) •
          (cotangentDerivation pX).d
            (Units.map (X.presheaf.map i).hom.toMonoidHom (u k) : X.presheaf.obj V)) := by
  -- Unchecked: omega is only identified with its defining exterior object at this abstract scheme.
  refine (sheafExteriorSection_restrict (cotangentSheaf pX) q i _).trans ?_
  apply congrArg (sheafExteriorSection (cotangentSheaf pX) q V)
  funext k
  exact characterOrdinaryUnitDlog_restrict pX (cotangentSheaf pX)
    (cotangentDerivation pX) i (u k)

/-- Use an already identified adjoint without reducing it inside a section carrier. -/
theorem characterRestrictPullback_global_of_adjoint
    {X Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (N : Y.Modules) (b : M.restrict j ⟶ N)
    (a : M ⟶ (Scheme.Modules.pushforward j).obj N)
    (ha : a = (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv M N
      ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M ≫ b))
    (U : Y.Opens) (m : M.val.obj (op ⊤)) :
    b.val.app (op U) (M.val.map (homOfLE (le_top : j ''ᵁ U ≤ ⊤)).op m) =
      N.val.map (homOfLE (le_top : U ≤ ⊤)).op (a.val.app (op ⊤) m) := by
  -- Unchecked: this rewrites only a morphism between abstract sheaves.
  rw [ha]
  exact characterRestrictPullback_global j M N b U m

/-- Eliminate the section restriction cast before inserting a concrete comparison. -/
theorem characterRestrictHom_apply_of_restriction
    {X Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (N : Y.Modules) (b : M.restrict j ⟶ N)
    (U : Y.Opens) (m : M.val.obj (op ⊤))
    (z : M.val.obj (op (j ''ᵁ U)))
    (hz : M.val.map (homOfLE (le_top : j ''ᵁ U ≤ ⊤)).op m = z) :
    b.val.app (op U) ((M.restrictAppIso j U).inv z) =
      b.val.app (op U) (M.val.map (homOfLE (le_top : j ''ᵁ U ≤ ⊤)).op m) := by
  -- Unchecked: restrictAppIso is evaluated only at abstract M.
  rw [← hz]
  exact congrArg (b.val.app (op U))
    (characterRestrictAppIso_inv_apply j M U
      (M.val.map (homOfLE (le_top : j ''ᵁ U ≤ ⊤)).op m))

/-- Evaluate a restriction square and an already proved generator identity. -/
theorem characterRestrictionSquare_apply_of_eq
    {X Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (M N : X.Modules) (P Q : Y.Modules)
    (e : M.restrict j ≅ P) (t : N.restrict j ≅ Q)
    (a : M ⟶ N) (g : P ⟶ Q)
    (hs : (Scheme.Modules.restrictFunctor j).map a ≫ t.hom = e.hom ≫ g)
    (U : Y.Opens) (m : M.val.obj (op (j ''ᵁ U)))
    (n : N.val.obj (op (j ''ᵁ U))) (hn : a.val.app (op (j ''ᵁ U)) m = n) :
    g.val.app (op U) (e.hom.val.app (op U) ((M.restrictAppIso j U).inv m)) =
      t.hom.val.app (op U) ((N.restrictAppIso j U).inv n) := by
  -- Unchecked: restriction of a morphism is computed only with abstract M and N.
  have h := congrArg
    (fun k : M.restrict j ⟶ Q =>
      k.val.app (op U) ((M.restrictAppIso j U).inv m)) hs
  simp only [characterModuleHom_comp_app] at h
  have hr : ((Scheme.Modules.restrictFunctor j).map a).val.app (op U)
      ((M.restrictAppIso j U).inv m) =
        (N.restrictAppIso j U).inv (a.val.app (op (j ''ᵁ U)) m) := rfl
  rw [hr, hn] at h
  exact h.symm

/-- Scalar compatibility evaluated with the two section modules abstract. -/
theorem characterModuleHom_apply_smul
    {X : Scheme} {M N : X.Modules} (a : M ⟶ N) (U : X.Opensᵒᵖ)
    (b : X.presheaf.obj U) (m : M.val.obj U) :
    a.val.app U (b • m) = b • a.val.app U m := by
  -- Unchecked: the canonical section-module instance agrees with the linear map's module.
  exact (a.val.app U).hom.map_smul b m

end

end Projective.GeometricCohomology

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry Opposite MvPolynomial
open Projective.CommonResidue Projective.GeometricCohomology
open scoped BigOperators TensorProduct

noncomputable section

private local instance characterTorusPullbackSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

local notation "T" => AddMonoidAlgebra R (s → ℤ)

private local instance characterTorusPullbackIsAffine : IsAffine F.toricTorus :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of T)))

theorem characterTorus_preimage_chart (c : F.Cone) :
    (⊤ : F.toricTorus.Opens) ≤ F.torusImmersion ⁻¹ᵁ (F.characterChartOpen c).1 := by
  intro z hz
  refine ⟨F.torusChart c z, trivial, ?_⟩
  exact congrArg (fun j : F.toricTorus ⟶ F.schemeGlueData.glued => j z)
    (F.torusImmersion_eq_chart c).symm

theorem characterTorus_appLE_frame (c : F.Cone) (r : F.Ray) :
    F.torusImmersion.appLE (F.characterChartOpen c).1 ⊤ (F.characterTorus_preimage_chart c)
      (F.characterRayFrame c r).value =
      (Scheme.ΓSpecIso (CommRingCat.of T)).inv (F.chartToLaurent c (F.rayEquation c r)) := by
  -- Unchecked: the explicit chart-image carrier is definitionally characterChartOpen.
  let i : Spec (CommRingCat.of (MvPolynomial s R)) ⟶ F.schemeGlueData.glued :=
    F.schemeGlueData.ι c
  let k : F.toricTorus ⟶ Spec (CommRingCat.of (MvPolynomial s R)) := F.torusChart c
  let a : Γ(Spec (CommRingCat.of (MvPolynomial s R)), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv (F.rayEquation c r)
  have hki : k ≫ i = F.torusImmersion := (F.torusImmersion_eq_chart c).symm
  have hcomp : (⊤ : F.toricTorus.Opens) ≤
      (k ≫ i) ⁻¹ᵁ (i ''ᵁ (⊤ : (Spec (CommRingCat.of (MvPolynomial s R))).Opens)) := by
    intro z hz
    exact ⟨k z, trivial, rfl⟩
  have hframe : (F.characterRayFrame c r).value = (i.appIso ⊤).inv a :=
    F.characterRayFrame_value c r
  have hframe' := congrArg
    (fun v : Γ(F.schemeGlueData.glued,
        i ''ᵁ (⊤ : (Spec (CommRingCat.of (MvPolynomial s R))).Opens)) =>
      (k ≫ i).appLE (i ''ᵁ (⊤ : (Spec (CommRingCat.of (MvPolynomial s R))).Opens))
        ⊤ hcomp v) hframe
  have hchange := ConcreteCategory.congr_hom
    (characterAppLE_congr hki (F.characterChartOpen c).1 ⊤ hcomp
      (F.characterTorus_preimage_chart c)) (F.characterRayFrame c r).value
  have hnat : k.appTop a = (Scheme.ΓSpecIso (CommRingCat.of T)).inv
      (F.chartToLaurent c (F.rayEquation c r)) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (F.chartToLaurent c).toRingHom)) (F.rayEquation c r)).symm
  exact hchange.symm.trans
    (hframe'.trans ((characterAppLE_comp_frame i k a hcomp).trans hnat))

theorem characterTorus_appLE_coordinate (c : F.Cone) (i : s) :
    F.torusImmersion.appLE (F.characterChartOpen c).1 ⊤ (F.characterTorus_preimage_chart c)
      (F.characterRayFrame c (F.rayOf c i)).value =
      (F.characterTorusUnit (F.dualCharacter c i) : F.toricTorus.presheaf.obj (op ⊤)) := by
  rw [F.characterTorus_appLE_frame, F.rayEquation_present, F.chartToLaurent_X,
    F.characterTorusUnit_coe]

def characterTorusIntrinsicPushforward :
    logCotangentSheaf F.schemeBase F.toricLogBoundary ⟶
      (Scheme.Modules.pushforward F.torusImmersion).obj
        (logCotangentSheaf F.torusBase F.characterTorusBoundary) :=
  logCotangentPushforwardTo F.schemeBase F.toricLogBoundary F.torusImmersion
    F.torusBase F.torusImmersion_comp_base F.characterTorusBoundary id (fun _ => rfl)

def characterTorusSection (U : F.schemeGlueData.glued.Opens)
    (h : (⊤ : F.toricTorus.Opens) ≤ F.torusImmersion ⁻¹ᵁ U)
    (m : (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj (op U)) :
    (logCotangentSheaf F.torusBase F.characterTorusBoundary).val.obj (op ⊤) :=
  (logCotangentSheaf F.torusBase F.characterTorusBoundary).val.map (homOfLE h).op
    (F.characterTorusIntrinsicPushforward.val.app (op U) m)

theorem characterTorusSection_frame
    (U : F.schemeGlueData.glued.Opens) (t : LogFrame F.toricLogBoundary U)
    (h : (⊤ : F.toricTorus.Opens) ≤ F.torusImmersion ⁻¹ᵁ U)
    (w : (F.toricTorus.presheaf.obj (op ⊤))ˣ)
    (hv : F.torusImmersion.appLE U ⊤ h t.value = (w : F.toricTorus.presheaf.obj (op ⊤))) :
    F.characterTorusSection U h
      (logCotangentDlog F.schemeBase F.toricLogBoundary (op U) t) =
      (↑w⁻¹ : F.toricTorus.presheaf.obj (op ⊤)) •
        logCotangentD F.torusBase F.characterTorusBoundary (op ⊤)
          (w : F.toricTorus.presheaf.obj (op ⊤)) := by
  -- Unchecked: the pulled-back affine frame uses the local IsAffine instance above.
  let N := logCotangentSheaf F.torusBase F.characterTorusBoundary
  let t' := t.pullbackTo F.schemeBase F.toricLogBoundary F.torusImmersion
    F.characterTorusBoundary id (fun _ => rfl) ⟨⊤, isAffineOpen_top _⟩ h
  have ht : t'.value = (w : F.toricTorus.presheaf.obj (op ⊤)) :=
    (LogFrame.pullbackTo_value F.schemeBase F.toricLogBoundary F.torusImmersion
      F.characterTorusBoundary id (fun _ => rfl) t ⟨⊤, isAffineOpen_top _⟩ h).trans hv
  have hpull : F.characterTorusSection U h
      (logCotangentDlog F.schemeBase F.toricLogBoundary (op U) t) =
      logCotangentDlog F.torusBase F.characterTorusBoundary (op ⊤) t' :=
    logCotangentPushforwardTo_dlog_affine F.schemeBase F.toricLogBoundary
      F.torusImmersion F.torusBase F.torusImmersion_comp_base F.characterTorusBoundary
      id (fun _ => rfl) (op U) t ⟨⊤, isAffineOpen_top _⟩ h
  have hrel : (w : F.toricTorus.presheaf.obj (op ⊤)) •
      logCotangentDlog F.torusBase F.characterTorusBoundary (op ⊤) t' =
      logCotangentD F.torusBase F.characterTorusBoundary (op ⊤)
        (w : F.toricTorus.presheaf.obj (op ⊤)) := by
    have h := (logCotangentDerivation F.torusBase F.characterTorusBoundary).boundary
      (op ⊤) t'
    change t'.value • logCotangentDlog F.torusBase F.characterTorusBoundary (op ⊤) t' =
      logCotangentD F.torusBase F.characterTorusBoundary (op ⊤) t'.value at h
    simpa only [ht] using h
  have hinv (z : N.val.obj (op ⊤)) :
      (↑w⁻¹ : F.toricTorus.presheaf.obj (op ⊤)) •
        ((w : F.toricTorus.presheaf.obj (op ⊤)) • z) = z := by
    rw [smul_smul, Units.inv_mul, one_smul]
  have hinvrel := congrArg
    (fun z : N.val.obj (op ⊤) => (↑w⁻¹ : F.toricTorus.presheaf.obj (op ⊤)) • z) hrel
  exact hpull.trans ((hinv _).symm.trans hinvrel)

theorem characterTorusSection_coordinate (c : F.Cone) (i : s) :
    F.characterTorusSection (F.characterChartOpen c).1 (F.characterTorus_preimage_chart c)
      (logCotangentDlog F.schemeBase F.toricLogBoundary (op (F.characterChartOpen c).1)
        (F.characterRayFrame c (F.rayOf c i))) =
      (↑(F.characterTorusUnit (F.dualCharacter c i))⁻¹ : F.toricTorus.presheaf.obj (op ⊤)) •
        logCotangentD F.torusBase F.characterTorusBoundary (op ⊤)
          (F.characterTorusUnit (F.dualCharacter c i) : F.toricTorus.presheaf.obj (op ⊤)) :=
  F.characterTorusSection_frame (F.characterChartOpen c).1
    (F.characterRayFrame c (F.rayOf c i)) (F.characterTorus_preimage_chart c)
    (F.characterTorusUnit (F.dualCharacter c i)) (F.characterTorus_appLE_coordinate c i)

theorem characterTorusSection_chart (c : F.Cone) (u : s → ℤ) :
    F.characterTorusSection (F.characterChartOpen c).1 (F.characterTorus_preimage_chart c)
      (F.characterChartSection c u) =
      (↑(F.characterTorusUnit u)⁻¹ : F.toricTorus.presheaf.obj (op ⊤)) •
        logCotangentD F.torusBase F.characterTorusBoundary (op ⊤)
          (F.characterTorusUnit u : F.toricTorus.presheaf.obj (op ⊤)) := by
  change F.characterTorusSection (F.characterChartOpen c).1 (F.characterTorus_preimage_chart c)
    (∑ i, dotProduct u (F.basis c i) •
      logCotangentDlog F.schemeBase F.toricLogBoundary (op (F.characterChartOpen c).1)
        (F.characterRayFrame c (F.rayOf c i))) = _
  simp only [characterTorusSection, map_sum, map_zsmul]
  change (∑ i, dotProduct u (F.basis c i) •
    F.characterTorusSection (F.characterChartOpen c).1 (F.characterTorus_preimage_chart c)
      (logCotangentDlog F.schemeBase F.toricLogBoundary (op (F.characterChartOpen c).1)
        (F.characterRayFrame c (F.rayOf c i)))) = _
  simp only [F.characterTorusSection_coordinate]
  have h := logCotangentUnitDlog_signedProduct F.torusBase F.characterTorusBoundary (op ⊤)
    (fun i => F.characterTorusUnit (F.dualCharacter c i))
    (fun i => dotProduct u (F.basis c i))
  rw [F.characterTorusUnit_product] at h
  exact h.symm

theorem characterTorusSection_restrict
    {U V : F.schemeGlueData.glued.Opens} (i : V ≤ U)
    (hU : (⊤ : F.toricTorus.Opens) ≤ F.torusImmersion ⁻¹ᵁ U)
    (hV : (⊤ : F.toricTorus.Opens) ≤ F.torusImmersion ⁻¹ᵁ V)
    (m : (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj (op U)) :
    F.characterTorusSection V hV
      ((logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map (homOfLE i).op m) =
      F.characterTorusSection U hU m := by
  -- Unchecked: the inner map below is the underlying map of pushforward restriction.
  let N := logCotangentSheaf F.torusBase F.characterTorusBoundary
  let a := F.characterTorusIntrinsicPushforward
  have hi : F.torusImmersion ⁻¹ᵁ V ≤ F.torusImmersion ⁻¹ᵁ U := by
    intro x hx
    exact i hx
  have hn := PresheafOfModules.naturality_apply a.val (homOfLE i).op m
  have hn' := congrArg
    (fun z : N.val.obj (op (F.torusImmersion ⁻¹ᵁ V)) =>
      N.val.map (homOfLE hV).op z) hn
  change F.characterTorusSection V hV
      ((logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map (homOfLE i).op m) =
    N.val.map (homOfLE hV).op
      (N.val.map (homOfLE hi).op (a.val.app (op U) m)) at hn'
  refine hn'.trans ?_
  change N.val.map (homOfLE hV).op
      (N.val.map (homOfLE hi).op (a.val.app (op U) m)) =
    N.val.map (homOfLE hU).op (a.val.app (op U) m)
  rw [← PresheafOfModules.map_comp_apply]
  congr 1

theorem characterTorusSection_top
    (m : (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj (op ⊤)) :
    F.characterTorusSection ⊤ (by intro x hx; trivial) m =
      F.characterTorusIntrinsicPushforward.val.app (op ⊤) m := by
  change (logCotangentSheaf F.torusBase F.characterTorusBoundary).val.map
    (𝟙 (op ⊤)) _ = _
  rw [PresheafOfModules.map_id]
  rfl

theorem characterGlobalSection_torus_intrinsic (u : s → ℤ) :
    F.characterTorusIntrinsicPushforward.val.app (op ⊤) (F.characterGlobalSection u) =
      (↑(F.characterTorusUnit u)⁻¹ : F.toricTorus.presheaf.obj (op ⊤)) •
        logCotangentD F.torusBase F.characterTorusBoundary (op ⊤)
          (F.characterTorusUnit u : F.toricTorus.presheaf.obj (op ⊤)) := by
  let c : F.Cone := (F.complete 0).choose
  have h := F.characterTorusSection_restrict
    (le_top : (F.characterChartOpen c).1 ≤ ⊤)
    (by intro x hx; trivial) (F.characterTorus_preimage_chart c) (F.characterGlobalSection u)
  rw [F.characterGlobalSection_on_chart, F.characterTorusSection_top] at h
  exact h.symm.trans (F.characterTorusSection_chart c u)

/-- On the actual torus the global character section is the ordinary unit
logarithmic derivative of the actual character. -/
theorem characterGlobalSection_torus_ordinary (u : s → ℤ) :
    F.characterTorusCotangentOrdinaryIso.hom.val.app (op ⊤)
      (F.characterTorusIntrinsicPushforward.val.app (op ⊤) (F.characterGlobalSection u)) =
      (↑(F.characterTorusUnit u)⁻¹ : F.toricTorus.presheaf.obj (op ⊤)) •
        (cotangentDerivation F.torusBase).d
          (F.characterTorusUnit u : F.toricTorus.presheaf.obj (op ⊤)) := by
  rw [F.characterGlobalSection_torus_intrinsic, map_smul, F.characterTorusUnit_coe,
    F.characterTorusCotangentOrdinaryIso_top_d]

def characterTorusFormsPushforward (q : Nat) :
    omegaLog F.schemeBase F.toricLogBoundary q ⟶
      (Scheme.Modules.pushforward F.torusImmersion).obj (omega F.torusBase q) :=
  omegaLogPushforwardTo F.schemeBase F.toricLogBoundary F.torusImmersion
    F.torusBase F.torusImmersion_comp_base F.characterTorusBoundary id (fun _ => rfl) q ≫
      (Scheme.Modules.pushforward F.torusImmersion).map (F.characterTorusOrdinaryIso q).hom

/-- Only the outer composition of the torus comparison is exposed. -/
theorem characterTorusRestrictionIso_hom (q : Nat) :
    (F.characterTorusRestrictionIso q).hom =
      (omegaLogRestrictIso F.schemeBase F.toricLogBoundary F.torusImmersion q).hom ≫
        eqToHom (congrArg (fun p => omegaLog p F.characterTorusBoundary q)
          F.torusImmersion_comp_base) ≫
          (F.characterTorusOrdinaryIso q).hom := by
  set_option backward.isDefEq.respectTransparency true in
    exact Projective.ToricLogTorusAdjunctionTransport.hom_of_eq_trans_three_middle
      (C := F.toricTorus.Modules)
      (F.characterTorusRestrictionIso q)
      (omegaLogRestrictIso F.schemeBase F.toricLogBoundary F.torusImmersion q)
      (eqToIso (congrArg (fun p => omegaLog p F.characterTorusBoundary q)
        F.torusImmersion_comp_base))
      (F.characterTorusOrdinaryIso q) rfl
      (eqToHom (congrArg (fun p => omegaLog p F.characterTorusBoundary q)
        F.torusImmersion_comp_base))
      (eqToIso.hom (congrArg (fun p => omegaLog p F.characterTorusBoundary q)
        F.torusImmersion_comp_base))

/-- The two factors of the ordinary pushforward remain named morphisms. -/
theorem characterTorusFormsPushforward_eq (q : Nat) :
    F.characterTorusFormsPushforward q =
      omegaLogPushforwardTo F.schemeBase F.toricLogBoundary F.torusImmersion
        F.torusBase F.torusImmersion_comp_base F.characterTorusBoundary id (fun _ => rfl) q ≫
        (Scheme.Modules.pushforward F.torusImmersion).map
          (F.characterTorusOrdinaryIso q).hom := by
  -- Unchecked: this delta step exposes only the defining binary composition.
  unfold characterTorusFormsPushforward
  rfl

/-- This map is exactly adjoint to the literal omegaLogRestrictIso torus
comparison, followed by the proved ordinary identification. -/
theorem characterTorusFormsPushforward_adjoint (q : Nat) :
    F.characterTorusFormsPushforward q =
      (Scheme.Modules.pullbackPushforwardAdjunction F.torusImmersion).homEquiv _ _
        ((Scheme.Modules.restrictFunctorIsoPullback F.torusImmersion).inv.app
          (omegaLog F.schemeBase F.toricLogBoundary q) ≫
            (F.characterTorusRestrictionIso q).hom) := by
  have hN :
      omegaLogPushforwardTo F.schemeBase F.toricLogBoundary F.torusImmersion
        F.torusBase F.torusImmersion_comp_base F.characterTorusBoundary id
        (fun _ => rfl) q =
      (Scheme.Modules.pullbackPushforwardAdjunction F.torusImmersion).homEquiv
        (omegaLog F.schemeBase F.toricLogBoundary q)
        (omegaLog F.torusBase F.characterTorusBoundary q)
        ((Scheme.Modules.restrictFunctorIsoPullback F.torusImmersion).inv.app
          (omegaLog F.schemeBase F.toricLogBoundary q) ≫
          (omegaLogRestrictIso F.schemeBase F.toricLogBoundary F.torusImmersion q).hom ≫
          eqToHom (congrArg (fun p => omegaLog p F.characterTorusBoundary q)
            F.torusImmersion_comp_base)) := by
    have hG :
        HEq (omegaLogPushforwardTo F.schemeBase F.toricLogBoundary F.torusImmersion
          F.torusBase F.torusImmersion_comp_base F.characterTorusBoundary id
          (fun _ => rfl) q)
        (omegaLogPushforwardTo F.schemeBase F.toricLogBoundary F.torusImmersion
          F.torusBase F.torusImmersion_comp_base
          (flatPullbackBoundary F.toricLogBoundary F.torusImmersion) id
          (fun _ => rfl) q) := by
      exact Projective.ToricLogTorusAdjunctionTransport.pushforwardTo_boundary_heq
        (R := R) (X := F.schemeGlueData.glued) (Y := F.toricTorus)
        F.schemeBase F.toricLogBoundary F.torusImmersion
        F.torusBase F.torusImmersion_comp_base
        F.characterTorusBoundary (flatPullbackBoundary F.toricLogBoundary F.torusImmersion)
        id id (fun _ => rfl) (fun _ => rfl) rfl HEq.rfl q
    have hA :
        HEq
          ((Scheme.Modules.pullbackPushforwardAdjunction F.torusImmersion).homEquiv
            (omegaLog F.schemeBase F.toricLogBoundary q)
            (omegaLog F.torusBase F.characterTorusBoundary q)
            ((Scheme.Modules.restrictFunctorIsoPullback F.torusImmersion).inv.app
              (omegaLog F.schemeBase F.toricLogBoundary q) ≫
              (omegaLogRestrictIso F.schemeBase F.toricLogBoundary F.torusImmersion q).hom ≫
              eqToHom (congrArg (fun p => omegaLog p F.characterTorusBoundary q)
                F.torusImmersion_comp_base)))
          ((Scheme.Modules.pullbackPushforwardAdjunction F.torusImmersion).homEquiv
            (omegaLog F.schemeBase F.toricLogBoundary q)
            (omegaLog F.torusBase (flatPullbackBoundary F.toricLogBoundary F.torusImmersion) q)
            ((Scheme.Modules.restrictFunctorIsoPullback F.torusImmersion).inv.app
              (omegaLog F.schemeBase F.toricLogBoundary q) ≫
              (omegaLogRestrictIso F.schemeBase F.toricLogBoundary F.torusImmersion q).hom ≫
              eqToHom (congrArg (fun p => omegaLog p
                (flatPullbackBoundary F.toricLogBoundary F.torusImmersion) q)
                F.torusImmersion_comp_base))) := by
      set_option backward.isDefEq.respectTransparency true in
        refine Projective.ToricLogTorusAdjunctionTransport.pullback_homEquiv_heq
          (X := F.schemeGlueData.glued) (Y := F.toricTorus)
          F.torusImmersion (omegaLog F.schemeBase F.toricLogBoundary q)
          (omegaLog F.torusBase F.characterTorusBoundary q)
          (omegaLog F.torusBase (flatPullbackBoundary F.toricLogBoundary F.torusImmersion) q)
          rfl _ _ ?_
        refine Projective.ToricLogIsoEndpointTransport.comp_heq
          (C := F.toricTorus.Modules) _ _ _ _ rfl rfl rfl ?_ ?_
        · exact HEq.rfl
        · refine Projective.ToricLogIsoEndpointTransport.comp_heq
            (C := F.toricTorus.Modules) _ _ _ _ rfl rfl rfl ?_ ?_
          · refine Projective.ToricLogIsoEndpointTransport.hom_heq _ _ rfl rfl ?_
            exact HEq.rfl
          · exact Projective.ToricLogTorusAdjunctionTransport.eqToHom_heq _ _ rfl rfl
    have hCommon := omegaLogPushforwardTo_normalizedOpen
      (R := R) (X := F.schemeGlueData.glued) (Y := F.toricTorus)
      F.schemeBase F.toricLogBoundary
      F.torusImmersion F.torusBase F.torusImmersion_comp_base q
    set_option backward.isDefEq.respectTransparency true in
      exact eq_of_heq (hG.trans ((heq_of_eq hCommon).trans hA.symm))
  set_option backward.isDefEq.respectTransparency true in
    exact Projective.ToricLogTorusAdjunctionTransport.pushforward_adjoint
      (X := F.schemeGlueData.glued) (Y := F.toricTorus)
      F.torusImmersion
      (omegaLog F.schemeBase F.toricLogBoundary q)
      (omegaLog (F.torusImmersion ≫ F.schemeBase)
        (flatPullbackBoundary F.toricLogBoundary F.torusImmersion) q)
      (omegaLog F.torusBase F.characterTorusBoundary q)
      (omega F.torusBase q)
      (omegaLogRestrictIso F.schemeBase F.toricLogBoundary F.torusImmersion q).hom
      (eqToHom (congrArg (fun p => omegaLog p F.characterTorusBoundary q)
        F.torusImmersion_comp_base))
      (F.characterTorusOrdinaryIso q).hom
      (F.characterTorusRestrictionIso q).hom
      (omegaLogPushforwardTo F.schemeBase F.toricLogBoundary F.torusImmersion
        F.torusBase F.torusImmersion_comp_base F.characterTorusBoundary id
        (fun _ => rfl) q)
      (F.characterTorusFormsPushforward q)
      (F.characterTorusRestrictionIso_hom q)
      hN
      (F.characterTorusFormsPushforward_eq q)

/-- The decomposable global character wedge restricts to the wedge of ordinary
unit logarithmic derivatives, in every degree, including the empty wedge. -/
theorem characterGlobalWedge_torus_ordinary (q : Nat) (u : Fin q → s → ℤ) :
    (F.characterTorusFormsPushforward q).val.app (op ⊤) (F.characterGlobalWedge q u) =
      sheafExteriorSection (cotangentSheaf F.torusBase) q (op ⊤)
        (fun i => (↑(F.characterTorusUnit (u i))⁻¹ : F.toricTorus.presheaf.obj (op ⊤)) •
          (cotangentDerivation F.torusBase).d
            (F.characterTorusUnit (u i) : F.toricTorus.presheaf.obj (op ⊤))) := by
  -- Unchecked: preimage of top is reduced once in hp, before applying the exterior-map law.
  let M := logCotangentSheaf F.schemeBase F.toricLogBoundary
  let N := logCotangentSheaf F.torusBase F.characterTorusBoundary
  let P := cotangentSheaf F.torusBase
  let a : M ⟶ (Scheme.Modules.pushforward F.torusImmersion).obj N :=
    F.characterTorusIntrinsicPushforward
  let e : N ⟶ P := F.characterTorusCotangentOrdinaryIso.hom
  let z : Fin q → M.val.obj (op ⊤) := fun i => F.characterGlobalSection (u i)
  let w : Fin q → N.val.obj (op ⊤) := fun i => a.val.app (op ⊤) (z i)
  have hp : (sheafExteriorPushforward F.torusImmersion a q).val.app (op ⊤)
      (sheafExteriorSection M q (op ⊤) z) =
      sheafExteriorSection N q (op ⊤) w :=
    sheafExteriorPushforward_section F.torusImmersion a q (op ⊤) z
  have hm := sheafExteriorMap_section e q (op ⊤) w
  have he : (fun i => e.val.app (op ⊤) (w i)) =
      (fun i => (↑(F.characterTorusUnit (u i))⁻¹ : F.toricTorus.presheaf.obj (op ⊤)) •
        (cotangentDerivation F.torusBase).d
          (F.characterTorusUnit (u i) : F.toricTorus.presheaf.obj (op ⊤))) := by
    funext i
    exact F.characterGlobalSection_torus_ordinary (u i)
  change (sheafExteriorMap e q).val.app (op ⊤)
    ((sheafExteriorPushforward F.torusImmersion a q).val.app (op ⊤)
      (sheafExteriorSection M q (op ⊤) z)) = _
  exact (congrArg ((sheafExteriorMap e q).val.app (op ⊤)) hp).trans
    (hm.trans (congrArg (sheafExteriorSection P q (op ⊤)) he))

theorem characterLogMap_torus_generator (q : Nat) (u : Fin q → s → ℤ) :
    (F.characterLogMap q ≫ F.characterTorusFormsPushforward q).val.app (op ⊤)
      (F.characterExteriorSourceGenerator q
        ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u)) =
      sheafExteriorSection (cotangentSheaf F.torusBase) q (op ⊤)
        (fun i => (↑(F.characterTorusUnit (u i))⁻¹ : F.toricTorus.presheaf.obj (op ⊤)) •
          (cotangentDerivation F.torusBase).d
            (F.characterTorusUnit (u i) : F.toricTorus.presheaf.obj (op ⊤))) := by
  change (F.characterTorusFormsPushforward q).val.app (op ⊤)
    ((F.characterLogMap q).val.app (op ⊤) _) = _
  rw [F.characterLogMap_global_generator, one_smul, F.characterGlobalWedge_torus_ordinary]

/-- The same character unit on any actual open of the torus. -/
def characterTorusUnitOnOpen (U : F.toricTorus.Opens) (u : s → ℤ) :
    (F.toricTorus.presheaf.obj (op U))ˣ :=
  Units.map ((F.toricTorus.presheaf.map
    (homOfLE (le_top : U ≤ ⊤)).op).hom.toMonoidHom) (F.characterTorusUnit u)

/-- The ordinary unit-dlog formula persists on every actual torus open. -/
theorem characterGlobalWedge_torus_ordinary_restrict
    (U : F.toricTorus.Opens) (q : Nat) (u : Fin q → s → ℤ) :
    (omega F.torusBase q).val.map (homOfLE (le_top : U ≤ ⊤)).op
      ((F.characterTorusFormsPushforward q).val.app (op ⊤) (F.characterGlobalWedge q u)) =
      sheafExteriorSection (cotangentSheaf F.torusBase) q (op U)
        (fun i => (↑(F.characterTorusUnitOnOpen U (u i))⁻¹ :
            F.toricTorus.presheaf.obj (op U)) •
          (cotangentDerivation F.torusBase).d
            (F.characterTorusUnitOnOpen U (u i) : F.toricTorus.presheaf.obj (op U))) := by
  -- Unchecked: characterTorusUnitOnOpen reduces only to Units.map in the final specialization.
  exact (congrArg
    ((omega F.torusBase q).val.map (homOfLE (le_top : U ≤ ⊤)).op)
    (F.characterGlobalWedge_torus_ordinary q u)).trans
      (characterOrdinaryUnitWedge_restrict F.torusBase q
        (homOfLE (le_top : U ≤ ⊤)).op (fun k => F.characterTorusUnit (u k)))

end

end Projective.ToricChart.SmoothFan


/- ===== Response source block 25: torus_character_all_open_claim.txt ===== -/

/-
STATIC SOURCE CLAIM, not compiled or kernel checked.  This final torus block
uses the unchanged canonical source on the actual torus, the proved intrinsic
unit-label elimination, and the literal omegaLogRestrictIso comparison.
-/

namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry Opposite
open Projective.CommonResidue Projective.GeometricCohomology

noncomputable section

-- Public local instance so the endpoint uses the identical canonical section action.
local instance characterTorusOpenSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

/-- The actual ordinary-form map on the torus, with its canonical character
source.  Its target is the accepted ordinary omega constructor. -/
def characterLogMapOnTorus (q : Nat) :
    F.characterExteriorSourceOnOpen F.torusImmersion q ⟶ omega F.torusBase q :=
  (F.characterExteriorSourceRestrictIso F.torusImmersion q).inv ≫
    (Scheme.Modules.restrictFunctor F.torusImmersion).map (F.characterLogMap q) ≫
      (F.characterTorusRestrictionIso q).hom

/-- The literal torus restriction square. -/
theorem characterLogMapOnTorus_square (q : Nat) :
    (Scheme.Modules.restrictFunctor F.torusImmersion).map (F.characterLogMap q) ≫
        (F.characterTorusRestrictionIso q).hom =
      (F.characterExteriorSourceRestrictIso F.torusImmersion q).hom ≫
        F.characterLogMapOnTorus q := by
  rw [characterLogMapOnTorus, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

theorem characterLogMapOnTorus_isIso (q : Nat) : IsIso (F.characterLogMapOnTorus q) := by
  haveI := F.characterLogMap_isIso q
  change IsIso ((F.characterExteriorSourceRestrictIso F.torusImmersion q).inv ≫
    (Scheme.Modules.restrictFunctor F.torusImmersion).map (F.characterLogMap q) ≫
      (F.characterTorusRestrictionIso q).hom)
  infer_instance

/-- The ordinary comparison on every actual torus open is the restriction of
the already identified intrinsic pushforward on global sections. -/
theorem characterTorusRestrictionIso_global (q : Nat) (U : F.toricTorus.Opens)
    (m : (omegaLog F.schemeBase F.toricLogBoundary q).val.obj (op ⊤)) :
    (F.characterTorusRestrictionIso q).hom.val.app (op U)
      ((omegaLog F.schemeBase F.toricLogBoundary q).val.map
        (homOfLE (le_top : F.torusImmersion ''ᵁ U ≤ ⊤)).op m) =
      (omega F.torusBase q).val.map (homOfLE (le_top : U ≤ ⊤)).op
        ((F.characterTorusFormsPushforward q).val.app (op ⊤) m) := by
  -- Unchecked: the adjunction equation is supplied before specializing its section law.
  exact characterRestrictPullback_global_of_adjoint F.torusImmersion
    (omegaLog F.schemeBase F.toricLogBoundary q) (omega F.torusBase q)
    (F.characterTorusRestrictionIso q).hom (F.characterTorusFormsPushforward q)
    (F.characterTorusFormsPushforward_adjoint q) U m

/-- Every actual torus-open restriction of a global character wedge is the
ordinary wedge of unit logarithmic derivatives on that open. -/
theorem characterWedge_torus_ordinary (q : Nat) (U : F.toricTorus.Opens)
    (u : Fin q → s → ℤ) :
    (F.characterTorusRestrictionIso q).hom.val.app (op U)
      (((omegaLog F.schemeBase F.toricLogBoundary q).restrictAppIso F.torusImmersion U).inv
        (F.characterWedge q (op (F.torusImmersion ''ᵁ U)) u)) =
      sheafExteriorSection (cotangentSheaf F.torusBase) q (op U)
        (fun i => (↑(F.characterTorusUnitOnOpen U (u i))⁻¹ :
            F.toricTorus.presheaf.obj (op U)) •
          (cotangentDerivation F.torusBase).d
            (F.characterTorusUnitOnOpen U (u i) : F.toricTorus.presheaf.obj (op U))) := by
  -- Unchecked: the generic restriction lemma removes the cast without unfolding the torus comparison.
  exact (characterRestrictHom_apply_of_restriction F.torusImmersion
    (omegaLog F.schemeBase F.toricLogBoundary q) (omega F.torusBase q)
    (F.characterTorusRestrictionIso q).hom U (F.characterGlobalWedge q u)
    (F.characterWedge q (op (F.torusImmersion ''ᵁ U)) u)
    (F.characterGlobalWedge_restrict q (op (F.torusImmersion ''ᵁ U)) u)).trans
      ((F.characterTorusRestrictionIso_global q U (F.characterGlobalWedge q u)).trans
        (F.characterGlobalWedge_torus_ordinary_restrict U q u))

/-- The coefficient-one global character formula, isolated from the torus square. -/
theorem characterLogMap_section_generator (q : Nat)
    (U : F.schemeGlueData.glued.Opensᵒᵖ) (u : Fin q → s → ℤ) :
    (F.characterLogMap q).val.app U
      (F.characterExteriorSection q U (exteriorPower.ιMulti ℤ q u)) =
      F.characterWedge q U u := by
  -- Unchecked: simplification uses only the two occurrences of one_smul.
  simpa only [one_smul] using F.characterLogMap_decomposable q U
    (1 : F.schemeGlueData.glued.presheaf.obj U) u

/-- Evaluate the already proved torus square at a character generator. -/
theorem characterLogMapOnTorus_generator (q : Nat) (U : F.toricTorus.Opens)
    (u : Fin q → s → ℤ) :
    (F.characterLogMapOnTorus q).val.app (op U)
      (F.characterExteriorSectionOnOpen F.torusImmersion q U
        (exteriorPower.ιMulti ℤ q u)) =
      sheafExteriorSection (cotangentSheaf F.torusBase) q (op U)
        (fun i => (↑(F.characterTorusUnitOnOpen U (u i))⁻¹ :
            F.toricTorus.presheaf.obj (op U)) •
          (cotangentDerivation F.torusBase).d
            (F.characterTorusUnitOnOpen U (u i) : F.toricTorus.presheaf.obj (op U))) := by
  have hR :
      (F.characterExteriorSourceRestrictIso F.torusImmersion q).hom ≫
          F.characterLogMapOnTorus q =
        @Iso.hom (F.toricTorus.Modules) _
          ((F.characterExteriorSource q).restrict F.torusImmersion)
          (F.characterExteriorSourceOnOpen F.torusImmersion q)
          (F.characterExteriorSourceRestrictIso F.torusImmersion q) ≫
          F.characterLogMapOnTorus q := by
    set_option backward.isDefEq.respectTransparency true in
      apply eq_of_heq
      refine Projective.ToricLogIsoEndpointTransport.comp_heq
        (C := F.toricTorus.Modules) _ _ _ _ rfl rfl rfl ?_ ?_
      · refine Projective.ToricLogIsoEndpointTransport.hom_heq _ _ rfl rfl ?_
        exact HEq.rfl
      · exact HEq.rfl
  have hs :
      (Scheme.Modules.restrictFunctor F.torusImmersion).map (F.characterLogMap q) ≫
          (F.characterTorusRestrictionIso q).hom =
        @Iso.hom (F.toricTorus.Modules) _
          ((F.characterExteriorSource q).restrict F.torusImmersion)
          (F.characterExteriorSourceOnOpen F.torusImmersion q)
          (F.characterExteriorSourceRestrictIso F.torusImmersion q) ≫
          F.characterLogMapOnTorus q :=
    (F.characterLogMapOnTorus_square q).trans hR
  have hS := characterRestrictionSquare_apply_of_eq
    (X := F.schemeGlueData.glued) (Y := F.toricTorus) F.torusImmersion
    (F.characterExteriorSource q) (omegaLog F.schemeBase F.toricLogBoundary q)
    (F.characterExteriorSourceOnOpen F.torusImmersion q) (omega F.torusBase q)
    (F.characterExteriorSourceRestrictIso F.torusImmersion q)
    (F.characterTorusRestrictionIso q) (F.characterLogMap q) (F.characterLogMapOnTorus q)
    hs U
    (F.characterExteriorSection q (op (F.torusImmersion ''ᵁ U))
      (exteriorPower.ιMulti ℤ q u))
    (F.characterWedge q (op (F.torusImmersion ''ᵁ U)) u)
    (F.characterLogMap_section_generator q (op (F.torusImmersion ''ᵁ U)) u)
  have hInput :
      HEq
        ((F.characterExteriorSourceRestrictIso F.torusImmersion q).hom.val.app (op U)
          (((F.characterExteriorSource q).restrictAppIso F.torusImmersion U).inv
            (F.characterExteriorSection q (op (F.torusImmersion ''ᵁ U))
              (exteriorPower.ιMulti ℤ q u))))
        ((@Iso.hom (F.toricTorus.Modules) _
          ((F.characterExteriorSource q).restrict F.torusImmersion)
          (F.characterExteriorSourceOnOpen F.torusImmersion q)
          (F.characterExteriorSourceRestrictIso F.torusImmersion q)).val.app (op U)
          (((F.characterExteriorSource q).restrictAppIso F.torusImmersion U).inv
            (F.characterExteriorSection q (op (F.torusImmersion ''ᵁ U))
              (exteriorPower.ιMulti ℤ q u)))) := by
    set_option backward.isDefEq.respectTransparency true in
      refine Projective.ToricLogSectionEndpointTransport.hom_app_apply_heq
        (X := F.toricTorus) _ _ rfl rfl ?_ (op U) _ _ HEq.rfl
      refine Projective.ToricLogIsoEndpointTransport.hom_heq _ _ rfl rfl ?_
      exact HEq.rfl
  have hLeft := congrArg (fun z => (F.characterLogMapOnTorus q).val.app (op U) z)
    (eq_of_heq hInput)
  rw [characterExteriorSectionOnOpen]
  exact hLeft.trans (hS.trans (F.characterWedge_torus_ordinary q U u))

set_option backward.isDefEq.respectTransparency true in
/-- The requested coefficient formula for the literal torus map holds for
arbitrary regular coefficients on every actual torus open, in every degree. -/
theorem characterLogMapOnTorus_decomposable (q : Nat) (U : F.toricTorus.Opens)
    (b : F.toricTorus.presheaf.obj (op U)) (u : Fin q → s → ℤ) :
    (F.characterLogMapOnTorus q).val.app (op U)
      (b • F.characterExteriorSectionOnOpen F.torusImmersion q U
        (exteriorPower.ιMulti ℤ q u)) =
      b • sheafExteriorSection (cotangentSheaf F.torusBase) q (op U)
        (fun i => (↑(F.characterTorusUnitOnOpen U (u i))⁻¹ :
            F.toricTorus.presheaf.obj (op U)) •
          (cotangentDerivation F.torusBase).d
            (F.characterTorusUnitOnOpen U (u i) : F.toricTorus.presheaf.obj (op U))) := by
  rw [map_smul]
  exact congrArg (fun z : (omega F.torusBase q).val.obj (op U) => b • z)
    (F.characterLogMapOnTorus_generator q U u)

end

end Projective.ToricChart.SmoothFan


/- ===== Response source block 26: character_log_map_overlap_square_claim.txt ===== -/

/-
STATIC SOURCE CLAIM, not compiled or kernel checked.  This block is appended
inside the original owned module, after the completed global-map claims,
the source affine normalizations, the intrinsic overlap presentation, the
actual global-wedge coordinates, and omegaLogPushforwardTo_normalizedOpen.
The morphism square below concerns the actual restricted characterLogMap,
the canonical source, and the accepted intrinsic affine presentation.
-/

namespace Projective.GeometricCohomology

open CategoryTheory AlgebraicGeometry Opposite
open Projective.CommonResidue

noncomputable section

universe v

/-- Recover an affine form from its coordinates using only the top-section Iso identity. -/
theorem characterOmegaLogAffineSections_hom
    (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (B : LabelledCartierBoundary.{0, v} (Spec (CommRingCat.of A)))
    (y : Fin (Nat.card B.J) → A)
    (hy : ∀ a, (B.component ((Finite.equivFin B.J).symm a)).val.ideal
      ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a)})
    (hr : ∀ a, Function.Injective (fun z => y a * z))
    (q : Nat)
    (z : (omegaLog (Spec.map (CommRingCat.ofHom (algebraMap R A))) B q).val.obj (op ⊤)) :
    (omegaLog_affine R A B y hy hr q).hom.val.app (op ⊤) z =
      (tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (LogForms R A y q))).hom
          (omegaLogAffineSections R A B y hy hr q z) := by
  -- Unchecked: the global-section functor's component is definitionally evaluation at top.
  let K := ModuleCat.of A (LogForms R A y q)
  let e := tilde.isoTop (R := CommRingCat.of A) K
  let a := (omegaLog_affine R A B y hy hr q).hom.val.app (op ⊤) z
  have h : e.hom (e.inv a) = a := e.toLinearEquiv.apply_symm_apply a
  exact h.symm

private theorem characterRestrictPullback_top
    {X Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (N : Y.Modules) (b : M.restrict j ⟶ N)
    (m : M.val.obj (op ⊤)) :
    b.val.app (op ⊤)
      (M.val.map (homOfLE (le_top : j ''ᵁ (⊤ : Y.Opens) ≤ ⊤)).op m) =
      (((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv M N
        ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M ≫ b)).val.app
          (op ⊤) m) := by
  -- Unchecked: the identity component reduces after rewriting the abstract presheaf map.
  have h := characterRestrictPullback_global j M N b ⊤ m
  have hi : (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op =
      𝟙 (op (⊤ : Y.Opens)) := Subsingleton.elim _ _
  rw [hi, PresheafOfModules.map_id] at h
  exact h

/-- The affine-chart comparison on an arbitrary global form is the intrinsic
pullback followed by the accepted affine coordinate presentation. -/
theorem characterOmegaLogAffineChart_global
    {R : Type} [CommRing R] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
    (A : Type) [CommRing A] [Algebra R A]
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (hp : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (y : Fin (Nat.card B.J) → A)
    (hy : ∀ a, ((flatPullbackBoundary B j).component
      ((Finite.equivFin B.J).symm a)).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a)})
    (hr : ∀ a, Function.Injective (fun z => y a * z))
    (q : Nat) (m : (omegaLog pX B q).val.obj (op ⊤)) :
    (omegaLog_affineChart pX B A j hp y hy hr q).hom.val.app (op ⊤)
      ((omegaLog pX B q).val.map
        (homOfLE (le_top : j ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ⊤)).op m) =
      (tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (LogForms R A y q))).hom
          (omegaLogAffineSections R A (flatPullbackBoundary B j) y hy hr q
            ((omegaLogPushforwardTo pX B j
              (Spec.map (CommRingCat.ofHom (algebraMap R A))) hp
              (flatPullbackBoundary B j) id (fun _ => rfl) q).val.app (op ⊤) m)) := by
  set_option backward.isDefEq.respectTransparency true in
    exact Projective.ToricLogAffineGlobalTransport.affineChart_global_transport
      pX B A j hp y hy hr q m
      (omegaLog_affineChart pX B A j hp y hy hr q)
      (omegaLogRestrictIso pX B j q)
      (eqToIso (congrArg (fun p => omegaLog p (flatPullbackBoundary B j) q) hp))
      (eqToIso.hom (congrArg (fun p => omegaLog p (flatPullbackBoundary B j) q) hp))
      (omegaLog_affine R A (flatPullbackBoundary B j) y hy hr q) rfl
      (omegaLogPushforwardTo pX B j
        (Spec.map (CommRingCat.ofHom (algebraMap R A))) hp
        (flatPullbackBoundary B j) id (fun _ => rfl) q)
      (omegaLogPushforwardTo_normalizedOpen (R := R) (X := X)
        (Y := Spec (CommRingCat.of A)) pX B j
        (Spec.map (CommRingCat.ofHom (algebraMap R A))) hp q)
      (characterOmegaLogAffineSections_hom R A (flatPullbackBoundary B j) y hy hr q)

end

end Projective.GeometricCohomology


namespace Projective.ToricChart.SmoothFan

open CategoryTheory AlgebraicGeometry Opposite
open Projective.CommonResidue Projective.GeometricCohomology
open scoped TensorProduct

noncomputable section

private local instance characterOverlapSquareSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

/-- The canonical character source on the actual localized overlap. -/
def characterExteriorSourceOnOverlapIso (c d : F.Cone) (q : Nat) :
    (F.characterExteriorSource q).restrict (F.characterOverlapInclusion c d) ≅
      tilde (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))
        (ModuleCat.of (Localization.Away (F.overlapElement c d))
          ((Localization.Away (F.overlapElement c d)) ⊗[R]
            (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ))))) :=
  F.characterExteriorSourceAffineChartIso
    (Localization.Away (F.overlapElement c d)) (F.characterOverlapInclusion c d)
    (F.characterOverlap_schemeBase c d) q

/-- Retain all labels in the accepted affine presentation, then apply the
proved unit-label relations to obtain the common-ray presentation. -/
def characterOverlapAffineIso (c d : F.Cone) (q : Nat) :
    (omegaLog F.schemeBase F.toricLogBoundary q).restrict
        (F.characterOverlapInclusion c d) ≅
      tilde (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))
        (ModuleCat.of (Localization.Away (F.overlapElement c d))
          (LogForms R (Localization.Away (F.overlapElement c d))
            (Projective.ToricChart.chartBoundary
              (F.commonRays c d) (F.overlapElement c d)) q)) :=
  omegaLog_affineChart F.schemeBase F.toricLogBoundary
    (Localization.Away (F.overlapElement c d)) (F.characterOverlapInclusion c d)
    (F.characterOverlap_schemeBase c d) (F.characterOverlapEquations c d)
    (F.characterOverlapEquations_ideal c d) (F.characterOverlapEquations_regular c d) q ≪≫
      (tilde.functor (CommRingCat.of (Localization.Away (F.overlapElement c d)))).mapIso
        (exteriorEquiv (Localization.Away (F.overlapElement c d))
          (F.characterOverlapLogEquiv c d) q).toModuleIso

theorem characterExteriorSourceOnOverlapIso_generator
    (c d : F.Cone) (q : Nat)
    (m : characterExteriorModule (R := R) (s := s) q) :
    (F.characterExteriorSourceOnOverlapIso c d q).hom.val.app (op ⊤)
      ((F.characterExteriorSource q).val.map
        (homOfLE (le_top : (F.characterOverlapInclusion c d) ''ᵁ
          (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤ ⊤)).op
            (F.characterExteriorSourceGenerator q m)) =
      (tilde.isoTop (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))
        (ModuleCat.of (Localization.Away (F.overlapElement c d))
          ((Localization.Away (F.overlapElement c d)) ⊗[R]
            (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))).hom
          ((1 : Localization.Away (F.overlapElement c d)) ⊗ₜ[R] m) :=
  F.characterExteriorSourceAffineChartIso_generator
    (Localization.Away (F.overlapElement c d)) (F.characterOverlapInclusion c d)
    (F.characterOverlap_schemeBase c d) q m

theorem characterExteriorSourceOnOverlapIso_inv_generator
    (c d : F.Cone) (q : Nat)
    (m : characterExteriorModule (R := R) (s := s) q) :
    (F.characterExteriorSourceOnOverlapIso c d q).inv.val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))
        (ModuleCat.of (Localization.Away (F.overlapElement c d))
          ((Localization.Away (F.overlapElement c d)) ⊗[R]
            (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))).hom
              ((1 : Localization.Away (F.overlapElement c d)) ⊗ₜ[R] m)) =
      (F.characterExteriorSource q).val.map
        (homOfLE (le_top : (F.characterOverlapInclusion c d) ''ᵁ
          (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤ ⊤)).op
            (F.characterExteriorSourceGenerator q m) := by
  rw [← F.characterExteriorSourceOnOverlapIso_generator c d q m]
  exact ConcreteCategory.congr_hom
    (congrArg (fun k => k.val.app (op ⊤))
      (F.characterExteriorSourceOnOverlapIso c d q).hom_inv_id) _

theorem characterOverlapFormsSection_top (c d : F.Cone) (q : Nat)
    (m : (omegaLog F.schemeBase F.toricLogBoundary q).val.obj (op ⊤)) :
    F.characterOverlapFormsSection c d q ⊤ (by intro x hx; trivial) m =
      (omegaLogPushforwardTo F.schemeBase F.toricLogBoundary
        (F.characterOverlapInclusion c d)
        (Spec.map (CommRingCat.ofHom
          (algebraMap R (Localization.Away (F.overlapElement c d)))))
        (F.characterOverlap_schemeBase c d) (F.characterOverlapBoundary c d)
        id (fun _ => rfl) q).val.app (op ⊤) m := by
  change (omegaLog
    (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away (F.overlapElement c d)))))
    (F.characterOverlapBoundary c d) q).val.map (𝟙 (op ⊤)) _ = _
  rw [PresheafOfModules.map_id]
  rfl

private theorem characterOverlapAffineIso_hom (c d : F.Cone) (q : Nat) :
    (F.characterOverlapAffineIso c d q).hom =
      (omegaLog_affineChart F.schemeBase F.toricLogBoundary
        (Localization.Away (F.overlapElement c d)) (F.characterOverlapInclusion c d)
        (F.characterOverlap_schemeBase c d) (F.characterOverlapEquations c d)
        (F.characterOverlapEquations_ideal c d)
        (F.characterOverlapEquations_regular c d) q).hom ≫
      tilde.map (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))
        (exteriorEquiv (Localization.Away (F.overlapElement c d))
          (F.characterOverlapLogEquiv c d) q).toModuleIso.hom := by
  -- Unchecked: only the outer Iso and functor projections are simplified.
  simp only [characterOverlapAffineIso, Iso.trans_hom, Functor.mapIso_hom, tilde.functor_map]

private theorem characterOverlapFormsCoordinates_top (c d : F.Cone) (q : Nat)
    (m : (omegaLog F.schemeBase F.toricLogBoundary q).val.obj (op ⊤)) :
    F.characterOverlapFormsCoordinates c d q ⊤ (by intro x hx; trivial) m =
      (exteriorEquiv (Localization.Away (F.overlapElement c d))
        (F.characterOverlapLogEquiv c d) q).toModuleIso.hom
        (omegaLogAffineSections R (Localization.Away (F.overlapElement c d))
          (F.characterOverlapBoundary c d) (F.characterOverlapEquations c d)
          (F.characterOverlapEquations_ideal c d)
          (F.characterOverlapEquations_regular c d) q
          ((omegaLogPushforwardTo F.schemeBase F.toricLogBoundary
            (F.characterOverlapInclusion c d)
            (Spec.map (CommRingCat.ofHom
              (algebraMap R (Localization.Away (F.overlapElement c d)))))
            (F.characterOverlap_schemeBase c d) (F.characterOverlapBoundary c d)
            id (fun _ => rfl) q).val.app (op ⊤) m)) := by
  exact congrArg
    (fun z => (exteriorEquiv (Localization.Away (F.overlapElement c d))
      (F.characterOverlapLogEquiv c d) q)
      (omegaLogAffineSections R (Localization.Away (F.overlapElement c d))
        (F.characterOverlapBoundary c d) (F.characterOverlapEquations c d)
        (F.characterOverlapEquations_ideal c d)
        (F.characterOverlapEquations_regular c d) q z))
    (F.characterOverlapFormsSection_top c d q m)

/-- The target affine chart presentation is the coordinate map of the actual
intrinsic pullback on global sections.  This also identifies the scalar
and restriction conventions of the two independently defined maps. -/
theorem characterOverlapAffineIso_global (c d : F.Cone) (q : Nat)
    (m : (omegaLog F.schemeBase F.toricLogBoundary q).val.obj (op ⊤)) :
    (F.characterOverlapAffineIso c d q).hom.val.app (op ⊤)
      ((omegaLog F.schemeBase F.toricLogBoundary q).val.map
        (homOfLE (le_top : (F.characterOverlapInclusion c d) ''ᵁ
          (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤ ⊤)).op m) =
      (tilde.isoTop (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))
        (ModuleCat.of (Localization.Away (F.overlapElement c d))
          (LogForms R (Localization.Away (F.overlapElement c d))
            (Projective.ToricChart.chartBoundary
              (F.commonRays c d) (F.overlapElement c d)) q))).hom
        (F.characterOverlapFormsCoordinates c d q ⊤ (by intro x hx; trivial) m) := by
  let P := (omegaLog F.schemeBase F.toricLogBoundary q).restrict
    (F.characterOverlapInclusion c d)
  let M := (fun (K : Type) [CommRing K] [Algebra R K]
      {I : Type} (y : I → K) => ModuleCat.of K (LogForms R K y q))
    (Localization.Away (F.overlapElement c d))
    (I := Fin (Nat.card F.toricLogBoundary.J)) (F.characterOverlapEquations c d)
  let N : ModuleCat (Localization.Away (F.overlapElement c d)) :=
    ModuleCat.of (Localization.Away (F.overlapElement c d))
      (LogForms R (Localization.Away (F.overlapElement c d))
        (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d)) q)
  let k : M ⟶ N := (exteriorEquiv (Localization.Away (F.overlapElement c d))
    (F.characterOverlapLogEquiv c d) q).toModuleIso.hom
  have hc := F.characterOverlapFormsCoordinates_top c d q m
  have he : (F.characterOverlapAffineIso c d q).hom =
      (omegaLog_affineChart F.schemeBase F.toricLogBoundary
        (Localization.Away (F.overlapElement c d))
        (F.characterOverlapInclusion c d) (F.characterOverlap_schemeBase c d)
        (F.characterOverlapEquations c d) (F.characterOverlapEquations_ideal c d)
        (F.characterOverlapEquations_regular c d) q).hom ≫
          tilde.map (R := CommRingCat.of (Localization.Away (F.overlapElement c d))) k := by
    refine (F.characterOverlapAffineIso_hom c d q).trans ?_
    set_option backward.isDefEq.respectTransparency true in
      apply eq_of_heq
      refine Projective.ToricLogIsoEndpointTransport.comp_heq
        (C := (Spec (CommRingCat.of (Localization.Away (F.overlapElement c d)))).Modules)
        _ _ _ _ rfl rfl rfl ?_ ?_
      · refine Projective.ToricLogIsoEndpointTransport.hom_heq _ _ rfl rfl ?_
        exact HEq.rfl
      · exact HEq.rfl
  let z0 : P.val.obj (op ⊤) :=
    (omegaLog F.schemeBase F.toricLogBoundary q).val.map
      (homOfLE (le_top : (F.characterOverlapInclusion c d) ''ᵁ
        (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤ ⊤)).op m
  let z : P.val.obj (op ⊤) :=
    (omegaLog F.schemeBase F.toricLogBoundary q).val.map
      (homOfLE (le_top : (F.characterOverlapInclusion c d) ''ᵁ
        (⊤ : (Spec (CommRingCat.of (Localization.Away (F.overlapElement c d)))).Opens) ≤ ⊤)).op m
  have hz : z0 = z := rfl
  set_option backward.isDefEq.respectTransparency true in
    let p0 := Projective.ToricLogAffineCoordinateFactorization.factorization_global_of_restriction
      (R := R) (X := F.schemeGlueData.glued)
      F.schemeBase F.toricLogBoundary (Localization.Away (F.overlapElement c d))
      (F.characterOverlapInclusion c d) (F.characterOverlap_schemeBase c d)
      (F.characterOverlapEquations c d) (F.characterOverlapEquations_ideal c d)
      (F.characterOverlapEquations_regular c d) q (N := N)
    let p1 := p0 (F.characterOverlapAffineIso c d q)
    let p2 := p1 k
    let p3 := p2 he
    let p4 := p3 m
    let p5 := p4
      ((omegaLog F.schemeBase F.toricLogBoundary q).val.map
        (homOfLE (le_top : (F.characterOverlapInclusion c d) ''ᵁ
          (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤ ⊤)).op m)
    let p6 := p5 hz
    let p7 := p6 (F.characterOverlapFormsCoordinates c d q ⊤ (by intro x hx; trivial) m)
    let p8 := p7 hc.symm
    exact p8

end

noncomputable section OrderedOverlapSquare

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [LinearOrder s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

theorem characterLogMap_onOverlap_generator
    (c d : F.Cone) (q : Nat) (u : Fin q → s → ℤ) :
    (F.characterOverlapAffineIso c d q).hom.val.app (op ⊤)
      (((Scheme.Modules.restrictFunctor (F.characterOverlapInclusion c d)).map
        (F.characterLogMap q)).val.app (op ⊤)
          ((F.characterExteriorSourceOnOverlapIso c d q).inv.val.app (op ⊤)
            ((tilde.isoTop (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))
              (ModuleCat.of (Localization.Away (F.overlapElement c d))
                ((Localization.Away (F.overlapElement c d)) ⊗[R]
                  (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))).hom
                ((1 : Localization.Away (F.overlapElement c d)) ⊗ₜ[R]
                  ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u))))) =
      (tilde.isoTop (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))
        (ModuleCat.of (Localization.Away (F.overlapElement c d))
          (LogForms R (Localization.Away (F.overlapElement c d))
            (Projective.ToricChart.chartBoundary
              (F.commonRays c d) (F.overlapElement c d)) q))).hom
        (exteriorPower.ιMulti (Localization.Away (F.overlapElement c d)) q
          (fun i => Projective.ToricChart.characterLog
            (F.commonRays c d) (F.overlapElement c d) (F.basis c) (u i))) := by
  have hsrc := F.characterExteriorSourceOnOverlapIso_inv_generator c d q
    ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u)
  have hmap := characterRestrictMap_global
    (F.characterOverlapInclusion c d) (F.characterLogMap q) ⊤
    (F.characterExteriorSourceGenerator q
      ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u))
  have hw : (F.characterLogMap q).val.app (op ⊤)
      (F.characterExteriorSourceGenerator q
        ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u)) =
      F.characterGlobalWedge q u := by
    have h := F.characterLogMap_global_generator q (1 : R) u
    simpa only [one_smul] using h
  have h1 := congrArg
    (((Scheme.Modules.restrictFunctor (F.characterOverlapInclusion c d)).map
      (F.characterLogMap q)).val.app (op ⊤)) hsrc
  have h2 := congrArg
    ((omegaLog F.schemeBase F.toricLogBoundary q).val.map
      (homOfLE (le_top : (F.characterOverlapInclusion c d) ''ᵁ
        (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤ ⊤)).op) hw
  have h3 := h1.trans (hmap.trans h2)
  have h4 := congrArg ((F.characterOverlapAffineIso c d q).hom.val.app (op ⊤)) h3
  have ha := F.characterOverlapAffineIso_global c d q (F.characterGlobalWedge q u)
  have hc := F.characterGlobalWedge_overlap_coordinates c d q u
  conv_rhs =>
    arg -1
    rw (config := { transparency := .default }) [← hc]
  set_option backward.isDefEq.respectTransparency true in
    exact h4.trans ha


private theorem characterOverlapCoefficient_hom_generator
    (c d : F.Cone) (q : Nat) (u : Fin q → s → ℤ) :
    (Projective.ToricChart.characterCoefficientEquiv
      (F.commonRays c d) (F.overlapElement c d)
      (F.isUnit_overlapPoint c d) (F.basis c) q).toModuleIso.hom
        ((1 : Localization.Away (F.overlapElement c d)) ⊗ₜ[R]
          ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u)) =
      exteriorPower.ιMulti (Localization.Away (F.overlapElement c d)) q
        (fun i => Projective.ToricChart.characterLog
          (F.commonRays c d) (F.overlapElement c d) (F.basis c) (u i)) := by
  -- Unchecked: this coercion unfolds only the abstract linear-equivalence ModuleCat wrapper.
  change Projective.ToricChart.characterCoefficientEquiv
    (F.commonRays c d) (F.overlapElement c d)
    (F.isUnit_overlapPoint c d) (F.basis c) q
      ((1 : Localization.Away (F.overlapElement c d)) ⊗ₜ[R]
        ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u)) = _
  simpa only [map_one, mul_one, one_smul] using
    (Projective.ToricChart.characterCoefficientEquiv_tmul_tmul_ιMulti
      (F.commonRays c d) (F.overlapElement c d)
      (F.isUnit_overlapPoint c d) (F.basis c) q
      (1 : Localization.Away (F.overlapElement c d)) (1 : R) u)

/-- The literal sheaf square for the actual restricted global character map
on each localized overlap, with its unchanged canonical source. -/
theorem characterLogMap_overlap_square (c d : F.Cone) (q : Nat) :
    (Scheme.Modules.restrictFunctor (F.characterOverlapInclusion c d)).map
        (F.characterLogMap q) ≫ (F.characterOverlapAffineIso c d q).hom =
      (F.characterExteriorSourceOnOverlapIso c d q).hom ≫
        tilde.map (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))
          (Projective.ToricChart.characterCoefficientEquiv
            (F.commonRays c d) (F.overlapElement c d)
            (F.isUnit_overlapPoint c d) (F.basis c) q).toModuleIso.hom := by
  let hSquare := characterSourceTilde_square_decomposable R
    (Localization.Away (F.overlapElement c d)) (s := s) q
    (P := (F.characterExteriorSource q).restrict (F.characterOverlapInclusion c d))
    (Q := (omegaLog F.schemeBase F.toricLogBoundary q).restrict
      (F.characterOverlapInclusion c d))
    (N := ModuleCat.of (Localization.Away (F.overlapElement c d))
      (LogForms R (Localization.Away (F.overlapElement c d))
        (Projective.ToricChart.chartBoundary
          (F.commonRays c d) (F.overlapElement c d)) q))
    (F.characterExteriorSourceOnOverlapIso c d q)
    ((Scheme.Modules.restrictFunctor (F.characterOverlapInclusion c d)).map
      (F.characterLogMap q))
    (F.characterOverlapAffineIso c d q).hom
    (Projective.ToricChart.characterCoefficientEquiv
      (F.commonRays c d) (F.overlapElement c d)
      (F.isUnit_overlapPoint c d) (F.basis c) q).toModuleIso.hom
    (by
      intro u
      have hNative := F.characterLogMap_onOverlap_generator c d q u
      conv at hNative =>
        rhs
        arg -1
        rw (config := { transparency := .default })
          [← F.characterOverlapCoefficient_hom_generator c d q u]
      set_option backward.isDefEq.respectTransparency true in
        apply eq_of_heq
        refine HEq.trans ?_ (HEq.trans (heq_of_eq hNative) ?_)
        swap
        · apply heq_of_eq
          apply congrArg
            ((tilde.isoTop (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))
              (ModuleCat.of (Localization.Away (F.overlapElement c d))
                (LogForms R (Localization.Away (F.overlapElement c d))
                  (Projective.ToricChart.chartBoundary
                    (F.commonRays c d) (F.overlapElement c d)) q))).hom)
          apply eq_of_heq
          refine Projective.ToricLogModuleEvaluationTransport.hom_apply_heq
            (R := Localization.Away (F.overlapElement c d))
            (R' := Localization.Away (F.overlapElement c d))
            (rR' := CommRing.toRing)
            _ _ rfl HEq.rfl HEq.rfl HEq.rfl ?_ _ _ HEq.rfl
          exact HEq.rfl
        · apply heq_of_eq
          apply congrArg ((F.characterOverlapAffineIso c d q).hom.val.app (op ⊤))
          apply eq_of_heq
          refine Projective.ToricLogSectionEndpointTransport.hom_app_apply_heq_scheme
            (X := Spec (CommRingCat.of (Localization.Away (F.overlapElement c d))))
            (X' := Spec (CommRingCat.of (Localization.Away (F.overlapElement c d))))
            (M := (F.characterExteriorSource q).restrict (F.characterOverlapInclusion c d))
            (N := (omegaLog F.schemeBase F.toricLogBoundary q).restrict
              (F.characterOverlapInclusion c d))
            (M' := (Scheme.Modules.restrictFunctor (F.characterOverlapInclusion c d)).obj
              (F.characterExteriorSource q))
            (N' := (Scheme.Modules.restrictFunctor (F.characterOverlapInclusion c d)).obj
              (omegaLog F.schemeBase F.toricLogBoundary q))
            ((Scheme.Modules.restrictFunctor (F.characterOverlapInclusion c d)).map
              (F.characterLogMap q))
            ((Scheme.Modules.restrictFunctor (F.characterOverlapInclusion c d)).map
              (F.characterLogMap q))
            rfl HEq.rfl HEq.rfl HEq.rfl _ _ HEq.rfl _ _ ?_
          refine Projective.ToricLogSourceInverseTransport.iso_inv_app_apply_heq_scheme
            (X := Spec (CommRingCat.of (Localization.Away (F.overlapElement c d))))
            (X' := Spec (CommRingCat.of (Localization.Away (F.overlapElement c d))))
            _ _ rfl HEq.rfl HEq.rfl ?_ _ _ HEq.rfl _ _ ?_
          · exact HEq.rfl
          · apply HEq.symm
            exact Projective.ToricLogSourceInverseTransport.tilde_isoTop_character_generator_hom_apply_heq
              R (Localization.Away (F.overlapElement c d)) q _ rfl _ u HEq.rfl)
  exact hSquare


/-- Both coefficient scalars occur in the actual localized-overlap generator
formula; the result holds in every exterior degree. -/
theorem characterLogMap_onOverlap_decomposable (c d : F.Cone) (q : Nat)
    (a : Localization.Away (F.overlapElement c d)) (r : R) (u : Fin q → s → ℤ) :
    (F.characterOverlapAffineIso c d q).hom.val.app (op ⊤)
      (((Scheme.Modules.restrictFunctor (F.characterOverlapInclusion c d)).map
        (F.characterLogMap q)).val.app (op ⊤)
          ((F.characterExteriorSourceOnOverlapIso c d q).inv.val.app (op ⊤)
            ((tilde.isoTop (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))
              (ModuleCat.of (Localization.Away (F.overlapElement c d))
                ((Localization.Away (F.overlapElement c d)) ⊗[R]
                  (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))).hom
                (a ⊗ₜ[R] (r ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u))))) =
      (tilde.isoTop (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))
        (ModuleCat.of (Localization.Away (F.overlapElement c d))
          (LogForms R (Localization.Away (F.overlapElement c d))
            (Projective.ToricChart.chartBoundary
              (F.commonRays c d) (F.overlapElement c d)) q))).hom
        ((a * algebraMap R (Localization.Away (F.overlapElement c d)) r) •
          exteriorPower.ιMulti (Localization.Away (F.overlapElement c d)) q
            (fun i => Projective.ToricChart.characterLog
              (F.commonRays c d) (F.overlapElement c d) (F.basis c) (u i))) := by
  let A := Localization.Away (F.overlapElement c d)
  let M : ModuleCat A := ModuleCat.of A (A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ))))
  let N : ModuleCat A := ModuleCat.of A
    (LogForms R A (Projective.ToricChart.chartBoundary
      (F.commonRays c d) (F.overlapElement c d)) q)
  let e := F.characterExteriorSourceOnOverlapIso c d q
  let g := (Scheme.Modules.restrictFunctor (F.characterOverlapInclusion c d)).map
    (F.characterLogMap q)
  let t := (F.characterOverlapAffineIso c d q).hom
  let k : M ⟶ N := (Projective.ToricChart.characterCoefficientEquiv
    (F.commonRays c d) (F.overlapElement c d)
    (F.isUnit_overlapPoint c d) (F.basis c) q).toModuleIso.hom
  let z : M := a ⊗ₜ[R] (r ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u)
  have hs : g ≫ t = e.hom ≫ tilde.map (R := CommRingCat.of A) k :=
    F.characterLogMap_overlap_square c d q
  have ht := characterTilde_square_apply e g t k hs z
  have hk : k z = (a * algebraMap R A r) •
      exteriorPower.ιMulti A q
        (fun i => Projective.ToricChart.characterLog
          (F.commonRays c d) (F.overlapElement c d) (F.basis c) (u i)) :=
    Projective.ToricChart.characterCoefficientEquiv_tmul_tmul_ιMulti
      (F.commonRays c d) (F.overlapElement c d)
      (F.isUnit_overlapPoint c d) (F.basis c) q a r u
  let hFinal := ht.trans (congrArg ((tilde.isoTop (R := CommRingCat.of A) N).hom) hk)
  set_option backward.isDefEq.respectTransparency true in
    apply eq_of_heq
    refine HEq.trans ?_ (heq_of_eq hFinal)
    refine Projective.ToricLogSectionEndpointTransport.hom_app_apply_heq_scheme
      (X := Spec (CommRingCat.of (Localization.Away (F.overlapElement c d))))
      (X' := Spec (CommRingCat.of (Localization.Away (F.overlapElement c d))))
      (M := (omegaLog F.schemeBase F.toricLogBoundary q).restrict
        (F.characterOverlapInclusion c d))
      (N := tilde (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))
        (ModuleCat.of (Localization.Away (F.overlapElement c d))
          (LogForms R (Localization.Away (F.overlapElement c d))
            (Projective.ToricChart.chartBoundary
              (F.commonRays c d) (F.overlapElement c d)) q)))
      (M' := (Scheme.Modules.restrictFunctor (F.characterOverlapInclusion c d)).obj
        (omegaLog F.schemeBase F.toricLogBoundary q))
      (N' := tilde (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))
        (ModuleCat.of (Localization.Away (F.overlapElement c d))
          (LogForms R (Localization.Away (F.overlapElement c d))
            (Projective.ToricChart.chartBoundary
              (F.commonRays c d) (F.overlapElement c d)) q)))
      (F.characterOverlapAffineIso c d q).hom (F.characterOverlapAffineIso c d q).hom
      rfl HEq.rfl HEq.rfl HEq.rfl _ _ HEq.rfl _ _ ?_
    refine Projective.ToricLogSectionEndpointTransport.hom_app_apply_heq_scheme
      (X := Spec (CommRingCat.of (Localization.Away (F.overlapElement c d))))
      (X' := Spec (CommRingCat.of (Localization.Away (F.overlapElement c d))))
      (M := (Scheme.Modules.restrictFunctor (F.characterOverlapInclusion c d)).obj
        (F.characterExteriorSource q))
      (N := (Scheme.Modules.restrictFunctor (F.characterOverlapInclusion c d)).obj
        (omegaLog F.schemeBase F.toricLogBoundary q))
      (M' := (F.characterExteriorSource q).restrict (F.characterOverlapInclusion c d))
      (N' := (Scheme.Modules.restrictFunctor (F.characterOverlapInclusion c d)).obj
        (omegaLog F.schemeBase F.toricLogBoundary q))
      ((Scheme.Modules.restrictFunctor (F.characterOverlapInclusion c d)).map
        (F.characterLogMap q))
      ((Scheme.Modules.restrictFunctor (F.characterOverlapInclusion c d)).map
        (F.characterLogMap q))
      rfl HEq.rfl HEq.rfl HEq.rfl _ _ HEq.rfl _ _ ?_
    exact HEq.rfl

/-- The actual canonical global source wedge has the literal single-coordinate
vector in the affine source presentation on each overlap. -/
theorem characterExteriorSource_overlap_basis_coordinates
    (c d : F.Cone) (q : Nat) (S : Set.powersetCard s q) :
    Projective.ToricChart.characterSourceCoordinates
      R (Localization.Away (F.overlapElement c d)) q
      ((tilde.isoTop (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))
        (ModuleCat.of (Localization.Away (F.overlapElement c d))
          ((Localization.Away (F.overlapElement c d)) ⊗[R]
            (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))).inv
        ((F.characterExteriorSourceOnOverlapIso c d q).hom.val.app (op ⊤)
          ((F.characterExteriorSource q).val.map
            (homOfLE (le_top : (F.characterOverlapInclusion c d) ''ᵁ
              (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤ ⊤)).op
            (F.characterExteriorSourceGenerator q
              ((1 : R) ⊗ₜ[ℤ] ((Pi.basisFun ℤ s).exteriorPower q S)))))) =
      Finsupp.single S 1 := by
  -- Unchecked: use the bundled module isomorphism identity, avoiding LinearEquiv coercion matching.
  let A := Localization.Away (F.overlapElement c d)
  let M : ModuleCat A := ModuleCat.of A (A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ))))
  let e := tilde.isoTop (R := CommRingCat.of A) M
  let z : M := (1 : A) ⊗ₜ[R]
    ((1 : R) ⊗ₜ[ℤ] ((Pi.basisFun ℤ s).exteriorPower q S))
  let C := Projective.ToricChart.characterSourceCoordinates R A (σ := s) q
  have hg := F.characterExteriorSourceOnOverlapIso_generator c d q
    ((1 : R) ⊗ₜ[ℤ] ((Pi.basisFun ℤ s).exteriorPower q S))
  have hh := congrArg (fun x => C (e.inv x)) hg
  have hi : e.inv (e.hom z) = z := ConcreteCategory.congr_hom e.hom_inv_id z
  have hc := Projective.ToricChart.characterSourceCoordinates_basis R A q
    (1 : A) (1 : R) S
  have hc' : C z = Finsupp.single S (1 : A) := by
    simpa only [map_one, mul_one] using hc
  exact hh.trans ((congrArg C hi).trans hc')

end OrderedOverlapSquare

end Projective.ToricChart.SmoothFan

/-!
The common affine presentation lemmas keep their canonical declarations in
`Projective.GeometricCohomology`. Re-export them through the toric public
namespace so that all targets of this unit are available from the same API.
-/

namespace Projective.ToricChart.SmoothFan

export Projective.GeometricCohomology
  (logCotangentAffineChart_inv_top_dlog omegaLog_affineChart_top_generator
    characterOmegaLogAffineChart_global)

#print axioms logCotangentAffineChart_inv_top_dlog
#print axioms omegaLog_affineChart_top_generator
#print axioms characterOmegaLogAffineChart_global

end Projective.ToricChart.SmoothFan
