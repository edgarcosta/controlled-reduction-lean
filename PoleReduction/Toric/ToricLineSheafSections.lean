import PoleReduction.Toric.ToricIntersectionSchemes
import PoleReduction.Toric.ToricLineSheaf
import PoleReduction.DifferentialForms.SheafInterfaces
import PoleReduction.DifferentialForms.ComplexDescent

/-!
# Laurent numerators for toric line sheaves

Projection to a participating chart, followed by localization and multiplication
by its support character, identifies sections with Laurent numerators. The
character transition makes this map independent of the chart. Completeness and
convex-hull separation identify global support with all lattice points of the hull.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MvPolynomial
open scoped BigOperators

namespace Projective.ToricChart.SmoothFan

open FiniteOrderedCech ToricVanishing ConvexNerve

variable {R : Type} [CommRing R] {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)
  {Q : Finset (s → ℤ)} (a : F.CartierSupportData Q)

/-- Laurent polynomials supported in the allowed weights of a finite intersection. -/
def Numerators (_a : F.CartierSupportData Q) (I : NonemptySet F.Cone) :
    Submodule R (AddMonoidAlgebra R (s → ℤ)) :=
  AddMonoidAlgebra.supported R R
    (allowed (polyhedralCone (dualFunctional F.basis)) Q I.val)

lemma mem_Numerators (I : NonemptySet F.Cone) (g : AddMonoidAlgebra R (s → ℤ)) :
    g ∈ F.Numerators a I ↔ ∀ u ∈ g.coeff.support,
      u ∈ allowed (polyhedralCone (dualFunctional F.basis)) Q I.val := Iff.rfl

lemma Numerators_restricts {I J : NonemptySet F.Cone} (h : I.val ⊆ J.val) :
    F.Numerators a I ≤ F.Numerators a J := by
  intro g hg u hu w hw
  apply hg hu w
  simp only [Set.mem_iInter] at hw ⊢
  exact fun c hc => hw c (h hc)

/-- Restriction of numerators is inclusion in the common Laurent ring. -/
def numeratorRestriction {I J : NonemptySet F.Cone} (h : I.val ⊆ J.val) :
    F.Numerators a I →ₗ[R] F.Numerators a J :=
  Submodule.inclusion (F.Numerators_restricts a h)

@[simp]
lemma numeratorRestriction_apply {I J : NonemptySet F.Cone} (h : I.val ⊆ J.val)
    (g : F.Numerators a I) : (F.numeratorRestriction a h g).val = g.val := rfl

lemma numeratorRestriction_comp {I J K : NonemptySet F.Cone}
    (h : I.val ⊆ J.val) (k : J.val ⊆ K.val) :
    (F.numeratorRestriction a k).comp (F.numeratorRestriction a h) =
      F.numeratorRestriction a (h.trans k) := rfl

section Ordered
variable [LinearOrder F.Cone]

/-- Alternating inclusion on the existing increasing Cech index. -/
def numeratorDelta (r : ℕ) :
    Cochains (fun I => F.Numerators a I) r →ₗ[R]
      Cochains (fun I => F.Numerators a I) (r + 1) :=
  delta R (fun I => F.Numerators a I) (fun h => F.numeratorRestriction a h) r

lemma numeratorDelta_comp (r : ℕ) :
    (F.numeratorDelta a (r + 1)).comp (F.numeratorDelta a r) = 0 :=
  delta_comp R (fun I => F.Numerators a I) (fun h => F.numeratorRestriction a h)
    (fun h k => F.numeratorRestriction_comp a h k) r

/-- The ordered complex of numerator modules and their inclusions. -/
def numeratorCech : CochainComplex (ModuleCat R) ℕ :=
  DifferentialForms.linearCochainComplex R
    (fun r => Cochains (fun I => F.Numerators a I) r)
    (F.numeratorDelta a)
    (fun r x => congrArg (fun t => t x) (F.numeratorDelta_comp a r))

end Ordered

lemma support_minimizes (c : F.Cone) (w : s → ℚ)
    (hw : w ∈ polyhedralCone (dualFunctional F.basis) c) (u : s → ℤ) (hu : u ∈ Q) :
    pairing (a.q c) w ≤ pairing u w := by
  apply sub_nonneg.mp
  rw [← pairing_sub_int]
  exact F.pairing_nonneg_of_coordinates c _ w hw (a.q_le c u hu)

lemma mem_allowed_support_iff (I : NonemptySet F.Cone)
    (c : F.Cone) (hc : c ∈ I.val) (u : s → ℤ) :
    u ∈ allowed (polyhedralCone (dualFunctional F.basis)) Q I.val ↔
      ∀ i, (∀ d ∈ I.val, i ∈ F.commonRays c d) →
        0 ≤ dotProduct (u - a.q c) (F.basis c i) := by
  rw [mem_allowed_iff_of_minimizer _ _ hc (a.q_mem c)
    (fun w hw v hv => F.support_minimizes a c w hw v hv)]
  constructor
  · intro hu i hi
    have hw : (fun k => (F.basis c i k : ℚ)) ∈
        ⋂ d ∈ I.val, polyhedralCone (dualFunctional F.basis) d := by
      simp only [Set.mem_iInter]
      intro d hd j
      obtain ⟨l, hl⟩ := F.mem_commonRays.mp (hi d hd)
      rw [← hl, F.dualFunctional_intCast]
      simp only [Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> norm_num
    have h := sub_nonneg.mpr (hu _ hw)
    rw [← pairing_sub_int, pairing_intCast] at h
    exact_mod_cast h
  · intro hu w hw
    have hw' : ∀ d ∈ I.val,
        w ∈ polyhedralCone (dualFunctional F.basis) d := by
      simpa only [Set.mem_iInter] using hw
    apply sub_nonneg.mp
    rw [← pairing_sub_int, F.pairing_basis_expansion c]
    apply Finset.sum_nonneg
    intro i hi
    by_cases hcommon : ∀ d ∈ I.val, i ∈ F.commonRays c d
    · exact mul_nonneg (hw' c hc i) (by exact_mod_cast hu i hcommon)
    · push Not at hcommon
      obtain ⟨d, hd, hid⟩ := hcommon
      have hnot : F.basis c i ∉ Set.range (F.basis d) := by
        rintro ⟨j, hj⟩
        exact hid (F.mem_commonRays.mpr ⟨j, hj⟩)
      rw [F.inter_rational c d w (hw' c hc) (hw' d hd) i hnot, zero_mul]

/-- Laurent polynomials supported in the real convex hull of the finite support. -/
def polytopeNumerators (_a : F.CartierSupportData Q) : Submodule R (AddMonoidAlgebra R (s → ℤ)) :=
  AddMonoidAlgebra.supported R R
    {u | Toric.exponentPoint u ∈ convexHull ℝ (Toric.exponentPoint '' (Q : Set (s → ℤ)))}

lemma mem_polytopeNumerators_iff (g : AddMonoidAlgebra R (s → ℤ)) :
    g ∈ F.polytopeNumerators a ↔
      ∀ c, g ∈ F.Numerators a (⟨{c}, Finset.singleton_nonempty c⟩) := by
  constructor
  · intro hg c u hu w hw
    exact (forall_exists_le_iff_mem_convexHull Q u).mpr (hg hu) w
  · intro hg u hu
    apply (forall_exists_le_iff_mem_convexHull Q u).mp
    intro w
    obtain ⟨c, hc⟩ := complete_of_lattice F.basis F.complete w
    exact hg c hu w (by simpa using hc)


private lemma sections_dualCharacter_eq_dualBasis (c : F.Cone) (i : s) :
    F.dualCharacter c i = LocalAlgebraHelpers.dualBasis (F.basis c) i := by
  ext j
  simp [dualCharacter]

private lemma sections_dotProduct_dualCharacter (c : F.Cone) (i j : s) :
    dotProduct (F.dualCharacter c i) (F.basis c j) = if i = j then 1 else 0 := by
  rw [F.sections_dualCharacter_eq_dualBasis]
  exact LocalAlgebraHelpers.dotProduct_dualBasis _ _ _

private lemma sections_sum_dotProduct_dualCharacter (c : F.Cone) (w : s → ℤ) :
    (∑ i, dotProduct w (F.basis c i) • F.dualCharacter c i) = w := by
  simpa only [F.sections_dualCharacter_eq_dualBasis, LocalAlgebraHelpers.dualBasis_repr] using
    (LocalAlgebraHelpers.dualBasis (F.basis c)).sum_repr w

private lemma sections_chartToLaurent_eq_embedding (c : F.Cone) :
    F.chartToLaurent c = LocalAlgebraHelpers.embedding (F.basis c) := by
  simp only [chartToLaurent, LocalAlgebraHelpers.embedding, F.sections_dualCharacter_eq_dualBasis]

private lemma sections_chartToLaurent_X (c : F.Cone) (i : s) :
    F.chartToLaurent c (X i) = AddMonoidAlgebra.single (F.dualCharacter c i) 1 := by
  simp [chartToLaurent]

private theorem sections_chartToLaurent_injective (c : F.Cone) :
    Function.Injective (F.chartToLaurent c) := by
  rw [F.sections_chartToLaurent_eq_embedding]
  exact LocalAlgebraHelpers.embedding_injective _

private lemma sections_chartToLaurent_monomial (c : F.Cone) (d : s →₀ ℕ) (r : R) :
    F.chartToLaurent c (monomial d r) = AddMonoidAlgebra.single (F.chartWeight c d) r := by
  rw [F.sections_chartToLaurent_eq_embedding]
  exact LocalAlgebraHelpers.embedding_monomial _ _ _

private theorem sections_isUnit_chartToLaurent_inter (V : NonemptySet F.Cone) (c : F.Cone) :
    IsUnit (F.chartToLaurent c (F.maximalInterElement V c)) := by
  classical
  simp only [maximalInterElement, overlapElement, map_prod]
  apply IsUnit.prod_iff.mpr
  intro a ha
  apply IsUnit.prod_iff.mpr
  intro i hi
  rw [F.sections_chartToLaurent_X]
  exact (CHK.latticeUnit R _).isUnit

def lineIntersectionToLaurent (V : NonemptySet F.Cone) (c : F.Cone) :
    Localization.Away (F.maximalInterElement V c) →ₐ[R] AddMonoidAlgebra R (s → ℤ) :=
  IsLocalization.Away.liftAlgHom _ (F.sections_isUnit_chartToLaurent_inter V c)

private lemma sections_maximalInterToLaurent_algebraMap (V : NonemptySet F.Cone) (c : F.Cone)
    (p : MvPolynomial s R) :
    F.lineIntersectionToLaurent V c (algebraMap (MvPolynomial s R) _ p) = F.chartToLaurent c p := by
  exact IsLocalization.Away.lift_eq (F.maximalInterElement V c)
    (F.sections_isUnit_chartToLaurent_inter V c) p

theorem lineIntersectionToLaurent_injective (V : NonemptySet F.Cone) (c : F.Cone) :
    Function.Injective (F.lineIntersectionToLaurent V c) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (F.maximalInterElement V c)) (F.lineIntersectionToLaurent V c).toRingHom).2
  intro p q
  constructor
  · intro h
    exact congrArg (F.lineIntersectionToLaurent V c) h
  · intro h
    apply congrArg (algebraMap (MvPolynomial s R) _)
    apply F.sections_chartToLaurent_injective c
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      F.sections_maximalInterToLaurent_algebraMap] using h

private lemma sections_maximalInter_unit_coordinate (V : NonemptySet F.Cone) (c : F.Cone) (i : s)
    (h : ∃ a ∈ V.val, i ∉ F.commonRays c a) :
    IsUnit (algebraMap (MvPolynomial s R)
      (Localization.Away (F.maximalInterElement V c)) (X i)) := by
  obtain ⟨a, ha, hi⟩ := h
  apply IsLocalization.Away.isUnit_of_dvd (F.maximalInterElement V c)
  exact (Finset.dvd_prod_of_mem (fun j => (X j : MvPolynomial s R))
    (Finset.mem_compl.mpr hi)).trans
      (Finset.dvd_prod_of_mem (F.overlapElement c) ha)

private lemma sections_chartToLaurent_interElement (V : NonemptySet F.Cone) (c : F.Cone) :
    F.chartToLaurent c (F.maximalInterElement V c) =
      AddMonoidAlgebra.single (F.interWeight V c) 1 := by
  simp [maximalInterElement, overlapElement, map_prod, F.sections_chartToLaurent_X,
    AddMonoidAlgebra.prod_single, interWeight]

private lemma sections_dotProduct_interWeight (V : NonemptySet F.Cone) (c : F.Cone) (i : s)
    (hi : ∀ a ∈ V.val, i ∈ F.commonRays c a) :
    dotProduct (F.interWeight V c) (F.basis c i) = 0 := by
  simp only [interWeight, sum_dotProduct]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro j hj
  rw [F.sections_dotProduct_dualCharacter]
  have hji : j ≠ i := by
    intro h
    subst j
    exact (Finset.mem_compl.mp hj) (hi a ha)
  simp [hji]

private lemma sections_chartToLaurent_supported (c : F.Cone) (p : MvPolynomial s R) :
    (F.chartToLaurent c p).coeff ∈ Finsupp.supported R R
      {w | ∀ i, 0 ≤ dotProduct w (F.basis c i)} := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
      rw [F.sections_chartToLaurent_monomial]
      exact Finsupp.single_mem_supported R r (fun i => by
        change 0 ≤ dotProduct (LocalAlgebraHelpers.weight (F.basis c) d) (F.basis c i)
        rw [LocalAlgebraHelpers.dotProduct_weight]
        exact Int.natCast_nonneg _)
  | add p q hp hq =>
      rw [map_add, AddMonoidAlgebra.coeff_add]
      exact Submodule.add_mem _ hp hq

private lemma sections_maximalInterToLaurent_support (V : NonemptySet F.Cone) (c : F.Cone)
    (b : Localization.Away (F.maximalInterElement V c))
    (u : s → ℤ) (hu : u ∈ (F.lineIntersectionToLaurent V c b).coeff.support)
    (i : s) (hi : ∀ a ∈ V.val, i ∈ F.commonRays c a) :
    0 ≤ dotProduct u (F.basis c i) := by
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (F.maximalInterElement V c) b
  have he := congrArg (F.lineIntersectionToLaurent V c) hp
  simp only [map_mul, map_pow, F.sections_maximalInterToLaurent_algebraMap,
    F.sections_chartToLaurent_interElement, AddMonoidAlgebra.single_pow, one_pow] at he
  have hc := congrArg (fun z : AddMonoidAlgebra R (s → ℤ) =>
    z.coeff (u + n • F.interWeight V c)) he
  simp only [AddMonoidAlgebra.coeff_mul_single_add, mul_one] at hc
  have hs : u + n • F.interWeight V c ∈ (F.chartToLaurent c p).coeff.support := by
    rw [Finsupp.mem_support_iff, ← hc]
    exact Finsupp.mem_support_iff.mp hu
  have hh := (Finsupp.mem_supported R _).mp (F.sections_chartToLaurent_supported c p) hs i
  simpa only [add_dotProduct, smul_dotProduct, F.sections_dotProduct_interWeight V c i hi,
    smul_zero, add_zero] using hh

private lemma sections_maximalInterToLaurent_laurentMonomial (V : NonemptySet F.Cone) (c : F.Cone)
    (w : s → ℤ)
    (hw : ∀ i, (∀ a ∈ V.val, i ∈ F.commonRays c a) →
      0 ≤ dotProduct w (F.basis c i)) :
    F.lineIntersectionToLaurent V c
      (laurentMonomial
        (fun i => algebraMap (MvPolynomial s R)
          (Localization.Away (F.maximalInterElement V c)) (X i))
        (fun i => dotProduct w (F.basis c i))) = AddMonoidAlgebra.single w 1 := by
  change (F.lineIntersectionToLaurent V c).toRingHom _ = _
  rw [map_laurentMonomial]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      F.sections_maximalInterToLaurent_algebraMap, F.sections_chartToLaurent_X]
    rw [LocalAlgebraHelpers.laurentMonomial_single, F.sections_sum_dotProduct_dualCharacter]
  · intro i hi
    apply F.sections_maximalInter_unit_coordinate
    by_contra! h
    exact (not_le_of_gt hi) (hw i h)

/-- The coefficient in frame `c`, multiplied by its support character. -/
def supportTwistedInterMap (I : NonemptySet F.Cone) (c : F.Cone) :
    Localization.Away (F.maximalInterElement I c) →ₗ[R] AddMonoidAlgebra R (s → ℤ) :=
  (LinearMap.mulLeft R (AddMonoidAlgebra.single (a.q c) 1)).comp
    (F.lineIntersectionToLaurent I c).toLinearMap

lemma mem_supportTwistedInterMap_range_coordinates (V : NonemptySet F.Cone)
    (c : F.Cone) (g : AddMonoidAlgebra R (s → ℤ)) :
    g ∈ LinearMap.range (F.supportTwistedInterMap a V c) ↔
      ∀ u ∈ g.coeff.support, ∀ i,
        (∀ a ∈ V.val, i ∈ F.commonRays c a) →
          0 ≤ dotProduct (u - a.q c) (F.basis c i) := by
  constructor
  · rintro ⟨b, rfl⟩ u hu i hi
    have hu' : - a.q c + u ∈
        (F.lineIntersectionToLaurent V c b).coeff.support := by
      simpa [supportTwistedInterMap, Finsupp.mem_support_iff,
        AddMonoidAlgebra.coeff_single_mul_apply] using hu
    simpa [sub_eq_add_neg, add_comm] using
      F.sections_maximalInterToLaurent_support V c b _ hu' i hi
  · intro hg
    let S : Set (s → ℤ) := {u | ∀ i,
      (∀ a ∈ V.val, i ∈ F.commonRays c a) →
        0 ≤ dotProduct (u - a.q c) (F.basis c i)}
    have hmem : g ∈ AddMonoidAlgebra.supported R R S := hg
    have hle : AddMonoidAlgebra.supported R R S ≤
        LinearMap.range (F.supportTwistedInterMap a V c) := by
      rw [AddMonoidAlgebra.supported_eq_span_single]
      apply Submodule.span_le.mpr
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨laurentMonomial
        (fun i => algebraMap (MvPolynomial s R)
          (Localization.Away (F.maximalInterElement V c)) (X i))
        (fun i => dotProduct (u - a.q c)
          (F.basis c i)), ?_⟩
      change AddMonoidAlgebra.single _ 1 * F.lineIntersectionToLaurent V c _ = _
      rw [F.sections_maximalInterToLaurent_laurentMonomial V c _ hu,
        AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1
      abel
    exact hle hmem

lemma mem_supportTwistedInterMap_range_iff (I : NonemptySet F.Cone)
    (c : F.Cone) (hc : c ∈ I.val) (g : AddMonoidAlgebra R (s → ℤ)) :
    g ∈ LinearMap.range (F.supportTwistedInterMap a I c) ↔ g ∈ F.Numerators a I := by
  rw [F.mem_supportTwistedInterMap_range_coordinates a, F.mem_Numerators a]
  exact forall₂_congr fun u _ => (F.mem_allowed_support_iff a I c hc u).symm

lemma supportTwistedInterMap_injective (I : NonemptySet F.Cone) (c : F.Cone) :
    Function.Injective (F.supportTwistedInterMap a I c) := by
  intro x y h
  apply F.lineIntersectionToLaurent_injective I c
  exact (CHK.latticeUnit R (a.q c)).isUnit.mul_left_cancel h

/-- Every allowed numerator has a unique coefficient in each participating chart. -/
def supportNumeratorEquiv (I : NonemptySet F.Cone) (c : F.Cone) (hc : c ∈ I.val) :
    Localization.Away (F.maximalInterElement I c) ≃ₗ[R] F.Numerators a I :=
  LinearEquiv.ofBijective
    ((F.supportTwistedInterMap a I c).codRestrict _ (fun x =>
      (F.mem_supportTwistedInterMap_range_iff a I c hc _).mp ⟨x, rfl⟩))
    ⟨fun x y h => F.supportTwistedInterMap_injective a I c (congrArg Subtype.val h),
      fun g => by
        obtain ⟨b, hb⟩ := (F.mem_supportTwistedInterMap_range_iff a I c hc g).mpr g.property
        exact ⟨b, Subtype.ext hb⟩⟩

@[simp]
lemma supportNumeratorEquiv_apply (I : NonemptySet F.Cone) (c : F.Cone) (hc : c ∈ I.val)
    (b : Localization.Away (F.maximalInterElement I c)) :
    (F.supportNumeratorEquiv a I c hc b).val = F.supportTwistedInterMap a I c b := rfl

section Newton
variable [IsDomain R]

lemma lineIntersectionToLaurent_eq_existing (I : NonemptySet F.Cone) (c : F.Cone) :
    F.lineIntersectionToLaurent I c = F.maximalInterToLaurent I c := by
  apply IsLocalization.algHom_ext (Submonoid.powers (F.maximalInterElement I c))
  apply AlgHom.ext
  intro p
  exact (F.sections_maximalInterToLaurent_algebraMap I c p).trans
    (F.maximalInterToLaurent_algebraMap I c p).symm

lemma supportTwistedInterMap_newton (m : ℕ) (I : NonemptySet F.Cone) (c : F.Cone) :
    F.supportTwistedInterMap (F.newtonSupportData m) I c = F.twistedInterMap m I c := by
  simp only [supportTwistedInterMap, twistedInterMap,
    F.lineIntersectionToLaurent_eq_existing, newtonSupportData]

variable [LinearOrder F.Cone]

lemma Numerators_newton (m : ℕ) (I : NonemptySet F.Cone) :
    F.Numerators (F.newtonSupportData m) I = F.maximalNumeratorSections m I := by
  ext g
  rw [maximalNumeratorSections, ← F.supportTwistedInterMap_newton]
  exact (F.mem_supportTwistedInterMap_range_iff _ I _ (Finset.min'_mem _ _) g).symm

end Newton

set_option backward.isDefEq.respectTransparency false in
lemma lineCoefficientProjection_isIso_app (I : NonemptySet F.Cone)
    (c : F.Cone) (hc : c ∈ I.val) :
    IsIso ((F.lineCoefficientProjection a c).app (F.toricIntersectionOpen I)) := by
  let j := F.schemeGlueData.ι c
  let W := F.toricIntersectionOpen I
  let U := j ⁻¹ᵁ W
  have he : j ''ᵁ U = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact inf_eq_right.mpr (F.toricIntersectionOpen_le I c hc)
  have hmap : IsIso ((Scheme.Modules.restrictFunctor j).map
      (F.lineCoefficientProjection a c)) := by
    have ht : IsIso (F.lineChartCoefficientMap a c) :=
      (F.lineChartTrivialization a c).isIso_hom
    change IsIso ((Scheme.Modules.restrictFunctor j).map
        (F.lineCoefficientProjection a c) ≫
      (Scheme.Modules.restrictAdjunction j).counit.app _) at ht
    exact (isIso_comp_right_iff _ _).mp ht
  have hx := Scheme.Modules.Hom.isIso_iff_isIso_app.mp hmap U
  change IsIso ((F.lineCoefficientProjection a c).app (j ''ᵁ U)) at hx
  rwa [he] at hx

set_option backward.isDefEq.respectTransparency false in
/-- The chart coefficient ring on an intersection is its prescribed localization. -/
def lineCoefficientRingIso (I : NonemptySet F.Cone) (c : F.Cone) :
    (F.schemeGlueData.U c).presheaf.obj (op
      (F.schemeGlueData.ι c ⁻¹ᵁ F.toricIntersectionOpen I)) ≅
        CommRingCat.of (Localization.Away (F.maximalInterElement I c)) := by
  let k := F.toricIntersectionChartMap I c
  let V := F.schemeGlueData.ι c ⁻¹ᵁ F.toricIntersectionOpen I
  have hV : V = k.opensRange := by
    exact (F.chart_preimage_toricIntersection I c).trans
      (Scheme.Hom.opensRange_localizationAway
        (R := CommRingCat.of (MvPolynomial s R)) (F.maximalInterElement I c)).symm
  have hk : IsIso (k.app V) := k.isIso_app V (le_of_eq hV)
  have he : k ⁻¹ᵁ V = ⊤ := by
    rw [hV, Scheme.Hom.preimage_opensRange]
  exact asIso (k.app V) ≪≫
    (Spec (CommRingCat.of (Localization.Away (F.maximalInterElement I c)))).presheaf.mapIso
      (eqToIso he).op.symm ≪≫
    Scheme.ΓSpecIso (CommRingCat.of (Localization.Away (F.maximalInterElement I c)))

set_option backward.isDefEq.respectTransparency false in
/-- A section determines its unique coefficient in a participating chart. -/
def lineSectionCoefficientAddEquiv (I : NonemptySet F.Cone)
    (c : F.Cone) (hc : c ∈ I.val) :
    Γ(F.lineSheaf a, F.toricIntersectionOpen I) ≃+
      Localization.Away (F.maximalInterElement I c) := by
  have := F.lineCoefficientProjection_isIso_app a I c hc
  exact AddEquiv.ofBijective
    (((F.lineCoefficientRingIso I c).hom.hom.toAddMonoidHom).comp
      ((F.lineCoefficientProjection a c).app (F.toricIntersectionOpen I)).hom)
    ((ConcreteCategory.bijective_of_isIso (F.lineCoefficientRingIso I c).hom).comp
      (ConcreteCategory.bijective_of_isIso
        ((F.lineCoefficientProjection a c).app (F.toricIntersectionOpen I))))

@[simp]
lemma lineSectionCoefficientAddEquiv_apply (I : NonemptySet F.Cone)
    (c : F.Cone) (hc : c ∈ I.val) (z : Γ(F.lineSheaf a, F.toricIntersectionOpen I)) :
    F.lineSectionCoefficientAddEquiv a I c hc z =
      (F.lineCoefficientRingIso I c).hom.hom
        ((F.lineCoefficientProjection a c).app (F.toricIntersectionOpen I) z) := rfl

lemma lineIntersectionChartMap_preimage (I : NonemptySet F.Cone) (c : F.Cone) :
    F.toricIntersectionChartMap I c ⁻¹ᵁ
      (F.schemeGlueData.ι c ⁻¹ᵁ F.toricIntersectionOpen I) = ⊤ := by
  have hV : F.schemeGlueData.ι c ⁻¹ᵁ F.toricIntersectionOpen I =
      (F.toricIntersectionChartMap I c).opensRange :=
    (F.chart_preimage_toricIntersection I c).trans
      (Scheme.Hom.opensRange_localizationAway
        (R := CommRingCat.of (MvPolynomial s R)) (F.maximalInterElement I c)).symm
  rw [hV, Scheme.Hom.preimage_opensRange]

set_option backward.isDefEq.respectTransparency false in
lemma lineCoefficientRingIso_hom (I : NonemptySet F.Cone) (c : F.Cone) :
    (F.lineCoefficientRingIso I c).hom =
      (F.toricIntersectionChartMap I c).appLE
        (F.schemeGlueData.ι c ⁻¹ᵁ F.toricIntersectionOpen I) ⊤
        (le_of_eq (F.lineIntersectionChartMap_preimage I c).symm) ≫
      (Scheme.ΓSpecIso (CommRingCat.of
        (Localization.Away (F.maximalInterElement I c)))).hom := rfl

set_option backward.isDefEq.respectTransparency false in
lemma lineIntersectionMap_schemeBase (I : NonemptySet F.Cone) (c : F.Cone) :
    F.toricIntersectionChartMap I c ≫ F.schemeGlueData.ι c ≫ F.schemeBase =
      Spec.map (CommRingCat.ofHom (algebraMap R
        (Localization.Away (F.maximalInterElement I c)))) := by
  rw [F.chart_schemeBase]
  change Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial s R) _)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial s R))) = _
  rw [← Spec.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma lineCoefficientRingIso_scalar_map (I : NonemptySet F.Cone) (c : F.Cone) :
    (CommRingCat.ofHom (GeometricCohomology.baseScalarMap F.schemeBase)) ≫
      F.schemeGlueData.glued.presheaf.map
        (homOfLE (show F.toricIntersectionOpen I ≤ ⊤ from le_top)).op ≫
      (F.schemeGlueData.ι c).app (F.toricIntersectionOpen I) ≫
      (F.lineCoefficientRingIso I c).hom =
        CommRingCat.ofHom (algebraMap R (Localization.Away (F.maximalInterElement I c))) := by
  let W := F.toricIntersectionOpen I
  let k := F.toricIntersectionChartMap I c
  let j := F.schemeGlueData.ι c
  let L := CommRingCat.of (Localization.Away (F.maximalInterElement I c))
  rw [F.lineCoefficientRingIso_hom]
  change (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ F.schemeBase.appTop ≫
    F.schemeGlueData.glued.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ≫
    j.app W ≫ k.appLE (j ⁻¹ᵁ W) ⊤ _ ≫ (Scheme.ΓSpecIso L).hom = _
  rw [← Category.assoc (j.app W), ← Scheme.Hom.comp_appLE]
  rw [Scheme.Hom.map_appLE_assoc]
  have ht : (k ≫ j).appLE ⊤ ⊤ (by simp) = (k ≫ j).appTop := by
    simp [Scheme.Hom.appLE]
  rw [ht]
  change (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
    (k ≫ j ≫ F.schemeBase).appTop ≫ (Scheme.ΓSpecIso L).hom = _
  rw [F.lineIntersectionMap_schemeBase, Scheme.ΓSpecIso_naturality]
  exact (Scheme.ΓSpecIso (CommRingCat.of R)).inv_hom_id_assoc _

set_option backward.isDefEq.respectTransparency false in
lemma lineCoefficientRingIso_scalar (I : NonemptySet F.Cone) (c : F.Cone) (r : R) :
    (F.lineCoefficientRingIso I c).hom.hom
      ((F.schemeGlueData.ι c).app (F.toricIntersectionOpen I)
        (F.schemeGlueData.glued.presheaf.map
          (homOfLE (show F.toricIntersectionOpen I ≤ ⊤ from le_top)).op
            (GeometricCohomology.baseScalarMap F.schemeBase r))) =
      algebraMap R (Localization.Away (F.maximalInterElement I c)) r :=
by
  have he := congrArg (fun φ : CommRingCat.of R ⟶
    CommRingCat.of (Localization.Away (F.maximalInterElement I c)) => φ.hom)
      (F.lineCoefficientRingIso_scalar_map I c)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at he
  exact congrArg (fun φ => φ r) he

set_option backward.isDefEq.respectTransparency false in
/-- The actual section coefficient, with scalars restricted along the structural map. -/
def lineSectionCoefficient (I : NonemptySet F.Cone) (c : F.Cone) (hc : c ∈ I.val) :
    GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) (F.toricIntersectionOpen I) →ₗ[R]
      Localization.Away (F.maximalInterElement I c) where
  toFun := F.lineSectionCoefficientAddEquiv a I c hc
  map_add' := (F.lineSectionCoefficientAddEquiv a I c hc).map_add
  map_smul' r z := by
    rw [RingHom.id_apply, F.lineSectionCoefficientAddEquiv_apply,
      GeometricCohomology.baseLinear_smul, Scheme.Modules.Hom.app_smul]
    change (F.lineCoefficientRingIso I c).hom.hom
        (((F.schemeGlueData.ι c).app (F.toricIntersectionOpen I)).hom
          (F.schemeGlueData.glued.presheaf.map
            (homOfLE (show F.toricIntersectionOpen I ≤ ⊤ from le_top)).op
              (GeometricCohomology.baseScalarMap F.schemeBase r)) *
          (show Γ(F.schemeGlueData.U c, F.schemeGlueData.ι c ⁻¹ᵁ F.toricIntersectionOpen I) from
            (F.lineCoefficientProjection a c).app (F.toricIntersectionOpen I) z)) = _
    rw [map_mul, F.lineCoefficientRingIso_scalar, Algebra.smul_def]
    rfl

/-- The coefficient map and its inverse are linear over the original base ring. -/
def lineSectionCoefficientEquiv (I : NonemptySet F.Cone) (c : F.Cone) (hc : c ∈ I.val) :
    GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) (F.toricIntersectionOpen I) ≃ₗ[R]
      Localization.Away (F.maximalInterElement I c) :=
  LinearEquiv.ofBijective (F.lineSectionCoefficient a I c hc)
    (F.lineSectionCoefficientAddEquiv a I c hc).bijective

/-- A section in a chosen chart frame gives its Laurent numerator. -/
def toricSectionEquivAt (I : NonemptySet F.Cone) (c : F.Cone) (hc : c ∈ I.val) :
    GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) (F.toricIntersectionOpen I) ≃ₗ[R]
      F.Numerators a I :=
  (F.lineSectionCoefficientEquiv a I c hc).trans (F.supportNumeratorEquiv a I c hc)

lemma toricSectionEquivAt_apply (I : NonemptySet F.Cone) (c : F.Cone) (hc : c ∈ I.val)
    (z : GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) (F.toricIntersectionOpen I)) :
    (F.toricSectionEquivAt a I c hc z).val =
      AddMonoidAlgebra.single (a.q c) 1 *
        F.lineIntersectionToLaurent I c (F.lineSectionCoefficient a I c hc z) := rfl

/-- The section map uses a participating chart to express the numerator. -/
def toricSectionMap (I : NonemptySet F.Cone) :
    GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) (F.toricIntersectionOpen I) →ₗ[R]
      F.Numerators a I :=
  (F.toricSectionEquivAt a I I.property.choose I.property.choose_spec).toLinearMap

lemma toricSectionMap_bijective (I : NonemptySet F.Cone) :
    Function.Bijective (F.toricSectionMap a I) :=
  (F.toricSectionEquivAt a I I.property.choose I.property.choose_spec).bijective

private lemma sections_dotProduct_dualCharacter_apply (c : F.Cone) (i : s) (w : s → ℤ) :
    dotProduct (F.dualCharacter c i) w = (F.basis c).repr w i := by
  rw [F.sections_dualCharacter_eq_dualBasis]
  have h := congrArg (fun l : Module.Dual ℤ (s → ℤ) => l w)
    ((dotProductEquiv ℤ s).apply_symm_apply ((F.basis c).dualBasis i))
  change dotProduct ((dotProductEquiv ℤ s).symm ((F.basis c).dualBasis i)) w = _ at h
  simpa only [Module.Basis.dualBasis_apply, LocalAlgebraHelpers.dualBasis,
    Module.Basis.map_apply] using h


private lemma sections_transitionExponent_dualCharacter_sum (c d : F.Cone) (j : s) :
    (∑ i, F.transitionExponent d c i j • F.dualCharacter d i) = F.dualCharacter c j := by
  simpa only [transitionExponent, F.sections_dotProduct_dualCharacter_apply] using
    F.sections_sum_dotProduct_dualCharacter d (F.dualCharacter c j)

lemma lineIntersectionToLaurent_restriction {I J : NonemptySet F.Cone}
    (h : I.val ⊆ J.val) (c d : F.Cone) (hc : c ∈ I.val) :
    (F.lineIntersectionToLaurent J d).comp (F.toricIntersectionRingMap h c d hc) =
      F.lineIntersectionToLaurent I c := by
  apply IsLocalization.algHom_ext (Submonoid.powers (F.maximalInterElement I c))
  apply MvPolynomial.algHom_ext
  intro i
  change F.lineIntersectionToLaurent J d
    (F.toricIntersectionRingMap h c d hc (algebraMap (MvPolynomial s R) _ (X i))) =
    F.lineIntersectionToLaurent I c (algebraMap (MvPolynomial s R) _ (X i))
  rw [F.toricIntersectionRingMap_X]
  rw [show F.lineIntersectionToLaurent J d
      (F.transitionPoint d c
        (fun j => algebraMap (MvPolynomial s R)
          (Localization.Away (F.maximalInterElement J d)) (X j)) i) =
      F.transitionPoint d c
        (fun j => F.lineIntersectionToLaurent J d
          (algebraMap (MvPolynomial s R)
            (Localization.Away (F.maximalInterElement J d)) (X j))) i from
    F.map_transitionPoint (F.lineIntersectionToLaurent J d).toRingHom d c _
      (fun j hj => F.sections_maximalInter_unit_coordinate J d j ⟨c, h hc, hj⟩) i]
  simp only [F.sections_maximalInterToLaurent_algebraMap, F.sections_chartToLaurent_X,
    transitionPoint, LocalAlgebraHelpers.laurentMonomial_single,
    F.sections_transitionExponent_dualCharacter_sum]

/-- The character converting the restricted coefficient from frame `c` to frame `d`. -/
def lineIntersectionCharacter (J : NonemptySet F.Cone) (c d : F.Cone) :
    Localization.Away (F.maximalInterElement J d) :=
  laurentMonomial
    (fun i => algebraMap (MvPolynomial s R)
      (Localization.Away (F.maximalInterElement J d)) (X i))
    (fun i => dotProduct (a.q c - a.q d) (F.basis d i))

lemma lineIntersectionToLaurent_character (J : NonemptySet F.Cone) (c d : F.Cone)
    (hc : c ∈ J.val) :
    F.lineIntersectionToLaurent J d (F.lineIntersectionCharacter a J c d) =
      AddMonoidAlgebra.single (a.q c - a.q d) 1 := by
  apply F.sections_maximalInterToLaurent_laurentMonomial J d
  intro i hi
  exact le_of_eq (F.support_common_ray a d c i (hi c hc)).symm

/-- Restriction of coefficients includes the change of local frame. -/
def lineCoefficientRestriction {I J : NonemptySet F.Cone}
    (h : I.val ⊆ J.val) (c d : F.Cone) (hc : c ∈ I.val) :
    Localization.Away (F.maximalInterElement I c) →ₗ[R]
      Localization.Away (F.maximalInterElement J d) :=
  (LinearMap.mulLeft R (F.lineIntersectionCharacter a J c d)).comp
    (F.toricIntersectionRingMap h c d hc).toLinearMap

lemma supportTwistedInterMap_restriction {I J : NonemptySet F.Cone}
    (h : I.val ⊆ J.val) (c d : F.Cone) (hc : c ∈ I.val)
    (b : Localization.Away (F.maximalInterElement I c)) :
    F.supportTwistedInterMap a J d (F.lineCoefficientRestriction a h c d hc b) =
      F.supportTwistedInterMap a I c b := by
  change AddMonoidAlgebra.single (a.q d) 1 * F.lineIntersectionToLaurent J d
    (F.lineIntersectionCharacter a J c d * F.toricIntersectionRingMap h c d hc b) = _
  rw [map_mul, F.lineIntersectionToLaurent_character a J c d (h hc), ← mul_assoc,
    AddMonoidAlgebra.single_mul_single, one_mul]
  rw [add_sub_cancel]
  have he := congrArg (fun φ => φ b) (F.lineIntersectionToLaurent_restriction h c d hc)
  exact congrArg (fun t => AddMonoidAlgebra.single (a.q c) 1 * t) he

private lemma sections_intersection_overlap_unit (I : NonemptySet F.Cone)
    (c d : F.Cone) (hd : d ∈ I.val) :
    IsUnit (algebraMap (MvPolynomial s R)
      (Localization.Away (F.maximalInterElement I c)) (F.overlapElement c d)) := by
  classical
  exact IsLocalization.Away.isUnit_of_dvd (F.maximalInterElement I c)
    (Finset.dvd_prod_of_mem _ hd)

private def sections_overlapHom (I : NonemptySet F.Cone)
    (c d : F.Cone) (hd : d ∈ I.val) :
    Localization.Away (F.overlapElement c d) →ₐ[R]
      Localization.Away (F.maximalInterElement I c) :=
  IsLocalization.Away.liftAlgHom _ (f := IsScalarTower.toAlgHom R _ _)
    (F.sections_intersection_overlap_unit I c d hd)

private lemma sections_overlapHom_algebraMap (I : NonemptySet F.Cone)
    (c d : F.Cone) (hd : d ∈ I.val) (p : MvPolynomial s R) :
    F.sections_overlapHom I c d hd (algebraMap _ _ p) = algebraMap _ _ p :=
  IsLocalization.Away.lift_eq _ (F.sections_intersection_overlap_unit I c d hd) p

private def sections_overlapMap (I : NonemptySet F.Cone)
    (c d : F.Cone) (hd : d ∈ I.val) :
    Spec (CommRingCat.of (Localization.Away (F.maximalInterElement I c))) ⟶
      F.schemeGlueData.V (c, d) :=
  Spec.map (CommRingCat.ofHom (F.sections_overlapHom I c d hd).toRingHom)

set_option backward.isDefEq.respectTransparency false in
private lemma sections_overlapMap_left (I : NonemptySet F.Cone)
    (c d : F.Cone) (hd : d ∈ I.val) :
    F.sections_overlapMap I c d hd ≫ F.schemeGlueData.f c d =
      F.toricIntersectionChartMap I c := by
  change Spec.map (CommRingCat.ofHom (F.sections_overlapHom I c d hd).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap _ _)) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact F.sections_overlapHom_algebraMap I c d hd

set_option backward.isDefEq.respectTransparency false in
private lemma sections_overlapMap_right (I : NonemptySet F.Cone)
    (c d : F.Cone) (hc : c ∈ I.val) (_hd : d ∈ I.val) :
    F.sections_overlapMap I d c hc ≫ F.schemeGlueData.t d c ≫ F.schemeGlueData.f c d =
      Spec.map (CommRingCat.ofHom
        (F.toricIntersectionRingMap (I := I) (J := I) (fun _ h => h) c d hc).toRingHom) ≫
          F.toricIntersectionChartMap I c := by
  rw [← cancel_mono (F.schemeGlueData.ι c)]
  rw [Category.assoc, Category.assoc, F.schemeGlueData.glue_condition,
    ← Category.assoc, F.sections_overlapMap_left]
  exact (F.toricIntersectionRingMap_inclusion (fun _ h => h) c d hc).symm

private lemma sections_overlapHom_character (I : NonemptySet F.Cone)
    (c d : F.Cone) (hc : c ∈ I.val) :
    F.sections_overlapHom I d c hc (F.lineOverlapCharacter a d c) =
      F.lineIntersectionCharacter a I c d := by
  change (F.sections_overlapHom I d c hc).toRingHom
    (F.supportCharacter a d c (F.overlapPoint d c)) = _
  rw [F.map_supportCharacter a _ d c _ (F.isUnit_overlapPoint d c)]
  change laurentMonomial _ _ = laurentMonomial _ _
  congr 1
  funext i
  exact F.sections_overlapHom_algebraMap I d c hc (X i)

set_option backward.isDefEq.respectTransparency false in
private lemma sections_overlap_preimage (I : NonemptySet F.Cone)
    (c d : F.Cone) (hc : c ∈ I.val) :
    ⊤ ≤ F.sections_overlapMap I d c hc ⁻¹ᵁ
      (F.lineOverlapMap d c ⁻¹ᵁ F.toricIntersectionOpen I) := by
  change ⊤ ≤ (F.sections_overlapMap I d c hc ≫
    F.schemeGlueData.f d c ≫ F.schemeGlueData.ι d) ⁻¹ᵁ F.toricIntersectionOpen I
  rw [← Category.assoc, F.sections_overlapMap_left]
  exact le_of_eq (F.lineIntersectionChartMap_preimage I d).symm

set_option backward.isDefEq.respectTransparency false in
private lemma sections_pull_left (I : NonemptySet F.Cone)
    (c d : F.Cone) (hc : c ∈ I.val) :
    (F.schemeGlueData.f d c).app (F.schemeGlueData.ι d ⁻¹ᵁ F.toricIntersectionOpen I) ≫
      (F.sections_overlapMap I d c hc).appLE
        (F.lineOverlapMap d c ⁻¹ᵁ F.toricIntersectionOpen I) ⊤
        (F.sections_overlap_preimage I c d hc) ≫
      (Scheme.ΓSpecIso (CommRingCat.of
        (Localization.Away (F.maximalInterElement I d)))).hom =
      (F.lineCoefficientRingIso I d).hom := by
  change (F.schemeGlueData.f d c).app
    (F.schemeGlueData.ι d ⁻¹ᵁ F.toricIntersectionOpen I) ≫
    (F.sections_overlapMap I d c hc).appLE
      (F.schemeGlueData.f d c ⁻¹ᵁ
        (F.schemeGlueData.ι d ⁻¹ᵁ F.toricIntersectionOpen I)) ⊤ _ ≫ _ = _
  rw [← Scheme.Hom.comp_appLE_assoc]
  simp only [F.sections_overlapMap_left]
  rw [F.lineCoefficientRingIso_hom]

set_option backward.isDefEq.respectTransparency false in
private lemma sections_pull_right (I : NonemptySet F.Cone)
    (c d : F.Cone) (hc : c ∈ I.val) (hd : d ∈ I.val)
    (h : F.lineOverlapMap d c ⁻¹ᵁ F.toricIntersectionOpen I ≤
      (F.schemeGlueData.t d c ≫ F.schemeGlueData.f c d) ⁻¹ᵁ
        (F.schemeGlueData.ι c ⁻¹ᵁ F.toricIntersectionOpen I)) :
    (F.schemeGlueData.t d c ≫ F.schemeGlueData.f c d).appLE
      (F.schemeGlueData.ι c ⁻¹ᵁ F.toricIntersectionOpen I)
      (F.lineOverlapMap d c ⁻¹ᵁ F.toricIntersectionOpen I) h ≫
      (F.sections_overlapMap I d c hc).appLE
        (F.lineOverlapMap d c ⁻¹ᵁ F.toricIntersectionOpen I) ⊤
        (F.sections_overlap_preimage I c d hc) ≫
      (Scheme.ΓSpecIso (CommRingCat.of
        (Localization.Away (F.maximalInterElement I d)))).hom =
      (F.lineCoefficientRingIso I c).hom ≫ CommRingCat.ofHom
        (F.toricIntersectionRingMap (I := I) (J := I) (fun _ h => h) c d hc).toRingHom := by
  let φ := CommRingCat.ofHom
    (F.toricIntersectionRingMap (I := I) (J := I) (fun _ h => h) c d hc).toRingHom
  let k := F.toricIntersectionChartMap I c
  rw [Scheme.Hom.appLE_comp_appLE_assoc]
  simp only [F.sections_overlapMap_right I c d hc hd]
  rw [F.lineCoefficientRingIso_hom]
  have hp : ⊤ ≤ (Spec.map φ ≫ k) ⁻¹ᵁ
      (F.schemeGlueData.ι c ⁻¹ᵁ F.toricIntersectionOpen I) := by
    rw [Scheme.Hom.comp_preimage, F.lineIntersectionChartMap_preimage]
    simp
  change (Spec.map φ ≫ k).appLE
    (F.schemeGlueData.ι c ⁻¹ᵁ F.toricIntersectionOpen I) ⊤ hp ≫ _ =
      (k.appLE (F.schemeGlueData.ι c ⁻¹ᵁ F.toricIntersectionOpen I) ⊤ _ ≫
        (Scheme.ΓSpecIso _).hom) ≫ φ
  rw [Category.assoc, ← Scheme.ΓSpecIso_naturality φ]
  have ht : (Spec.map φ).appLE ⊤ ⊤ (by simp) = (Spec.map φ).appTop := by
    simp [Scheme.Hom.appLE]
  rw [← Category.assoc, ← ht, Scheme.Hom.appLE_comp_appLE]

set_option backward.isDefEq.respectTransparency false in
private lemma sections_pull_character_map (I : NonemptySet F.Cone)
    (c d : F.Cone) (hc : c ∈ I.val) :
    (F.schemeGlueData.V (d, c)).presheaf.map
      (homOfLE (show F.lineOverlapMap d c ⁻¹ᵁ F.toricIntersectionOpen I ≤ ⊤ from le_top)).op ≫
      (F.sections_overlapMap I d c hc).appLE
        (F.lineOverlapMap d c ⁻¹ᵁ F.toricIntersectionOpen I) ⊤
        (F.sections_overlap_preimage I c d hc) ≫
      (Scheme.ΓSpecIso (CommRingCat.of
        (Localization.Away (F.maximalInterElement I d)))).hom =
      (Scheme.ΓSpecIso (CommRingCat.of
        (Localization.Away (F.overlapElement d c)))).hom ≫
          CommRingCat.ofHom (F.sections_overlapHom I d c hc).toRingHom := by
  rw [Scheme.Hom.map_appLE_assoc]
  have ht : (F.sections_overlapMap I d c hc).appLE ⊤ ⊤ (by simp) =
      (F.sections_overlapMap I d c hc).appTop := by
    simp [Scheme.Hom.appLE]
  rw [ht]
  exact Scheme.ΓSpecIso_naturality _

set_option backward.isDefEq.respectTransparency false in
lemma lineSectionCoefficient_transition (I : NonemptySet F.Cone)
    (c d : F.Cone) (hc : c ∈ I.val) (hd : d ∈ I.val)
    (z : GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) (F.toricIntersectionOpen I)) :
    F.lineSectionCoefficient a I d hd z = F.lineCoefficientRestriction a
      (I := I) (J := I) (fun _ h => h) c d hc (F.lineSectionCoefficient a I c hc z) := by
  let W := F.toricIntersectionOpen I
  let U := F.lineOverlapMap d c ⁻¹ᵁ W
  let g := F.sections_overlapMap I d c hc
  let B := CommRingCat.of (Localization.Away (F.maximalInterElement I d))
  let O := CommRingCat.of (Localization.Away (F.overlapElement d c))
  let pull := (Scheme.ΓSpecIso B).hom.hom.comp
    (g.appLE U ⊤ (F.sections_overlap_preimage I c d hc)).hom
  have hleft (b : Γ(F.schemeGlueData.U d, F.schemeGlueData.ι d ⁻¹ᵁ W)) :
      pull ((F.schemeGlueData.f d c).app (F.schemeGlueData.ι d ⁻¹ᵁ W) b) =
        (F.lineCoefficientRingIso I d).hom.hom b :=
    ConcreteCategory.congr_hom (F.sections_pull_left I c d hc) b
  have hright (h : U ≤ (F.schemeGlueData.t d c ≫ F.schemeGlueData.f c d) ⁻¹ᵁ
      (F.schemeGlueData.ι c ⁻¹ᵁ W))
      (b : Γ(F.schemeGlueData.U c, F.schemeGlueData.ι c ⁻¹ᵁ W)) :
      pull ((F.schemeGlueData.t d c ≫ F.schemeGlueData.f c d).appLE
        (F.schemeGlueData.ι c ⁻¹ᵁ W) U h b) =
        F.toricIntersectionRingMap (I := I) (J := I) (fun _ h => h) c d hc
          ((F.lineCoefficientRingIso I c).hom.hom b) :=
    ConcreteCategory.congr_hom (F.sections_pull_right I c d hc hd h) b
  have hchar : pull ((F.schemeGlueData.V (d, c)).presheaf.map
      (homOfLE (show U ≤ ⊤ from le_top)).op
        ((Scheme.ΓSpecIso O).inv.hom (F.lineOverlapCharacter a d c))) =
      F.lineIntersectionCharacter a I c d := by
    have he := ConcreteCategory.congr_hom (F.sections_pull_character_map I c d hc)
      ((Scheme.ΓSpecIso O).inv.hom (F.lineOverlapCharacter a d c))
    change pull _ = F.sections_overlapHom I d c hc
      ((Scheme.ΓSpecIso O).hom.hom
        ((Scheme.ΓSpecIso O).inv.hom (F.lineOverlapCharacter a d c))) at he
    have hz := ConcreteCategory.congr_hom (Scheme.ΓSpecIso O).inv_hom_id
      (F.lineOverlapCharacter a d c)
    change (Scheme.ΓSpecIso O).hom.hom
      ((Scheme.ΓSpecIso O).inv.hom (F.lineOverlapCharacter a d c)) =
        F.lineOverlapCharacter a d c at hz
    rw [hz, F.sections_overlapHom_character] at he
    exact he
  have he := congrArg pull (F.lineChartTrivialization_transition_apply a d c W z)
  rw [map_mul, hleft, hchar, hright] at he
  exact he

lemma toricSectionEquivAt_anchor_independent (I : NonemptySet F.Cone)
    (c d : F.Cone) (hc : c ∈ I.val) (hd : d ∈ I.val) :
    (F.toricSectionEquivAt a I c hc).toLinearMap =
      (F.toricSectionEquivAt a I d hd).toLinearMap := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change F.supportTwistedInterMap a I c (F.lineSectionCoefficient a I c hc z) =
    F.supportTwistedInterMap a I d (F.lineSectionCoefficient a I d hd z)
  rw [F.lineSectionCoefficient_transition a I c d hc hd]
  exact (F.supportTwistedInterMap_restriction a (fun _ h => h) c d hc _).symm

lemma toricSectionMap_eq_anchor (I : NonemptySet F.Cone)
    (c : F.Cone) (hc : c ∈ I.val) :
    F.toricSectionMap a I = (F.toricSectionEquivAt a I c hc).toLinearMap :=
  F.toricSectionEquivAt_anchor_independent a I _ c I.property.choose_spec hc

/-- Restriction of actual base-ring-linear sections to a smaller open intersection. -/
def toricSectionRestriction {I J : NonemptySet F.Cone} (h : I.val ⊆ J.val) :
    GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) (F.toricIntersectionOpen I) →ₗ[R]
      GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) (F.toricIntersectionOpen J) :=
  (((GeometricCohomology.baseLinear F.schemeBase).obj (F.lineSheaf a)).obj.map
    (homOfLE (F.toricIntersectionOpen_antitone h)).op).hom

set_option backward.isDefEq.respectTransparency false in
private lemma sections_ringIso_restriction {I J : NonemptySet F.Cone}
    (h : I.val ⊆ J.val) (c : F.Cone) (hc : c ∈ I.val) :
    (F.schemeGlueData.U c).presheaf.map
      (homOfLE (((TopologicalSpace.Opens.map (F.schemeGlueData.ι c).base).map
        (homOfLE (F.toricIntersectionOpen_antitone h))).le)).op ≫
      (F.lineCoefficientRingIso J c).hom =
      (F.lineCoefficientRingIso I c).hom ≫
        CommRingCat.ofHom (F.toricIntersectionRingMap h c c hc).toRingHom := by
  let φ := CommRingCat.ofHom (F.toricIntersectionRingMap h c c hc).toRingHom
  let k := F.toricIntersectionChartMap I c
  let V := F.schemeGlueData.ι c ⁻¹ᵁ F.toricIntersectionOpen I
  have hgeom : Spec.map φ ≫ k = F.toricIntersectionChartMap J c := by
    rw [← cancel_mono (F.schemeGlueData.ι c), Category.assoc]
    exact F.toricIntersectionRingMap_inclusion h c c hc
  rw [F.lineCoefficientRingIso_hom, Scheme.Hom.map_appLE_assoc,
    F.lineCoefficientRingIso_hom]
  have hp : ⊤ ≤ (Spec.map φ ≫ k) ⁻¹ᵁ V := by
    rw [Scheme.Hom.comp_preimage, F.lineIntersectionChartMap_preimage]
    simp
  have hq : (Spec.map φ ≫ k).appLE V ⊤ hp ≫ (Scheme.ΓSpecIso _).hom =
      (k.appLE V ⊤ (le_of_eq (F.lineIntersectionChartMap_preimage I c).symm) ≫
        (Scheme.ΓSpecIso _).hom) ≫ φ := by
    rw [Category.assoc, ← Scheme.ΓSpecIso_naturality φ]
    have ht : (Spec.map φ).appLE ⊤ ⊤ (by simp) = (Spec.map φ).appTop := by
      simp [Scheme.Hom.appLE]
    rw [← Category.assoc, ← ht, Scheme.Hom.appLE_comp_appLE]
  simp only [hgeom] at hq
  exact hq

set_option backward.isDefEq.respectTransparency false in
lemma lineSectionCoefficient_restriction {I J : NonemptySet F.Cone}
    (h : I.val ⊆ J.val) (c : F.Cone) (hc : c ∈ I.val)
    (z : GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) (F.toricIntersectionOpen I)) :
    F.lineSectionCoefficient a J c (h hc) (F.toricSectionRestriction a h z) =
      F.toricIntersectionRingMap h c c hc (F.lineSectionCoefficient a I c hc z) := by
  let i := homOfLE (F.toricIntersectionOpen_antitone h)
  have hn := ConcreteCategory.congr_hom
    ((F.lineCoefficientProjection a c).mapPresheaf.naturality i.op) z
  have hr := ConcreteCategory.congr_hom (F.sections_ringIso_restriction h c hc)
    ((F.lineCoefficientProjection a c).app (F.toricIntersectionOpen I) z)
  change (F.lineCoefficientProjection a c).app (F.toricIntersectionOpen J)
      ((F.lineSheaf a).presheaf.map i.op z) = _ at hn
  change (F.lineCoefficientRingIso J c).hom.hom
      ((F.lineCoefficientProjection a c).app (F.toricIntersectionOpen J)
        ((F.lineSheaf a).presheaf.map i.op z)) = _
  rw [hn]
  exact hr

lemma toricSectionMap_restriction {I J : NonemptySet F.Cone} (h : I.val ⊆ J.val) :
    (F.toricSectionMap a J).comp (F.toricSectionRestriction a h) =
      (F.numeratorRestriction a h).comp (F.toricSectionMap a I) := by
  obtain ⟨c, hc⟩ := I.property
  rw [F.toricSectionMap_eq_anchor a I c hc,
    F.toricSectionMap_eq_anchor a J c (h hc)]
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change F.supportTwistedInterMap a J c
      (F.lineSectionCoefficient a J c (h hc) (F.toricSectionRestriction a h z)) =
    F.supportTwistedInterMap a I c (F.lineSectionCoefficient a I c hc z)
  rw [F.lineSectionCoefficient_restriction a h c hc]
  change AddMonoidAlgebra.single (a.q c) 1 *
    F.lineIntersectionToLaurent J c
      (F.toricIntersectionRingMap h c c hc (F.lineSectionCoefficient a I c hc z)) = _
  exact congrArg (fun t => AddMonoidAlgebra.single (a.q c) 1 * t)
    (congrArg (fun φ => φ (F.lineSectionCoefficient a I c hc z))
      (F.lineIntersectionToLaurent_restriction h c c hc))

/-- Restriction of global sections to a finite chart intersection. -/
def toricGlobalRestriction (I : NonemptySet F.Cone) :
    GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) ⊤ →ₗ[R]
      GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) (F.toricIntersectionOpen I) :=
  (((GeometricCohomology.baseLinear F.schemeBase).obj (F.lineSheaf a)).obj.map
    (homOfLE (show F.toricIntersectionOpen I ≤ ⊤ from le_top)).op).hom

lemma toricGlobalRestriction_trans {I J : NonemptySet F.Cone} (h : I.val ⊆ J.val) :
    (F.toricSectionRestriction a h).comp (F.toricGlobalRestriction a I) =
      F.toricGlobalRestriction a J := by
  change ((((GeometricCohomology.baseLinear F.schemeBase).obj (F.lineSheaf a)).obj.map
      (homOfLE (show F.toricIntersectionOpen I ≤ ⊤ from le_top)).op) ≫
    (((GeometricCohomology.baseLinear F.schemeBase).obj (F.lineSheaf a)).obj.map
      (homOfLE (F.toricIntersectionOpen_antitone h)).op)).hom = _
  rw [← Functor.map_comp]
  rfl

private def sections_allCharts : NonemptySet F.Cone :=
  ⟨Finset.univ, ⟨(F.complete 0).choose, Finset.mem_univ _⟩⟩

/-- The common Laurent polynomial obtained by restricting a global section. -/
def globalSectionLaurent :
    GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) ⊤ →ₗ[R]
      AddMonoidAlgebra R (s → ℤ) :=
  (F.Numerators a F.sections_allCharts).subtype.comp
    ((F.toricSectionMap a F.sections_allCharts).comp
      (F.toricGlobalRestriction a F.sections_allCharts))

lemma globalSectionLaurent_intersection (I : NonemptySet F.Cone)
    (z : GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) ⊤) :
    (F.toricSectionMap a I (F.toricGlobalRestriction a I z)).val =
      F.globalSectionLaurent a z := by
  have h : I.val ⊆ F.sections_allCharts.val := Finset.subset_univ _
  have he := congrArg (fun φ => (φ (F.toricGlobalRestriction a I z)).val)
    (F.toricSectionMap_restriction a h)
  have hz := congrArg (fun φ => φ z) (F.toricGlobalRestriction_trans a h)
  change (F.toricSectionMap a F.sections_allCharts
      (F.toricSectionRestriction a h (F.toricGlobalRestriction a I z))).val = _ at he
  change F.toricSectionRestriction a h (F.toricGlobalRestriction a I z) =
    F.toricGlobalRestriction a F.sections_allCharts z at hz
  rw [hz] at he
  exact he.symm

lemma globalSectionLaurent_mem
    (z : GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) ⊤) :
    F.globalSectionLaurent a z ∈ F.polytopeNumerators a := by
  rw [F.mem_polytopeNumerators_iff a]
  intro c
  rw [← F.globalSectionLaurent_intersection a ⟨{c}, Finset.singleton_nonempty c⟩ z]
  exact (F.toricSectionMap a _ (F.toricGlobalRestriction a _ z)).property

/-- Global sections have support in the convex hull, including its nonvertex lattice points. -/
def toricGlobalSectionMap :
    GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) ⊤ →ₗ[R]
      F.polytopeNumerators a :=
  (F.globalSectionLaurent a).codRestrict _ (F.globalSectionLaurent_mem a)

/-- The inverse section map on any finite intersection. -/
def toricSectionEquiv (I : NonemptySet F.Cone) :
    GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) (F.toricIntersectionOpen I) ≃ₗ[R]
      F.Numerators a I :=
  LinearEquiv.ofBijective (F.toricSectionMap a I) (F.toricSectionMap_bijective a I)

lemma polytopeNumerators_le_Numerators (I : NonemptySet F.Cone) :
    F.polytopeNumerators a ≤ F.Numerators a I := by
  intro g hg u hu w _
  exact (forall_exists_le_iff_mem_convexHull Q u).mpr (hg hu) w

/-- The local section with a prescribed global Laurent numerator. -/
def toricNumeratorSection (I : NonemptySet F.Cone) :
    F.polytopeNumerators a →ₗ[R]
      GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) (F.toricIntersectionOpen I) :=
  (F.toricSectionEquiv a I).symm.toLinearMap.comp
    (Submodule.inclusion (F.polytopeNumerators_le_Numerators a I))

@[simp]
lemma toricSectionMap_numeratorSection (I : NonemptySet F.Cone) (g : F.polytopeNumerators a) :
    F.toricSectionMap a I (F.toricNumeratorSection a I g) =
      Submodule.inclusion (F.polytopeNumerators_le_Numerators a I) g :=
  (F.toricSectionEquiv a I).apply_symm_apply _

lemma toricNumeratorSection_restriction {I J : NonemptySet F.Cone} (h : I.val ⊆ J.val)
    (g : F.polytopeNumerators a) :
    F.toricSectionRestriction a h (F.toricNumeratorSection a I g) =
      F.toricNumeratorSection a J g := by
  apply (F.toricSectionMap_bijective a J).injective
  change ((F.toricSectionMap a J).comp (F.toricSectionRestriction a h)) _ = _
  rw [F.toricSectionMap_restriction a h]
  change F.numeratorRestriction a h (F.toricSectionMap a I (F.toricNumeratorSection a I g)) = _
  rw [F.toricSectionMap_numeratorSection, F.toricSectionMap_numeratorSection]
  rfl

private lemma sections_singletons_cover :
    (⨆ c, F.toricIntersectionOpen ⟨{c}, Finset.singleton_nonempty c⟩) = ⊤ := by
  simpa only [toricIntersectionOpen, Finset.inf_singleton] using F.toricCover_eq_top

lemma toricGlobalSectionMap_injective : Function.Injective (F.toricGlobalSectionMap a) := by
  intro z w h
  let S := (GeometricCohomology.baseLinear F.schemeBase).obj (F.lineSheaf a)
  apply S.eq_of_locally_eq' (fun c => F.toricIntersectionOpen ⟨{c}, Finset.singleton_nonempty c⟩)
    ⊤ (fun _ => homOfLE le_top) (le_of_eq F.sections_singletons_cover.symm) z w
  intro c
  apply (F.toricSectionMap_bijective a ⟨{c}, Finset.singleton_nonempty c⟩).injective
  apply Subtype.ext
  change (F.toricSectionMap a _ (F.toricGlobalRestriction a _ z)).val =
    (F.toricSectionMap a _ (F.toricGlobalRestriction a _ w)).val
  rw [F.globalSectionLaurent_intersection, F.globalSectionLaurent_intersection]
  exact congrArg (fun g : F.polytopeNumerators a => g.val) h

private lemma sections_local_compatible (g : F.polytopeNumerators a) :
    TopCat.Presheaf.IsCompatible
      ((GeometricCohomology.baseLinear F.schemeBase).obj (F.lineSheaf a)).obj
      (fun c => F.toricIntersectionOpen ⟨{c}, Finset.singleton_nonempty c⟩)
      (fun c => F.toricNumeratorSection a ⟨{c}, Finset.singleton_nonempty c⟩ g) := by
  intro c d
  let S := (GeometricCohomology.baseLinear F.schemeBase).obj (F.lineSheaf a)
  let I : NonemptySet F.Cone := ⟨{c}, Finset.singleton_nonempty c⟩
  let J : NonemptySet F.Cone := ⟨{d}, Finset.singleton_nonempty d⟩
  let K : NonemptySet F.Cone := ⟨{c, d}, by simp⟩
  have hI : I.val ⊆ K.val := by simp [I, K]
  have hJ : J.val ⊆ K.val := by simp [J, K]
  have he : F.toricIntersectionOpen K =
      F.toricIntersectionOpen I ⊓ F.toricIntersectionOpen J := by
    simp [I, J, K, toricIntersectionOpen]
  have hcompat := (F.toricNumeratorSection_restriction a hI g).trans
    (F.toricNumeratorSection_restriction a hJ g).symm
  apply (ConcreteCategory.bijective_of_isIso (S.obj.map (eqToHom he).op)).injective
  change (S.obj.map (eqToHom he).op)
      ((S.obj.map (TopologicalSpace.Opens.infLELeft
        (F.toricIntersectionOpen I) (F.toricIntersectionOpen J)).op)
        (F.toricNumeratorSection a I g)) =
    (S.obj.map (eqToHom he).op)
      ((S.obj.map (TopologicalSpace.Opens.infLERight
        (F.toricIntersectionOpen I) (F.toricIntersectionOpen J)).op)
        (F.toricNumeratorSection a J g))
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact hcompat

lemma toricGlobalSectionMap_surjective : Function.Surjective (F.toricGlobalSectionMap a) := by
  intro g
  let S := (GeometricCohomology.baseLinear F.schemeBase).obj (F.lineSheaf a)
  obtain ⟨z, hz, _⟩ := S.existsUnique_gluing'
    (fun c => F.toricIntersectionOpen ⟨{c}, Finset.singleton_nonempty c⟩) ⊤
    (fun _ => homOfLE le_top) (le_of_eq F.sections_singletons_cover.symm)
    (fun c => F.toricNumeratorSection a ⟨{c}, Finset.singleton_nonempty c⟩ g)
    (F.sections_local_compatible a g)
  refine ⟨z, Subtype.ext ?_⟩
  obtain ⟨c, _⟩ := F.complete 0
  change F.globalSectionLaurent a z = g.val
  rw [← F.globalSectionLaurent_intersection a ⟨{c}, Finset.singleton_nonempty c⟩ z]
  change (F.toricSectionMap a _ (S.obj.map (homOfLE (show
    F.toricIntersectionOpen ⟨{c}, Finset.singleton_nonempty c⟩ ≤ ⊤ from le_top)).op z)).val = g.val
  rw [hz c, F.toricSectionMap_numeratorSection]
  rfl

/-- Global sections are exactly the Laurent polynomials supported in the real convex hull. -/
def toric_line_sections :
    GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) ⊤ ≃ₗ[R]
      F.polytopeNumerators a :=
  LinearEquiv.ofBijective (F.toricGlobalSectionMap a)
    ⟨F.toricGlobalSectionMap_injective a, F.toricGlobalSectionMap_surjective a⟩

lemma toric_line_sections_restriction (I : NonemptySet F.Cone)
    (z : GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) ⊤) :
    (F.toricSectionMap a I (F.toricGlobalRestriction a I z)).val =
      (F.toric_line_sections a z).val :=
  F.globalSectionLaurent_intersection a I z

lemma toricSectionEquivAt_restriction {I J : NonemptySet F.Cone}
    (h : I.val ⊆ J.val) (c d : F.Cone) (hc : c ∈ I.val) (hd : d ∈ J.val) :
    (F.toricSectionEquivAt a J d hd).toLinearMap.comp (F.toricSectionRestriction a h) =
      (F.numeratorRestriction a h).comp (F.toricSectionEquivAt a I c hc).toLinearMap := by
  rw [← F.toricSectionMap_eq_anchor a I c hc, ← F.toricSectionMap_eq_anchor a J d hd]
  exact F.toricSectionMap_restriction a h

lemma toric_line_sections_coefficient (I : NonemptySet F.Cone)
    (c : F.Cone) (hc : c ∈ I.val)
    (z : GeometricCohomology.SecR F.schemeBase (F.lineSheaf a) ⊤) :
    (F.toric_line_sections a z).val = AddMonoidAlgebra.single (a.q c) 1 *
      F.lineIntersectionToLaurent I c
        (F.lineSectionCoefficient a I c hc (F.toricGlobalRestriction a I z)) := by
  rw [← F.toric_line_sections_restriction a I z, F.toricSectionMap_eq_anchor a I c hc]
  rfl

lemma toricSectionMap_newton [IsDomain R] (m : ℕ) (I : NonemptySet F.Cone)
    (c : F.Cone) (hc : c ∈ I.val)
    (z : GeometricCohomology.SecR F.schemeBase (F.lineSheaf (F.newtonSupportData m))
      (F.toricIntersectionOpen I)) :
    (F.toricSectionMap (F.newtonSupportData m) I z).val =
      F.twistedInterMap m I c (F.lineSectionCoefficient (F.newtonSupportData m) I c hc z) := by
  rw [F.toricSectionMap_eq_anchor (F.newtonSupportData m) I c hc]
  change F.supportTwistedInterMap (F.newtonSupportData m) I c _ = _
  rw [F.supportTwistedInterMap_newton]
  rfl

end Projective.ToricChart.SmoothFan
