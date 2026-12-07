import PoleReduction.Toric.ToricSchemeGluing
import PoleReduction.Toric.IntegerSignModel
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! # Smooth proper toric atlases

The chart maps glue because the prescribed overlaps preserve scalars.
Completeness gives integral chart coordinates over any valuation ring; the fan
intersection condition makes the resulting valuative lift unique, including on the boundary.
-/

noncomputable section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open scoped BigOperators

local infixr:80 " >> " => CategoryTheory.CategoryStruct.comp
local notation:50 x " IN " s:50 => Membership.mem s x

namespace Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> Int)} (F : SmoothFan f)

omit [DecidableEq s] in
/-- For each lattice vector, some cone contains the chosen face and has nonnegative
coordinates outside that face. -/
theorem exists_cone_containing_face (c : F.Cone) (J : Finset s) (w : s -> Int) :
    exists d : F.Cone,
      (forall i, i IN J -> F.basis c i IN Set.range (F.basis d)) /\
      (forall j, Not (F.basis d j IN F.basis c '' (J : Set s)) ->
        0 <= (F.basis d).repr w j) := by
  classical
  let v : s -> Int := J.sum (F.basis c)
  let N : Int := 1 + Finset.univ.sum (fun d : F.Cone =>
    Finset.univ.sum (fun j : s => |(F.basis d).repr w j|))
  have hN : 0 < N := by
    have := Finset.sum_nonneg (fun d (_ : d IN (Finset.univ : Finset F.Cone)) =>
      Finset.sum_nonneg (fun j (_ : j IN (Finset.univ : Finset s)) =>
        abs_nonneg ((F.basis d).repr w j)))
    dsimp only [N]
    omega
  have hbound (d : F.Cone) (j : s) : (F.basis d).repr w j < N := by
    have h1 := Finset.single_le_sum (fun k (_ : k IN (Finset.univ : Finset s)) =>
      abs_nonneg ((F.basis d).repr w k)) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum
      (fun e (_ : e IN (Finset.univ : Finset F.Cone)) =>
        Finset.sum_nonneg (fun k (_ : k IN (Finset.univ : Finset s)) =>
          abs_nonneg ((F.basis e).repr w k))) (Finset.mem_univ d)
    have := le_abs_self ((F.basis d).repr w j)
    dsimp only [N]
    omega
  cases F.complete (HSMul.hSMul N v + w) with
  | intro d hd =>
    have hd' (j : s) : 0 <= N * (F.basis d).repr v j + (F.basis d).repr w j := by
      simpa only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul] using hd j
    have hvd (j : s) : 0 <= (F.basis d).repr v j := by
      by_contra h
      have hneg : (F.basis d).repr v j <= -1 := by omega
      have := mul_le_mul_of_nonneg_left hneg hN.le
      have := hd' j
      have := hbound d j
      nlinarith
    have hvc (i : s) : (F.basis c).repr v i = if i IN J then 1 else 0 := by
      simp [v, map_sum, Finset.sum_apply', Finsupp.single_apply, eq_comm]
    have hface (i : s) (hi : i IN J) : F.basis c i IN Set.range (F.basis d) := by
      by_contra h
      have := F.inter c d v (fun k => by rw [hvc]; split <;> omega) hvd i h
      simp [hvc, hi] at this
    refine Exists.intro d (And.intro hface ?_)
    intro j hj
    have hvj : (F.basis d).repr v j = 0 := by
      simp only [v, map_sum, Finset.sum_apply']
      apply Finset.sum_eq_zero
      intro i hi
      cases hface i hi with
      | intro k hk =>
        have hkj : Not (k = j) := by
          intro h
          subst k
          exact hj (Exists.intro i (And.intro hi hk.symm))
        rw [<- hk, Module.Basis.repr_self_apply]
        simp [hkj]
    simpa [hvj] using hd' j

/-- Coordinates of an ordered-group weight after changing the lattice basis. -/
def transitionWeights {Γ : Type*} [AddCommGroup Γ]
    (c d : F.Cone) (a : s -> Γ) : s -> Γ :=
  fun j => ∑ i, F.transitionExponent c d i j • a i

omit [DecidableEq s] in
private lemma repr_sum_basis (c d : F.Cone) (z : s -> ℤ) (j : s) :
    (F.basis d).repr (∑ i, z i • F.basis c i) j =
      ∑ i, F.transitionExponent c d i j * z i := by
  simp only [map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
  simp only [transitionExponent, mul_comm]

omit [DecidableEq s] in
/-- Completeness selects a cone containing the chosen face with nonnegative
transverse coordinates, even for weights in a non-Archimedean ordered group. -/
theorem exists_cone_containing_face_weights
    {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (c : F.Cone) (J : Finset s) (a : s -> Γ) :
    ∃ d : F.Cone,
      (∀ i ∈ J, F.basis c i ∈ Set.range (F.basis d)) ∧
      (∀ j, F.basis d j ∉ F.basis c '' (J : Set s) ->
        0 <= F.transitionWeights c d a j) := by
  obtain ⟨z, hz⟩ := exists_integer_sign_model
    (fun dj : F.Cone × s => fun i => F.transitionExponent c dj.1 i dj.2) a
  obtain ⟨d, hface, hd⟩ := F.exists_cone_containing_face c J
    (∑ i, z i • F.basis c i)
  refine ⟨d, hface, fun j hj => ?_⟩
  exact (hz (d, j)).1.mp (by simpa only [F.repr_sum_basis] using hd j hj)

omit [DecidableEq s] in
/-- Nonnegative weights in two cones vanish on every noncommon ray. -/
theorem inter_weights
    {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (c d : F.Cone) (a : s -> Γ)
    (hc : ∀ i, 0 <= a i) (hd : ∀ j, 0 <= F.transitionWeights c d a j) :
    ∀ i, i ∉ F.commonRays c d -> a i = 0 := by
  classical
  let rows : s ⊕ s -> s -> ℤ := Sum.elim
    (fun j i => if i = j then 1 else 0) (fun j i => F.transitionExponent c d i j)
  obtain ⟨z, hz⟩ := exists_integer_sign_model rows a
  have hzi (i : s) : (0 <= z i ↔ 0 <= a i) ∧ (z i = 0 ↔ a i = 0) := by
    simpa [rows] using hz (Sum.inl i)
  let w := ∑ i, z i • F.basis c i
  have hwc (i : s) : (F.basis c).repr w i = z i := by
    simp only [w, map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply,
      smul_eq_mul, Module.Basis.repr_self_apply]
    simp
  have hwd (j : s) : 0 <= (F.basis d).repr w j := by
    rw [F.repr_sum_basis]
    exact (hz (Sum.inr j)).1.mpr (hd j)
  intro i hi
  apply (hzi i).2.mp
  rw [← hwc]
  apply F.inter c d w (fun j => by rw [hwc]; exact (hzi j).1.mpr (hc j)) hwd i
  simpa only [mem_commonRays, Set.mem_range] using hi

/-- The structural map induced by the scalar maps on the cone charts. -/
def schemeBase : Quiver.Hom F.schemeGlueData.glued (Spec (CommRingCat.of R)) := by
  fapply Multicoequalizer.desc
  · exact fun _ => Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial s R)))
  rintro ⟨c, d⟩
  change Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial s R) (Localization.Away (F.overlapElement c d)))) >>
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial s R))) =
    (Spec.map (CommRingCat.ofHom (F.overlapEquiv c d).toRingHom) >>
      Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial s R) (Localization.Away (F.overlapElement d c))))) >>
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial s R)))
  simp only [<- Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r
  exact ((F.overlapEquiv c d).commutes r).symm

@[reassoc (attr := simp)]
theorem chart_schemeBase (c : F.Cone) :
    F.schemeGlueData.ι c >> F.schemeBase =
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial s R))) :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- The specified overlap identifies with the intersection of its two chart images. -/
def schemeOverlapIso (c d : F.Cone) :
    Iso (F.schemeGlueData.V (c, d))
      (pullback (F.schemeGlueData.ι c) (F.schemeGlueData.ι d)) :=
  (F.schemeGlueData.vPullbackConeIsLimit c d).conePointUniqueUpToIso
    (pullback.isLimit _ _)

@[reassoc (attr := simp)]
theorem schemeOverlapIso_fst (c d : F.Cone) :
    (F.schemeOverlapIso c d).hom >> pullback.fst _ _ = F.schemeGlueData.f c d :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.left

@[reassoc (attr := simp)]
theorem schemeOverlapIso_snd (c d : F.Cone) :
    (F.schemeOverlapIso c d).hom >> pullback.snd _ _ =
      F.schemeGlueData.t c d >> F.schemeGlueData.f d c :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.right

set_option backward.isDefEq.respectTransparency false in
instance smooth_schemeBase : Smooth F.schemeBase := by
  have : IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  apply IsZariskiLocalAtSource.of_openCover (P := @AlgebraicGeometry.Smooth.{0})
    (f := F.schemeBase)
    F.schemeGlueData.openCover
  intro c
  change F.Cone at c
  change Smooth (F.schemeGlueData.ι c >> F.schemeBase)
  rw [F.chart_schemeBase]
  rw [HasRingHomProperty.Spec_iff (P := @Smooth) (Q := RingHom.Smooth)]
  exact RingHom.smooth_algebraMap.mpr inferInstance

instance compactSpace_glued : CompactSpace F.schemeGlueData.glued := by
  let : Finite F.schemeGlueData.openCover.I₀ := inferInstanceAs (Finite F.Cone)
  let (c : F.schemeGlueData.openCover.I₀) :
      CompactSpace (F.schemeGlueData.openCover.X c) :=
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of (MvPolynomial s R))))
  exact F.schemeGlueData.openCover.compactSpace

instance quasiCompact_schemeBase : QuasiCompact F.schemeBase := inferInstance

instance quasiSeparatedSpace_glued : QuasiSeparatedSpace F.schemeGlueData.glued := by
  apply Scheme.quasiSeparatedSpace_of_isOpenCover
    (fun c => (F.schemeGlueData.ι c).opensRange)
    F.schemeGlueData.openCover.isOpenCover_opensRange
  · intro c
    have : IsAffine (F.schemeGlueData.U c) :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of (MvPolynomial s R))))
    exact isAffineOpen_opensRange (F.schemeGlueData.ι c)
  · intro c d
    have : IsAffine (F.schemeGlueData.V (c, d)) :=
      inferInstanceAs (IsAffine
        (Spec (CommRingCat.of (Localization.Away (F.overlapElement c d)))))
    have : IsAffine (pullback (F.schemeGlueData.ι c) (F.schemeGlueData.ι d)) :=
      IsAffine.of_isIso (F.schemeOverlapIso c d).inv
    let g := pullback.fst (F.schemeGlueData.ι c) (F.schemeGlueData.ι d) >>
      F.schemeGlueData.ι c
    have h := isCompact_univ.image g.continuous
    dsimp only [g] at h
    rw [Set.image_univ, IsOpenImmersion.range_pullback_to_base_of_left] at h
    exact h

instance quasiSeparated_schemeBase : QuasiSeparated F.schemeBase := inferInstance

end Projective.ToricChart.SmoothFan

open Additive

namespace Projective.ToricChart

private def unitOrOne {K : Type*} [Field K] (x : K) : Kˣ := by
  classical
  exact if h : x = 0 then 1 else Units.mk0 x h

private lemma unitOrOne_val {K : Type*} [Field K] {x : K} (hx : x ≠ 0) :
    (unitOrOne x : K) = x := by simp [unitOrOne, hx]

private lemma laurentMonomial_units {s K : Type*} [Fintype s] [Field K]
    (x : s -> K) (e : s -> ℤ) (he : ∀ i, x i = 0 -> e i = 0) :
    laurentMonomial x e = ((∏ i, unitOrOne (x i) ^ e i : Kˣ) : K) := by
  classical
  rw [laurentMonomial, Units.coe_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : x i = 0
  · simp [he i hi]
  · rw [Units.val_zpow_eq_zpow_val, unitOrOne_val hi]
    cases e i <;> simp [Ring.inverse_eq_inv, zpow_negSucc]

private abbrev WeightGroup (A K : Type*) [CommRing A] [IsDomain A] [ValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] :=
  OrderDual (Additive ((ValuationRing.ValueGroup A K)ˣ))

private def weightHom (A K : Type*) [CommRing A] [IsDomain A] [ValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] :
    Additive Kˣ →+ WeightGroup A K :=
  (Units.map ((ValuationRing.valuation A K) : K →* ValuationRing.ValueGroup A K)).toAdditive

private def weight (A K : Type*) [CommRing A] [IsDomain A] [ValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] (x : K) : WeightGroup A K :=
  weightHom A K (Additive.ofMul (unitOrOne x))

private lemma weight_nonneg_iff (A K : Type*) [CommRing A] [IsDomain A] [ValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] {x : K} (hx : x ≠ 0) :
    0 <= weight A K x ↔ ∃ a : A, algebraMap A K a = x := by
  change (Units.map ((ValuationRing.valuation A K) : K →* ValuationRing.ValueGroup A K)
    (unitOrOne x)) <= 1 ↔ _
  rw [← Units.val_le_val]
  change (ValuationRing.valuation A K) (unitOrOne x : K) <= 1 ↔ _
  rw [unitOrOne_val hx]
  exact ValuationRing.mem_integer_iff A K x

private lemma weight_zero (A K : Type*) [CommRing A] [IsDomain A] [ValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] : weight A K 0 = 0 := by
  change weightHom A K (Additive.ofMul (unitOrOne (0 : K))) = 0
  rw [show unitOrOne (0 : K) = 1 by simp [unitOrOne]]
  exact map_zero (weightHom A K)

private lemma weight_laurentMonomial (A K : Type*) [CommRing A] [IsDomain A]
    [ValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    {s : Type*} [Fintype s] (x : s -> K) (e : s -> ℤ)
    (he : ∀ i, x i = 0 -> e i = 0) :
    weight A K (laurentMonomial x e) = ∑ i, e i • weight A K (x i) := by
  rw [laurentMonomial_units x e he]
  have hu (u : Kˣ) : unitOrOne (u : K) = u := by
    apply Units.ext
    exact unitOrOne_val u.ne_zero
  simp only [weight, hu]
  have hsum : Additive.ofMul (∏ i, unitOrOne (x i) ^ e i) =
      ∑ i, e i • Additive.ofMul (unitOrOne (x i)) := by
    simp only [ofMul_prod, ofMul_zpow]
  rw [hsum, map_sum]
  simp only [map_zsmul]

namespace SmoothFan

variable {R : Type} [CommRing R] {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> ℤ)} (F : SmoothFan f)

omit [DecidableEq s] in
private lemma exponent_zero_off_face (c d : F.Cone) (J : Finset s)
    (hJ : ∀ i ∈ J, F.basis c i ∈ Set.range (F.basis d)) (j : s)
    (hj : F.basis d j ∉ F.basis c '' (J : Set s)) (i : s) (hi : i ∈ J) :
    F.transitionExponent c d i j = 0 := by
  classical
  obtain ⟨k, hk⟩ := hJ i hi
  rw [F.transitionExponent_common c d i k hk j, ite_eq_right]
  intro hjk
  subst k
  exact hj ⟨i, hi, hk.symm⟩

omit [DecidableEq s] in
/-- Every field-valued chart point has integral coordinates in a chart whose
prescribed overlap contains that point, including points on the boundary. -/
theorem exists_integral_transition
    {A K : Type} [CommRing A] [IsDomain A] [ValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (c : F.Cone) (x : s -> K) :
    ∃ d : F.Cone,
      (∀ i, i ∉ F.commonRays c d -> x i ≠ 0) ∧
      ∃ y : s -> A, (fun j => algebraMap A K (y j)) = F.transitionPoint c d x := by
  classical
  let J := Finset.univ.filter (fun i => x i = 0)
  obtain ⟨d, hJ, hd⟩ := F.exists_cone_containing_face_weights c J (weight A K ∘ x)
  have hcd (i : s) (hi : i ∉ F.commonRays c d) : x i ≠ 0 := by
    intro hx
    exact hi (F.mem_commonRays.mpr (hJ i (by simpa [J] using hx)))
  have hunit (i : s) (hi : i ∉ F.commonRays c d) : IsUnit (x i) :=
    isUnit_iff_ne_zero.mpr (hcd i hi)
  have hy (j : s) : ∃ a : A, algebraMap A K a = F.transitionPoint c d x j := by
    by_cases hj : F.basis d j ∈ F.basis c '' (J : Set s)
    · obtain ⟨i, hi, hij⟩ := hj
      obtain ⟨v, hv⟩ := F.transitionPoint_common c d x hunit i j hij.symm
      have hxi : x i = 0 := by simpa [J] using hi
      exact ⟨0, by simp [hv, hxi]⟩
    · have he (i : s) (hi : x i = 0) : F.transitionExponent c d i j = 0 :=
        F.exponent_zero_off_face c d J hJ j hj i (by simpa [J] using hi)
      have hn : F.transitionPoint c d x j ≠ 0 := by
        rw [transitionPoint, laurentMonomial_units x _ he]
        exact Units.ne_zero _
      apply (weight_nonneg_iff A K hn).mp
      rw [transitionPoint, weight_laurentMonomial A K x _ he]
      exact hd j hj
  choose y hy using hy
  exact ⟨d, hcd, y, funext hy⟩

omit [DecidableEq s] in
private lemma transitionWeights_add {Γ : Type*} [AddCommGroup Γ]
    (c d : F.Cone) (a b : s -> Γ) (j : s) :
    F.transitionWeights c d (fun i => a i + b i) j =
      F.transitionWeights c d a j + F.transitionWeights c d b j := by
  simp only [transitionWeights, smul_add, Finset.sum_add_distrib]

private lemma transitionWeights_face {Γ : Type*} [AddCommGroup Γ]
    (c d : F.Cone) (J : Finset s)
    (hJ : ∀ i ∈ J, F.basis c i ∈ Set.range (F.basis d)) (T : Γ) (j : s) :
    F.transitionWeights c d (fun i => if i ∈ J then T else 0) j =
      (by classical exact if F.basis d j ∈ F.basis c '' (J : Set s) then T else 0) := by
  classical
  simp only [transitionWeights, smul_ite, smul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  split_ifs with hj
  · obtain ⟨i, hi, hij⟩ := hj
    rw [Finset.sum_eq_single i]
    · rw [F.transitionExponent_common c d i j hij.symm j]
      simp
    · intro k hk hki
      obtain ⟨l, hl⟩ := hJ k hk
      rw [F.transitionExponent_common c d k l hl j, ite_eq_right, zero_smul]
      intro hjl
      subst l
      exact hki ((F.basis c).injective (hl.symm.trans hij.symm))
    · exact fun h => (h hi).elim
  · apply Finset.sum_eq_zero
    intro i hi
    rw [F.exponent_zero_off_face c d J hJ j hj i hi, zero_smul]

omit [DecidableEq s] in
/-- Integral chart presentations that agree generically agree on an overlap
defined over the valuation ring. The fan intersection forces its denominators to be units. -/
theorem overlap_units_of_integral_transition
    {A K : Type} [CommRing A] [IsDomain A] [ValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (c d : F.Cone) (x y : s -> A)
    (hcd : ∀ i, i ∉ F.commonRays c d -> x i ≠ 0)
    (hxy : F.transitionPoint c d (fun i => algebraMap A K (x i)) =
      (fun j => algebraMap A K (y j))) :
    (∀ i, i ∉ F.commonRays c d -> IsUnit (x i)) ∧ F.transitionPoint c d x = y := by
  classical
  let a : s -> WeightGroup A K := fun i => weight A K (algebraMap A K (x i))
  let J := Finset.univ.filter (fun i => x i = 0)
  have hJ (i : s) (hi : i ∈ J) : F.basis c i ∈ Set.range (F.basis d) := by
    apply F.mem_commonRays.mp
    by_contra h
    exact hcd i h (by simpa [J] using hi)
  have ha (i : s) : 0 <= a i := by
    by_cases hi : x i = 0
    · simp [a, hi, weight_zero]
    · have hn : algebraMap A K (x i) ≠ 0 :=
        fun h => hi ((IsFractionRing.injective A K) (by simpa using h))
      exact (weight_nonneg_iff A K hn).mpr ⟨x i, rfl⟩
  let b := F.transitionWeights c d a
  have hb (j : s) (hj : F.basis d j ∉ F.basis c '' (J : Set s)) : 0 <= b j := by
    have he (i : s) (hi : algebraMap A K (x i) = 0) :
        F.transitionExponent c d i j = 0 := by
      apply F.exponent_zero_off_face c d J hJ j hj i
      simpa [J] using (IsFractionRing.injective A K) (by simpa using hi)
    have hn : F.transitionPoint c d (fun i => algebraMap A K (x i)) j ≠ 0 := by
      rw [transitionPoint, laurentMonomial_units _ _ he]
      exact Units.ne_zero _
    have hw := (weight_nonneg_iff A K hn).mpr ⟨y j, congrFun hxy j |>.symm⟩
    rw [transitionPoint, weight_laurentMonomial A K _ _ he] at hw
    exact hw
  let T := ∑ j, |b j|
  have hT : 0 <= T := Finset.sum_nonneg (fun j _ => abs_nonneg (b j))
  have hbound (j : s) : -b j <= T :=
    (neg_le_abs (b j)).trans (Finset.single_le_sum (fun i _ => abs_nonneg (b i))
      (Finset.mem_univ j))
  let a' : s -> WeightGroup A K := fun i => a i + if i ∈ J then T else 0
  have ha' (i : s) : 0 <= a' i := by
    exact add_nonneg (ha i) (by split_ifs <;> simp_all)
  have hb' (j : s) : 0 <= F.transitionWeights c d a' j := by
    have he : F.transitionWeights c d a' j = b j +
        if F.basis d j ∈ F.basis c '' (J : Set s) then T else 0 := by
      rw [show a' = (fun i => a i + if i ∈ J then T else 0) from rfl,
        F.transitionWeights_add, F.transitionWeights_face c d J hJ T j]
    rw [he]
    split_ifs with hj
    · exact neg_le_iff_add_nonneg'.mp (hbound j)
    · simpa using hb j hj
  have hunits (i : s) (hi : i ∉ F.commonRays c d) : IsUnit (x i) := by
    have hzero := F.inter_weights c d a' ha' hb' i hi
    have hiJ : i ∉ J := fun h => hi (F.mem_commonRays.mpr (hJ i h))
    have hzero' : weight A K (algebraMap A K (x i)) = 0 := by
      simpa only [a', hiJ, ite_false, add_zero] using hzero
    apply (ValuationRing.integers A K).isUnit_iff_valuation_eq_one.mpr
    change (Units.map ((ValuationRing.valuation A K) : K →* ValuationRing.ValueGroup A K)
      (unitOrOne (algebraMap A K (x i)))) = 1 at hzero'
    have hv := congrArg
      (fun u : (ValuationRing.ValueGroup A K)ˣ => (u : ValuationRing.ValueGroup A K)) hzero'
    change (ValuationRing.valuation A K) (unitOrOne (algebraMap A K (x i)) : K) = 1 at hv
    have hn : algebraMap A K (x i) ≠ 0 :=
      fun h => hcd i hi ((IsFractionRing.injective A K) (by simpa using h))
    rwa [unitOrOne_val hn] at hv
  refine ⟨hunits, funext fun j => (IsFractionRing.injective A K) ?_⟩
  rw [F.map_transitionPoint (algebraMap A K) c d x hunits]
  exact congrFun hxy j

end SmoothFan
end Projective.ToricChart


namespace Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> ℤ)} (F : SmoothFan f)

private abbrev evalMorphism {A : Type} [CommRing A] (ρ : R →+* A) (x : s -> A) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom ρ x))

set_option backward.isDefEq.respectTransparency false in
private lemma evalMorphism_base {A : Type} [CommRing A]
    (c : F.Cone) (ρ : R →+* A) (x : s -> A) :
    evalMorphism ρ x ≫ F.schemeGlueData.ι c ≫ F.schemeBase =
      Spec.map (CommRingCat.ofHom ρ) := by
  rw [F.chart_schemeBase, evalMorphism, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r
  simp

set_option backward.isDefEq.respectTransparency false in
/-- A map from a local spectrum factors through one of the actual cone charts,
and its polynomial evaluation uses the prescribed scalar map. -/
theorem exists_chart_eval_over_base
    {A : Type} [CommRing A] [IsLocalRing A] (ρ : R →+* A)
    (g : Spec (CommRingCat.of A) ⟶ F.schemeGlueData.glued)
    (hg : g ≫ F.schemeBase = Spec.map (CommRingCat.ofHom ρ)) :
    ∃ c : F.Cone, ∃ x : s -> A,
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom ρ x)) ≫ F.schemeGlueData.ι c = g := by
  obtain ⟨c, y, hy⟩ := F.schemeGlueData.ι_jointly_surjective (g (IsLocalRing.closedPoint A))
  have hrange : Set.range g ⊆ Set.range (F.schemeGlueData.ι c) := by
    rintro _ ⟨a, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint a).map g.continuous).mem_open
      (F.schemeGlueData.ι c).opensRange.isOpen ⟨y, hy⟩
  let lift := IsOpenImmersion.lift (F.schemeGlueData.ι c) g hrange
  obtain ⟨q, hq⟩ := Spec.map_surjective lift
  have hqbase : Spec.map q ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial s R))) =
      Spec.map (CommRingCat.ofHom ρ) := by
    rw [hq, ← F.chart_schemeBase, ← Category.assoc, IsOpenImmersion.lift_fac, hg]
  have hscalar : q.hom.comp (algebraMap R (MvPolynomial s R)) = ρ := by
    rw [← Spec.map_comp] at hqbase
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hqbase)
  let x : s -> A := fun i => q.hom (X i)
  have heval : MvPolynomial.eval₂Hom ρ x = q.hom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simpa using (RingHom.congr_fun hscalar r).symm
    · intro i
      simp [x]
  refine ⟨c, x, ?_⟩
  rw [heval]
  change Spec.map q ≫ _ = g
  rw [hq]
  exact IsOpenImmersion.lift_fac _ _ _

set_option backward.isDefEq.respectTransparency false in
private lemma chart_eval_eq_iff {A : Type} [CommRing A]
    (c d : F.Cone) (ρ : R →+* A) (x y : s -> A) :
    evalMorphism ρ x ≫ F.schemeGlueData.ι c =
      evalMorphism ρ y ≫ F.schemeGlueData.ι d ↔
    (∀ i, i ∉ F.commonRays c d -> IsUnit (x i)) ∧ F.transitionPoint c d x = y := by
  constructor
  · intro h
    let k := pullback.lift (evalMorphism ρ x) (evalMorphism ρ y) h ≫
      (F.schemeOverlapIso c d).inv
    have hk1 : k ≫ F.schemeGlueData.f c d = evalMorphism ρ x := by
      rw [← F.schemeOverlapIso_fst]
      simp only [k, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
    have hk2 : k ≫ F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c =
        evalMorphism ρ y := by
      rw [← F.schemeOverlapIso_snd]
      simp only [k, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]
    obtain ⟨q, hq⟩ : ∃ q : CommRingCat.of (Localization.Away (F.overlapElement c d)) ⟶
        CommRingCat.of A, Spec.map q = k := Spec.map_surjective k
    have hqx : q.hom.comp (algebraMap (MvPolynomial s R)
        (Localization.Away (F.overlapElement c d))) = MvPolynomial.eval₂Hom ρ x := by
      rw [← hq] at hk1
      change Spec.map q ≫ Spec.map (CommRingCat.ofHom (algebraMap _ _)) = _ at hk1
      rw [← Spec.map_comp] at hk1
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective hk1)
    have hqy : (q.hom.comp (F.overlapEquiv c d).toRingHom).comp
        (algebraMap (MvPolynomial s R) (Localization.Away (F.overlapElement d c))) =
        MvPolynomial.eval₂Hom ρ y := by
      rw [← hq] at hk2
      change Spec.map q ≫ Spec.map (CommRingCat.ofHom (F.overlapEquiv c d).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap _ _)) = _ at hk2
      simp only [← Spec.map_comp] at hk2
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective hk2)
    have hcoord (i : s) : q.hom (F.overlapPoint c d i) = x i := by
      simpa [overlapPoint] using RingHom.congr_fun hqx (X i)
    refine ⟨fun i hi => hcoord i ▸ (F.isUnit_overlapPoint c d i hi).map q.hom, ?_⟩
    funext j
    have hy := RingHom.congr_fun hqy (X j)
    change q.hom (F.overlapHom c d (algebraMap _ _ (X j))) = _ at hy
    rw [F.overlapHom_X, F.map_transitionPoint q.hom c d _ (F.isUnit_overlapPoint c d)] at hy
    simpa only [hcoord, eval₂Hom_X'] using hy
  · rintro ⟨hx, rfl⟩
    have hu : IsUnit ((MvPolynomial.eval₂Hom ρ x) (F.overlapElement c d)) := by
      simp only [overlapElement, map_prod, eval₂Hom_X']
      exact IsUnit.prod_iff.mpr (fun i hi => hx i (Finset.mem_compl.mp hi))
    let q : Localization.Away (F.overlapElement c d) →+* A :=
      IsLocalization.Away.lift (F.overlapElement c d) hu
    let k := Spec.map (CommRingCat.ofHom q)
    have hqx : q.comp (algebraMap (MvPolynomial s R)
        (Localization.Away (F.overlapElement c d))) = MvPolynomial.eval₂Hom ρ x := by
      exact IsLocalization.Away.lift_comp (S := Localization.Away (F.overlapElement c d))
        (F.overlapElement c d) hu
    have hcoord (i : s) : q (F.overlapPoint c d i) = x i := by
      simpa [overlapPoint] using RingHom.congr_fun hqx (X i)
    have hk1 : k ≫ F.schemeGlueData.f c d = evalMorphism ρ x := by
      change Spec.map (CommRingCat.ofHom q) ≫
        Spec.map (CommRingCat.ofHom (algebraMap _ _)) = _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext hqx)
    have hk2 : k ≫ F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c =
        evalMorphism ρ (F.transitionPoint c d x) := by
      change Spec.map (CommRingCat.ofHom q) ≫
        Spec.map (CommRingCat.ofHom (F.overlapEquiv c d).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap _ _)) = _
      simp only [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro r
        change q (F.overlapHom c d (algebraMap _ _ (C r))) = _
        have hc := congrArg q ((F.overlapHom c d).commutes r)
        simp only [IsScalarTower.algebraMap_apply R (MvPolynomial s R)
          (Localization.Away (F.overlapElement c d)),
          IsScalarTower.algebraMap_apply R (MvPolynomial s R)
          (Localization.Away (F.overlapElement d c)), MvPolynomial.algebraMap_eq] at hc
        rw [hc]
        simpa using RingHom.congr_fun hqx (C r)
      · intro j
        change q (F.overlapHom c d (algebraMap _ _ (X j))) = _
        simp only [CommRingCat.hom_ofHom, eval₂Hom_X']
        rw [F.overlapHom_X, F.map_transitionPoint q c d _ (F.isUnit_overlapPoint c d)]
        simp only [hcoord]
    rw [← hk1, ← hk2]
    simp only [Category.assoc]
    congr 1
    rw [← F.schemeOverlapIso_fst_assoc, ← F.schemeOverlapIso_snd_assoc]
    exact congrArg (fun t => (F.schemeOverlapIso c d).hom ≫ t) pullback.condition

omit [Fintype s] [DecidableEq s] in
set_option backward.isDefEq.respectTransparency false in
private lemma evalMorphism_comp {A K : Type} [CommRing A] [CommRing K]
    (ρ : R →+* A) (κ : A →+* K) (x : s -> A) :
    Spec.map (CommRingCat.ofHom κ) ≫ evalMorphism ρ x =
      evalMorphism (κ.comp ρ) (fun i => κ (x i)) := by
  rw [evalMorphism, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext <;> intro i <;> simp

set_option backward.isDefEq.respectTransparency false in
private theorem valuative_lift_exists (S : ValuativeCommSq F.schemeBase) :
    Nonempty S.commSq.LiftStruct := by
  let ρ := (Spec.preimage S.i₂).hom
  let κ := algebraMap S.R S.K
  have hρ : Spec.map (CommRingCat.ofHom ρ) = S.i₂ := Spec.map_preimage S.i₂
  have hg : S.i₁ ≫ F.schemeBase = Spec.map (CommRingCat.ofHom (κ.comp ρ)) := by
    rw [S.commSq.w, ← hρ, ← Spec.map_comp]
    rfl
  obtain ⟨c, x, hx⟩ := F.exists_chart_eval_over_base (κ.comp ρ) S.i₁ hg
  obtain ⟨d, hcd, y, hy⟩ := F.exists_integral_transition (A := S.R) c x
  refine ⟨⟨evalMorphism ρ y ≫ F.schemeGlueData.ι d, ?_, ?_⟩⟩
  · rw [← Category.assoc, evalMorphism_comp]
    change evalMorphism (κ.comp ρ) (fun j => algebraMap S.R S.K (y j)) ≫ _ = _
    rw [hy]
    exact ((F.chart_eval_eq_iff c d (κ.comp ρ) x (F.transitionPoint c d x)).mpr
      ⟨fun i hi => isUnit_iff_ne_zero.mpr (hcd i hi), rfl⟩).symm.trans hx
  · rw [Category.assoc, F.evalMorphism_base, hρ]

set_option backward.isDefEq.respectTransparency false in
private theorem valuative_lift_subsingleton (S : ValuativeCommSq F.schemeBase) :
    Subsingleton S.commSq.LiftStruct := by
  let ρ := (Spec.preimage S.i₂).hom
  let κ := algebraMap S.R S.K
  have hρ : Spec.map (CommRingCat.ofHom ρ) = S.i₂ := Spec.map_preimage S.i₂
  constructor
  intro L M
  apply CommSq.LiftStruct.ext
  obtain ⟨c, x, hx⟩ := F.exists_chart_eval_over_base ρ L.l (L.fac_right.trans hρ.symm)
  obtain ⟨d, y, hy⟩ := F.exists_chart_eval_over_base ρ M.l (M.fac_right.trans hρ.symm)
  have hgeneric : evalMorphism (κ.comp ρ) (fun i => κ (x i)) ≫ F.schemeGlueData.ι c =
      evalMorphism (κ.comp ρ) (fun i => κ (y i)) ≫ F.schemeGlueData.ι d := by
    rw [← evalMorphism_comp, ← evalMorphism_comp, Category.assoc, Category.assoc, hx, hy]
    exact L.fac_left.trans M.fac_left.symm
  obtain ⟨hunit, hxy⟩ := (F.chart_eval_eq_iff c d (κ.comp ρ)
    (fun i => κ (x i)) (fun i => κ (y i))).mp hgeneric
  have hnonzero (i : s) (hi : i ∉ F.commonRays c d) : x i ≠ 0 := by
    intro h
    have := (hunit i hi).ne_zero
    exact this (by simp [κ, h])
  have h := F.overlap_units_of_integral_transition (K := S.K) c d x y hnonzero hxy
  rw [← hx, ← hy]
  exact (F.chart_eval_eq_iff c d ρ x y).mpr h

set_option backward.isDefEq.respectTransparency false in
/-- The glued scheme of a finite complete smooth fan is proper over the base ring. -/
instance proper_schemeBase : IsProper F.schemeBase := by
  apply IsProper.of_valuativeCriterion
  intro S
  obtain ⟨L⟩ := F.valuative_lift_exists S
  let : Subsingleton S.commSq.LiftStruct := F.valuative_lift_subsingleton S
  exact ⟨{ default := L, uniq := fun M => Subsingleton.elim M L }⟩

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed cone charts and overlap maps form a smooth proper atlas. -/
theorem toric_atlas_smooth_proper :
    exists base : Quiver.Hom F.schemeGlueData.glued (Spec (CommRingCat.of R)),
    exists j : (c : F.Cone) -> Quiver.Hom (F.schemeGlueData.U c) F.schemeGlueData.glued,
      (forall c, IsOpenImmersion (j c)) ∧
      (forall x : F.schemeGlueData.glued, exists c, exists y, j c y = x) ∧
      (forall c d, exists e : Iso (F.schemeGlueData.V (c, d)) (pullback (j c) (j d)),
        e.hom ≫ pullback.fst _ _ = F.schemeGlueData.f c d ∧
        e.hom ≫ pullback.snd _ _ = F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c) ∧
      (forall c, j c ≫ base =
        Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial s R)))) ∧
      Smooth base ∧ IsProper base := by
  exact ⟨F.schemeBase, F.schemeGlueData.ι,
    F.schemeGlueData.ι_isOpenImmersion, F.schemeGlueData.ι_jointly_surjective,
    fun c d => ⟨F.schemeOverlapIso c d, F.schemeOverlapIso_fst c d,
      F.schemeOverlapIso_snd c d⟩,
    F.chart_schemeBase, F.smooth_schemeBase, F.proper_schemeBase⟩

end Projective.ToricChart.SmoothFan
