import PoleReduction.Toric.ToricProperAtlas
import PoleReduction.Toric.ToricChartSections

/-! # Finite intersections of toric charts

The intersection is an open subscheme of the glued fan scheme.
Its inverse image in any participating chart is the principal open obtained by
inverting the product of the pairwise overlap elements.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

local infixr:80 " >> " => CategoryTheory.CategoryStruct.comp
local infixr:10 " ~> " => Quiver.Hom
local infix:10 " ~= " => CategoryTheory.Iso
local notation "TOP" => Top.top
local notation "ID" => CategoryTheory.CategoryStruct.id
local notation:50 x " IN " s:50 => Membership.mem s x
local notation:50 x " NOTIN " s:50 => Not (Membership.mem s x)
local infixr:35 " AND " => And

namespace Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] {sigma : Type} [Fintype sigma] [DecidableEq sigma]
  {f : AddMonoidAlgebra R (sigma -> Int)} (F : SmoothFan f)

set_option backward.isDefEq.respectTransparency false in
private instance chart_isOpenImmersion (c : F.Cone) :
    IsOpenImmersion (F.schemeGlueData.openCover.f c) :=
  F.schemeGlueData.openCover.map_prop c

/-- The open image of each chart in the glued fan scheme. -/
def toricCover (c : F.Cone) : F.schemeGlueData.glued.Opens :=
  (F.schemeGlueData.openCover.f c).opensRange

lemma toricCover_eq_top : (iSup fun c => F.toricCover c) = TOP := by
  apply top_unique
  intro x _
  apply TopologicalSpace.Opens.mem_iSup.mpr
  cases F.schemeGlueData.openCover.exists_eq x with
  | intro c hc =>
    cases hc with
    | intro y hy =>
      exact Exists.intro c (Exists.intro y hy)

/-- The open intersection of a nonempty finite family of chart images. -/
def toricIntersectionOpen (I : FiniteOrderedCech.NonemptySet F.Cone) :
    F.schemeGlueData.glued.Opens := I.val.inf F.toricCover

/-- The scheme carried by the actual intersection of chart images. -/
abbrev toricIntersection (I : FiniteOrderedCech.NonemptySet F.Cone) : Scheme :=
  (F.toricIntersectionOpen I).toScheme

/-- The inclusion of the intersection into the glued fan scheme. -/
def toricIntersectionInclusion (I : FiniteOrderedCech.NonemptySet F.Cone) :
    F.toricIntersection I ~> F.schemeGlueData.glued :=
  F.schemeGlueData.glued.ofRestrict (F.toricIntersectionOpen I).isOpenEmbedding

set_option backward.isDefEq.respectTransparency false in
instance toricIntersectionInclusion_isOpenImmersion
    (I : FiniteOrderedCech.NonemptySet F.Cone) :
    IsOpenImmersion (F.toricIntersectionInclusion I) := by
  unfold toricIntersectionInclusion
  infer_instance

lemma toricIntersectionInclusion_range (I : FiniteOrderedCech.NonemptySet F.Cone) :
    Set.range (F.toricIntersectionInclusion I) = F.toricIntersectionOpen I :=
  Subtype.range_val

lemma toricIntersectionOpen_le (I : FiniteOrderedCech.NonemptySet F.Cone)
    (c : F.Cone) (hc : c IN I.val) :
    F.toricIntersectionOpen I <= (F.schemeGlueData.openCover.f c).opensRange :=
  Finset.inf_le hc

lemma toricIntersectionOpen_antitone {I J : FiniteOrderedCech.NonemptySet F.Cone}
    (h : I.val <= J.val) : F.toricIntersectionOpen J <= F.toricIntersectionOpen I := by
  exact Finset.le_inf fun c hc => F.toricIntersectionOpen_le J c (h hc)

set_option backward.isDefEq.respectTransparency false in
private lemma chart_preimage_chart (c d : F.Cone) :
    (TopologicalSpace.Opens.map (F.schemeGlueData.openCover.f c).base).obj
      (F.schemeGlueData.openCover.f d).opensRange =
      PrimeSpectrum.basicOpen (F.overlapElement c d) := by
  dsimp only [Scheme.GlueData.openCover]
  rw [<- Scheme.Hom.opensRange_pullbackFst]
  rw [<- Scheme.Hom.opensRange_comp_of_isIso (F.schemeOverlapIso c d).hom]
  simp only [F.schemeOverlapIso_fst c d]
  exact Scheme.Hom.opensRange_localizationAway
    (R := CommRingCat.of (MvPolynomial sigma R)) (F.overlapElement c d)

set_option backward.isDefEq.respectTransparency false in
lemma chart_preimage_toricIntersection (I : FiniteOrderedCech.NonemptySet F.Cone)
    (c : F.Cone) :
    (TopologicalSpace.Opens.map (F.schemeGlueData.openCover.f c).base).obj
      (F.toricIntersectionOpen I) =
      PrimeSpectrum.basicOpen (F.maximalInterElement I c) := by
  classical
  change (TopologicalSpace.Opens.map (F.schemeGlueData.openCover.f c).base).obj
    (I.val.inf fun d => (F.schemeGlueData.openCover.f d).opensRange) =
      PrimeSpectrum.basicOpen (I.val.prod fun d => F.overlapElement c d)
  induction I.val using Finset.induction_on with
  | empty => simp
  | @insert d s hd ih =>
    simp [Finset.inf_insert, Finset.prod_insert hd, PrimeSpectrum.basicOpen_mul,
      Scheme.Hom.preimage_inf, F.chart_preimage_chart, ih]

/-- The localization map into the chosen chart. -/
def toricIntersectionChartMap (I : FiniteOrderedCech.NonemptySet F.Cone) (c : F.Cone) :
    Spec (CommRingCat.of (Localization.Away (F.maximalInterElement I c))) ~>
      F.schemeGlueData.U c :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _))

set_option backward.isDefEq.respectTransparency false in
instance toricIntersectionChartMap_isOpenImmersion
    (I : FiniteOrderedCech.NonemptySet F.Cone) (c : F.Cone) :
    IsOpenImmersion (F.toricIntersectionChartMap I c) := by
  unfold toricIntersectionChartMap
  infer_instance

/-- The principal open mapped into the glued scheme through its chosen chart. -/
def toricIntersectionMap (I : FiniteOrderedCech.NonemptySet F.Cone) (c : F.Cone) :
    Spec (CommRingCat.of (Localization.Away (F.maximalInterElement I c))) ~>
      F.schemeGlueData.glued :=
  F.toricIntersectionChartMap I c >> F.schemeGlueData.openCover.f c

set_option backward.isDefEq.respectTransparency false in
instance toricIntersectionMap_isOpenImmersion
    (I : FiniteOrderedCech.NonemptySet F.Cone) (c : F.Cone) :
    IsOpenImmersion (F.toricIntersectionMap I c) := by
  unfold toricIntersectionMap
  infer_instance

set_option backward.isDefEq.respectTransparency false in
lemma toricIntersectionMap_opensRange (I : FiniteOrderedCech.NonemptySet F.Cone)
    (c : F.Cone) (hc : c IN I.val) :
    (F.toricIntersectionMap I c).opensRange = F.toricIntersectionOpen I := by
  dsimp only [toricIntersectionMap]
  rw [Scheme.Hom.opensRange_comp]
  have h := F.chart_preimage_toricIntersection I c
  have hLoc : (F.toricIntersectionChartMap I c).opensRange =
      PrimeSpectrum.basicOpen (F.maximalInterElement I c) :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (MvPolynomial sigma R)) _
  change (F.schemeGlueData.openCover.f c).opensFunctor.obj
    (F.toricIntersectionChartMap I c).opensRange = _
  rw [hLoc, <- h, Scheme.Hom.image_preimage_eq_opensRange_inf,
    inf_eq_right.mpr (F.toricIntersectionOpen_le I c hc)]

/-- The finite intersection, identified with its prescribed principal localization. -/
def toricIntersectionIso (I : FiniteOrderedCech.NonemptySet F.Cone)
    (c : F.Cone) (hc : c IN I.val) :
    F.toricIntersection I ~=
      Spec (CommRingCat.of (Localization.Away (F.maximalInterElement I c))) :=
  IsOpenImmersion.isoOfRangeEq (F.toricIntersectionInclusion I)
    (F.toricIntersectionMap I c)
    (by rw [F.toricIntersectionInclusion_range]; exact congrArg SetLike.coe
          (F.toricIntersectionMap_opensRange I c hc).symm)

instance toricIntersection_isAffine (I : FiniteOrderedCech.NonemptySet F.Cone) :
    IsAffine (F.toricIntersection I) := by
  cases I.property with
  | intro c hc =>
    exact IsAffine.of_isIso (F.toricIntersectionIso I c hc).hom

@[reassoc (attr := simp)]
lemma toricIntersectionIso_hom_inclusion (I : FiniteOrderedCech.NonemptySet F.Cone)
    (c : F.Cone) (hc : c IN I.val) :
    (F.toricIntersectionIso I c hc).hom >> F.toricIntersectionMap I c =
      (F.toricIntersectionInclusion I) :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

@[reassoc (attr := simp)]
lemma toricIntersectionIso_inv_inclusion (I : FiniteOrderedCech.NonemptySet F.Cone)
    (c : F.Cone) (hc : c IN I.val) :
    (F.toricIntersectionIso I c hc).inv >> (F.toricIntersectionInclusion I) =
      F.toricIntersectionMap I c :=
  IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Projection from the intersection into any participating chart. -/
def toricIntersectionProjection (I : FiniteOrderedCech.NonemptySet F.Cone)
    (c : F.Cone) (hc : c IN I.val) : F.toricIntersection I ~> F.schemeGlueData.U c :=
  IsOpenImmersion.lift (F.schemeGlueData.openCover.f c) (F.toricIntersectionInclusion I)
    (by rw [F.toricIntersectionInclusion_range]; exact F.toricIntersectionOpen_le I c hc)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma toricIntersectionProjection_inclusion (I : FiniteOrderedCech.NonemptySet F.Cone)
    (c : F.Cone) (hc : c IN I.val) :
    F.toricIntersectionProjection I c hc >> F.schemeGlueData.openCover.f c =
      (F.toricIntersectionInclusion I) :=
  IsOpenImmersion.lift_fac _ _ _

set_option backward.isDefEq.respectTransparency false in
lemma toricIntersectionProjection_eq (I : FiniteOrderedCech.NonemptySet F.Cone)
    (c : F.Cone) (hc : c IN I.val) :
    F.toricIntersectionProjection I c hc =
      (F.toricIntersectionIso I c hc).hom >> F.toricIntersectionChartMap I c := by
  rw [<- cancel_mono (F.schemeGlueData.openCover.f c), toricIntersectionProjection_inclusion,
    Category.assoc]
  exact (F.toricIntersectionIso_hom_inclusion I c hc).symm

/-- Geometric restriction from a larger family of charts to a smaller one. -/
def toricIntersectionRestriction {I J : FiniteOrderedCech.NonemptySet F.Cone}
    (h : I.val <= J.val) : F.toricIntersection J ~> F.toricIntersection I :=
  F.schemeGlueData.glued.homOfLE (F.toricIntersectionOpen_antitone h)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma toricIntersectionRestriction_inclusion {I J : FiniteOrderedCech.NonemptySet F.Cone}
    (h : I.val <= J.val) :
    F.toricIntersectionRestriction h >> (F.toricIntersectionInclusion I) =
      (F.toricIntersectionInclusion J) := by
  exact IsOpenImmersion.lift_fac _ _ _

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma toricIntersectionRestriction_projection {I J : FiniteOrderedCech.NonemptySet F.Cone}
    (h : I.val <= J.val) (c : F.Cone) (hc : c IN I.val) :
    F.toricIntersectionRestriction h >> F.toricIntersectionProjection I c hc =
      F.toricIntersectionProjection J c (h hc) := by
  rw [<- cancel_mono (F.schemeGlueData.openCover.f c)]
  simp


private lemma intersection_overlap_unit (I : FiniteOrderedCech.NonemptySet F.Cone)
    (c d : F.Cone) (hd : d IN I.val) :
    IsUnit (algebraMap (MvPolynomial sigma R)
      (Localization.Away (F.maximalInterElement I c)) (F.overlapElement c d)) := by
  classical
  exact IsLocalization.Away.isUnit_of_dvd (F.maximalInterElement I c)
    (Finset.dvd_prod_of_mem _ hd)

private def intersectionToOverlap (I : FiniteOrderedCech.NonemptySet F.Cone)
    (c d : F.Cone) (hd : d IN I.val) :
    AlgHom R (Localization.Away (F.overlapElement c d))
      (Localization.Away (F.maximalInterElement I c)) :=
  IsLocalization.Away.liftAlgHom _ (f := IsScalarTower.toAlgHom R _ _)
    (F.intersection_overlap_unit I c d hd)

@[simp] private lemma intersectionToOverlap_algebraMap
    (I : FiniteOrderedCech.NonemptySet F.Cone) (c d : F.Cone) (hd : d IN I.val)
    (p : MvPolynomial sigma R) :
    F.intersectionToOverlap I c d hd (algebraMap _ _ p) = algebraMap _ _ p :=
  IsLocalization.Away.lift_eq _ (F.intersection_overlap_unit I c d hd) p

/-- The coordinate map from a principal intersection to another participating chart. -/
def toricIntersectionCoordinateMap (I : FiniteOrderedCech.NonemptySet F.Cone)
    (c d : F.Cone) (hd : d IN I.val) :
    AlgHom R (MvPolynomial sigma R) (Localization.Away (F.maximalInterElement I c)) :=
  (F.intersectionToOverlap I c d hd).comp
    ((F.overlapHom c d).comp (IsScalarTower.toAlgHom R _ _))

@[simp] lemma toricIntersectionCoordinateMap_X
    (I : FiniteOrderedCech.NonemptySet F.Cone) (c d : F.Cone) (hd : d IN I.val)
    (i : sigma) :
    F.toricIntersectionCoordinateMap I c d hd (X i) =
      F.transitionPoint c d (fun j => algebraMap (MvPolynomial sigma R)
        (Localization.Away (F.maximalInterElement I c)) (X j)) i := by
  change F.intersectionToOverlap I c d hd
    (F.overlapHom c d (algebraMap _ _ (X i))) = _
  rw [F.overlapHom_X]
  change (F.intersectionToOverlap I c d hd).toRingHom
    (F.transitionPoint c d (F.overlapPoint c d) i) = _
  rw [F.map_transitionPoint (F.intersectionToOverlap I c d hd).toRingHom c d _
    (F.isUnit_overlapPoint c d)]
  simp

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma toricIntersectionCoordinateMap_inclusion
    (I : FiniteOrderedCech.NonemptySet F.Cone) (c d : F.Cone) (hd : d IN I.val) :
    Spec.map (CommRingCat.ofHom (F.toricIntersectionCoordinateMap I c d hd).toRingHom) >>
      F.schemeGlueData.openCover.f d = F.toricIntersectionMap I c := by
  have ht : Spec.map (CommRingCat.ofHom
      (F.toricIntersectionCoordinateMap I c d hd).toRingHom) =
      Spec.map (CommRingCat.ofHom (F.intersectionToOverlap I c d hd).toRingHom) >>
        F.schemeGlueData.t c d >> F.schemeGlueData.f d c := by
    change Spec.map (CommRingCat.ofHom
        (F.toricIntersectionCoordinateMap I c d hd).toRingHom) =
      Spec.map (CommRingCat.ofHom (F.intersectionToOverlap I c d hd).toRingHom) >>
        Spec.map (CommRingCat.ofHom (F.overlapHom c d).toRingHom) >>
          Spec.map (CommRingCat.ofHom (algebraMap _ _))
    rw [<- Spec.map_comp, <- Spec.map_comp]
    rfl
  rw [ht, Category.assoc, Category.assoc]
  dsimp only [Scheme.GlueData.openCover]
  erw [F.schemeGlueData.glue_condition c d]
  rw [<- Category.assoc]
  congr 1
  change Spec.map (CommRingCat.ofHom (F.intersectionToOverlap I c d hd).toRingHom) >>
    Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial sigma R)
      (Localization.Away (F.overlapElement c d)))) = F.toricIntersectionChartMap I c
  rw [<- Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  exact F.intersectionToOverlap_algebraMap I c d hd p

set_option backward.isDefEq.respectTransparency false in
lemma toricIntersectionProjection_coordinates
    (I : FiniteOrderedCech.NonemptySet F.Cone) (c d : F.Cone)
    (hc : c IN I.val) (hd : d IN I.val) :
    (F.toricIntersectionIso I c hc).inv >> F.toricIntersectionProjection I d hd =
      Spec.map (CommRingCat.ofHom (F.toricIntersectionCoordinateMap I c d hd).toRingHom) := by
  rw [<- cancel_mono (F.schemeGlueData.openCover.f d)]
  simp only [Category.assoc, toricIntersectionProjection_inclusion,
    toricIntersectionIso_inv_inclusion, toricIntersectionCoordinateMap_inclusion]

private lemma intersection_coordinate_unit (I : FiniteOrderedCech.NonemptySet F.Cone)
    (c : F.Cone) (i : sigma) (hi : Exists fun a => a IN I.val AND i NOTIN F.commonRays c a) :
    IsUnit (algebraMap (MvPolynomial sigma R)
      (Localization.Away (F.maximalInterElement I c)) (X i)) := by
  classical
  cases hi with
  | intro a ha =>
    cases ha with
    | intro ha hi =>
      apply IsLocalization.Away.isUnit_of_dvd (F.maximalInterElement I c)
      exact (Finset.dvd_prod_of_mem (fun j => (X j : MvPolynomial sigma R))
        (Finset.mem_compl.mpr hi)).trans (Finset.dvd_prod_of_mem _ ha)

private lemma intersection_restriction_unit {I J : FiniteOrderedCech.NonemptySet F.Cone}
    (h : I.val <= J.val) (c d : F.Cone) (hc : c IN I.val) :
    IsUnit (F.toricIntersectionCoordinateMap J d c (h hc) (F.maximalInterElement I c)) := by
  classical
  let x : sigma -> Localization.Away (F.maximalInterElement J d) :=
    fun j => algebraMap (MvPolynomial sigma R) _ (X j)
  have hx : forall j, j NOTIN F.commonRays d c -> IsUnit (x j) :=
    fun j hj => F.intersection_coordinate_unit J d j (Exists.intro c (And.intro (h hc) hj))
  have hy : forall a, a IN I.val -> forall i, i NOTIN F.commonRays c a ->
      IsUnit (F.transitionPoint d c x i) := by
    intro a ha i hi
    by_cases hicd : i IN F.commonRays c d
    case pos =>
      cases F.mem_commonRays.mp hicd with
      | intro j hji =>
        have hja : j NOTIN F.commonRays d a := by
          intro hja
          cases F.mem_commonRays.mp hja with
          | intro l hl =>
            exact hi (F.mem_commonRays.mpr (Exists.intro l (hl.trans hji)))
        cases F.transitionPoint_common d c x hx j i hji.symm with
        | intro v hv =>
          rw [hv]
          exact v.isUnit.mul
            (F.intersection_coordinate_unit J d j (Exists.intro a (And.intro (h ha) hja)))
    case neg => exact F.isUnit_transitionPoint d c x hx i hicd
  change IsUnit ((F.toricIntersectionCoordinateMap J d c (h hc)).toMonoidHom
    (I.val.prod fun a => F.overlapElement c a))
  rw [map_prod]
  apply IsUnit.prod_iff.mpr
  intro a ha
  change IsUnit ((F.toricIntersectionCoordinateMap J d c (h hc)).toMonoidHom
    ((Compl.compl (F.commonRays c a)).prod fun i => (X i : MvPolynomial sigma R)))
  rw [map_prod]
  apply IsUnit.prod_iff.mpr
  intro i hi
  change IsUnit (F.toricIntersectionCoordinateMap J d c (h hc) (X i))
  rw [F.toricIntersectionCoordinateMap_X]
  exact hy a ha i (Finset.mem_compl.mp hi)

/-- Localization and change of anchor for nested finite chart intersections. -/
def toricIntersectionRingMap {I J : FiniteOrderedCech.NonemptySet F.Cone}
    (h : I.val <= J.val) (c d : F.Cone) (hc : c IN I.val) :
    AlgHom R (Localization.Away (F.maximalInterElement I c))
      (Localization.Away (F.maximalInterElement J d)) :=
  IsLocalization.Away.liftAlgHom _ (F.intersection_restriction_unit h c d hc)

@[simp] lemma toricIntersectionRingMap_algebraMap
    {I J : FiniteOrderedCech.NonemptySet F.Cone}
    (h : I.val <= J.val) (c d : F.Cone) (hc : c IN I.val) (p : MvPolynomial sigma R) :
    F.toricIntersectionRingMap h c d hc (algebraMap _ _ p) =
      F.toricIntersectionCoordinateMap J d c (h hc) p :=
  IsLocalization.Away.lift_eq _ (F.intersection_restriction_unit h c d hc) p

@[simp] lemma toricIntersectionRingMap_X {I J : FiniteOrderedCech.NonemptySet F.Cone}
    (h : I.val <= J.val) (c d : F.Cone) (hc : c IN I.val) (i : sigma) :
    F.toricIntersectionRingMap h c d hc (algebraMap (MvPolynomial sigma R) _ (X i)) =
      F.transitionPoint d c (fun j => algebraMap (MvPolynomial sigma R)
        (Localization.Away (F.maximalInterElement J d)) (X j)) i := by
  rw [F.toricIntersectionRingMap_algebraMap, F.toricIntersectionCoordinateMap_X]

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma toricIntersectionRingMap_inclusion {I J : FiniteOrderedCech.NonemptySet F.Cone}
    (h : I.val <= J.val) (c d : F.Cone) (hc : c IN I.val) :
    Spec.map (CommRingCat.ofHom (F.toricIntersectionRingMap h c d hc).toRingHom) >>
      F.toricIntersectionMap I c = F.toricIntersectionMap J d := by
  have he : Spec.map (CommRingCat.ofHom
      (F.toricIntersectionRingMap h c d hc).toRingHom) >>
      F.toricIntersectionChartMap I c =
      Spec.map (CommRingCat.ofHom
        (F.toricIntersectionCoordinateMap J d c (h hc)).toRingHom) := by
    rw [toricIntersectionChartMap, <- Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    exact F.toricIntersectionRingMap_algebraMap h c d hc p
  rw [toricIntersectionMap, <- Category.assoc, he,
    F.toricIntersectionCoordinateMap_inclusion]

lemma toricIntersectionRestriction_naturality
    {I J : FiniteOrderedCech.NonemptySet F.Cone}
    (h : I.val <= J.val) (c d : F.Cone) (hc : c IN I.val) (hd : d IN J.val) :
    F.toricIntersectionRestriction h >> (F.toricIntersectionIso I c hc).hom =
      (F.toricIntersectionIso J d hd).hom >>
        Spec.map (CommRingCat.ofHom (F.toricIntersectionRingMap h c d hc).toRingHom) := by
  rw [<- cancel_mono (F.toricIntersectionMap I c)]
  simp only [Category.assoc, toricIntersectionIso_hom_inclusion,
    toricIntersectionRestriction_inclusion, toricIntersectionRingMap_inclusion]

lemma toricIntersectionRestriction_coordinates
    {I J : FiniteOrderedCech.NonemptySet F.Cone}
    (h : I.val <= J.val) (c d : F.Cone) (hc : c IN I.val) (hd : d IN J.val) :
    (F.toricIntersectionIso J d hd).inv >> F.toricIntersectionRestriction h >>
      (F.toricIntersectionIso I c hc).hom =
        Spec.map (CommRingCat.ofHom (F.toricIntersectionRingMap h c d hc).toRingHom) := by
  rw [F.toricIntersectionRestriction_naturality h c d hc hd]
  simp

set_option backward.isDefEq.respectTransparency false in
lemma toricIntersection_anchor_change (I : FiniteOrderedCech.NonemptySet F.Cone)
    (c d : F.Cone) (hc : c IN I.val) (hd : d IN I.val) :
    (F.toricIntersectionIso I d hd).inv >> (F.toricIntersectionIso I c hc).hom =
      Spec.map (CommRingCat.ofHom
        (F.toricIntersectionRingMap (I := I) (J := I) (fun _ h => h) c d hc).toRingHom) := by
  simpa only [toricIntersectionRestriction, Scheme.homOfLE_rfl, Category.id_comp]
    using F.toricIntersectionRestriction_coordinates (fun _ h => h) c d hc hd

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma toricIntersectionRestriction_refl (I : FiniteOrderedCech.NonemptySet F.Cone) :
    F.toricIntersectionRestriction (I := I) (J := I) (fun _ h => h) = ID _ := by
  simp [toricIntersectionRestriction]

@[reassoc (attr := simp)]
lemma toricIntersectionRestriction_trans
    {I J K : FiniteOrderedCech.NonemptySet F.Cone}
    (h : I.val <= J.val) (k : J.val <= K.val) :
    F.toricIntersectionRestriction k >> F.toricIntersectionRestriction h =
      F.toricIntersectionRestriction (h.trans k) := by
  rw [<- cancel_mono (F.toricIntersectionInclusion I)]
  simp


lemma toricIntersectionRingMap_comp
    {I J K : FiniteOrderedCech.NonemptySet F.Cone}
    (h : I.val <= J.val) (k : J.val <= K.val) (c d e : F.Cone)
    (hc : c IN I.val) (hd : d IN J.val) :
    (F.toricIntersectionRingMap k d e hd).comp (F.toricIntersectionRingMap h c d hc) =
      F.toricIntersectionRingMap (h.trans k) c e hc := by
  have he : CommRingCat.ofHom
      ((F.toricIntersectionRingMap k d e hd).comp
        (F.toricIntersectionRingMap h c d hc)).toRingHom =
      CommRingCat.ofHom (F.toricIntersectionRingMap (h.trans k) c e hc).toRingHom := by
    apply Spec.map_injective
    rw [show CommRingCat.ofHom
      ((F.toricIntersectionRingMap k d e hd).comp
        (F.toricIntersectionRingMap h c d hc)).toRingHom =
      CommRingCat.ofHom (F.toricIntersectionRingMap h c d hc).toRingHom >>
        CommRingCat.ofHom (F.toricIntersectionRingMap k d e hd).toRingHom from rfl,
      Spec.map_comp]
    rw [<- cancel_mono (F.toricIntersectionMap I c)]
    simp only [Category.assoc, toricIntersectionRingMap_inclusion]
  apply AlgHom.ext
  intro x
  exact congrArg (fun phi => phi.hom x) he

@[simp] lemma toricIntersectionRingMap_refl
    (I : FiniteOrderedCech.NonemptySet F.Cone) (c : F.Cone) (hc : c IN I.val) :
    F.toricIntersectionRingMap (I := I) (J := I) (fun _ h => h) c c hc = AlgHom.id R _ := by
  apply IsLocalization.algHom_ext (Submonoid.powers (F.maximalInterElement I c))
  apply MvPolynomial.algHom_ext
  intro i
  change F.toricIntersectionRingMap (fun _ h => h) c c hc (algebraMap _ _ (X i)) = _
  rw [F.toricIntersectionRingMap_X, F.transitionPoint_self]
  rfl

variable [IsDomain R]

lemma toricIntersectionRingMap_laurent
    {I J : FiniteOrderedCech.NonemptySet F.Cone}
    (h : I.val <= J.val) (c d : F.Cone) (hc : c IN I.val) (hd : d IN J.val) :
    (F.maximalInterToLaurent J d).comp (F.toricIntersectionRingMap h c d hc) =
      F.maximalInterToLaurent I c := by
  cases F.exists_maximalRestriction h c d hc hd with
  | intro phi hphi =>
    cases hphi with
    | intro hphi hX =>
      have he : F.toricIntersectionRingMap h c d hc = phi := by
        apply IsLocalization.algHom_ext (Submonoid.powers (F.maximalInterElement I c))
        apply MvPolynomial.algHom_ext
        intro i
        change F.toricIntersectionRingMap h c d hc (algebraMap _ _ (X i)) =
          phi (algebraMap _ _ (X i))
        rw [F.toricIntersectionRingMap_X, hX]
      rw [he, hphi]

lemma toricIntersectionRingMap_eq_existing
    {I J : FiniteOrderedCech.NonemptySet F.Cone}
    (h : I.val <= J.val) (c d : F.Cone) (hc : c IN I.val) (hd : d IN J.val)
    (phi : AlgHom R (Localization.Away (F.maximalInterElement I c))
      (Localization.Away (F.maximalInterElement J d)))
    (hphi : (F.maximalInterToLaurent J d).comp phi = F.maximalInterToLaurent I c) :
    F.toricIntersectionRingMap h c d hc = phi := by
  apply AlgHom.ext
  intro x
  apply F.maximalInterToLaurent_injective J d
  exact congrArg (fun psi => psi x)
    ((F.toricIntersectionRingMap_laurent h c d hc hd).trans hphi.symm)

end Projective.ToricChart.SmoothFan
