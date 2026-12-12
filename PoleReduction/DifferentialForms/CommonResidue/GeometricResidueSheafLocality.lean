import PoleReduction.DifferentialForms.CommonResidue.StrictSNCCoordinates
import PoleReduction.DifferentialForms.CommonResidue.SNCFiniteAtlas
import PoleReduction.DifferentialForms.SheafBaseLinear
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Gluing actual sheaf maps on adapted affine charts

The basis is obtained from the geometric SNC hypotheses. This module supplies
restriction, extension from that basis, and section locality independently of
the logarithmic sheaf comparisons.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Projective.GeometricCohomology

namespace Projective.CommonResidue.GeometricSNC

open TopologicalSpace Projective.GeometricCohomology

variable {R : Type} [CommRing R]

variable {n : Nat} (G : RelativeStrictSNCPair R n)

def sectionRestrict (F : G.X.Modules) {U V : G.X.Opens} (h : V <= U) :
    LinearMap (RingHom.id R) (Sec G F U) (Sec G F V) :=
  (((baseLinear G.toBase).obj F).obj.map (homOfLE h).op).hom

theorem sectionRestrict_apply (F : G.X.Modules) {U V : G.X.Opens}
    (h : V <= U) (a : Sec G F U) :
    sectionRestrict G F h a = F.presheaf.map (homOfLE h).op a := rfl

theorem sectionRestrict_refl (F : G.X.Modules) (U : G.X.Opens) :
    sectionRestrict G F (le_refl U) = LinearMap.id := by
  have h : (homOfLE (le_refl U)).op = CategoryStruct.id (op U) :=
    Subsingleton.elim _ _
  unfold sectionRestrict
  rw [h]
  exact congrArg ModuleCat.Hom.hom
    (((baseLinear G.toBase).obj F).obj.map_id (op U))

theorem sectionRestrict_comp (F : G.X.Modules) {U V W : G.X.Opens}
    (h : V <= U) (k : W <= V) :
    (sectionRestrict G F k).comp (sectionRestrict G F h) =
      sectionRestrict G F (k.trans h) := by
  have hcomp : (homOfLE (k.trans h)).op =
      CategoryStruct.comp (homOfLE h).op (homOfLE k).op :=
    Subsingleton.elim _ _
  unfold sectionRestrict
  rw [hcomp, Functor.map_comp]
  rfl

def sectionMap {F H : G.X.Modules}
    (f : Quiver.Hom ((baseLinear G.toBase).obj F) ((baseLinear G.toBase).obj H))
    (U : G.X.Opens) : LinearMap (RingHom.id R) (Sec G F U) (Sec G H U) :=
  (f.hom.app (op U)).hom

theorem sectionMap_restrict {F H : G.X.Modules}
    (f : Quiver.Hom ((baseLinear G.toBase).obj F) ((baseLinear G.toBase).obj H))
    {U V : G.X.Opens} (h : V <= U) (a : Sec G F U) :
    sectionRestrict G H h (sectionMap G f U a) =
      sectionMap G f V (sectionRestrict G F h a) := by
  exact congrArg
    (fun k : Quiver.Hom (Sec G F U) (Sec G H V) => k.hom a)
    (f.hom.naturality (homOfLE h).op).symm

structure AdaptedAffineChart where
  U : G.X.affineOpens
  chart : AdaptedChartOn G U

def adaptedAffineBasis (c : AdaptedAffineChart G) : G.X.Opens := c.U.val

theorem exists_adaptedAffine_le (W : G.X.Opens) (x : G.X)
    (hx : Membership.mem W x) :
    exists U : G.X.affineOpens, And (Membership.mem U.val x)
      (And (U.val <= W) (Nonempty (AdaptedChartOn G U))) := by
  obtain ⟨V, ⟨hxV, hV⟩⟩ :=
    sncAt_exists_good_affine (beta G) G.boundary G.transverse x
      (relativeStrictSNC_SNCAt G x)
  choose U hU hxU hUV using exists_isAffineOpen_mem_and_subset
    (X := G.X) (U := Min.min V.val W) (x := x) (And.intro hxV hx)
  refine Exists.intro (Subtype.mk U hU)
    (And.intro hxU (And.intro (hUV.trans inf_le_right) ?_))
  exact good_restrict (beta G) G.boundary G.transverse
    (hUV.trans inf_le_left) hV

theorem adaptedAffineBasis_isBasis :
    Opens.IsBasis (Set.range (adaptedAffineBasis G)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro W x hx
  obtain ⟨U, ⟨hxU, ⟨hUW, hC⟩⟩⟩ :=
    exists_adaptedAffine_le G W x hx
  let c : AdaptedAffineChart G := { U := U, chart := Classical.choice hC }
  exact Exists.intro U.val
    (And.intro (Exists.intro c rfl) (And.intro hxU hUW))

def adaptedSectionTransformation (F H : G.X.Modules)
    (d : forall c : AdaptedAffineChart G,
      Quiver.Hom (Sec G F c.U.val) (Sec G H c.U.val))
    (hn : forall c e : AdaptedAffineChart G, forall h : e.U.val <= c.U.val,
      CategoryStruct.comp
        (((baseLinear G.toBase).obj F).obj.map (homOfLE h).op) (d e) =
      CategoryStruct.comp (d c)
        (((baseLinear G.toBase).obj H).obj.map (homOfLE h).op)) :
    Quiver.Hom
      (((inducedFunctor (adaptedAffineBasis G)).op).comp
        ((baseLinear G.toBase).obj F).obj)
      (((inducedFunctor (adaptedAffineBasis G)).op).comp
        ((baseLinear G.toBase).obj H).obj) where
  app c := d c.unop
  naturality c e f := by
    change CategoryStruct.comp
      (((baseLinear G.toBase).obj F).obj.map f.unop.hom.op) (d e.unop) =
      CategoryStruct.comp (d c.unop)
        (((baseLinear G.toBase).obj H).obj.map f.unop.hom.op)
    have hf : f.unop.hom = homOfLE f.unop.hom.le := Subsingleton.elim _ _
    rw [hf]
    exact hn c.unop e.unop f.unop.hom.le

def glueAdaptedSectionMaps (F H : G.X.Modules)
    (d : forall c : AdaptedAffineChart G,
      Quiver.Hom (Sec G F c.U.val) (Sec G H c.U.val))
    (hn : forall c e : AdaptedAffineChart G, forall h : e.U.val <= c.U.val,
      CategoryStruct.comp
        (((baseLinear G.toBase).obj F).obj.map (homOfLE h).op) (d e) =
      CategoryStruct.comp (d c)
        (((baseLinear G.toBase).obj H).obj.map (homOfLE h).op)) :
    Quiver.Hom ((baseLinear G.toBase).obj F) ((baseLinear G.toBase).obj H) :=
  { hom := TopCat.Sheaf.restrictHomEquivHom
      ((baseLinear G.toBase).obj F).obj ((baseLinear G.toBase).obj H)
      (adaptedAffineBasis_isBasis G) (adaptedSectionTransformation G F H d hn) }

theorem glueAdaptedSectionMaps_app (F H : G.X.Modules)
    (d : forall c : AdaptedAffineChart G,
      Quiver.Hom (Sec G F c.U.val) (Sec G H c.U.val))
    (hn : forall c e : AdaptedAffineChart G, forall h : e.U.val <= c.U.val,
      CategoryStruct.comp
        (((baseLinear G.toBase).obj F).obj.map (homOfLE h).op) (d e) =
      CategoryStruct.comp (d c)
        (((baseLinear G.toBase).obj H).obj.map (homOfLE h).op))
    (c : AdaptedAffineChart G) :
    (glueAdaptedSectionMaps G F H d hn).hom.app (op c.U.val) = d c := by
  dsimp only [glueAdaptedSectionMaps]
  simpa only [adaptedSectionTransformation, adaptedAffineBasis] using TopCat.Sheaf.extend_hom_app
    ((baseLinear G.toBase).obj F).obj ((baseLinear G.toBase).obj H)
    (adaptedAffineBasis_isBasis G) (adaptedSectionTransformation G F H d hn) c

theorem adaptedSheafHom_ext (F H : G.X.Modules)
    {f g : Quiver.Hom ((baseLinear G.toBase).obj F) ((baseLinear G.toBase).obj H)}
    (h : forall c : AdaptedAffineChart G,
      f.hom.app (op c.U.val) = g.hom.app (op c.U.val)) : f = g := by
  apply CategoryTheory.Sheaf.hom_ext
  exact TopCat.Sheaf.hom_ext _ _ (adaptedAffineBasis_isBasis G) h

theorem adaptedSections_ext (F : G.X.Modules) (U : G.X.Opens)
    (a b : Sec G F U)
    (h : forall c : AdaptedAffineChart G, forall hc : c.U.val <= U,
      sectionRestrict G F hc a = sectionRestrict G F hc b) : a = b := by
  classical
  have hloc : forall x : U, exists c : AdaptedAffineChart G,
      And (Membership.mem c.U.val (x : G.X)) (c.U.val <= U) := by
    intro x
    obtain ⟨V, ⟨hxV, ⟨hVU, hC⟩⟩⟩ :=
      exists_adaptedAffine_le G U x.val x.property
    exact Exists.intro { U := V, chart := Classical.choice hC } (And.intro hxV hVU)
  choose c hx hsub using hloc
  refine ((baseLinear G.toBase).obj F).eq_of_locally_eq'
    (U := fun x : U => (c x).U.val) U
    (fun x => homOfLE (hsub x)) ?_ a b ?_
  next =>
    intro x hxU
    exact Opens.mem_iSup.mpr (Exists.intro (Subtype.mk x hxU) (hx (Subtype.mk x hxU)))
  next =>
    intro x
    exact h (c x) (hsub x)

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
  (U : G.X.affineOpens) (C : AdaptedChartOn G U)

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat}
  (G : RelativeStrictSNCPair R n)

theorem exists_finiteAdaptedRefinement (U : G.X.affineOpens) :
    exists s : Finset (AdaptedAffineChart G),
      And (forall c, Membership.mem s c -> c.U.val <= U.val)
        (forall x : G.X, Membership.mem U.val x ->
          exists c, And (Membership.mem s c) (Membership.mem c.U.val x)) := by
  classical
  have hlocal : forall x : U.val, exists c : AdaptedAffineChart G,
      And (Membership.mem c.U.val (x : G.X)) (c.U.val <= U.val) := by
    intro x
    obtain ⟨V, ⟨hxV, ⟨hVU, hC⟩⟩⟩ :=
      exists_adaptedAffine_le G U.val x.val x.property
    exact Exists.intro { U := V, chart := Classical.choice hC }
      (And.intro hxV hVU)
  choose c hx hsub using hlocal
  have hcover : (U.val : Set G.X) <=
      Set.iUnion (fun x : U.val => ((c x).U.val : Set G.X)) := by
    intro x hxU
    exact Set.mem_iUnion.mpr
      (Exists.intro (Subtype.mk x hxU) (hx (Subtype.mk x hxU)))
  obtain ⟨t, ht⟩ := U.property.isCompact.elim_finite_subcover
    (fun x : U.val => ((c x).U.val : Set G.X))
    (fun x => (c x).U.val.isOpen) hcover
  refine Exists.intro (t.image c) (And.intro ?_ ?_)
  next =>
    intro d hd
    obtain ⟨x, ⟨_hxt, hxd⟩⟩ := Finset.mem_image.mp hd
    rw [<- hxd]
    exact hsub x
  next =>
    intro x hxU
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (ht hxU)
    obtain ⟨hyt, hxy⟩ := Set.mem_iUnion.mp hy
    exact Exists.intro (c y)
      (And.intro (Finset.mem_image.mpr (Exists.intro y (And.intro hyt rfl))) hxy)

end Projective.CommonResidue.GeometricSNC

