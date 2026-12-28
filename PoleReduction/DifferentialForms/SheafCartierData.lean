import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Effective Cartier ideals

An effective Cartier ideal has a regular generator near each point.
Flat pullback preserves regular multiplication on affine sections.
-/

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

local notation3 "Gamma(" X ", " U ")" =>
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace X)))).obj
      (Opposite.op U)

universe u

private abbrev openInclusion {X : Scheme.{u}} (U : X.Opens) :
    Quiver.Hom U.toScheme X := CategoryTheory.over U.toScheme X

private instance {X : Scheme.{u}} (U : X.Opens) : IsOpenImmersion (openInclusion U) :=
  by
    rw [openInclusion, Scheme.Opens.over_def]
    infer_instance

def IsEffectiveCartierIdeal (X : Scheme.{u}) (I : X.IdealSheafData) : Prop :=
  forall x : X, Exists fun U : X.affineOpens =>
    And (Membership.mem U.1 x) (Exists fun t : Gamma(X, U) =>
      And (I.ideal U = Ideal.span {t})
        (Function.Injective (fun a : Gamma(X, U) => t * a)))

def EffectiveCartierData (X : Scheme.{u}) :=
  { I : X.IdealSheafData // IsEffectiveCartierIdeal X I }

def zeroCartierData (X : Scheme.{u}) : EffectiveCartierData X :=
  Subtype.mk Top.top fun x => by
    choose U hU hx hsubset using exists_isAffineOpen_mem_and_subset
      (X := X) (U := Top.top) (x := x) (by trivial)
    refine Exists.intro (Subtype.mk U hU) (And.intro hx (Exists.intro 1 (And.intro ?_ ?_)))
    next => simp
    next => intro a b h; simpa only [one_mul] using h

private theorem ideal_comap_top {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (I : Y.IdealSheafData) (f : Quiver.Hom X Y) :
    (I.comap f).ideal (Subtype.mk Top.top (isAffineOpen_top X)) =
      (I.ideal (Subtype.mk Top.top (isAffineOpen_top Y))).map f.appTop.hom := by
  apply le_antisymm
  next =>
    have h : I.comap f <= Scheme.IdealSheafData.ofIdealTop
        ((I.ideal (Subtype.mk Top.top (isAffineOpen_top Y))).map f.appTop.hom) := by
      rw [<- Scheme.IdealSheafData.le_map_iff_comap_le]
      apply Scheme.IdealSheafData.le_of_isAffine
      rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
      convert! (Ideal.le_comap_map (I := I.ideal (Subtype.mk Top.top (isAffineOpen_top Y)))
        (f := f.appTop.hom)) using 1
      simp
      rfl
    simpa using h (Subtype.mk Top.top (isAffineOpen_top X))
  next =>
    rw [Ideal.map_le_iff_le_comap]
    have h := I.le_map_comap f
    have hh := h (Subtype.mk Top.top (isAffineOpen_top Y))
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom] at hh
    exact hh

private theorem ideal_comap_open_top {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) :
    (I.comap (openInclusion U.1)).ideal
        (show U.1.toScheme.affineOpens from Subtype.mk Top.top (isAffineOpen_top U.1.toScheme)) =
      (I.ideal U).map U.1.topIso.inv.hom := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have hIso : (openInclusion U.1).appIso (Top.top : U.1.toScheme.Opens) = Iso.refl _ :=
    X.ofRestrict_appIso _ _
  rw [hIso]
  simp only [Iso.refl_inv]
  have himage : (openInclusion U.1).opensFunctor.obj Top.top = U.1 :=
    U.1.isOpenEmbedding_obj_top
  convert! (I.map_ideal
    (U := Subtype.mk ((openInclusion U.1).opensFunctor.obj Top.top)
      ((isAffineOpen_top U.1.toScheme).image_of_isOpenImmersion
        (openInclusion U.1)))
    (V := U) (show (Subtype.mk _ _ : X.affineOpens) <= U from himage.le)).symm using 1

private theorem ideal_comap_affine {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (f : Quiver.Hom X Y) (U : Y.affineOpens) (V : X.affineOpens)
    (e : V.1 <= (TopologicalSpace.Opens.map f.base).obj U.1) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U V e).hom := by
  have h := ideal_comap_top (I.comap (openInclusion U.1)) (f.resLE U V e)
  have he : CategoryStruct.comp (f.resLE U V e) (openInclusion U.1) =
      CategoryStruct.comp (openInclusion V.1) f := by simp [openInclusion]
  rw [<- Scheme.IdealSheafData.comap_comp, he,
    Scheme.IdealSheafData.comap_comp, ideal_comap_open_top, ideal_comap_open_top] at h
  have hh := congrArg (Ideal.map V.1.topIso.hom.hom) h
  simp only [Ideal.map_map, <- CommRingCat.hom_comp, Scheme.Hom.appTop,
    Scheme.Hom.resLE_app_top, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, CommRingCat.hom_id, Ideal.map_id] at hh
  exact hh

private theorem flat_mul_injective {R S : Type u} [CommRing R] [CommRing S]
    (f : RingHom R S) (hf : f.Flat) (t : R)
    (ht : Function.Injective (fun a : R => t * a)) :
    Function.Injective (fun a : S => f t * a) := by
  let := f.toAlgebra
  let : Module.Flat R S := hf
  have hreg : IsRegular t := (Commute.isRegular_iff (fun a => mul_comm t a)).mpr ht
  have h := Module.Flat.isSMulRegular_of_isRegular (M := S) hreg
  simpa only [IsSMulRegular, Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h

def effectiveCartierData_flatPullback {X Y : Scheme.{u}} (D : EffectiveCartierData X)
    (f : Quiver.Hom Y X) [Flat f] : EffectiveCartierData Y :=
  Subtype.mk (D.val.comap f) fun y => by
    choose U hy t ht hreg using D.property (f y)
    choose V hV hyV hVU using exists_isAffineOpen_mem_and_subset
      (X := Y) (U := (TopologicalSpace.Opens.map f.base).obj U.1) (x := y) hy
    refine Exists.intro (Subtype.mk V hV)
      (And.intro hyV (Exists.intro ((f.appLE U V hVU).hom t) (And.intro ?_ ?_)))
    next =>
      rw [ideal_comap_affine D.val f U (Subtype.mk V hV) hVU, ht, Ideal.map_span]
      simp only [Set.image_singleton]
    next => exact flat_mul_injective (f.appLE U V hVU).hom (f.flat_appLE U.2 hV hVU) t hreg

@[simp]
theorem zeroCartierData_val (X : Scheme.{u}) : (zeroCartierData X).val = Top.top := rfl

theorem zeroCartierData_ideal (X : Scheme.{u}) (U : X.affineOpens) :
    (zeroCartierData X).val.ideal U = Ideal.span {1} := by
  simp

@[simp]
theorem effectiveCartierData_flatPullback_val {X Y : Scheme.{u}}
    (D : EffectiveCartierData X) (f : Quiver.Hom Y X) [Flat f] :
    (effectiveCartierData_flatPullback D f).val = D.val.comap f := rfl

@[simp]
theorem effectiveCartierData_flatPullback_id {X : Scheme.{u}}
    (D : EffectiveCartierData X) :
    effectiveCartierData_flatPullback D (CategoryStruct.id X) = D := by
  apply Subtype.ext
  exact D.val.comap_id

@[simp]
theorem effectiveCartierData_flatPullback_comp {X Y Z : Scheme.{u}}
    (D : EffectiveCartierData X) (f : Quiver.Hom Y X) (g : Quiver.Hom Z Y) [Flat f] [Flat g] :
    effectiveCartierData_flatPullback D (CategoryStruct.comp g f) =
      effectiveCartierData_flatPullback (effectiveCartierData_flatPullback D f) g := by
  apply Subtype.ext
  exact D.val.comap_comp g f

@[simp]
theorem effectiveCartierData_flatPullback_zero {X Y : Scheme.{u}}
    (f : Quiver.Hom Y X) [Flat f] :
    effectiveCartierData_flatPullback (zeroCartierData X) f = zeroCartierData Y := by
  apply Subtype.ext
  exact Scheme.IdealSheafData.comap_top f

end AlgebraicGeometry
