import Mathlib.Data.Nat.Digits.Lemmas
import PoleReduction.DifferentialForms.CommonResidue.RelativeStrictSNCPair
import PoleReduction.DifferentialForms.SheafFormsPullback.BaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Generic fibres of strict SNC pairs and their affine opens, formed by base change.

The digits import preserves the accepted generated alternating-sum equation body.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
local infixr:80 " THEN " => CategoryStruct.comp
local infixl:68 " JOIN " => Max.max

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

def scalarExtension (R K : Type) [CommRing R] [Field K] [Algebra R K] :
    Quiver.Hom (Spec (CommRingCat.of K)) (Spec (CommRingCat.of R)) :=
  Spec.map (CommRingCat.ofHom (algebraMap R K))

variable (K : Type) [Field K] [Algebra R K]

def genericScheme : Scheme := pullback G.toBase (scalarExtension R K)

def genericProjection : Quiver.Hom (genericScheme G K) G.X := pullback.fst _ _

def genericToBase : Quiver.Hom (genericScheme G K) (Spec (CommRingCat.of K)) :=
  pullback.snd _ _

theorem generic_base_square :
    genericProjection G K THEN G.toBase = genericToBase G K THEN scalarExtension R K :=
  pullback.condition

theorem cartierIdeal_flat_pullback {X Y : Scheme} (f : Quiver.Hom X Y) [Flat f]
    (I : Y.IdealSheafData) (hI : CartierIdeal Y I) : CartierIdeal X (I.comap f) :=
  (AlgebraicGeometry.effectiveCartierData_flatPullback (Subtype.mk I hI) f).property

private def idealGenericIso (I : G.X.IdealSheafData) :
    Iso (I.comap (genericProjection G K)).subscheme
      (pullback (closedInclusion I THEN G.toBase) (scalarExtension R K)) :=
  Iso.trans (I.comapIso (genericProjection G K))
    (Iso.trans (pullbackSymmetry _ _)
      (pullbackRightPullbackFstIso G.toBase (scalarExtension R K) (closedInclusion I)))

set_option backward.isDefEq.respectTransparency false in
private theorem idealGenericIso_fst (I : G.X.IdealSheafData) :
    (idealGenericIso G K I).hom THEN pullback.fst _ _ THEN closedInclusion I =
      closedInclusion (I.comap (genericProjection G K)) THEN genericProjection G K := by
  simp [idealGenericIso, closedInclusion, Scheme.IdealSheafData.subschemeFunctor,
    genericProjection, genericScheme, Category.assoc, pullback.condition]

set_option backward.isDefEq.respectTransparency false in
private theorem idealGenericIso_snd (I : G.X.IdealSheafData) :
    (idealGenericIso G K I).hom THEN pullback.snd _ _ =
      closedInclusion (I.comap (genericProjection G K)) THEN genericToBase G K := by
  simp [idealGenericIso, closedInclusion, Scheme.IdealSheafData.subschemeFunctor,
    genericProjection, genericToBase, genericScheme, Category.assoc]

private theorem comap_finset_sup (s : Finset G.J) :
    (s.sup G.boundary).comap (genericProjection G K) =
      s.sup (fun j => (G.boundary j).comap (genericProjection G K)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sup_insert, ih]

private theorem smooth_generic_ideal (I : G.X.IdealSheafData) (d : Nat)
    (h : SmoothOfRelativeDimension d (closedInclusion I THEN G.toBase)) :
    SmoothOfRelativeDimension d
      (closedInclusion (I.comap (genericProjection G K)) THEN genericToBase G K) := by
  have : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension d) :=
    smoothOfRelativeDimension_isStableUnderBaseChange d
  have hs : SmoothOfRelativeDimension d
      (pullback.snd (closedInclusion I THEN G.toBase) (scalarExtension R K)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @SmoothOfRelativeDimension d) (IsPullback.of_hasPullback _ _) h
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension d) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hc := (MorphismProperty.cancel_left_of_respectsIso
    (@SmoothOfRelativeDimension d) (idealGenericIso G K I).hom
    (pullback.snd (closedInclusion I THEN G.toBase) (scalarExtension R K))).mpr hs
  simpa only [idealGenericIso_snd] using hc

private theorem empty_generic_ideal (I : G.X.IdealSheafData) (h : IsEmpty I.subscheme) :
    IsEmpty (I.comap (genericProjection G K)).subscheme :=
  IsEmpty.mk (fun x => h.false (((pullback.fst
    (closedInclusion I THEN G.toBase) (scalarExtension R K)).base)
    ((idealGenericIso G K I).hom.base x)))

section FractionField

variable [IsDomain R] [IsFractionRing R K]

instance scalarExtension_flat : Flat (scalarExtension R K) := by
  apply Flat.SpecMap_iff.mpr
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K (nonZeroDivisors R))

instance genericProjection_flat : Flat (genericProjection G K) :=
  inferInstanceAs (Flat (pullback.fst G.toBase (scalarExtension R K)))

end FractionField

def genericPair (G : RelativeStrictSNCPair R n)
    (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K] :
    RelativeStrictSNCPair K n where
  X := genericScheme G K
  toBase := genericToBase G K
  proper := inferInstanceAs (IsProper (pullback.snd G.toBase (scalarExtension R K)))
  dimension := by
    have : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension n) :=
      smoothOfRelativeDimension_isStableUnderBaseChange n
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @SmoothOfRelativeDimension n) (IsPullback.of_hasPullback _ _) G.dimension
  J := G.J
  boundary j := (G.boundary j).comap (genericProjection G K)
  transverse := G.transverse.comap (genericProjection G K)
  boundaryCartier j := cartierIdeal_flat_pullback _ _ (G.boundaryCartier j)
  transverseCartier := cartierIdeal_flat_pullback _ _ G.transverseCartier
  boundaryStrata s := by
    rw [<- comap_finset_sup G K s]
    rcases G.boundaryStrata s with hs | hs
    next => exact Or.inl (And.intro hs.1 (smooth_generic_ideal G K _ _ hs.2))
    next => exact Or.inr (empty_generic_ideal G K _ hs)
  transverseStrata s := by
    rw [<- comap_finset_sup G K s, <- Scheme.IdealSheafData.comap_sup]
    rcases G.transverseStrata s with hs | hs
    next => exact Or.inl (And.intro hs.1 (smooth_generic_ideal G K _ _ hs.2))
    next => exact Or.inr (empty_generic_ideal G K _ hs)

variable [domainR : IsDomain R] [fractionRK : IsFractionRing R K]

theorem genericPair_X : (genericPair G K).X = genericScheme G K := rfl

theorem genericPair_boundary (j : G.J) :
    (genericPair G K).boundary j = (G.boundary j).comap (genericProjection G K) := rfl

theorem genericPair_transverse :
    (genericPair G K).transverse = G.transverse.comap (genericProjection G K) := rfl

private def idealGenericIsoOfEq (I : G.X.IdealSheafData)
    (I' : (genericScheme G K).IdealSheafData)
    (h : I.comap (genericProjection G K) = I') :
    Iso I'.subscheme (pullback (closedInclusion I THEN G.toBase) (scalarExtension R K)) := by
  subst I'
  exact idealGenericIso G K I

omit domainR fractionRK in
private theorem idealGenericIsoOfEq_fst (I : G.X.IdealSheafData)
    (I' : (genericScheme G K).IdealSheafData)
    (h : I.comap (genericProjection G K) = I') :
    (idealGenericIsoOfEq G K I I' h).hom THEN pullback.fst _ _ THEN closedInclusion I =
      closedInclusion I' THEN genericProjection G K := by
  subst I'
  exact idealGenericIso_fst G K I

omit domainR fractionRK in
private theorem idealGenericIsoOfEq_snd (I : G.X.IdealSheafData)
    (I' : (genericScheme G K).IdealSheafData)
    (h : I.comap (genericProjection G K) = I') :
    (idealGenericIsoOfEq G K I I' h).hom THEN pullback.snd _ _ =
      closedInclusion I' THEN genericToBase G K := by
  subst I'
  exact idealGenericIso_snd G K I

def genericBoundaryStratumIso (s : Finset G.J) :
    Iso ((s.sup (genericPair G K).boundary).subscheme)
      (pullback (closedInclusion (s.sup G.boundary) THEN G.toBase) (scalarExtension R K)) :=
  idealGenericIsoOfEq G K _ _ (comap_finset_sup G K s)

def genericTransverseStratumIso (s : Finset G.J) :
    Iso ((s.sup (genericPair G K).boundary JOIN (genericPair G K).transverse).subscheme)
      (pullback (closedInclusion (s.sup G.boundary JOIN G.transverse) THEN G.toBase)
        (scalarExtension R K)) :=
  idealGenericIsoOfEq G K _ _ (by
    rw [Scheme.IdealSheafData.comap_sup, comap_finset_sup G K s]
    rfl)

theorem genericBoundaryStratum_fst (s : Finset G.J) :
    (genericBoundaryStratumIso G K s).hom THEN pullback.fst _ _ THEN
        closedInclusion (s.sup G.boundary) =
      closedInclusion (s.sup (genericPair G K).boundary) THEN genericProjection G K :=
  idealGenericIsoOfEq_fst G K _ _ _

theorem genericTransverseStratum_fst (s : Finset G.J) :
    (genericTransverseStratumIso G K s).hom THEN pullback.fst _ _ THEN
        closedInclusion (s.sup G.boundary JOIN G.transverse) =
      closedInclusion (s.sup (genericPair G K).boundary JOIN (genericPair G K).transverse)
        THEN genericProjection G K :=
  idealGenericIsoOfEq_fst G K _ _ _

theorem genericBoundaryStratum_snd (s : Finset G.J) :
    (genericBoundaryStratumIso G K s).hom THEN pullback.snd _ _ =
      closedInclusion (s.sup (genericPair G K).boundary) THEN genericToBase G K :=
  idealGenericIsoOfEq_snd G K _ _ _

theorem genericTransverseStratum_snd (s : Finset G.J) :
    (genericTransverseStratumIso G K s).hom THEN pullback.snd _ _ =
      closedInclusion (s.sup (genericPair G K).boundary JOIN (genericPair G K).transverse)
        THEN genericToBase G K :=
  idealGenericIsoOfEq_snd G K _ _ _

private instance scalarExtension_affine : IsAffineHom (scalarExtension R K) := by
  unfold scalarExtension
  infer_instance

private instance genericProjection_affine : IsAffineHom (genericProjection G K) := by
  have : MorphismProperty.IsStableUnderBaseChange (@IsAffineHom) :=
    isAffineHom_isStableUnderBaseChange
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsAffineHom) (IsPullback.of_hasPullback G.toBase (scalarExtension R K)).flip
    (scalarExtension_affine (R := R) K)

set_option backward.isDefEq.respectTransparency false in
def genericOpen (U : G.X.affineOpens) : (genericPair G K).X.affineOpens := by
  change (genericScheme G K).affineOpens
  exact Subtype.mk (TopologicalSpace.Opens.comap (genericProjection G K).base.hom U.val)
    (U.property.preimage (genericProjection G K))

set_option backward.isDefEq.respectTransparency false in
theorem genericOpen_val (U : G.X.affineOpens) :
    (genericOpen G K U).val =
      TopologicalSpace.Opens.comap (genericProjection G K).base.hom U.val := rfl

set_option backward.isDefEq.respectTransparency false in
theorem genericOpen_mono {U V : G.X.affineOpens} (h : V.val <= U.val) :
    (genericOpen G K V).val <= (genericOpen G K U).val :=
  fun _ hx => h hx

set_option backward.isDefEq.respectTransparency false in
def genericOpenIso (U : G.X.affineOpens) :
    Iso ((genericOpen G K U).val.toScheme)
      (pullback (openInclusion U.val THEN G.toBase) (scalarExtension R K)) :=
  Iso.trans (pullbackRestrictIsoRestrict (genericProjection G K) U.val).symm
    (Iso.trans (pullbackSymmetry _ _)
      (pullbackRightPullbackFstIso G.toBase (scalarExtension R K) (openInclusion U.val)))

set_option backward.isDefEq.respectTransparency false in
theorem genericOpen_fst (U : G.X.affineOpens) :
    (genericOpenIso G K U).hom THEN pullback.fst _ _ THEN openInclusion U.val =
      openInclusion (genericOpen G K U).val THEN genericProjection G K := by
  simp only [genericOpenIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    pullbackRightPullbackFstIso_hom_fst_assoc]
  have h : openInclusion U.val = CategoryTheory.over U.val.toScheme G.X := rfl
  simp only [h]
  change (pullbackRestrictIsoRestrict (genericProjection G K) U.val).inv THEN
      (pullbackSymmetry (genericProjection G K) (openInclusion U.val)).hom THEN
      pullback.fst (openInclusion U.val) (genericProjection G K) THEN openInclusion U.val = _
  rw [pullback.condition, pullbackSymmetry_hom_comp_snd_assoc]
  exact pullbackRestrictIsoRestrict_inv_fst_assoc (genericProjection G K) U.val
    (genericProjection G K)

local instance affineSectionsAlgebra (U : G.X.affineOpens) :
    Algebra R (AffineSections G.X U) :=
  (baseOn (beta G) U).toAlgebra

local instance genericSectionsAlgebra (U : G.X.affineOpens) :
    Algebra R (AffineSections (genericPair G K).X (genericOpen G K U)) :=
  ((baseOn (beta (genericPair G K)) (genericOpen G K U)).comp (algebraMap R K)).toAlgebra

set_option backward.isDefEq.respectTransparency false in
def genericOpenFunctionMap (U : G.X.affineOpens) : AlgHom R
    (AffineSections G.X U) (AffineSections (genericPair G K).X (genericOpen G K U)) where
  toRingHom := ((genericProjection G K).app U.val).hom
  commutes' r := by
    change ((genericProjection G K).app U.val) ((baseOn (beta G) U) r) =
      (baseOn (beta (genericPair G K)) (genericOpen G K U)) (algebraMap R K r)
    have hr := Projective.GeometricCohomology.baseScalars_pushforward
      G.toBase (genericProjection G K THEN G.toBase) (genericProjection G K) rfl U.val r
    have ht := Projective.GeometricCohomology.baseScalarMap_restrictScalars
      (genericProjection G K THEN G.toBase) (genericToBase G K) (generic_base_square G K)
    change ((genericProjection G K).app U.val) ((baseOn (beta G) U) r) =
      ((genericScheme G K).presheaf.map (homOfLE le_top).op)
        (Projective.GeometricCohomology.baseScalarMap
          (genericProjection G K THEN G.toBase) r) at hr
    rw [ht] at hr
    exact hr

private abbrev specSectionsIso (A : CommRingCat) : Iso (GlobalSections (Spec A)) A := by
  exact Scheme.ΓSpecIso A

private theorem specSectionsIso_inv_naturality {A B : CommRingCat} (f : Quiver.Hom A B) :
    f THEN (specSectionsIso B).inv = (specSectionsIso A).inv THEN (Spec.map f).appTop := by
  unfold specSectionsIso
  exact Scheme.ΓSpecIso_inv_naturality f

omit domainR fractionRK in
set_option backward.isDefEq.respectTransparency false in
private theorem affineFromSpec_base (U : G.X.affineOpens) :
    U.property.fromSpec THEN G.toBase = Spec.map (CommRingCat.ofHom (baseOn (beta G) U)) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec G.toBase
    (isAffineOpen_top _) U.property
    (show U.val <= TopologicalSpace.Opens.comap G.toBase.base.hom Top.top from le_top)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, <- Spec.map_comp] at h
  rw [<- h]
  congr 1

attribute [local instance] Algebra.TensorProduct.rightAlgebra

set_option backward.isDefEq.respectTransparency false in
def genericOpenTensorSpecIso (U : G.X.affineOpens) :
    Iso (Spec (CommRingCat.of (TensorProduct R K (AffineSections G.X U))))
      (genericOpen G K U).val.toScheme :=
  Iso.trans (Projective.GeometricCohomology.omegaAffineBaseChangeSpecIso
    R K (AffineSections G.X U) (TensorProduct R K (AffineSections G.X U)))
    (Iso.trans (asIso (pullback.map _ _ (openInclusion U.val THEN G.toBase) (scalarExtension R K)
      U.property.isoSpec.inv (CategoryStruct.id _) (CategoryStruct.id _)
      (by
        rw [Category.comp_id]
        change Spec.map (CommRingCat.ofHom (baseOn (beta G) U)) =
          U.property.fromSpec THEN G.toBase
        exact (affineFromSpec_base G U).symm)
      (by rfl))) (genericOpenIso G K U).symm)

set_option backward.isDefEq.respectTransparency false in
def genericOpenTensorEquiv (U : G.X.affineOpens) :
    RingEquiv (AffineSections (genericPair G K).X (genericOpen G K U))
      (TensorProduct R K (AffineSections G.X U)) :=
  (Iso.trans (genericOpen G K U).val.topIso.symm
    (Iso.trans (asIso (genericOpenTensorSpecIso G K U).hom.appTop)
      (specSectionsIso _))).commRingCatIsoToRingEquiv

set_option backward.isDefEq.respectTransparency false in
theorem genericOpenTensorSpecIso_fst (U : G.X.affineOpens) :
    (genericOpenTensorSpecIso G K U).hom THEN (genericOpenIso G K U).hom THEN pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom
        (algebraMap (AffineSections G.X U) (TensorProduct R K (AffineSections G.X U)))) THEN
          U.property.isoSpec.inv := by
  simp only [genericOpenTensorSpecIso, Iso.trans_hom, asIso_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, pullback.map, pullback.lift_fst]
  rw [<- Category.assoc, Projective.GeometricCohomology.omegaAffineBaseChangeSpecIso_fst]

set_option backward.isDefEq.respectTransparency false in
theorem genericOpenTensorSpecIso_snd (U : G.X.affineOpens) :
    (genericOpenTensorSpecIso G K U).hom THEN (genericOpenIso G K U).hom THEN pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom
        (algebraMap K (TensorProduct R K (AffineSections G.X U)))) := by
  simp only [genericOpenTensorSpecIso, Iso.trans_hom, asIso_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, pullback.map, pullback.lift_snd, Category.comp_id]
  exact Projective.GeometricCohomology.omegaAffineBaseChangeSpecIso_snd _ _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem affineSections_map {X Y : Scheme} (f : Quiver.Hom X Y)
    (U : Y.affineOpens) (V : X.affineOpens)
    (hpre : V.val <= TopologicalSpace.Opens.comap f.base.hom U.val)
    (B : Type) [CommRing B] (i : Iso (Spec (CommRingCat.of B)) V.val.toScheme)
    (rho : RingHom (AffineSections Y U) B)
    (hs : i.hom THEN f.resLE U.val V.val hpre =
      Spec.map (CommRingCat.ofHom rho) THEN U.property.isoSpec.inv)
    (a : AffineSections Y U) :
    (Iso.trans V.val.topIso.symm (Iso.trans (asIso i.hom.appTop)
      (specSectionsIso _))).commRingCatIsoToRingEquiv
      ((f.appLE U.val V.val hpre).hom a) = rho a := by
  have ht := congrArg Scheme.Hom.appTop hs
  have ht' := congrArg (fun f => U.val.topIso.inv THEN f THEN
    (specSectionsIso (CommRingCat.of B)).hom) ht
  simp only [Scheme.Hom.comp_appTop, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top,
    IsAffineOpen.isoSpec_inv_appTop, Category.assoc, Iso.inv_hom_id_assoc] at ht'
  simp only [<- Category.assoc] at ht'
  erw [<- specSectionsIso_inv_naturality] at ht'
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at ht'
  exact ConcreteCategory.congr_hom ht' a

set_option backward.isDefEq.respectTransparency false in
theorem genericOpenTensorEquiv_function (U : G.X.affineOpens) (a : AffineSections G.X U) :
    genericOpenTensorEquiv G K U (genericOpenFunctionMap G K U a) =
      TensorProduct.tmul R (1 : K) a := by
  have hrestrict : (genericOpenIso G K U).hom THEN pullback.fst _ _ =
      (genericProjection G K).resLE U.val (genericOpen G K U).val le_rfl := by
    have hr : (genericProjection G K).resLE U.val (genericOpen G K U).val le_rfl =
        morphismRestrict (genericProjection G K) U.val := Scheme.Hom.resLE_eq_morphismRestrict _
    rw [hr]
    simp only [genericOpenIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      pullbackRightPullbackFstIso_hom_fst, morphismRestrict]
    change (pullbackRestrictIsoRestrict (genericProjection G K) U.val).inv THEN
      (pullbackSymmetry (genericProjection G K) (openInclusion U.val)).hom THEN
        pullback.fst (openInclusion U.val) (genericProjection G K) = _
    rw [pullbackSymmetry_hom_comp_fst]
    rfl
  have hs := genericOpenTensorSpecIso_fst G K U
  rw [hrestrict] at hs
  have hmap : (genericProjection G K).appLE U.val (genericOpen G K U).val le_rfl =
      (genericProjection G K).app U.val := Scheme.Hom.appLE_eq_app _
  change genericOpenTensorEquiv G K U (((genericProjection G K).app U.val).hom a) = _
  simpa only [genericOpenTensorEquiv, hmap, Algebra.TensorProduct.right_algebraMap_apply]
    using! affineSections_map (genericProjection G K) U (genericOpen G K U) le_rfl
      (TensorProduct R K (AffineSections G.X U)) (genericOpenTensorSpecIso G K U)
      (algebraMap (AffineSections G.X U) (TensorProduct R K (AffineSections G.X U))) hs a

set_option backward.isDefEq.respectTransparency false in
theorem genericOpenTensorEquiv_scalar (U : G.X.affineOpens) (k : K) :
    genericOpenTensorEquiv G K U (baseOn (beta (genericPair G K)) (genericOpen G K U) k) =
      TensorProduct.tmul R k (1 : AffineSections G.X U) := by
  have h : (genericOpenTensorEquiv G K U).toRingHom.comp
      (baseOn (beta (genericPair G K)) (genericOpen G K U)) =
        algebraMap K (TensorProduct R K (AffineSections G.X U)) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    ext r
    change genericOpenTensorEquiv G K U (algebraMap R
      (AffineSections (genericPair G K).X (genericOpen G K U)) r) = _
    rw [<- (genericOpenFunctionMap G K U).commutes r, genericOpenTensorEquiv_function]
    change TensorProduct.tmul R (1 : K) (algebraMap R (AffineSections G.X U) r) =
      algebraMap R (TensorProduct R K (AffineSections G.X U)) r
    exact (Algebra.TensorProduct.algebraMap_apply' r).symm
  exact RingHom.congr_fun h k

set_option backward.isDefEq.respectTransparency false in
theorem genericOpen_snd (U : G.X.affineOpens) :
    (genericOpenIso G K U).hom THEN pullback.snd _ _ =
      openInclusion (genericOpen G K U).val THEN genericToBase G K := by
  simp only [genericOpenIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    pullbackRightPullbackFstIso_hom_snd]
  change (pullbackRestrictIsoRestrict (genericProjection G K) U.val).inv THEN
    (pullbackSymmetry (genericProjection G K) (openInclusion U.val)).hom THEN
      pullback.snd (openInclusion U.val) (genericProjection G K) THEN genericToBase G K = _
  rw [pullbackSymmetry_hom_comp_snd_assoc]
  exact pullbackRestrictIsoRestrict_inv_fst_assoc (genericProjection G K) U.val
    (genericToBase G K)

end Projective.CommonResidue.GeometricSNC
