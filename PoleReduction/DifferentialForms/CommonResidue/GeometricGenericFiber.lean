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

end Projective.CommonResidue.GeometricSNC
