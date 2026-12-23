/-
Copyright (c) 2026 Edgar Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edgar Costa
-/
import PoleReduction.DifferentialForms.SheafCech.OpenResolution

/-!
# Semantic checks for restriction of Godement resolutions

These checks retain arbitrary degrees, opens, sheaf maps, and scalars.
The support checks use the actual restricted sheaf category for exactness and Ext vanishing.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open Projective.GeometricCohomology Projective.GeometricCohomology.Godement
open Projective.GeometricCohomology.CechOpenResolution

variable {R : Type} [CommRing R] {T : TopCat.{0}}

example (V : Opens T) (M : RSheaf R T) (r : Nat) :
    (ambientSectionResolution V M).X r =
      ((Godement.resolution M).X r).obj.obj (op V) := rfl

example (V : Opens T) (M : RSheaf R T) :
    (ambientSectionAugmentation V M).f 0 =
      ((Godement.unit T).app M).hom.app (op V) := rfl

example (V : Opens T) (M : RSheaf R T) :
    ambientSectionAugmentation V M ≫ (openSectionResolutionIso V M).hom =
      (CochainComplex.single₀ _).map (restrictedSectionsIso V M).hom ≫
        sectionAugmentation (R := R) (T := TopCat.of V) (restrictedSheaf V M) :=
  openSectionResolutionIso_augmentation V M

example (V : Opens T) (M : RSheaf R T)
    (h : ∀ n : Nat, 0 < n →
      Subsingleton (SheafH (R := R) (T := TopCat.of V) (restrictedSheaf V M) n)) :
    QuasiIso (ambientSectionAugmentation V M) :=
  ambientSectionAugmentation_quasiIso V M h

example (V : Opens T) (M : RSheaf R T) :
    (openSectionResolutionIso V M).hom ≫ (openSectionResolutionIso V M).inv = 𝟙 _ :=
  (openSectionResolutionIso V M).hom_inv_id

example (V : Opens T) (M : RSheaf R T) :
    (openSectionResolutionIso V M).inv ≫ (openSectionResolutionIso V M).hom = 𝟙 _ :=
  (openSectionResolutionIso V M).inv_hom_id

example (V : Opens T) (M : RSheaf R T) (n : Nat) (A : Opens T) (hA : A ≤ V) :
    IsIso ((iterateRestriction V M n).hom.app (op A)) :=
  iterateRestriction_isIso V M n A hA

example (V : Opens T) (M : RSheaf R T) (n : Nat) :
    (MonadResolution.differential (stalkMonad (ModuleCat R) T) n).app M ≫
      iterateRestriction V M (n + 1) = iterateRestriction V M n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).map
          ((MonadResolution.differential (stalkMonad (ModuleCat R) (TopCat.of V)) n).app
            (restrictedSheaf V M)) :=
  iterateRestriction_differential V M n

example (M : RSheaf R T) (n : Nat) :
    IsIso ((iterateRestriction (⊥ : Opens T) M n).hom.app (op ⊥)) :=
  iterateRestriction_isIso ⊥ M n ⊥ le_rfl

example (V : Opens T) (M : RSheaf R T) :
    QuasiIsoAt (ambientSectionAugmentation V M) 0 :=
  ambientSectionAugmentation_quasiIsoAt_zero V M

example (V : Opens T) (M : RSheaf R T) (r : Nat) :
    (openSectionResolutionIso V M).hom.f r =
      (iterateRestriction V M (r + 1)).hom.app (op V) ≫
        (pushforwardOpenSectionsIso V
          ((MonadResolution.iterate (stalkMonad (ModuleCat R) (TopCat.of V))
            (r + 1)).obj (restrictedSheaf V M))).hom := rfl

example (V : Opens T) {M N : RSheaf R T} (f : M ⟶ N) :
    ambientSectionMap V f ≫ (openSectionResolutionIso V N).hom =
      (openSectionResolutionIso V M).hom ≫
        (sectionResolutionFunctor R (TopCat.of V)).map (V.sheafRestrict.map f) :=
  openSectionResolutionIso_naturality V f

example (V : Opens T) {M N : RSheaf R T} (f : M ⟶ N) :
    (sectionResolutionFunctor R (TopCat.of V)).map (V.sheafRestrict.map f) ≫
        (openSectionResolutionIso V N).inv =
      (openSectionResolutionIso V M).inv ≫ ambientSectionMap V f :=
  openSectionResolutionIso_inv_naturality V f

example (V W : Opens T) (h : W ≤ V) (M : RSheaf R T) :
    ambientSectionRestrict V W h M ≫ (openSectionResolutionIso W M).hom =
      (openSectionResolutionIso V M).hom ≫ intrinsicSectionRestrict V W h M :=
  openSectionResolutionIso_restrict V W h M

example (V W : Opens T) (h : W ≤ V) (M : RSheaf R T) :
    (openSectionResolutionIso V M).inv ≫ ambientSectionRestrict V W h M =
      intrinsicSectionRestrict V W h M ≫ (openSectionResolutionIso W M).inv :=
  openSectionResolutionIso_inv_restrict V W h M

example (V W Z : Opens T) (hWV : W ≤ V) (hZW : Z ≤ W) (M : RSheaf R T) :
    intrinsicSectionRestrict V W hWV M ≫ intrinsicSectionRestrict W Z hZW M =
      intrinsicSectionRestrict V Z (hZW.trans hWV) M :=
  intrinsicSectionRestrict_comp V W Z hWV hZW M

example (V : Opens T) (M : RSheaf R T) :
    intrinsicSectionRestrict V V le_rfl M = 𝟙 _ := intrinsicSectionRestrict_id V M

example (V W : Opens T) (h : W ≤ V) (M : RSheaf R T) (n : Nat) :
    iterateRestriction W M n = iterateRestriction V M n ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).map
        ((MonadResolution.iterate (stalkMonad (ModuleCat R) (TopCat.of V)) n).map
            (nestedRestrictionUnit V W h M) ≫
          (godementPushforwardIterate (nestedInclusion V W h) n).app
            (restrictedSheaf W M)) :=
  iterateRestriction_comp V W h M n

example (V : Opens T) (M : RSheaf R T) (n : Nat) (A : Opens T) (hA : A ≤ V) :
    have := iterateRestriction_isIso V M n A hA
    (asIso ((iterateRestriction V M n).hom.app (op A))).inv ≫
        (iterateRestriction V M n).hom.app (op A) = 𝟙 _ := by
  have := iterateRestriction_isIso V M n A hA
  exact (asIso ((iterateRestriction V M n).hom.app (op A))).inv_hom_id

example (V : Opens T) (M : RSheaf R T) (n : Nat) (x : V) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat R) x.val).map
      (iterateRestriction V M n).hom) := iterateRestriction_stalk_isIso V M n x

example (V : Opens T) (M : RSheaf R T) (n : Nat) (A : Opens T)
    (x : V) (hx : x.val ∈ A) :
    (iterateRestriction V M (n + 1)).hom.app (op A) ≫
      stalkProductEvaluation
        ((MonadResolution.iterate (stalkMonad (ModuleCat R) (TopCat.of V)) n).obj
          (restrictedSheaf V M)) ((Opens.map (inclusion V)).obj A) x hx =
      stalkProductEvaluation
        ((MonadResolution.iterate (stalkMonad (ModuleCat R) T) n).obj M) A x.val hx ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat R) x.val).map (iterateRestriction V M n).hom ≫
          TopCat.Presheaf.stalkPushforward (ModuleCat R) (inclusion V)
            (((MonadResolution.iterate (stalkMonad (ModuleCat R) (TopCat.of V)) n).obj
              (restrictedSheaf V M)).obj) x :=
  iterateRestriction_evaluation V M n A x hx

example (V : Opens T) (M : RSheaf R T) (n : Nat) (A B : Opens T) (h : B ≤ A) :
    ((MonadResolution.iterate (stalkMonad (ModuleCat R) T) n).obj M).obj.map
        (homOfLE h).op ≫ (iterateRestriction V M n).hom.app (op B) =
      (iterateRestriction V M n).hom.app (op A) ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).obj
          ((MonadResolution.iterate (stalkMonad (ModuleCat R) (TopCat.of V)) n).obj
            (restrictedSheaf V M))).obj.map (homOfLE h).op :=
  iterateRestriction_open_naturality V M n A B h

example (V : Opens T) (M : RSheaf R T) (r : Nat) (a : R)
    (s : (ambientSectionResolution V M).X r) :
    (openSectionResolutionIso V M).hom.f r (a • s) =
      a • (openSectionResolutionIso V M).hom.f r s :=
  map_smul ((openSectionResolutionIso V M).hom.f r).hom a s

example (V : Opens T) (M : RSheaf R T) (r : Nat) (a : R)
    (s : ((sectionResolutionFunctor R (TopCat.of V)).obj (restrictedSheaf V M)).X r) :
    (openSectionResolutionIso V M).inv.f r (a • s) =
      a • (openSectionResolutionIso V M).inv.f r s :=
  map_smul ((openSectionResolutionIso V M).inv.f r).hom a s

example (V : Opens T) (M : RSheaf R T) (a : R) :
    ambientSectionMap V (rSheafScalar a M) ≫ (openSectionResolutionIso V M).hom =
      (openSectionResolutionIso V M).hom ≫
        (sectionResolutionFunctor R (TopCat.of V)).map
          (V.sheafRestrict.map (rSheafScalar a M)) :=
  openSectionResolutionIso_naturality V (rSheafScalar a M)

example (V : Opens T) (M : RSheaf R T) (n m : Nat) :
    (openSectionResolutionIso V M).hom.f n ≫
        ((sectionResolutionFunctor R (TopCat.of V)).obj (restrictedSheaf V M)).d n m =
      (ambientSectionResolution V M).d n m ≫ (openSectionResolutionIso V M).hom.f m :=
  (openSectionResolutionIso V M).hom.comm n m

example (V : Opens T) (M : RSheaf R T) :
    (Godement.unit T).app M ≫ iterateRestriction V M 1 =
      restrictionUnit V M ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).map
          ((Godement.unit (TopCat.of V)).app (restrictedSheaf V M)) := by
  have h := iterateRestriction_differential V M 0
  change (Godement.adjunction (ModuleCat R) T).unit.app M ≫ _ =
    iterateRestriction V M 0 ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).map
        ((Godement.adjunction (ModuleCat R) (TopCat.of V)).unit.app
          (restrictedSheaf V M)) at h
  rw [Godement.adjunction_unit, Godement.adjunction_unit] at h
  rw [iterateRestriction_zero] at h
  exact h

example (V W : Opens T) (h : W ≤ V) (M : RSheaf R T) :
    (restrictedSheafCompIso V W h M).hom ≫ (restrictedSheafCompIso V W h M).inv = 𝟙 _ :=
  (restrictedSheafCompIso V W h M).hom_inv_id

namespace CechOpenResolutionSupport

set_option backward.isDefEq.respectTransparency false

theorem additive_restriction (V : Opens T) :
    (V.sheafRestrict (C := ModuleCat.{0} R)).Additive where
  map_add := by intros; rfl

attribute [local instance] additive_restriction

theorem exact_restriction (V : Opens T) :
    (V.sheafRestrict (C := ModuleCat.{0} R)).PreservesHomology := by
  let e : TopCat.Sheaf.pullback (ModuleCat.{0} R) (inclusion V) ≅ V.sheafRestrict :=
    V.isOpenEmbedding.sheafPullbackIso (ModuleCat.{0} R)
  have : (V.sheafRestrict (C := ModuleCat.{0} R)).IsRightAdjoint := by
    dsimp only [Opens.sheafRestrict]
    infer_instance
  have : (TopCat.Sheaf.pullback (ModuleCat.{0} R) (inclusion V)).IsLeftAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) (inclusion V)).isLeftAdjoint
  have : PreservesFiniteLimits (V.sheafRestrict (C := ModuleCat.{0} R)) := inferInstance
  have : PreservesFiniteColimits (V.sheafRestrict (C := ModuleCat.{0} R)) :=
    preservesFiniteColimits_of_natIso e
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

example (V : Opens T) (M : RSheaf R T) :
    QuasiIso (((V.sheafRestrict (C := ModuleCat.{0} R)).mapHomologicalComplex
      (ComplexShape.up Nat)).map (Godement.resolutionAugmentation M)) := by
  have := exact_restriction (R := R) V
  have := Godement.resolutionAugmentation_quasiIso M
  infer_instance

example (V : Opens T) (M : RSheaf R T) (r : Nat) :
    have := additive_restriction (R := R) V
    ((Godement.augmentedShortComplex M r).map
      (V.sheafRestrict (C := ModuleCat.{0} R))).Exact := by
  have := additive_restriction (R := R) V
  have := exact_restriction (R := R) V
  exact (Godement.augmented_exact M r).map _

theorem restricted_ambient_flasque (V : Opens T) (M : RSheaf R T) (r : Nat) :
    TopCat.Sheaf.IsFlasque (X := TopCat.of V)
      (restrictedSheaf V ((Godement.resolution M).X r)) := by
  have := Godement.resolution_isFlasque M r
  constructor
  intro A B i
  change Epi (((Godement.resolution M).X r).obj.map _)
  infer_instance

variable [HasExt.{0} (Sheaf (Opens.grothendieckTopology (TopCat.of T)) AddCommGrpCat.{0})]

example (M : RSheaf R T)
    (h : ∀ n : Nat, 0 < n → Subsingleton (Sheaf.H ((rSheafToAbelian R T).obj M) n)) :
    QuasiIso (Godement.sectionAugmentation M) := by
  have hv : ∀ n : Nat, 0 < n → Subsingleton (SheafH M n) := by
    intro n hn
    have := h n hn
    exact (godementSheafHComparison M n).injective.subsingleton
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero => infer_instance
  | succ n =>
    have := hv (n + 1) (by omega)
    have hz : IsZero (((sectionResolutionFunctor R T).obj M).homology (n + 1)) :=
      IsZero.of_iso (ModuleCat.isZero_of_subsingleton (SheafH M (n + 1)))
        (HomologicalComplex.homologyMapIso (degreeZeroTotalIso M) (n + 1)).symm
    apply (quasiIsoAt_iff_exactAt _ _
      (HomologicalComplex.exactAt_single_obj (ComplexShape.up Nat) 0 _ _ (by omega))).2
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hz

example (V : Opens T) (M : RSheaf R T) (r n : Nat)
    [HasExt.{0} (Sheaf (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{0})] :
    Subsingleton (Sheaf.H ((rSheafToAbelian R (TopCat.of V)).obj
      (restrictedSheaf V ((Godement.resolution M).X r))) (n + 1)) := by
  have := restricted_ambient_flasque V M r
  exact flasque_rSheafH_subsingleton _ n

example (V : Opens T) (N : RSheaf R (TopCat.of V)) (x : V) :
    IsIso (TopCat.Presheaf.stalkPushforward (ModuleCat R) (inclusion V) N.obj x) :=
  TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (ModuleCat R) V.isOpenEmbedding.isInducing N.obj x

end CechOpenResolutionSupport
