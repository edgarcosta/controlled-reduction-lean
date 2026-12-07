/-
Copyright (c) 2026 Edgar Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edgar Costa
-/
import PoleReduction.DifferentialForms.SheafCech.Complexes
import PoleReduction.DifferentialForms.SheafCech.GodementCover
import PoleReduction.DifferentialForms.SheafGodement.Pullback
import PoleReduction.DifferentialForms.SheafGodement.ExtComparison
import Mathlib.Topology.Sheaves.Over

/-!
# Godement resolutions on an open subspace

The ambient and intrinsic section resolutions use stalk monads on different spaces.
Restriction and the pushforward iterate comparison identify them: on every open inside the
subspace, induction reduces each successor to an isomorphism of products of stalks.
The resulting chain isomorphism preserves the germ augmentation and successive restrictions.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology TopCat.Presheaf
open Projective.GeometricCohomology
open Projective.GeometricCohomology.Godement

namespace Projective.GeometricCohomology.CechOpenResolution
variable {R : Type} [CommRing R] {T : TopCat.{0}}

abbrev inclusion (V : Opens T) : TopCat.of V ⟶ T :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

abbrev restrictedSheaf (V : Opens T) (M : RSheaf R T) :=
  (V.sheafRestrict (C := ModuleCat R)).obj M

def restrictionUnit (V : Opens T) (M : RSheaf R T) :
    M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).obj (restrictedSheaf V M) where
  hom :=
    { app := fun A => M.obj.map (homOfLE (by
        rintro x ⟨y, hy, rfl⟩
        exact hy)).op
      naturality := by
        intro A B f
        change M.obj.map _ ≫ M.obj.map _ = M.obj.map _ ≫ M.obj.map _
        rw [← M.obj.map_comp, ← M.obj.map_comp]
        congr 1 }

private theorem localStalk_isIso {M N : RSheaf R T} (V : Opens T) (f : M ⟶ N)
    (h : ∀ (A : Opens T), A ≤ V → IsIso (f.hom.app (op A))) (x : V) :
    IsIso ((stalkFunctor (ModuleCat R) x.val).map f.hom) := by
  let F := (V.isOpenEmbedding.functorNhds x).op
  have := Functor.initial_of_adjunction (V.isOpenEmbedding.adjunctionNhds x)
  let tau := Functor.whiskerLeft (OpenNhds.inclusion x.val).op f.hom
  have : ∀ A, IsIso ((Functor.whiskerLeft F tau).app A) := by
    intro A
    apply h
    rintro y ⟨z, hz, rfl⟩
    exact z.property
  have : IsIso (Functor.whiskerLeft F tau) := NatIso.isIso_of_isIso_app _
  have hn := (Functor.Final.colimIso F (E := ModuleCat R)).hom.naturality tau
  change colim.map (Functor.whiskerLeft F tau) ≫ _ =
    _ ≫ (stalkFunctor (ModuleCat R) x.val).map f.hom at hn
  have : IsIso ((Functor.Final.colimIso F (E := ModuleCat R)).hom.app
      ((OpenNhds.inclusion x.val).op ⋙ M.obj) ≫ (stalkFunctor (ModuleCat R) x.val).map f.hom) := by
    rw [← hn]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((Functor.Final.colimIso F (E := ModuleCat R)).hom.app
      ((OpenNhds.inclusion x.val).op ⋙ M.obj)) _

theorem restrictionUnit_isIso (V : Opens T) (M : RSheaf R T) (A : Opens T) (hA : A ≤ V) :
    IsIso ((restrictionUnit V M).hom.app (op A)) := by
  let B := V.isOpenEmbedding.functor.obj ((Opens.map (inclusion V)).obj A)
  have he : B = A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hA hx⟩, hx, rfl⟩
  have : IsIso (homOfLE (show B ≤ A from by
      rintro x ⟨y, hy, rfl⟩; exact hy)) := by
    have hi : IsIso (eqToHom he) := inferInstance
    convert hi using 1
    exact Subsingleton.elim _ _
  change IsIso (M.obj.map (homOfLE (show B ≤ A from by
    rintro x ⟨y, hy, rfl⟩; exact hy)).op)
  infer_instance

def iterateRestriction (V : Opens T) (M : RSheaf R T) (n : Nat) :
    (MonadResolution.iterate (stalkMonad (ModuleCat R) T) n).obj M ⟶
      (TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).obj
        ((MonadResolution.iterate (stalkMonad (ModuleCat R) (TopCat.of V)) n).obj
          (restrictedSheaf V M)) :=
  (MonadResolution.iterate (stalkMonad (ModuleCat R) T) n).map (restrictionUnit V M) ≫
    (godementPushforwardIterate (inclusion V) n).app (restrictedSheaf V M)

theorem iterateRestriction_succ (V : Opens T) (M : RSheaf R T) (n : Nat) :
    iterateRestriction V M (n + 1) =
      (stalkProduct (ModuleCat R) T).map (iterateRestriction V M n) ≫
        (godementPushforwardStep (inclusion V)).app
          ((MonadResolution.iterate (stalkMonad (ModuleCat R) (TopCat.of V)) n).obj
            (restrictedSheaf V M)) := by
  simp only [iterateRestriction, godementPushforwardIterate_succ, Functor.map_comp, Category.assoc]
  rfl

private theorem coordinates_projection (M : RSheaf R T) (A : Opens T) (x : A) :
    (GodementCover.stalkProductSectionsAtIso M A).hom ≫
      ModuleCat.ofHom (LinearMap.proj x) = stalkProductEvaluation M A x.val x.property := by
  rw [GodementCover.stalkProductSectionsAtIso_hom_comp_proj]
  rfl

private theorem step_evaluation (V : Opens T) (M : RSheaf R T)
    (N : RSheaf R (TopCat.of V))
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).obj N)
    (A : Opens T) (x : V) (hx : x.val ∈ A) :
    (((stalkProduct (ModuleCat R) T).map f ≫
      (godementPushforwardStep (inclusion V)).app N).hom.app (op A)) ≫
        stalkProductEvaluation N ((Opens.map (inclusion V)).obj A) x hx =
      stalkProductEvaluation M A x.val hx ≫
        (stalkFunctor (ModuleCat R) x.val).map f.hom ≫
          stalkPushforward (ModuleCat R) (inclusion V) N.obj x := by
  change (((stalkProduct (ModuleCat R) T).map f).hom.app (op A) ≫
    (godementPushforwardStepApp (inclusion V) N).hom.app (op A)) ≫ _ = _
  rw [Category.assoc, godementPushforwardStepApp_evaluation, ← Category.assoc,
    stalkProductEvaluation_map, Category.assoc]
  rfl

private def pointEquiv (V A : Opens T) (hA : A ≤ V) :
    ((Opens.map (inclusion V)).obj A) ≃ A where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, hA x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem step_local_iso (V : Opens T) (M : RSheaf R T)
    (N : RSheaf R (TopCat.of V))
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).obj N)
    (h : ∀ (A : Opens T), A ≤ V → IsIso (f.hom.app (op A)))
    (A : Opens T) (hA : A ≤ V) :
    IsIso ((((stalkProduct (ModuleCat R) T).map f ≫
      (godementPushforwardStep (inclusion V)).app N).hom.app (op A))) := by
  classical
  have hstalk : ∀ x : V, IsIso ((stalkFunctor (ModuleCat R) x.val).map f.hom) :=
    fun x => localStalk_isIso V f h x
  have hpush : ∀ x : V, IsIso (stalkPushforward (ModuleCat R) (inclusion V) N.obj x) :=
    fun x => stalkPushforward.stalkPushforward_iso_of_isInducing
      (ModuleCat R) V.isOpenEmbedding.isInducing N.obj x
  let e := pointEquiv V A hA
  let g := ((stalkProduct (ModuleCat R) T).map f ≫
    (godementPushforwardStep (inclusion V)).app N).hom.app (op A)
  let c := GodementCover.stalkProductSectionsAtIso M A
  let d := GodementCover.stalkProductSectionsAtIso N ((Opens.map (inclusion V)).obj A)
  let E := (LinearEquiv.piCongrLeft R
      (fun y : A => (stalkFunctor (ModuleCat R) y.val).obj M.obj) e).symm |>.trans
    (LinearEquiv.piCongrRight fun x =>
      (asIso ((stalkFunctor (ModuleCat R) x.val.val).map f.hom ≫
        stalkPushforward (ModuleCat R) (inclusion V) N.obj x.val)).toLinearEquiv)
  have hg : g ≫ d.hom = c.hom ≫ E.toModuleIso.hom := by
    ext s x
    have hp := congrArg (fun k => k s) (step_evaluation V M N f A x.val x.property)
    rw [← coordinates_projection N ((Opens.map (inclusion V)).obj A) x] at hp
    have hs := ConcreteCategory.congr_hom (coordinates_projection M A (e x)) s
    change c.hom s (e x) = stalkProductEvaluation M A x.val.val x.property s at hs
    change d.hom (g s) x =
      stalkPushforward (ModuleCat R) (inclusion V) N.obj x.val
        (((stalkFunctor (ModuleCat R) x.val.val).map f.hom) (c.hom s (e x)))
    rw [hs]
    exact hp
  have : IsIso (g ≫ d.hom) := by rw [hg]; infer_instance
  exact IsIso.of_isIso_comp_right g d.hom

theorem iterateRestriction_isIso (V : Opens T) (M : RSheaf R T) (n : Nat)
    (A : Opens T) (hA : A ≤ V) : IsIso ((iterateRestriction V M n).hom.app (op A)) := by
  induction n generalizing A with
  | zero => simpa [iterateRestriction, MonadResolution.iterate] using restrictionUnit_isIso V M A hA
  | succ n ih =>
    rw [iterateRestriction_succ]
    exact step_local_iso V _ _ (iterateRestriction V M n) ih A hA

theorem iterateRestriction_stalk_isIso (V : Opens T) (M : RSheaf R T) (n : Nat) (x : V) :
    IsIso ((stalkFunctor (ModuleCat R) x.val).map (iterateRestriction V M n).hom) :=
  localStalk_isIso V _ (iterateRestriction_isIso V M n) x

theorem iterateRestriction_differential (V : Opens T) (M : RSheaf R T) (n : Nat) :
    (MonadResolution.differential (stalkMonad (ModuleCat R) T) n).app M ≫
      iterateRestriction V M (n + 1) = iterateRestriction V M n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).map
          ((MonadResolution.differential (stalkMonad (ModuleCat R) (TopCat.of V)) n).app
            (restrictedSheaf V M)) := by
  dsimp only [iterateRestriction]
  rw [← Category.assoc, ← (MonadResolution.differential
    (stalkMonad (ModuleCat R) T) n).naturality, Category.assoc,
    godementPushforwardIterate_differential]
  simp only [Category.assoc]

theorem restrictionUnit_naturality (V : Opens T) {M N : RSheaf R T} (f : M ⟶ N) :
    f ≫ restrictionUnit V N = restrictionUnit V M ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).map
        ((V.sheafRestrict (C := ModuleCat R)).map f) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext A
  change f.hom.app A ≫ N.obj.map _ = M.obj.map _ ≫ f.hom.app _
  exact (f.hom.naturality _).symm

theorem iterateRestriction_naturality (V : Opens T) {M N : RSheaf R T} (f : M ⟶ N) (n : Nat) :
    (MonadResolution.iterate (stalkMonad (ModuleCat R) T) n).map f ≫ iterateRestriction V N n =
      iterateRestriction V M n ≫ (TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).map
        ((MonadResolution.iterate (stalkMonad (ModuleCat R) (TopCat.of V)) n).map
          ((V.sheafRestrict (C := ModuleCat R)).map f)) := by
  dsimp only [iterateRestriction]
  rw [← Category.assoc, ← Functor.map_comp, restrictionUnit_naturality, Functor.map_comp,
    Category.assoc]
  simpa only [Functor.comp_map, Category.assoc] using
    congrArg (fun k => (MonadResolution.iterate (stalkMonad (ModuleCat R) T) n).map
      (restrictionUnit V M) ≫ k)
      ((godementPushforwardIterate (R := R) (inclusion V) n).naturality
        ((V.sheafRestrict (C := ModuleCat R)).map f))

def sectionsFunctor (V : Opens T) : RSheaf R T ⥤ ModuleCat R :=
  TopCat.Sheaf.forget (ModuleCat R) T ⋙ (evaluation _ (ModuleCat R)).obj (op V)

instance sectionsFunctor_additive (V : Opens T) : (sectionsFunctor (R := R) V).Additive where
  map_add := rfl

def ambientSectionResolution (V : Opens T) (M : RSheaf R T) : CochainComplex (ModuleCat R) Nat :=
  ((sectionsFunctor V).mapHomologicalComplex (ComplexShape.up Nat)).obj (resolution M)

def pushforwardOpenSectionsIso (V : Opens T) (N : RSheaf R (TopCat.of V)) :
    (sectionsFunctor V).obj ((TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).obj N) ≅
      (rSections R (TopCat.of V)).obj N :=
  N.obj.mapIso (eqToIso (show (⊤ : Opens (TopCat.of V)) =
    (Opens.map (inclusion V)).obj V from by ext x; exact iff_of_true trivial x.property)).op

theorem pushforwardOpenSectionsIso_naturality (V : Opens T)
    {M N : RSheaf R (TopCat.of V)} (f : M ⟶ N) :
    (sectionsFunctor V).map ((TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).map f) ≫
      (pushforwardOpenSectionsIso V N).hom =
    (pushforwardOpenSectionsIso V M).hom ≫ (rSections R (TopCat.of V)).map f :=
  (f.hom.naturality _).symm

def openSectionResolutionMap (V : Opens T) (M : RSheaf R T) :
    ambientSectionResolution V M ⟶
      (sectionResolutionFunctor R (TopCat.of V)).obj (restrictedSheaf V M) where
  f r := (sectionsFunctor V).map (iterateRestriction V M (r + 1)) ≫
    (pushforwardOpenSectionsIso V ((MonadResolution.iterate (stalkMonad (ModuleCat R) (TopCat.of V))
      (r + 1)).obj (restrictedSheaf V M))).hom
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    dsimp only [ambientSectionResolution, resolution, sectionResolutionFunctor, Functor.comp_obj,
      Functor.mapHomologicalComplex, MonadResolution.complexFunctor, MonadResolution.complex]
    erw [CochainComplex.of_d, CochainComplex.of_d]
    rw [Category.assoc, ← pushforwardOpenSectionsIso_naturality]
    simp only [← Category.assoc, ← Functor.map_comp]
    rw [iterateRestriction_differential]

theorem openSectionResolutionMap_isIso (V : Opens T) (M : RSheaf R T) :
    IsIso (openSectionResolutionMap V M) := by
  have : ∀ r, IsIso ((openSectionResolutionMap V M).f r) := by
    intro r
    have := iterateRestriction_isIso V M (r + 1) V le_rfl
    change IsIso ((iterateRestriction V M (r + 1)).hom.app (op V) ≫ _)
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Sections of the ambient resolution identify with the intrinsic resolution on an open.
The comparison uses restriction and the stalk-product iterate map in every degree. -/
def openSectionResolutionIso (V : Opens T) (M : RSheaf R T) :
    ambientSectionResolution V M ≅
      (sectionResolutionFunctor R (TopCat.of V)).obj (restrictedSheaf V M) := by
  have := openSectionResolutionMap_isIso V M
  exact asIso (openSectionResolutionMap V M)

def restrictedSectionsIso (V : Opens T) (M : RSheaf R T) :
    (sectionsFunctor V).obj M ≅ (rSections R (TopCat.of V)).obj (restrictedSheaf V M) :=
  M.obj.mapIso (eqToIso (show V.isOpenEmbedding.functor.obj ⊤ = V from by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩; exact y.property
    · intro hx; exact ⟨⟨x, hx⟩, trivial, rfl⟩)).op

theorem restrictionUnit_sections (V : Opens T) (M : RSheaf R T) :
    (sectionsFunctor V).map (restrictionUnit V M) ≫
      (pushforwardOpenSectionsIso V (restrictedSheaf V M)).hom =
      (restrictedSectionsIso V M).hom := by
  change M.obj.map _ ≫ M.obj.map _ = M.obj.map _
  rw [← M.obj.map_comp]
  congr 1

def ambientSectionAugmentation (V : Opens T) (M : RSheaf R T) :
    (CochainComplex.single₀ _).obj ((sectionsFunctor V).obj M) ⟶ ambientSectionResolution V M :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨(sectionsFunctor V).map ((unit T).app M), by
      change (sectionsFunctor V).map ((unit T).app M) ≫
        (sectionsFunctor V).map ((resolution M).d 0 1) = 0
      rw [← Functor.map_comp, germ_d, Functor.map_zero]⟩

theorem openSectionResolutionMap_augmentation (V : Opens T) (M : RSheaf R T) :
    ambientSectionAugmentation V M ≫ openSectionResolutionMap V M =
      (CochainComplex.single₀ _).map (restrictedSectionsIso V M).hom ≫
        sectionAugmentation (R := R) (T := TopCat.of V) (restrictedSheaf V M) := by
  apply HomologicalComplex.from_single_hom_ext
  change (sectionsFunctor V).map ((unit T).app M) ≫
    ((sectionsFunctor V).map (iterateRestriction V M 1) ≫ _) =
      (restrictedSectionsIso V M).hom ≫ (rSections R (TopCat.of V)).map
        ((unit (TopCat.of V)).app (restrictedSheaf V M))
  rw [← Category.assoc, ← Functor.map_comp]
  have h := iterateRestriction_differential V M 0
  change ((adjunction (ModuleCat R) T).unit.app M) ≫ iterateRestriction V M 1 =
    iterateRestriction V M 0 ≫ (TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).map
      ((adjunction (ModuleCat R) (TopCat.of V)).unit.app (restrictedSheaf V M)) at h
  rw [adjunction_unit, adjunction_unit] at h
  rw [h, Functor.map_comp, Category.assoc]
  erw [pushforwardOpenSectionsIso_naturality V ((unit (TopCat.of V)).app (restrictedSheaf V M))]
  rw [← Category.assoc]
  change ((sectionsFunctor V).map (restrictionUnit V M) ≫
    (pushforwardOpenSectionsIso V (restrictedSheaf V M)).hom) ≫ _ = _
  rw [restrictionUnit_sections]

theorem openSectionResolutionIso_augmentation (V : Opens T) (M : RSheaf R T) :
    ambientSectionAugmentation V M ≫ (openSectionResolutionIso V M).hom =
      (CochainComplex.single₀ _).map (restrictedSectionsIso V M).hom ≫
        sectionAugmentation (R := R) (T := TopCat.of V) (restrictedSheaf V M) :=
  openSectionResolutionMap_augmentation V M

private theorem intrinsicAugmentation_quasiIso (M : RSheaf R T)
    (h : ∀ n : Nat, 0 < n → Subsingleton (SheafH M n)) :
    QuasiIso (sectionAugmentation M) := by
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero => infer_instance
  | succ n =>
    have := h (n + 1) (by omega)
    have hz : IsZero (((sectionResolutionFunctor R T).obj M).homology (n + 1)) :=
      IsZero.of_iso (ModuleCat.isZero_of_subsingleton (SheafH M (n + 1)))
        (HomologicalComplex.homologyMapIso (degreeZeroTotalIso M) (n + 1)).symm
    apply (quasiIsoAt_iff_exactAt _ _
      (HomologicalComplex.exactAt_single_obj (ComplexShape.up Nat) 0 _ _ (by omega))).2
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hz

theorem ambientSectionAugmentation_quasiIso (V : Opens T) (M : RSheaf R T)
    (h : ∀ n : Nat, 0 < n → Subsingleton
      (SheafH (R := R) (T := TopCat.of V) (restrictedSheaf V M) n)) :
    QuasiIso (ambientSectionAugmentation V M) := by
  have := openSectionResolutionMap_isIso V M
  have := intrinsicAugmentation_quasiIso (R := R) (T := TopCat.of V) (restrictedSheaf V M) h
  have : QuasiIso (ambientSectionAugmentation V M ≫ openSectionResolutionMap V M) := by
    rw [openSectionResolutionMap_augmentation]
    infer_instance
  exact quasiIso_of_comp_right (ambientSectionAugmentation V M) (openSectionResolutionMap V M)

theorem iterateRestriction_open_naturality (V : Opens T) (M : RSheaf R T) (n : Nat)
    (A B : Opens T) (h : B ≤ A) :
    ((MonadResolution.iterate (stalkMonad (ModuleCat R) T) n).obj M).obj.map
      (homOfLE h).op ≫ (iterateRestriction V M n).hom.app (op B) =
        (iterateRestriction V M n).hom.app (op A) ≫
          ((TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).obj
            ((MonadResolution.iterate (stalkMonad (ModuleCat R) (TopCat.of V)) n).obj
              (restrictedSheaf V M))).obj.map (homOfLE h).op :=
  (iterateRestriction V M n).hom.naturality _


/-- The successor comparison acts on each coordinate by the actual stalk maps. -/
theorem iterateRestriction_evaluation (V : Opens T) (M : RSheaf R T) (n : Nat)
    (A : Opens T) (x : V) (hx : x.val ∈ A) :
    (iterateRestriction V M (n + 1)).hom.app (op A) ≫
      stalkProductEvaluation
        ((MonadResolution.iterate (stalkMonad (ModuleCat R) (TopCat.of V)) n).obj
          (restrictedSheaf V M)) ((Opens.map (inclusion V)).obj A) x hx =
      stalkProductEvaluation
        ((MonadResolution.iterate (stalkMonad (ModuleCat R) T) n).obj M) A x.val hx ≫
        (stalkFunctor (ModuleCat R) x.val).map (iterateRestriction V M n).hom ≫
          stalkPushforward (ModuleCat R) (inclusion V)
            (((MonadResolution.iterate (stalkMonad (ModuleCat R) (TopCat.of V)) n).obj
              (restrictedSheaf V M)).obj) x := by
  rw [iterateRestriction_succ]
  exact step_evaluation V _ _ _ A x hx

def ambientSectionMap (V : Opens T) {M N : RSheaf R T} (f : M ⟶ N) :
    ambientSectionResolution V M ⟶ ambientSectionResolution V N :=
  ((sectionsFunctor V).mapHomologicalComplex (ComplexShape.up Nat)).map
    ((MonadResolution.complexFunctor (stalkMonad (ModuleCat R) T)).map f)

theorem openSectionResolutionIso_naturality (V : Opens T) {M N : RSheaf R T}
    (f : M ⟶ N) :
    ambientSectionMap V f ≫ (openSectionResolutionIso V N).hom =
      (openSectionResolutionIso V M).hom ≫
        (sectionResolutionFunctor R (TopCat.of V)).map
          ((V.sheafRestrict (C := ModuleCat R)).map f) := by
  apply HomologicalComplex.hom_ext
  intro r
  change (sectionsFunctor V).map
      ((MonadResolution.iterate (stalkMonad (ModuleCat R) T) (r + 1)).map f) ≫
      ((sectionsFunctor V).map (iterateRestriction V N (r + 1)) ≫ _) =
    ((sectionsFunctor V).map (iterateRestriction V M (r + 1)) ≫ _) ≫
      (rSections R (TopCat.of V)).map
        ((MonadResolution.iterate (stalkMonad (ModuleCat R) (TopCat.of V)) (r + 1)).map
          ((V.sheafRestrict (C := ModuleCat R)).map f))
  rw [Category.assoc, ← pushforwardOpenSectionsIso_naturality]
  simp only [← Category.assoc, ← Functor.map_comp]
  rw [iterateRestriction_naturality]

theorem openSectionResolutionIso_inv_naturality (V : Opens T) {M N : RSheaf R T}
    (f : M ⟶ N) :
    (sectionResolutionFunctor R (TopCat.of V)).map
        ((V.sheafRestrict (C := ModuleCat R)).map f) ≫
      (openSectionResolutionIso V N).inv =
    (openSectionResolutionIso V M).inv ≫ ambientSectionMap V f := by
  rw [← cancel_mono (openSectionResolutionIso V N).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [openSectionResolutionIso_naturality, Iso.inv_hom_id_assoc]

abbrev nestedInclusion (V W : Opens T) (h : W ≤ V) : TopCat.of W ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x => ⟨x.val, h x.property⟩,
    Continuous.subtype_mk continuous_subtype_val _⟩

/-- Restriction through an intermediate open, with both sheaves on their actual sites. -/
def nestedRestrictionUnit (V W : Opens T) (h : W ≤ V) (M : RSheaf R T) :
    restrictedSheaf V M ⟶
      (TopCat.Sheaf.pushforward (ModuleCat R) (nestedInclusion V W h)).obj
        (restrictedSheaf W M) where
  hom :=
    { app := fun A => M.obj.map (homOfLE (by
        rintro x ⟨y, hy, rfl⟩
        exact ⟨⟨y.val, h y.property⟩, hy, rfl⟩)).op
      naturality := by
        intro A B f
        change M.obj.map _ ≫ M.obj.map _ = M.obj.map _ ≫ M.obj.map _
        rw [← M.obj.map_comp, ← M.obj.map_comp]
        congr 1 }

theorem restrictionUnit_comp (V W : Opens T) (h : W ≤ V) (M : RSheaf R T) :
    restrictionUnit W M = restrictionUnit V M ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).map
        (nestedRestrictionUnit V W h M) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext A
  change M.obj.map _ = M.obj.map _ ≫ M.obj.map _
  rw [← M.obj.map_comp]
  congr 1

/-- The all-degree comparison on a smaller open factors through the intermediate site. -/
theorem iterateRestriction_comp (V W : Opens T) (h : W ≤ V)
    (M : RSheaf R T) (n : Nat) :
    iterateRestriction W M n = iterateRestriction V M n ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).map
        ((MonadResolution.iterate (stalkMonad (ModuleCat R) (TopCat.of V)) n).map
            (nestedRestrictionUnit V W h M) ≫
          (godementPushforwardIterate (nestedInclusion V W h) n).app
            (restrictedSheaf W M)) := by
  dsimp only [iterateRestriction]
  rw [restrictionUnit_comp V W h M, Functor.map_comp]
  have hc : (godementPushforwardIterate (inclusion W) n).app (restrictedSheaf W M) =
      (godementPushforwardIterate (inclusion V) n).app
        ((TopCat.Sheaf.pushforward (ModuleCat R) (nestedInclusion V W h)).obj
          (restrictedSheaf W M)) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).map
        ((godementPushforwardIterate (nestedInclusion V W h) n).app
          (restrictedSheaf W M)) :=
    godementPushforwardIterate_comp (nestedInclusion V W h) (inclusion V) n _
  rw [hc]
  simp only [Category.assoc, Functor.map_comp]
  congr 1
  simpa only [Functor.comp_map, Category.assoc] using
    congrArg (fun k => k ≫ (TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).map
      ((godementPushforwardIterate (nestedInclusion V W h) n).app (restrictedSheaf W M)))
      ((godementPushforwardIterate (inclusion V) n).naturality
        (nestedRestrictionUnit V W h M))

/-- Restrict sections of the ambient resolution along the given inclusion of opens. -/
def ambientSectionRestrict (V W : Opens T) (h : W ≤ V) (M : RSheaf R T) :
    ambientSectionResolution V M ⟶ ambientSectionResolution W M where
  f r := ((resolution M).X r).obj.map (homOfLE h).op
  comm' i j _ := ((resolution M).d i j).hom.naturality _

/-- Intrinsic restriction uses the accepted pushforward comparison and literal restriction. -/
def intrinsicSectionRestrict (V W : Opens T) (h : W ≤ V) (M : RSheaf R T) :
    (sectionResolutionFunctor R (TopCat.of V)).obj (restrictedSheaf V M) ⟶
      (sectionResolutionFunctor R (TopCat.of W)).obj (restrictedSheaf W M) :=
  (sectionResolutionFunctor R (TopCat.of V)).map (nestedRestrictionUnit V W h M) ≫
    (sectionResolutionPushforward (nestedInclusion V W h)).app (restrictedSheaf W M)


private theorem nestedSections (V W : Opens T) (h : W ≤ V)
    (M : RSheaf R T) (N : RSheaf R (TopCat.of V)) (P : RSheaf R (TopCat.of W))
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).obj N)
    (g : N ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) (nestedInclusion V W h)).obj P) :
    M.obj.map (homOfLE h).op ≫
      (f ≫ (TopCat.Sheaf.pushforward (ModuleCat R) (inclusion V)).map g).hom.app (op W) ≫
        (pushforwardOpenSectionsIso W P).hom =
    f.hom.app (op V) ≫ (pushforwardOpenSectionsIso V N).hom ≫
      (rSections R (TopCat.of V)).map g ≫
        (pushforwardSectionsIso (nestedInclusion V W h) P).hom := by
  change M.obj.map _ ≫ f.hom.app _ ≫ g.hom.app _ ≫ _ = _
  rw [← Category.assoc (M.obj.map _), f.hom.naturality, Category.assoc]
  congr 1
  change N.obj.map _ ≫ g.hom.app _ ≫ P.obj.map _ =
    N.obj.map _ ≫ g.hom.app _ ≫ P.obj.map _
  rw [← Category.assoc, g.hom.naturality, Category.assoc]
  conv_rhs => rw [← Category.assoc, g.hom.naturality, Category.assoc]
  change g.hom.app _ ≫ P.obj.map _ ≫ P.obj.map _ =
    g.hom.app _ ≫ P.obj.map _ ≫ P.obj.map _
  simp only [← P.obj.map_comp]
  congr 2

theorem openSectionResolutionIso_restrict (V W : Opens T) (h : W ≤ V)
    (M : RSheaf R T) :
    ambientSectionRestrict V W h M ≫ (openSectionResolutionIso W M).hom =
      (openSectionResolutionIso V M).hom ≫ intrinsicSectionRestrict V W h M := by
  apply HomologicalComplex.hom_ext
  intro r
  change ((resolution M).X r).obj.map (homOfLE h).op ≫
    ((iterateRestriction W M (r + 1)).hom.app (op W) ≫ _) =
      ((iterateRestriction V M (r + 1)).hom.app (op V) ≫ _) ≫
        ((MonadResolution.iterate (stalkMonad (ModuleCat R) (TopCat.of V))
          (r + 1)).map (nestedRestrictionUnit V W h M)).hom.app (op ⊤) ≫
          ((godementPushforwardIterate (nestedInclusion V W h) (r + 1)).app
            (restrictedSheaf W M)).hom.app (op ⊤) ≫ _
  rw [iterateRestriction_comp V W h M (r + 1)]
  convert nestedSections V W h
    ((resolution M).X r) _ _ (iterateRestriction V M (r + 1))
      ((MonadResolution.iterate (stalkMonad (ModuleCat R) (TopCat.of V)) (r + 1)).map
          (nestedRestrictionUnit V W h M) ≫
        (godementPushforwardIterate (nestedInclusion V W h) (r + 1)).app
          (restrictedSheaf W M)) using 1 <;> rfl


theorem openSectionResolutionIso_hom_f (V : Opens T) (M : RSheaf R T) (r : Nat) :
    (openSectionResolutionIso V M).hom.f r =
      (iterateRestriction V M (r + 1)).hom.app (op V) ≫
        (pushforwardOpenSectionsIso V
          ((MonadResolution.iterate (stalkMonad (ModuleCat R) (TopCat.of V))
            (r + 1)).obj (restrictedSheaf V M))).hom := rfl

theorem nestedRestrictionUnit_self (V : Opens T) (M : RSheaf R T) :
    nestedRestrictionUnit V V le_rfl M = 𝟙 (restrictedSheaf V M) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext A
  change M.obj.map _ = 𝟙 _
  rw [show (homOfLE _).op = 𝟙 _ from Subsingleton.elim _ _]
  exact M.obj.map_id _

theorem nestedRestrictionUnit_comp (V W Z : Opens T) (hWV : W ≤ V) (hZW : Z ≤ W)
    (M : RSheaf R T) :
    nestedRestrictionUnit V Z (hZW.trans hWV) M =
      nestedRestrictionUnit V W hWV M ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) (nestedInclusion V W hWV)).map
          (nestedRestrictionUnit W Z hZW M) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext A
  change M.obj.map _ = M.obj.map _ ≫ M.obj.map _
  rw [← M.obj.map_comp]
  congr 1

theorem ambientSectionRestrict_id (V : Opens T) (M : RSheaf R T) :
    ambientSectionRestrict V V le_rfl M = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro r
  change ((resolution M).X r).obj.map _ = 𝟙 _
  rw [show (homOfLE le_rfl).op = 𝟙 (op V) from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]

theorem ambientSectionRestrict_comp (V W Z : Opens T) (hWV : W ≤ V) (hZW : Z ≤ W)
    (M : RSheaf R T) :
    ambientSectionRestrict V W hWV M ≫ ambientSectionRestrict W Z hZW M =
      ambientSectionRestrict V Z (hZW.trans hWV) M := by
  apply HomologicalComplex.hom_ext
  intro r
  change ((resolution M).X r).obj.map _ ≫ ((resolution M).X r).obj.map _ =
    ((resolution M).X r).obj.map _
  rw [← Functor.map_comp]
  congr 1

theorem intrinsicSectionRestrict_id (V : Opens T) (M : RSheaf R T) :
    intrinsicSectionRestrict V V le_rfl M = 𝟙 _ := by
  apply (cancel_epi (openSectionResolutionIso V M).hom).mp
  rw [← openSectionResolutionIso_restrict, ambientSectionRestrict_id,
    Category.id_comp, Category.comp_id]

theorem intrinsicSectionRestrict_comp (V W Z : Opens T) (hWV : W ≤ V) (hZW : Z ≤ W)
    (M : RSheaf R T) :
    intrinsicSectionRestrict V W hWV M ≫ intrinsicSectionRestrict W Z hZW M =
      intrinsicSectionRestrict V Z (hZW.trans hWV) M := by
  apply (cancel_epi (openSectionResolutionIso V M).hom).mp
  rw [← Category.assoc, ← openSectionResolutionIso_restrict, Category.assoc,
    ← openSectionResolutionIso_restrict, ← Category.assoc, ambientSectionRestrict_comp,
    openSectionResolutionIso_restrict]

theorem openSectionResolutionIso_inv_restrict (V W : Opens T) (h : W ≤ V)
    (M : RSheaf R T) :
    (openSectionResolutionIso V M).inv ≫ ambientSectionRestrict V W h M =
      intrinsicSectionRestrict V W h M ≫ (openSectionResolutionIso W M).inv := by
  rw [← cancel_mono (openSectionResolutionIso W M).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [openSectionResolutionIso_restrict, Iso.inv_hom_id_assoc]

theorem ambientSectionMap_id (V : Opens T) (M : RSheaf R T) :
    ambientSectionMap V (𝟙 M) = 𝟙 _ := by
  unfold ambientSectionMap
  rw [CategoryTheory.Functor.map_id]
  exact CategoryTheory.Functor.map_id _ _

theorem ambientSectionMap_comp (V : Opens T) {M N P : RSheaf R T}
    (f : M ⟶ N) (g : N ⟶ P) :
    ambientSectionMap V (f ≫ g) = ambientSectionMap V f ≫ ambientSectionMap V g := by
  simp [ambientSectionMap]


theorem nestedInclusion_isOpenEmbedding (V W : Opens T) (h : W ≤ V) :
    IsOpenEmbedding (nestedInclusion V W h) :=
  IsOpenEmbedding.of_comp _ V.isOpenEmbedding W.isOpenEmbedding

/-- Restricting through an intermediate open agrees with direct restriction on image opens. -/
def restrictedSheafCompIso (V W : Opens T) (h : W ≤ V) (M : RSheaf R T) :
    ((nestedInclusion_isOpenEmbedding V W h).sheafPullback (ModuleCat R)).obj
        (restrictedSheaf V M) ≅ restrictedSheaf W M := by
  refine (fullyFaithfulSheafToPresheaf _ _).preimageIso ?_
  refine NatIso.ofComponents (fun A => M.obj.mapIso (eqToIso (show
    W.isOpenEmbedding.functor.obj A.unop =
      V.isOpenEmbedding.functor.obj
        ((nestedInclusion_isOpenEmbedding V W h).functor.obj A.unop) from ?_)).op) ?_
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y.val, h y.property⟩, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
  · intro A B f
    change M.obj.map _ ≫ M.obj.map _ = M.obj.map _ ≫ M.obj.map _
    rw [← M.obj.map_comp, ← M.obj.map_comp]
    congr 1


theorem iterateRestriction_zero (V : Opens T) (M : RSheaf R T) :
    iterateRestriction V M 0 = restrictionUnit V M := by
  simp [iterateRestriction, MonadResolution.iterate]

theorem ambientSectionAugmentation_quasiIsoAt_zero (V : Opens T) (M : RSheaf R T) :
    QuasiIsoAt (ambientSectionAugmentation V M) 0 := by
  have : QuasiIsoAt
      (ambientSectionAugmentation V M ≫ (openSectionResolutionIso V M).hom) 0 := by
    rw [openSectionResolutionIso_augmentation]
    infer_instance
  exact quasiIsoAt_of_comp_right (ambientSectionAugmentation V M)
    (openSectionResolutionIso V M).hom 0

end Projective.GeometricCohomology.CechOpenResolution
