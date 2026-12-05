import PoleReduction.DifferentialForms.SheafGodement.Core
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.ShortComplex.Linear

/-!
# Godement sections and Ext dimension shifting

The total-complex inclusions identify a degree-zero sheaf's totalization with its
section resolution. The germ unit identifies its zeroth cohomology with sections.
Forgetting coefficients preserves exactness through the stalk colimit comparison.
The resulting cycle sequences give the connecting maps for Ext dimension shifting.
Section cycles modulo boundaries then identify with Ext in every degree.
The comparison is natural in sheaf maps and intertwines every scalar endomorphism.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Preadditive

namespace Projective.GeometricCohomology.Godement

variable {R : Type} [CommRing R] {T : TopCat.{0}}

private theorem degreeZeroBicomplex_isZero (M : RSheaf R T) (r q : Nat) (hq : q ≠ 0) :
    IsZero (((godementBicomplex (degreeZero M)).X r).X q) := by
  change IsZero (((sectionResolutionFunctor R T).obj ((degreeZero M).X q)).X r)
  exact ((sectionResolutionFunctor R T) ⋙ HomologicalComplex.eval _ _ r).map_isZero
    (HomologicalComplex.isZero_single_obj_X _ _ _ q hq)

/-- The surviving summand of the total complex of a degree-zero sheaf. -/
def degreeZeroTotalInclusion (M : RSheaf R T) :
    (sectionResolutionFunctor R T).obj M ⟶ RGamma (degreeZero M) where
  f n := (godementBicomplex (degreeZero M)).ιTotal (ComplexShape.up Nat) n 0 n (by simp)
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    change _ ≫ ((godementBicomplex (degreeZero M)).D₁ (ComplexShape.up Nat) n (n + 1) +
      (godementBicomplex (degreeZero M)).D₂ (ComplexShape.up Nat) n (n + 1)) = _
    erw [comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
      HomologicalComplex₂.d₁_eq _ _ (show (ComplexShape.up Nat).Rel n (n + 1) from rfl) 0
        (n + 1) (by simp),
      HomologicalComplex₂.d₂_eq _ _ n (show (ComplexShape.up Nat).Rel 0 1 from rfl)
        (n + 1) (by simp)]
    have hz : ((godementBicomplex (degreeZero M)).X n).d 0 1 = 0 :=
      (degreeZeroBicomplex_isZero M n 1 (by omega)).eq_of_tgt _ _
    erw [hz, zero_comp, smul_zero, add_zero]
    change (1 : Intˣ) • _ = _
    erw [one_smul]
    rfl

private def degreeZeroTotalProjection (M : RSheaf R T) (n : Nat) :
    (RGamma (degreeZero M)).X n ⟶ ((sectionResolutionFunctor R T).obj M).X n :=
  (godementBicomplex (degreeZero M)).totalDesc (fun r q h =>
    if hq : q = 0 then by
      subst q
      exact (HomologicalComplex.XIsoOfEq ((sectionResolutionFunctor R T).obj M)
        (show r = n by simpa using h)).hom
    else 0)

private theorem degreeZeroTotalInclusion_projection (M : RSheaf R T) (n : Nat) :
    (degreeZeroTotalInclusion M).f n ≫ degreeZeroTotalProjection M n = 𝟙 _ := by
  change (godementBicomplex (degreeZero M)).ιTotal _ n 0 n _ ≫
    (godementBicomplex (degreeZero M)).totalDesc _ = _
  erw [HomologicalComplex₂.ι_totalDesc]
  simp
  rfl

private theorem degreeZeroTotalProjection_inclusion (M : RSheaf R T) (n : Nat) :
    degreeZeroTotalProjection M n ≫ (degreeZeroTotalInclusion M).f n = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro r q h
  change _ ≫ degreeZeroTotalProjection M n ≫ _ = _ ≫ _
  dsimp only [degreeZeroTotalProjection]
  erw [HomologicalComplex₂.ι_totalDesc_assoc]
  by_cases hq : q = 0
  · subst q
    have hr : r = n := by simpa using h
    subst r
    erw [dite_eq_left rfl]
    erw [Category.id_comp]
  · exact (degreeZeroBicomplex_isZero M r q hq).eq_of_src _ _

instance degreeZeroTotalInclusion_isIso (M : RSheaf R T) :
    IsIso (degreeZeroTotalInclusion M) := by
  have (n : Nat) : IsIso ((degreeZeroTotalInclusion M).f n) :=
    ⟨⟨degreeZeroTotalProjection M n, degreeZeroTotalInclusion_projection M n,
      degreeZeroTotalProjection_inclusion M n⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Collapse the total complex onto its unique nonzero row. -/
def degreeZeroTotalIso (M : RSheaf R T) :
    RGamma (degreeZero M) ≅ (sectionResolutionFunctor R T).obj M :=
  (asIso (degreeZeroTotalInclusion M)).symm

@[simp] theorem degreeZeroTotalIso_inv_f (M : RSheaf R T) (n : Nat) :
    (degreeZeroTotalIso M).inv.f n =
      (godementBicomplex (degreeZero M)).ιTotal (ComplexShape.up Nat) n 0 n (by simp) := rfl

theorem degreeZeroTotalInclusion_naturality {M N : RSheaf R T} (f : M ⟶ N) :
    (sectionResolutionFunctor R T).map f ≫ degreeZeroTotalInclusion N =
      degreeZeroTotalInclusion M ≫
        (RGammaFunctor R T).map ((CochainComplex.single₀ _).map f) := by
  ext n : 1
  change _ = (godementBicomplex (degreeZero M)).ιTotal _ n 0 n _ ≫
    (HomologicalComplex₂.total.map _ (ComplexShape.up Nat)).f n
  erw [HomologicalComplex₂.ιTotal_map]
  change _ = ((sectionResolutionFunctor R T).map
    (((CochainComplex.single₀ _).map f).f 0)).f n ≫ _
  rw [CochainComplex.single₀_map_f_zero]
  rfl

theorem degreeZeroTotalIso_naturality {M N : RSheaf R T} (f : M ⟶ N) :
    (RGammaFunctor R T).map ((CochainComplex.single₀ _).map f) ≫
        (degreeZeroTotalIso N).hom =
      (degreeZeroTotalIso M).hom ≫ (sectionResolutionFunctor R T).map f := by
  erw [← cancel_epi (degreeZeroTotalIso M).inv, Iso.inv_hom_id_assoc]
  change degreeZeroTotalInclusion M ≫ _ ≫ _ = _
  calc
    _ = ((sectionResolutionFunctor R T).map f ≫ degreeZeroTotalInclusion N) ≫
        (degreeZeroTotalIso N).hom := by
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (fun g => g ≫ (degreeZeroTotalIso N).hom)
          (degreeZeroTotalInclusion_naturality f).symm)
    _ = _ := by
      change (_ ≫ (degreeZeroTotalIso N).inv) ≫ (degreeZeroTotalIso N).hom = _
      simp

@[simp] theorem degreeZeroTotalIso_ι_hom (M : RSheaf R T) (n : Nat) :
    (godementBicomplex (degreeZero M)).ιTotal (ComplexShape.up Nat) n 0 n (by simp) ≫
      (degreeZeroTotalIso M).hom.f n = 𝟙 _ := by
  change (degreeZeroTotalIso M).inv.f n ≫ (degreeZeroTotalIso M).hom.f n = _
  exact congrArg (fun f => f.f n) (degreeZeroTotalIso M).inv_hom_id

end Projective.GeometricCohomology.Godement

namespace Projective.GeometricCohomology.Godement

variable {R : Type} [CommRing R] {T : TopCat.{0}}

instance rSheafToAbelian_additive : (rSheafToAbelian R T).Additive where
  map_add := by intros; rfl
def forgottenStalkIso (M : RSheaf R T) (x : T) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).obj
        ((rSheafToAbelian R T).obj M).obj ≅
      (forget₂ (ModuleCat R) AddCommGrpCat).obj
        ((TopCat.Presheaf.stalkFunctor (ModuleCat R) x).obj M.obj) :=
  (preservesColimitIso (forget₂ (ModuleCat R) AddCommGrpCat)
    ((OpenNhds.inclusion x).op ⋙ M.obj)).symm

theorem forgottenStalkIso_naturality {M N : RSheaf R T} (f : M ⟶ N) (x : T) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
        ((rSheafToAbelian R T).map f).hom ≫ (forgottenStalkIso N x).hom =
      (forgottenStalkIso M x).hom ≫
        (forget₂ (ModuleCat R) AddCommGrpCat).map
          ((TopCat.Presheaf.stalkFunctor (ModuleCat R) x).map f.hom) := by
  exact (preservesColimitNatIso (forget₂ (ModuleCat R) AddCommGrpCat)).inv.naturality
    (Functor.whiskerLeft (OpenNhds.inclusion x).op f.hom)

theorem rSheafToAbelian_exact (S : ShortComplex (RSheaf R T)) (hS : S.Exact) :
    (S.map (rSheafToAbelian R T)).Exact := by
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro x
  let F := TopCat.Sheaf.forget (ModuleCat R) T ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat R) x
  let e : ((S.map (rSheafToAbelian R T)).map
        (TopCat.Sheaf.forget AddCommGrpCat T ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat x)) ≅
      ((S.map F).map (forget₂ (ModuleCat R) AddCommGrpCat)) :=
    ShortComplex.isoMk (forgottenStalkIso S.X₁ x)
      (forgottenStalkIso S.X₂ x) (forgottenStalkIso S.X₃ x)
      (by convert! (forgottenStalkIso_naturality S.f x).symm using 1)
      (by convert! (forgottenStalkIso_naturality S.g x).symm using 1)
  exact ShortComplex.exact_of_iso e.symm ((hS.map F).map _)

end Projective.GeometricCohomology.Godement

namespace Projective.GeometricCohomology.Godement

variable {R : Type} [CommRing R] {T : TopCat.{0}}

instance rSheafToAbelian_preservesHomology : (rSheafToAbelian R T).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ rSheafToAbelian_exact

def cycleShortComplex (M : RSheaf R T) (n : Nat) : ShortComplex (RSheaf R T) :=
  ShortComplex.mk ((resolution M).iCycles n) ((resolution M).toCycles n (n + 1)) (by
    apply (cancel_mono ((resolution M).iCycles (n + 1))).mp
    rw [Category.assoc, HomologicalComplex.toCycles_i, zero_comp]
    exact HomologicalComplex.iCycles_d _ _ _)

theorem cycleShortComplex_exact (M : RSheaf R T) (n : Nat) :
    (cycleShortComplex M n).Exact := by
  apply ShortComplex.exact_of_f_is_kernel
  dsimp only [cycleShortComplex]
  refine KernelFork.IsLimit.ofι _ _
    (fun k hk => (resolution M).liftCycles k (n + 1) (by simp) (by
      rw [← (resolution M).toCycles_i n (n + 1), ← Category.assoc, hk, zero_comp]))
    ?_ ?_
  · intros; apply HomologicalComplex.liftCycles_i
  · intro W k hk m hm
    apply (cancel_mono ((resolution M).iCycles n)).mp
    rw [hm, HomologicalComplex.liftCycles_i]

instance cycleShortComplex_epi (M : RSheaf R T) (n : Nat) :
    Epi (cycleShortComplex M n).g := by
  have h := (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2)
    (by simp) (by simp)).mp (resolution_exactAt M n)
  change Epi ((resolution M).toCycles n (n + 1))
  apply (epi_comp_iff_of_isIso _
    ((resolution M).cyclesIsoSc' n (n + 1) (n + 2) (by simp) (by simp)).hom).mp
  rw [HomologicalComplex.toCycles_cyclesIsoSc'_hom]
  exact h.epi_toCycles

theorem cycleShortComplex_shortExact (M : RSheaf R T) (n : Nat) :
    (cycleShortComplex M n).ShortExact :=
  { exact := cycleShortComplex_exact M n
    mono_f := inferInstanceAs (Mono ((resolution M).iCycles n)) }

def forgottenCycleShortComplex (M : RSheaf R T) (n : Nat) :
    ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} T) :=
  (cycleShortComplex M n).map (rSheafToAbelian R T)

theorem forgottenCycleShortComplex_shortExact (M : RSheaf R T) (n : Nat) :
    (forgottenCycleShortComplex M n).ShortExact :=
  by
    have : Mono (cycleShortComplex M n).f := (cycleShortComplex_shortExact M n).mono_f
    have : (rSheafToAbelian R T).PreservesMonomorphisms :=
      Functor.preservesMonomorphisms_of_map_exact _ rSheafToAbelian_exact
    have : (rSheafToAbelian R T).PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_map_exact _ rSheafToAbelian_exact
    exact (cycleShortComplex_shortExact M n).map _

set_option backward.isDefEq.respectTransparency false

variable [HasExt.{0} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})]

theorem cycleConnecting_surjective (M : RSheaf R T) (j n : Nat) :
    Function.Surjective (Sheaf.H.δ (forgottenCycleShortComplex_shortExact M j) n (n + 1) rfl) := by
  intro x
  have : TopCat.Sheaf.IsFlasque ((resolution M).X j) := resolution_isFlasque M j
  have : Subsingleton (Sheaf.H (forgottenCycleShortComplex M j).X₂ (n + 1)) := by
    change Subsingleton (Sheaf.H ((rSheafToAbelian R T).obj ((resolution M).X j)) (n + 1))
    exact flasque_rSheafH_subsingleton ((resolution M).X j) n
  exact Sheaf.H.longSequence_exact₁ (forgottenCycleShortComplex_shortExact M j) x
    (Subsingleton.elim _ _) rfl

theorem cycleConnecting_injective (M : RSheaf R T) (j n : Nat) :
    Function.Injective
      (Sheaf.H.δ (forgottenCycleShortComplex_shortExact M j) (n + 1) (n + 2) rfl) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have : TopCat.Sheaf.IsFlasque ((resolution M).X j) := resolution_isFlasque M j
  have : Subsingleton (Sheaf.H (forgottenCycleShortComplex M j).X₂ (n + 1)) := by
    change Subsingleton (Sheaf.H ((rSheafToAbelian R T).obj ((resolution M).X j)) (n + 1))
    exact flasque_rSheafH_subsingleton ((resolution M).X j) n
  obtain ⟨y, hy⟩ := Sheaf.H.longSequence_exact₃
    (forgottenCycleShortComplex_shortExact M j) x rfl hx
  rw [← hy, Subsingleton.elim y 0, map_zero]

/-- Positive-degree dimension shifting by the actual connecting homomorphism. -/
def cycleConnectingEquiv (M : RSheaf R T) (j n : Nat) :
    Sheaf.H (forgottenCycleShortComplex M j).X₃ (n + 1) ≃+
      Sheaf.H (forgottenCycleShortComplex M j).X₁ (n + 2) :=
  AddEquiv.ofBijective _ ⟨cycleConnecting_injective M j n, cycleConnecting_surjective M j (n + 1)⟩

end Projective.GeometricCohomology.Godement

namespace Projective.GeometricCohomology.Godement

variable {R : Type} [CommRing R] {T : TopCat.{0}}

local instance : PreservesFiniteLimits (rSections R T) := by
  have : PreservesFiniteLimits (TopCat.Sheaf.forget (ModuleCat R) T) :=
    inferInstanceAs (PreservesFiniteLimits
      (sheafToPresheaf (Opens.grothendieckTopology T) (ModuleCat R)))
  have : PreservesFiniteLimits ((evaluation (Opens T)ᵒᵖ (ModuleCat R)).obj (op ⊤)) :=
    ⟨fun _ => evaluation_preservesLimitsOfShape (op ⊤)⟩
  exact comp_preservesFiniteLimits _ _

def sectionAugmentation (M : RSheaf R T) :
    (CochainComplex.single₀ _).obj ((rSections R T).obj M) ⟶
      (sectionResolutionFunctor R T).obj M :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨(rSections R T).map ((unit T).app M), by
      change (rSections R T).map _ ≫ (rSections R T).map
        ((MonadResolution.differential (stalkMonad (ModuleCat R) T) 1).app M) = 0
      erw [← Functor.map_comp]
      have h := congrArg (fun f => f.app M)
        (MonadResolution.differential_squared (stalkMonad (ModuleCat R) T) 0)
      change _ ≫ (MonadResolution.differential (stalkMonad (ModuleCat R) T) 1).app M = 0 at h
      convert! congrArg (rSections R T).map h using 1
      simp [← adjunction_unit]
      rfl⟩

instance sectionAugmentation_quasiIsoAt_zero (M : RSheaf R T) :
    QuasiIsoAt (sectionAugmentation M) 0 := by
  rw [CochainComplex.quasiIsoAt₀_iff]
  apply (ShortComplex.quasiIso_iff_of_zeros _
    (by simp; rfl) (by simp; rfl) (by simp; rfl)).mpr
  constructor
  · let e : ((augmentedShortComplex M 0).map (rSections R T)) ≅
        ShortComplex.mk ((sectionAugmentation M).f 0)
          (((sectionResolutionFunctor R T).obj M).d 0 1)
          (by convert! (sectionAugmentation M).comm 0 1 using 1) :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          dsimp only [ShortComplex.map, Functor.mapShortComplex, augmentedShortComplex,
            Iso.refl_hom]
          erw [Category.id_comp, Category.comp_id,
            CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
          rw [MonadResolution.differential_zero]
          rw [show (stalkMonad (ModuleCat R) T).η = unit T from adjunction_unit T]
          rfl)
        (by
          dsimp only [ShortComplex.map, Functor.mapShortComplex, augmentedShortComplex,
            Iso.refl_hom]
          erw [Category.id_comp])
    have : Mono (augmentedShortComplex M 0).f := by
      change Mono ((stalkMonad (ModuleCat R) T).η.app M)
      rw [show (stalkMonad (ModuleCat R) T).η = unit T from adjunction_unit T]
      exact godementUnit_mono M
    exact ShortComplex.exact_of_iso e
      ((augmented_exact M 0).map_of_mono_of_preservesKernel
        (rSections R T) inferInstance inferInstance)
  · change Mono ((sectionAugmentation M).f 0)
    dsimp [sectionAugmentation]
    erw [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
    have : Mono ((unit T).app M) := godementUnit_mono M
    convert! Functor.map_mono (rSections R T) ((unit T).app M) using 1

/-- Actual global sections identify with degree-zero resolution cohomology. -/
def sectionZeroIso (M : RSheaf R T) :
    (rSections R T).obj M ≅ ((sectionResolutionFunctor R T).obj M).homology 0 :=
  (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up Nat) 0
    ((rSections R T).obj M)).symm ≪≫ isoOfQuasiIsoAt (sectionAugmentation M) 0

/-- Degree-zero Godement cohomology identifies with actual global sections. -/
def godementZeroIso (M : RSheaf R T) : SheafH M 0 ≅ (rSections R T).obj M :=
  HomologicalComplex.homologyMapIso (degreeZeroTotalIso M) 0 ≪≫ (sectionZeroIso M).symm

def germClass (M : RSheaf R T) :
    (rSections R T).obj M ⟶ SheafH M 0 :=
  (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up Nat) 0
    ((rSections R T).obj M)).inv ≫
    HomologicalComplex.homologyMap (sectionAugmentation M ≫ degreeZeroTotalInclusion M) 0

@[simp] theorem godementZeroIso_inv (M : RSheaf R T) :
    (godementZeroIso M).inv = germClass M := by
  dsimp [godementZeroIso, sectionZeroIso, germClass]
  rw [HomologicalComplex.homologyMap_comp]
  rfl

@[simp] theorem germClass_sections (M : RSheaf R T) (s : (rSections R T).obj M) :
    (godementZeroIso M).hom (germClass M s) = s := by
  rw [← godementZeroIso_inv]
  exact ConcreteCategory.congr_hom (godementZeroIso M).inv_hom_id s

@[simp] theorem sectionAugmentation_f_zero (M : RSheaf R T) :
    (sectionAugmentation M).f 0 = (rSections R T).map ((unit T).app M) := by
  dsimp only [sectionAugmentation]
  erw [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  rfl

theorem sectionAugmentation_naturality {M N : RSheaf R T} (f : M ⟶ N) :
    (CochainComplex.single₀ _).map ((rSections R T).map f) ≫ sectionAugmentation N =
      sectionAugmentation M ≫ (sectionResolutionFunctor R T).map f := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
    simp only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
      sectionAugmentation_f_zero]
    change (rSections R T).map f ≫ (rSections R T).map ((unit T).app N) =
      (rSections R T).map ((unit T).app M) ≫
        (rSections R T).map ((stalkProduct (ModuleCat R) T).map f)
    erw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (rSections R T).map ((unit T).naturality f)
  | succ n =>
    exact (HomologicalComplex.isZero_single_obj_X _ 0 _ (n + 1) (by omega)).eq_of_src _ _

def germAugmentationNatTrans :
    rSections R T ⋙ CochainComplex.single₀ (ModuleCat R) ⟶
      CochainComplex.single₀ (RSheaf R T) ⋙ RGammaFunctor R T where
  app M := sectionAugmentation M ≫ degreeZeroTotalInclusion M
  naturality M N f := by
    change _ ≫ (sectionAugmentation N ≫ degreeZeroTotalInclusion N) =
      (sectionAugmentation M ≫ degreeZeroTotalInclusion M) ≫ _
    erw [← Category.assoc, sectionAugmentation_naturality, Category.assoc,
      degreeZeroTotalInclusion_naturality, Category.assoc]
    rfl


def germClassNatTrans : rSections R T ⟶
    CochainComplex.single₀ (RSheaf R T) ⋙ RGammaFunctor R T ⋙
      HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up Nat) 0 :=
  Functor.whiskerLeft (rSections R T)
      (HomologicalComplex.homologyFunctorSingleIso (ModuleCat R) (ComplexShape.up Nat) 0).inv ≫
    Functor.whiskerRight germAugmentationNatTrans
      (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up Nat) 0)

theorem germClass_naturality {M N : RSheaf R T} (f : M ⟶ N) :
    (rSections R T).map f ≫ germClass N = germClass M ≫
      HomologicalComplex.homologyMap
        ((RGammaFunctor R T).map ((CochainComplex.single₀ _).map f)) 0 :=
  germClassNatTrans.naturality f

/-- The cycle represented by the germ unit in the (0,0) total summand. -/
def germCycle (M : RSheaf R T) :
    (rSections R T).obj M ⟶ (RGamma (degreeZero M)).cycles 0 :=
  (RGamma (degreeZero M)).liftCycles
    ((sectionAugmentation M ≫ degreeZeroTotalInclusion M).f 0) 1 (by simp)
    (by
      have h := (sectionAugmentation M ≫ degreeZeroTotalInclusion M).comm 0 1
      convert! h using 1
      simp only [HomologicalComplex.single_obj_d, zero_comp]
      rfl)

@[simp] theorem germCycle_i (M : RSheaf R T) :
    germCycle M ≫ (RGamma (degreeZero M)).iCycles 0 =
      (rSections R T).map ((unit T).app M) ≫
        (godementBicomplex (degreeZero M)).ιTotal (ComplexShape.up Nat) 0 0 0 (by simp) := by
  dsimp only [germCycle]
  erw [HomologicalComplex.liftCycles_i]
  simp only [HomologicalComplex.comp_f, sectionAugmentation_f_zero]
  rfl

theorem germClass_eq_cycle (M : RSheaf R T) :
    germClass M = germCycle M ≫ (RGamma (degreeZero M)).homologyπ 0 := by
  let s := (CochainComplex.single₀ (ModuleCat R)).obj ((rSections R T).obj M)
  let e := HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up Nat) 0
    ((rSections R T).obj M)
  have he : e.hom ≫ germClass M = s.homologyπ 0 ≫
      HomologicalComplex.homologyMap (sectionAugmentation M ≫ degreeZeroTotalInclusion M) 0 := by
    dsimp [e, germClass, s]
    erw [← Category.assoc,
      HomologicalComplex.singleObjHomologySelfIso_hom_singleObjHomologySelfIso_inv]
    rfl
  have hcycle : e.inv ≫ HomologicalComplex.cyclesMap
      (sectionAugmentation M ≫ degreeZeroTotalInclusion M) 0 = germCycle M := by
    apply (cancel_mono ((RGamma (degreeZero M)).iCycles 0)).mp
    erw [Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc]
    dsimp only [germCycle]
    erw [HomologicalComplex.liftCycles_i]
    change 𝟙 _ ≫ _ = _
    exact Category.id_comp _
  apply (cancel_epi e.hom).mp
  exact he.trans ((HomologicalComplex.homologyπ_naturality
    (sectionAugmentation M ≫ degreeZeroTotalInclusion M) 0).trans (by
      erw [← hcycle]
      exact (congrArg (fun g => g ≫ (RGamma (degreeZero M)).homologyπ 0)
        (e.hom_inv_id_assoc
          (HomologicalComplex.cyclesMap
            (sectionAugmentation M ≫ degreeZeroTotalInclusion M) 0))).symm.trans
            (Category.assoc _ _ _)))

end Projective.GeometricCohomology.Godement

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {T : TopCat.{0}}

def rSheafScalar (a : R) (M : RSheaf R T) : M ⟶ M :=
  ⟨{ app := fun V => ModuleCat.ofHom (a • LinearMap.id)
     naturality := fun U V f => by
       ext s
       exact (map_smul (M.obj.map f).hom a s).symm }⟩

@[simp] theorem rSheafScalar_app (a : R) (M : RSheaf R T) (V : (Opens T)ᵒᵖ)
    (s : M.obj.obj V) : (rSheafScalar a M).hom.app V s = a • s := rfl

def godementSheafHZeroSections (M : RSheaf R T) :
    SheafH M 0 ≃+ M.obj.obj (op ⊤) :=
  (Godement.godementZeroIso M).toLinearEquiv.toAddEquiv

@[simp] theorem godementSheafHZeroSections_symm (M : RSheaf R T)
    (s : M.obj.obj (op ⊤)) :
    (godementSheafHZeroSections M).symm s = Godement.germClass M s := by
  exact congrArg (fun f => f s) (Godement.godementZeroIso_inv M)

theorem godementSheafHZeroSections_naturality {M N : RSheaf R T} (f : M ⟶ N) :
    HomologicalComplex.homologyMap
        ((RGammaFunctor R T).map ((CochainComplex.single₀ _).map f)) 0 ≫
      (Godement.godementZeroIso N).hom =
    (Godement.godementZeroIso M).hom ≫ (rSections R T).map f := by
  erw [← cancel_epi (Godement.godementZeroIso M).inv, Iso.inv_hom_id_assoc]
  rw [Godement.godementZeroIso_inv]
  calc
    _ = ((rSections R T).map f ≫ Godement.germClass N) ≫
        (Godement.godementZeroIso N).hom :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun g => g ≫ (Godement.godementZeroIso N).hom)
          (Godement.germClass_naturality f).symm)
    _ = _ := by
      rw [← Godement.godementZeroIso_inv]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false
variable [HasExt.{0} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})]

/-- The normalized additive comparison in degree zero. -/
def godementSheafHComparisonZero (M : RSheaf R T) :
    SheafH M 0 ≃+ Sheaf.H ((rSheafToAbelian R T).obj M) 0 :=
  (godementSheafHZeroSections M).trans
    (Sheaf.H.equiv₀ ((rSheafToAbelian R T).obj M) isTerminalTop).symm

@[simp] theorem godementSheafHComparisonZero_equiv0 (M : RSheaf R T) (x : SheafH M 0) :
    Sheaf.H.equiv₀ ((rSheafToAbelian R T).obj M) isTerminalTop
      (godementSheafHComparisonZero M x) = godementSheafHZeroSections M x :=
  (Sheaf.H.equiv₀ ((rSheafToAbelian R T).obj M) isTerminalTop).apply_symm_apply _

theorem godementSheafHComparisonZero_sections (M : RSheaf R T) (s : M.obj.obj (op ⊤)) :
    Sheaf.H.equiv₀ ((rSheafToAbelian R T).obj M) isTerminalTop
      (godementSheafHComparisonZero M (Godement.germClass M s)) = s := by
  rw [godementSheafHComparisonZero_equiv0]
  exact Godement.germClass_sections M s

theorem godementSheafHComparisonZero_naturality {M N : RSheaf R T} (f : M ⟶ N)
    (x : SheafH M 0) :
    godementSheafHComparisonZero N
        (HomologicalComplex.homologyMap
          ((RGammaFunctor R T).map ((CochainComplex.single₀ _).map f)) 0 x) =
      Sheaf.H.map ((rSheafToAbelian R T).map f) 0 (godementSheafHComparisonZero M x) := by
  apply (Sheaf.H.equiv₀ ((rSheafToAbelian R T).obj N) isTerminalTop).injective
  rw [godementSheafHComparisonZero_equiv0, ← Sheaf.H.equiv₀_naturality,
    godementSheafHComparisonZero_equiv0]
  exact ConcreteCategory.congr_hom (godementSheafHZeroSections_naturality f) x

theorem godementSheafHComparisonZero_smul (M : RSheaf R T) (a : R) (x : SheafH M 0) :
    godementSheafHComparisonZero M (a • x) =
      Sheaf.H.map ((rSheafToAbelian R T).map (rSheafScalar a M)) 0
        (godementSheafHComparisonZero M x) := by
  apply (Sheaf.H.equiv₀ ((rSheafToAbelian R T).obj M) isTerminalTop).injective
  rw [godementSheafHComparisonZero_equiv0, ← Sheaf.H.equiv₀_naturality,
    godementSheafHComparisonZero_equiv0]
  change (Godement.godementZeroIso M).hom (a • x) =
    a • (Godement.godementZeroIso M).hom x
  exact map_smul (Godement.godementZeroIso M).hom.hom _ _

theorem godementSheafHMap_scalar_zero (M : RSheaf R T) (a : R) (x : SheafH M 0) :
    HomologicalComplex.homologyMap
        ((RGammaFunctor R T).map ((CochainComplex.single₀ _).map (rSheafScalar a M))) 0 x =
      a • x := by
  apply (godementSheafHComparisonZero M).injective
  rw [godementSheafHComparisonZero_naturality, godementSheafHComparisonZero_smul]

theorem godementSheafHComparisonZero_trans_equiv0 (M : RSheaf R T) :
    (godementSheafHComparisonZero M).trans
        (Sheaf.H.equiv₀ ((rSheafToAbelian R T).obj M) isTerminalTop) =
      godementSheafHZeroSections M := by
  ext x
  exact godementSheafHComparisonZero_equiv0 M x

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology.Godement
variable {R : Type} [CommRing R] {T : TopCat.{0}}

def cycleShortComplexMap {M N : RSheaf R T} (f : M ⟶ N) (n : Nat) :
    cycleShortComplex M n ⟶ cycleShortComplex N n where
  τ₁ := HomologicalComplex.cyclesMap
    ((MonadResolution.complexFunctor (stalkMonad (ModuleCat R) T)).map f) n
  τ₂ := ((MonadResolution.complexFunctor (stalkMonad (ModuleCat R) T)).map f).f n
  τ₃ := HomologicalComplex.cyclesMap
    ((MonadResolution.complexFunctor (stalkMonad (ModuleCat R) T)).map f) (n + 1)
  comm₁₂ := HomologicalComplex.cyclesMap_i _ _
  comm₂₃ := by
    apply (cancel_mono ((resolution N).iCycles (n + 1))).mp
    dsimp only [cycleShortComplex]
    erw [Category.assoc, HomologicalComplex.toCycles_i,
      Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.toCycles_i_assoc]
    exact HomologicalComplex.Hom.comm _ _ _

set_option backward.isDefEq.respectTransparency false
variable [HasExt.{0} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})]

theorem cycleConnecting_zero_iff (M : RSheaf R T) (j : Nat)
    (s : (forgottenCycleShortComplex M j).X₃.obj.obj (op ⊤)) :
    Sheaf.H.δ (forgottenCycleShortComplex_shortExact M j) 0 1 rfl
        ((Sheaf.H.equiv₀ _ isTerminalTop).symm s) = 0 ↔
      ∃ t : (forgottenCycleShortComplex M j).X₂.obj.obj (op ⊤),
        (forgottenCycleShortComplex M j).g.hom.app (op ⊤) t = s := by
  constructor
  · exact Sheaf.H.longSequence_equiv₀_exact₃
      (forgottenCycleShortComplex_shortExact M j) isTerminalTop s
  · rintro ⟨t, rfl⟩
    rw [← Sheaf.H.equiv₀_symm_naturality]
    exact ConcreteCategory.congr_hom
      ((Sheaf.H.longSequence_exact (forgottenCycleShortComplex_shortExact M j) 0 1 rfl).zero 1) _

theorem cycleConnecting_naturality {M N : RSheaf R T} (f : M ⟶ N) (j n : Nat)
    (x : Sheaf.H (forgottenCycleShortComplex M j).X₃ n) :
    Sheaf.H.δ (forgottenCycleShortComplex_shortExact N j) n (n + 1) rfl
        (Sheaf.H.map ((rSheafToAbelian R T).map (cycleShortComplexMap f j).τ₃) n x) =
      Sheaf.H.map ((rSheafToAbelian R T).map (cycleShortComplexMap f j).τ₁) (n + 1)
        (Sheaf.H.δ (forgottenCycleShortComplex_shortExact M j) n (n + 1) rfl x) :=
  Sheaf.H.δ_naturality n (n + 1) rfl
    (forgottenCycleShortComplex_shortExact M j) (forgottenCycleShortComplex_shortExact N j)
    ((rSheafToAbelian R T).mapShortComplex.map (cycleShortComplexMap f j)) x
end Projective.GeometricCohomology.Godement

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite TopologicalSpace
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {T : TopCat.{0}}

theorem rSheafScalar_naturality (a : R) {M N : RSheaf R T} (f : M ⟶ N) :
    f ≫ rSheafScalar a N = rSheafScalar a M ≫ f := by
  apply CategoryTheory.Sheaf.hom_ext
  ext U s
  exact (map_smul (f.hom.app U).hom a s).symm

namespace Godement

theorem stalk_map_scalar (a : R) (M : RSheaf R T) (x : T) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat R) x).map (rSheafScalar a M).hom =
      a • 𝟙 _ := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hx
  rw [TopCat.Presheaf.stalkFunctor_map_germ]
  ext s
  exact map_smul (TopCat.Presheaf.germ M.obj U x hx).hom a s

theorem skyscraper_map_scalar (a : R) (A : ModuleCat R) (x : T) :
    (skyscraperSheafFunctor x).map (a • 𝟙 A) =
      rSheafScalar a ((skyscraperSheafFunctor x).obj A) := by
  classical
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  change (SkyscraperPresheafFunctor.map' x (a • 𝟙 A)).app U = _
  rw [SkyscraperPresheafFunctor.map'_app]
  by_cases h : x ∈ U.unop
  · erw [dite_eq_left h]
    change (eqToHom (ite_eq_left h) ≫ (a • 𝟙 A) ≫
      eqToHom (ite_eq_left h).symm) = a • 𝟙 _
    simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, eqToHom_trans]
    rfl
  · erw [dite_eq_right h]
    apply ((ite_eq_right h).symm.ndrec terminalIsTerminal).hom_ext

theorem stalkProduct_map_scalar (a : R) (M : RSheaf R T) :
    (stalkProduct (ModuleCat R) T).map (rSheafScalar a M) =
      rSheafScalar a ((stalkProduct (ModuleCat R) T).obj M) := by
  classical
  change (Limits.Pi.map (fun x : T => (skyscraperSheafFunctor x).map
    ((TopCat.Presheaf.stalkFunctor (ModuleCat R) x).map (rSheafScalar a M).hom))) = _
  apply Pi.hom_ext
  intro x
  rw [Limits.Pi.map_π]
  rw [stalk_map_scalar, skyscraper_map_scalar]
  exact rSheafScalar_naturality a _

theorem iterate_map_scalar (a : R) (M : RSheaf R T) (n : Nat) :
    (MonadResolution.iterate (stalkMonad (ModuleCat R) T) n).map (rSheafScalar a M) =
      rSheafScalar a ((MonadResolution.iterate (stalkMonad (ModuleCat R) T) n).obj M) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (stalkProduct (ModuleCat R) T).map
      ((MonadResolution.iterate (stalkMonad (ModuleCat R) T) n).map (rSheafScalar a M)) = _
    rw [ih, stalkProduct_map_scalar]
    rfl

theorem sectionResolution_map_scalar (a : R) (M : RSheaf R T) :
    (sectionResolutionFunctor R T).map (rSheafScalar a M) =
      a • 𝟙 ((sectionResolutionFunctor R T).obj M) := by
  ext n : 1
  change (rSections R T).map
    ((MonadResolution.iterate (stalkMonad (ModuleCat R) T) (n + 1)).map (rSheafScalar a M)) = _
  rw [iterate_map_scalar]
  rfl

theorem degreeZeroTotal_map_scalar (a : R) (M : RSheaf R T) :
    (RGammaFunctor R T).map ((CochainComplex.single₀ _).map (rSheafScalar a M)) =
      a • 𝟙 (RGamma (degreeZero M)) := by
  apply (cancel_epi (degreeZeroTotalInclusion M)).mp
  erw [← degreeZeroTotalInclusion_naturality, sectionResolution_map_scalar]
  ext n : 1
  dsimp only [HomologicalComplex.comp_f, HomologicalComplex.smul_f_apply,
    HomologicalComplex.id_f]
  erw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  rfl

end Godement

theorem moduleHomologyMap_scalar (K : CochainComplex (ModuleCat R) Nat) (a : R) (n : Nat) :
    HomologicalComplex.homologyMap (a • 𝟙 K) n = a • 𝟙 (K.homology n) := by
  change ShortComplex.homologyMap (a • 𝟙 (K.sc n)) = _
  rw [ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
  rfl

theorem godementSheafHMap_scalar (M : RSheaf R T) (a : R) (n : Nat) (x : SheafH M n) :
    HomologicalComplex.homologyMap
        ((RGammaFunctor R T).map ((CochainComplex.single₀ _).map (rSheafScalar a M))) n x =
      a • x := by
  erw [Godement.degreeZeroTotal_map_scalar]
  erw [moduleHomologyMap_scalar]
  rfl
end Projective.GeometricCohomology

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
noncomputable section
namespace Projective.GeometricCohomology.Godement
variable {R : Type} [CommRing R] {T : TopCat.{0}}

def augmentationCycleIso (M : RSheaf R T) : M ≅ (resolution M).cycles 0 := by
  have : Mono (augmentedShortComplex M 0).f := by
    change Mono ((stalkMonad (ModuleCat R) T).η.app M)
    rw [show (stalkMonad (ModuleCat R) T).η = unit T from adjunction_unit T]
    exact godementUnit_mono M
  exact (augmented_exact M 0).fIsKernel.conePointUniqueUpToIso
    ((resolution M).cyclesIsKernel 0 1 (by simp))

@[simp] theorem augmentationCycleIso_hom_i (M : RSheaf R T) :
    (augmentationCycleIso M).hom ≫ (resolution M).iCycles 0 = (unit T).app M := by
  have : Mono (augmentedShortComplex M 0).f := by
    change Mono ((stalkMonad (ModuleCat R) T).η.app M)
    rw [show (stalkMonad (ModuleCat R) T).η = unit T from adjunction_unit T]
    exact godementUnit_mono M
  dsimp only [augmentationCycleIso]
  have h := IsLimit.conePointUniqueUpToIso_hom_comp
    (augmented_exact M 0).fIsKernel
    ((resolution M).cyclesIsKernel 0 1 (by simp)) WalkingParallelPair.zero
  calc
    _ = (augmentedShortComplex M 0).f := h
    _ = _ := by
      change (stalkMonad (ModuleCat R) T).η.app M = _
      rw [show (stalkMonad (ModuleCat R) T).η = unit T from adjunction_unit T]

local instance : PreservesFiniteLimits (rSections R T) := by
  have : PreservesFiniteLimits (TopCat.Sheaf.forget (ModuleCat R) T) :=
    inferInstanceAs (PreservesFiniteLimits
      (sheafToPresheaf (Opens.grothendieckTopology T) (ModuleCat R)))
  have : PreservesFiniteLimits ((evaluation (Opens T)ᵒᵖ (ModuleCat R)).obj (op ⊤)) :=
    ⟨fun _ => evaluation_preservesLimitsOfShape (op ⊤)⟩
  exact comp_preservesFiniteLimits _ _

def sectionCyclesIso (M : RSheaf R T) (n : Nat) :
    ((sectionResolutionFunctor R T).obj M).cycles n ≅
      (rSections R T).obj ((resolution M).cycles n) := by
  exact (isLimitForkMapOfIsLimit' (rSections R T)
    ((resolution M).iCycles_d n (n + 1)) ((resolution M).cyclesIsKernel n (n + 1)
    (by simp))).conePointUniqueUpToIso
    (((sectionResolutionFunctor R T).obj M).cyclesIsKernel n (n + 1) (by simp)) |>.symm

@[simp] theorem sectionCyclesIso_hom_i (M : RSheaf R T) (n : Nat) :
    (sectionCyclesIso M n).hom ≫ (rSections R T).map ((resolution M).iCycles n) =
      ((sectionResolutionFunctor R T).obj M).iCycles n := by
  dsimp only [sectionCyclesIso, Iso.symm_hom]
  exact IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero

theorem augmentationCycleIso_naturality {M N : RSheaf R T} (f : M ⟶ N) :
    f ≫ (augmentationCycleIso N).hom = (augmentationCycleIso M).hom ≫
      HomologicalComplex.cyclesMap
        ((MonadResolution.complexFunctor (stalkMonad (ModuleCat R) T)).map f) 0 := by
  apply (cancel_mono ((resolution N).iCycles 0)).mp
  erw [Category.assoc, augmentationCycleIso_hom_i, Category.assoc,
    HomologicalComplex.cyclesMap_i, ← Category.assoc, augmentationCycleIso_hom_i]
  exact (unit T).naturality f

theorem sectionCyclesIso_toCycles (M : RSheaf R T) (n : Nat) :
    ((sectionResolutionFunctor R T).obj M).toCycles n (n + 1) ≫
        (sectionCyclesIso M (n + 1)).hom =
      (rSections R T).map ((resolution M).toCycles n (n + 1)) := by
  apply (cancel_mono ((rSections R T).map ((resolution M).iCycles (n + 1)))).mp
  erw [Category.assoc, sectionCyclesIso_hom_i, HomologicalComplex.toCycles_i,
    ← Functor.map_comp, HomologicalComplex.toCycles_i]
  rfl

theorem sectionCyclesIso_naturality {M N : RSheaf R T} (f : M ⟶ N) (n : Nat) :
    HomologicalComplex.cyclesMap ((sectionResolutionFunctor R T).map f) n ≫
        (sectionCyclesIso N n).hom = (sectionCyclesIso M n).hom ≫
      (rSections R T).map (HomologicalComplex.cyclesMap
        ((MonadResolution.complexFunctor (stalkMonad (ModuleCat R) T)).map f) n) := by
  apply (cancel_mono ((rSections R T).map ((resolution N).iCycles n))).mp
  erw [Category.assoc, sectionCyclesIso_hom_i, HomologicalComplex.cyclesMap_i,
    Category.assoc, ← Functor.map_comp, HomologicalComplex.cyclesMap_i,
    Functor.map_comp, ← Category.assoc, sectionCyclesIso_hom_i]
  rfl

end Projective.GeometricCohomology.Godement

namespace Projective.GeometricCohomology.Godement
variable {R : Type} [CommRing R] {T : TopCat.{0}}
set_option backward.isDefEq.respectTransparency false
variable [HasExt.{0} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})]

def sheafHDegreeEquiv (F : TopCat.Sheaf AddCommGrpCat.{0} T) {n m : Nat} (h : n = m) :
    Sheaf.H F n ≃+ Sheaf.H F m := h ▸ AddEquiv.refl _

theorem sheafHDegreeEquiv_naturality {F G : TopCat.Sheaf AddCommGrpCat.{0} T}
    (f : F ⟶ G) {n m : Nat} (h : n = m) (x : Sheaf.H F n) :
    sheafHDegreeEquiv G h (Sheaf.H.map f n x) =
      Sheaf.H.map f m (sheafHDegreeEquiv F h x) := by
  subst m
  rfl

def cycleShift (M : RSheaf R T) : (j n : Nat) →
    Sheaf.H ((rSheafToAbelian R T).obj ((resolution M).cycles j)) (n + 1) ≃+
      Sheaf.H ((rSheafToAbelian R T).obj ((resolution M).cycles 0)) (n + j+1)
  | 0, n => (sheafHDegreeEquiv _ (by omega))
  | j + 1, n => (cycleConnectingEquiv M j n).trans
      ((cycleShift M j (n + 1)).trans (sheafHDegreeEquiv _ (by omega)))

theorem cycleShift_naturality {M N : RSheaf R T} (f : M ⟶ N) (j n : Nat)
    (x : Sheaf.H ((rSheafToAbelian R T).obj ((resolution M).cycles j)) (n + 1)) :
    cycleShift N j n (Sheaf.H.map ((rSheafToAbelian R T).map
      (HomologicalComplex.cyclesMap
        ((MonadResolution.complexFunctor (stalkMonad (ModuleCat R) T)).map f) j)) (n + 1) x) =
      Sheaf.H.map ((rSheafToAbelian R T).map (HomologicalComplex.cyclesMap
        ((MonadResolution.complexFunctor (stalkMonad (ModuleCat R) T)).map f) 0)) (n + j+1)
        (cycleShift M j n x) := by
  induction j generalizing n with
  | zero => exact sheafHDegreeEquiv_naturality _ _ _
  | succ j ih =>
    change sheafHDegreeEquiv _ _ (cycleShift N j (n + 1)
      (Sheaf.H.δ (forgottenCycleShortComplex_shortExact N j) (n + 1) (n + 2) rfl
        (Sheaf.H.map _ (n + 1) x))) = _
    erw [cycleConnecting_naturality f j (n + 1), ih, sheafHDegreeEquiv_naturality]
    rfl

theorem sheafHMap_square
    {A B C D : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ C} {i : C ⟶ D}
    (w : f ≫ g = h ≫ i) (n : Nat) (x : Sheaf.H A n) :
    Sheaf.H.map g n (Sheaf.H.map f n x) =
      Sheaf.H.map i n (Sheaf.H.map h n x) := by
  rw [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, w]


def cycleAugmentationEquiv (M : RSheaf R T) (n : Nat) :
    Sheaf.H ((rSheafToAbelian R T).obj ((resolution M).cycles 0)) n ≃+
      Sheaf.H ((rSheafToAbelian R T).obj M) n :=
  Iso.addCommGroupIsoToAddEquiv
    ((Sheaf.functorH (Opens.grothendieckTopology T) n).mapIso
      ((rSheafToAbelian R T).mapIso (augmentationCycleIso M).symm))

@[simp] theorem cycleAugmentationEquiv_apply (M : RSheaf R T) (n : Nat)
    (x : Sheaf.H ((rSheafToAbelian R T).obj ((resolution M).cycles 0)) n) :
    cycleAugmentationEquiv M n x =
      Sheaf.H.map ((rSheafToAbelian R T).map (augmentationCycleIso M).inv) n x := rfl


omit [HasExt.{0} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})] in
theorem augmentationCycleIso_inv_naturality {M N : RSheaf R T} (f : M ⟶ N) :
    HomologicalComplex.cyclesMap
        ((MonadResolution.complexFunctor (stalkMonad (ModuleCat R) T)).map f) 0 ≫
      (augmentationCycleIso N).inv = (augmentationCycleIso M).inv ≫ f := by
  apply (cancel_mono (augmentationCycleIso N).hom).mp
  erw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, augmentationCycleIso_naturality, Iso.inv_hom_id_assoc]

theorem cycleAugmentationEquiv_naturality {M N : RSheaf R T} (f : M ⟶ N) (n : Nat)
    (x : Sheaf.H ((rSheafToAbelian R T).obj ((resolution M).cycles 0)) n) :
    cycleAugmentationEquiv N n (Sheaf.H.map ((rSheafToAbelian R T).map
      (HomologicalComplex.cyclesMap
        ((MonadResolution.complexFunctor (stalkMonad (ModuleCat R) T)).map f) 0)) n x) =
      Sheaf.H.map ((rSheafToAbelian R T).map f) n (cycleAugmentationEquiv M n x) := by
  rw [cycleAugmentationEquiv_apply, cycleAugmentationEquiv_apply]
  have h := congrArg (rSheafToAbelian R T).map (augmentationCycleIso_inv_naturality f)
  simp only [Functor.map_comp] at h
  exact sheafHMap_square h n x


def positiveCycleEquiv (M : RSheaf R T) (n : Nat) :
    Sheaf.H ((rSheafToAbelian R T).obj ((resolution M).cycles n)) 1 ≃+
      Sheaf.H ((rSheafToAbelian R T).obj M) (n + 1) :=
  ((cycleShift M n 0).trans (sheafHDegreeEquiv _ (by omega))).trans
    (cycleAugmentationEquiv M (n + 1))


theorem positiveCycleEquiv_naturality {M N : RSheaf R T} (f : M ⟶ N) (n : Nat)
    (x : Sheaf.H ((rSheafToAbelian R T).obj ((resolution M).cycles n)) 1) :
    positiveCycleEquiv N n (Sheaf.H.map ((rSheafToAbelian R T).map
      (HomologicalComplex.cyclesMap
        ((MonadResolution.complexFunctor (stalkMonad (ModuleCat R) T)).map f) n)) 1 x) =
      Sheaf.H.map ((rSheafToAbelian R T).map f) (n + 1) (positiveCycleEquiv M n x) := by
  change cycleAugmentationEquiv N _ (sheafHDegreeEquiv _ _ (cycleShift N n 0
    (Sheaf.H.map _ 1 x))) = _
  erw [cycleShift_naturality, sheafHDegreeEquiv_naturality,
    cycleAugmentationEquiv_naturality]
  rfl


def cycleExtMap (M : RSheaf R T) (n : Nat) :
    ((sectionResolutionFunctor R T).obj M).cycles (n + 1) →+
      Sheaf.H ((rSheafToAbelian R T).obj M) (n + 1) :=
  (positiveCycleEquiv M n).toAddMonoidHom.comp
    ((Sheaf.H.δ (forgottenCycleShortComplex_shortExact M n) 0 1 rfl).comp
      ((Sheaf.H.equiv₀ _ isTerminalTop).symm.toAddMonoidHom.comp
        (sectionCyclesIso M (n + 1)).hom.hom.toAddMonoidHom))

theorem cycleExtMap_zero_iff (M : RSheaf R T) (n : Nat)
    (x : ((sectionResolutionFunctor R T).obj M).cycles (n + 1)) :
    cycleExtMap M n x = 0 ↔ ∃ t : ((sectionResolutionFunctor R T).obj M).X n,
      ((sectionResolutionFunctor R T).obj M).toCycles n (n + 1) t = x := by
  change positiveCycleEquiv M n
    (Sheaf.H.δ (forgottenCycleShortComplex_shortExact M n) 0 1 rfl
      ((Sheaf.H.equiv₀ (forgottenCycleShortComplex M n).X₃ isTerminalTop).symm
        ((sectionCyclesIso M (n + 1)).hom x))) = 0 ↔ _
  rw [AddEquiv.map_eq_zero_iff]
  erw [cycleConnecting_zero_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, (sectionCyclesIso M (n + 1)).toLinearEquiv.injective ?_⟩
    exact (ConcreteCategory.congr_hom (sectionCyclesIso_toCycles M n) t).trans ht
  · rintro ⟨t, rfl⟩
    exact ⟨t, (ConcreteCategory.congr_hom (sectionCyclesIso_toCycles M n) t).symm⟩

theorem cycleExtMap_boundary (M : RSheaf R T) (n : Nat)
    (t : ((sectionResolutionFunctor R T).obj M).X n) :
    cycleExtMap M n (((sectionResolutionFunctor R T).obj M).toCycles n (n + 1) t) = 0 :=
  (cycleExtMap_zero_iff M n _).mpr ⟨t, rfl⟩

theorem cycleExtMap_surjective (M : RSheaf R T) (n : Nat) :
    Function.Surjective (cycleExtMap M n) := by
  exact (positiveCycleEquiv M n).surjective.comp
    ((cycleConnecting_surjective M n 0).comp
      ((Sheaf.H.equiv₀ _ isTerminalTop).symm.surjective.comp
        (sectionCyclesIso M (n + 1)).toLinearEquiv.surjective))


theorem cycleExtMap_naturality {M N : RSheaf R T} (f : M ⟶ N) (n : Nat)
    (x : ((sectionResolutionFunctor R T).obj M).cycles (n + 1)) :
    cycleExtMap N n (HomologicalComplex.cyclesMap
      ((sectionResolutionFunctor R T).map f) (n + 1) x) =
      Sheaf.H.map ((rSheafToAbelian R T).map f) (n + 1) (cycleExtMap M n x) := by
  let s := (sectionCyclesIso M (n + 1)).hom x
  let g := (rSheafToAbelian R T).map (cycleShortComplexMap f n).τ₃
  have h := ConcreteCategory.congr_hom (sectionCyclesIso_naturality f (n + 1)) x
  have h0 : (Sheaf.H.equiv₀ (forgottenCycleShortComplex N n).X₃ isTerminalTop).symm
        ((sectionCyclesIso N (n + 1)).hom
          (HomologicalComplex.cyclesMap ((sectionResolutionFunctor R T).map f) (n + 1) x)) =
      Sheaf.H.map g 0 ((Sheaf.H.equiv₀ (forgottenCycleShortComplex M n).X₃ isTerminalTop).symm s) :=
    (congrArg (Sheaf.H.equiv₀ (forgottenCycleShortComplex N n).X₃ isTerminalTop).symm h).trans
      (Sheaf.H.equiv₀_symm_naturality isTerminalTop g s).symm
  exact (congrArg (fun z => positiveCycleEquiv N n
      (Sheaf.H.δ (forgottenCycleShortComplex_shortExact N n) 0 1 rfl z)) h0).trans
    ((congrArg (positiveCycleEquiv N n) (cycleConnecting_naturality f n 0
      ((Sheaf.H.equiv₀ (forgottenCycleShortComplex M n).X₃ isTerminalTop).symm s))).trans
        (positiveCycleEquiv_naturality f n _))


def comparisonShortComplex (M : RSheaf R T) (n : Nat) : ShortComplex AddCommGrpCat :=
  ShortComplex.mk
    ((forget₂ (ModuleCat R) AddCommGrpCat).map
      (((sectionResolutionFunctor R T).obj M).toCycles n (n + 1)))
    (AddCommGrpCat.ofHom (cycleExtMap M n)) (by
      ext t
      exact cycleExtMap_boundary M n t)

theorem comparisonShortComplex_exact (M : RSheaf R T) (n : Nat) :
    (comparisonShortComplex M n).Exact := by
  rw [ShortComplex.ab_exact_iff]
  intro x hx
  exact (cycleExtMap_zero_iff M n x).mp hx

instance comparisonShortComplex_epi (M : RSheaf R T) (n : Nat) :
    Epi (comparisonShortComplex M n).g :=
  (AddCommGrpCat.epi_iff_surjective _).mpr (cycleExtMap_surjective M n)

def sectionExtIso (M : RSheaf R T) (n : Nat) :
    (forget₂ (ModuleCat R) AddCommGrpCat).obj
        (((sectionResolutionFunctor R T).obj M).homology (n + 1)) ≅
      AddCommGrpCat.of (Sheaf.H ((rSheafToAbelian R T).obj M) (n + 1)) :=
  (CokernelCofork.mapIsColimit _
    (((sectionResolutionFunctor R T).obj M).homologyIsCokernel n (n + 1) (by simp))
    (forget₂ (ModuleCat R) AddCommGrpCat)).coconePointUniqueUpToIso
      (comparisonShortComplex_exact M n).gIsCokernel

@[simp] theorem sectionExtIso_π_hom (M : RSheaf R T) (n : Nat) :
    (forget₂ (ModuleCat R) AddCommGrpCat).map
        (((sectionResolutionFunctor R T).obj M).homologyπ (n + 1)) ≫
      (sectionExtIso M n).hom = AddCommGrpCat.ofHom (cycleExtMap M n) := by
  dsimp only [sectionExtIso]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (CokernelCofork.mapIsColimit _
      (((sectionResolutionFunctor R T).obj M).homologyIsCokernel n (n + 1) (by simp))
      (forget₂ (ModuleCat R) AddCommGrpCat))
    (comparisonShortComplex_exact M n).gIsCokernel WalkingParallelPair.one

theorem sectionExtIso_naturality {M N : RSheaf R T} (f : M ⟶ N) (n : Nat) :
    (forget₂ (ModuleCat R) AddCommGrpCat).map
        (HomologicalComplex.homologyMap ((sectionResolutionFunctor R T).map f) (n + 1)) ≫
      (sectionExtIso N n).hom = (sectionExtIso M n).hom ≫
        AddCommGrpCat.ofHom (Sheaf.H.map ((rSheafToAbelian R T).map f) (n + 1)) := by
  ext y
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective
    (((sectionResolutionFunctor R T).obj M).homologyπ (n + 1))).mp inferInstance y
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality ((sectionResolutionFunctor R T).map f) (n + 1)) x
  have hM := ConcreteCategory.congr_hom (sectionExtIso_π_hom M n) x
  have hN := ConcreteCategory.congr_hom (sectionExtIso_π_hom N n)
    (HomologicalComplex.cyclesMap ((sectionResolutionFunctor R T).map f) (n + 1) x)
  exact (congrArg ((sectionExtIso N n).hom) h).trans
    (hN.trans ((cycleExtMap_naturality f n x).trans
      (congrArg (Sheaf.H.map ((rSheafToAbelian R T).map f) (n + 1)) hM.symm)))

end Projective.GeometricCohomology.Godement

namespace Projective.GeometricCohomology.Godement
variable {R : Type} [CommRing R] {T : TopCat.{0}}

theorem degreeZeroTotal_homology_naturality {M N : RSheaf R T} (f : M ⟶ N) (n : Nat) :
    HomologicalComplex.homologyMap
        ((RGammaFunctor R T).map ((CochainComplex.single₀ _).map f)) n ≫
      (HomologicalComplex.homologyMapIso (degreeZeroTotalIso N) n).hom =
    (HomologicalComplex.homologyMapIso (degreeZeroTotalIso M) n).hom ≫
      HomologicalComplex.homologyMap ((sectionResolutionFunctor R T).map f) n := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up Nat) n
  exact (H.map_comp _ _).symm.trans
    ((congrArg H.map (degreeZeroTotalIso_naturality f)).trans (H.map_comp _ _))


end Projective.GeometricCohomology.Godement

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {T : TopCat.{0}}
set_option backward.isDefEq.respectTransparency false
variable [HasExt.{0} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})]

def godementSheafHComparison (M : RSheaf R T) : (n : Nat) →
    SheafH M n ≃+ Sheaf.H ((rSheafToAbelian R T).obj M) n
  | 0 => godementSheafHComparisonZero M
  | n + 1 => Iso.addCommGroupIsoToAddEquiv
      ((forget₂ (ModuleCat R) AddCommGrpCat).mapIso
        (HomologicalComplex.homologyMapIso (Godement.degreeZeroTotalIso M) (n + 1)) ≪≫
          Godement.sectionExtIso M n)

@[simp] theorem godementSheafHComparison_zero (M : RSheaf R T) :
    godementSheafHComparison M 0 = godementSheafHComparisonZero M := rfl

theorem godementSheafHComparison_cycle (M : RSheaf R T) (n : Nat)
    (x : ((sectionResolutionFunctor R T).obj M).cycles (n + 1)) :
    godementSheafHComparison M (n + 1)
      ((HomologicalComplex.homologyMapIso (Godement.degreeZeroTotalIso M) (n + 1)).inv
        (((sectionResolutionFunctor R T).obj M).homologyπ (n + 1) x)) =
      Godement.cycleExtMap M n x := by
  let e := HomologicalComplex.homologyMapIso (Godement.degreeZeroTotalIso M) (n + 1)
  change (Godement.sectionExtIso M n).hom (e.hom (e.inv _)) = _
  erw [ConcreteCategory.congr_hom e.inv_hom_id]
  exact ConcreteCategory.congr_hom (Godement.sectionExtIso_π_hom M n) x


theorem godementSheafHComparison_naturality {M N : RSheaf R T} (f : M ⟶ N)
    (n : Nat) (x : SheafH M n) :
    godementSheafHComparison N n
        (HomologicalComplex.homologyMap
          ((RGammaFunctor R T).map ((CochainComplex.single₀ _).map f)) n x) =
      Sheaf.H.map ((rSheafToAbelian R T).map f) n (godementSheafHComparison M n x) := by
  cases n with
  | zero => exact godementSheafHComparisonZero_naturality f x
  | succ n =>
    have h := ConcreteCategory.congr_hom
      (Godement.degreeZeroTotal_homology_naturality f (n + 1)) x
    exact (congrArg ((Godement.sectionExtIso N n).hom) h).trans
      (ConcreteCategory.congr_hom (Godement.sectionExtIso_naturality f n) _)

theorem godementSheafHComparison_sections (M : RSheaf R T) (s : M.obj.obj (op ⊤)) :
    Sheaf.H.equiv₀ ((rSheafToAbelian R T).obj M) isTerminalTop
      (godementSheafHComparison M 0 (Godement.germClass M s)) = s :=
  godementSheafHComparisonZero_sections M s

theorem godementSheafHComparison_trans_equiv0 (M : RSheaf R T) :
    (godementSheafHComparison M 0).trans
        (Sheaf.H.equiv₀ ((rSheafToAbelian R T).obj M) isTerminalTop) =
      godementSheafHZeroSections M := godementSheafHComparisonZero_trans_equiv0 M

theorem godementSheafHComparison_smul (M : RSheaf R T) (a : R) (n : Nat)
    (x : SheafH M n) :
    godementSheafHComparison M n (a • x) =
      Sheaf.H.map ((rSheafToAbelian R T).map (rSheafScalar a M)) n
        (godementSheafHComparison M n x) := by
  rw [← godementSheafHMap_scalar M a n x]
  exact godementSheafHComparison_naturality _ n x

end Projective.GeometricCohomology
