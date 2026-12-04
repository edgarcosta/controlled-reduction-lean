import PoleReduction.DifferentialForms.SheafGodement.Core
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.Pi

/-!
# Exact stalk-product section functors

Stalk exactness and exact products make stalk-product sections exact.
These functors preserve the vertical quasi-isomorphisms of the Godement bicomplex.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite TopologicalSpace
  TopCat.Presheaf

attribute [local instance] Classical.propDecidable

namespace Projective.GeometricCohomology.Godement

variable (R : Type) [CommRing R] (T : TopCat.{0})

instance stalkProduct_additive : (stalkProduct (ModuleCat R) T).Additive :=
  inferInstanceAs (stalkMonad (ModuleCat R) T).toFunctor.Additive

instance stalkFamily_preservesFiniteLimits :
    PreservesFiniteLimits (stalkFamily (ModuleCat R) T) where
  preservesFiniteLimits J _ _ :=
    { preservesLimit := fun {F} =>
        { preserves := fun {c} hc =>
            ⟨by
              let c' := fun x => CategoryTheory.pi.coneCompEval
                ((stalkFamily (ModuleCat R) T).mapCone c) x
              let h := CategoryTheory.pi.coneOfConeEvalIsLimit
                (F := F ⋙ stalkFamily (ModuleCat R) T) (c := c') (fun x => by
                  change IsLimit
                    ((TopCat.Sheaf.forget (ModuleCat R) T ⋙ stalkFunctor (ModuleCat R) x).mapCone c)
                  exact isLimitOfPreserves _ hc)
              exact h.ofIsoLimit (Cone.ext (Iso.refl _) (by intro j; rfl))⟩ } }

instance stalkProduct_preservesFiniteLimits :
    PreservesFiniteLimits (stalkProduct (ModuleCat R) T) := by
  have := (adjunction (ModuleCat R) T).rightAdjoint_preservesLimits
  exact comp_preservesFiniteLimits _ _

private theorem skyscraper_map_epi {A B : ModuleCat R} (f : A ⟶ B) [Epi f]
    (x : T) (U : (Opens T)ᵒᵖ) :
    Epi (((skyscraperSheafFunctor x).map f).hom.app U) := by
  classical
  dsimp [skyscraperSheafFunctor, skyscraperPresheafFunctor,
    SkyscraperPresheafFunctor.map', ObjectProperty.homMk]
  split_ifs with h
  · infer_instance
  · have hA : IsTerminal ((skyscraperPresheaf x A).obj U) := by
      simpa only [skyscraperPresheaf_obj, h, ↓reduceIte] using
        (terminalIsTerminal (C := ModuleCat R))
    have hB : IsTerminal ((skyscraperPresheaf x B).obj U) := by
      simpa only [skyscraperPresheaf_obj, h, ↓reduceIte] using
        (terminalIsTerminal (C := ModuleCat R))
    exact @IsIso.epi_of_iso _ _ _ _ _ (isIso_of_isTerminal hA hB _)

private theorem stalkProduct_map_app_epi {M N : RSheaf R T} (f : M ⟶ N) [Epi f]
    (U : (Opens T)ᵒᵖ) : Epi (((stalkProduct (ModuleCat R) T).map f).hom.app U) := by
  classical
  let ev := TopCat.Sheaf.forget (ModuleCat R) T ⋙ (evaluation _ (ModuleCat R)).obj U
  have : PreservesLimitsOfShape (Discrete T) ev := by
    dsimp [ev]
    have : PreservesLimitsOfShape (Discrete T) ((evaluation _ (ModuleCat R)).obj U) :=
      evaluation_preservesLimitsOfShape U
    exact comp_preservesLimitsOfShape _ _
  let F := fun x : T => skyscraperSheaf x ((stalkFunctor (ModuleCat R) x).obj M.obj)
  let G := fun x : T => skyscraperSheaf x ((stalkFunctor (ModuleCat R) x).obj N.obj)
  let a : ∀ x : T, F x ⟶ G x := fun x => (skyscraperSheafFunctor x).map
    ((stalkFunctor (ModuleCat R) x).map f.hom)
  have : ∀ x, Epi (ev.map (a x)) := fun x => by
    have : Epi ((stalkFunctor (ModuleCat R) x).map f.hom) :=
      inferInstanceAs (Epi ((TopCat.Sheaf.forget (ModuleCat R) T ⋙
        stalkFunctor (ModuleCat R) x).map f))
    exact skyscraper_map_epi R T ((stalkFunctor (ModuleCat R) x).map f.hom) x U
  let α : Discrete.functor (fun x => ev.obj (F x)) ⟶
      Discrete.functor (fun x => ev.obj (G x)) :=
    Discrete.natTrans fun x => ev.map (a x.as)
  have : ∀ x, Epi (α.app x) := fun x => ‹∀ x, Epi (ev.map (a x))› x.as
  have : Epi α := NatTrans.epi_of_epi_app _
  have : Epi (Limits.Pi.map (fun x => ev.map (a x))) :=
    Functor.map_epi (lim : (Discrete T ⥤ ModuleCat R) ⥤ ModuleCat R) α
  have eq : ev.map (Limits.Pi.map a) ≫ piComparison ev G =
      piComparison ev F ≫ Limits.Pi.map (fun x => ev.map (a x)) := by
    apply Pi.hom_ext
    intro x
    rw [Category.assoc, piComparison_comp_π, ← ev.map_comp, Limits.Pi.map_π]
    rw [Category.assoc, Limits.Pi.map_π, piComparison_comp_π_assoc, ev.map_comp]
  have : Epi (ev.map (Limits.Pi.map a) ≫ piComparison ev G) := by
    rw [eq]
    infer_instance
  change Epi (ev.map (Limits.Pi.map a))
  exact (epi_comp_iff_of_isIso _ (piComparison ev G)).mp inferInstance

instance stalkProduct_preservesEpimorphisms :
    (stalkProduct (ModuleCat R) T).PreservesEpimorphisms where
  preserves f _ := by
    have : ∀ U, Epi (((stalkProduct (ModuleCat R) T).map f).hom.app U) :=
      stalkProduct_map_app_epi R T f
    have : Epi (((stalkProduct (ModuleCat R) T).map f).hom) := NatTrans.epi_of_epi_app _
    exact (TopCat.Sheaf.forget (ModuleCat R) T).epi_of_epi_map this

instance stalkProduct_preservesHomology :
    (stalkProduct (ModuleCat R) T).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

def skyscraperSectionsIso (x : T) (A : ModuleCat R) :
    (rSections R T).obj (skyscraperSheaf x A) ≅ A :=
  eqToIso (by
    change (if x ∈ (⊤ : Opens T) then _ else _) = _
    simp)

@[reassoc] theorem skyscraperSectionsIso_naturality (x : T) {A B : ModuleCat R}
    (f : A ⟶ B) :
    (rSections R T).map ((skyscraperSheafFunctor x).map f) ≫
        (skyscraperSectionsIso R T x B).hom =
      (skyscraperSectionsIso R T x A).hom ≫ f := by
  change (SkyscraperPresheafFunctor.map' x f).app (op ⊤) ≫ _ = _
  rw [SkyscraperPresheafFunctor.map'_app]
  simp [skyscraperSectionsIso]

def stalkProductSectionsIso (M : RSheaf R T) :
    (rSections R T).obj ((stalkProduct (ModuleCat R) T).obj M) ≅
      ModuleCat.of R (∀ x : T, (stalkFunctor (ModuleCat R) x).obj M.obj) := by
  classical
  let F := fun x : T => skyscraperSheaf x ((stalkFunctor (ModuleCat R) x).obj M.obj)
  have : PreservesLimitsOfShape (Discrete T) (rSections R T) := by
    unfold rSections
    have : PreservesLimitsOfShape (Discrete T)
        ((evaluation _ (ModuleCat R)).obj (op (⊤ : Opens T))) :=
      evaluation_preservesLimitsOfShape _
    exact comp_preservesLimitsOfShape _ _
  exact PreservesProduct.iso (rSections R T) F ≪≫
    Limits.Pi.mapIso (fun x => skyscraperSectionsIso R T x _) ≪≫
    ModuleCat.piIsoPi _

@[reassoc] theorem stalkProductSectionsIso_hom_comp_proj (M : RSheaf R T) (x : T) :
    (stalkProductSectionsIso R T M).hom ≫ ModuleCat.ofHom (LinearMap.proj x) =
      (rSections R T).map
        (Pi.π (fun y : T => skyscraperSheaf y ((stalkFunctor (ModuleCat R) y).obj M.obj)) x) ≫
          (skyscraperSectionsIso R T x _).hom := by
  simp [stalkProductSectionsIso]

@[reassoc] theorem stalkProductSectionsIso_naturality {M N : RSheaf R T} (f : M ⟶ N) :
    (rSections R T).map ((stalkProduct (ModuleCat R) T).map f) ≫
        (stalkProductSectionsIso R T N).hom =
      (stalkProductSectionsIso R T M).hom ≫ ModuleCat.ofHom
        (LinearMap.pi (fun x : T =>
          ((stalkFunctor (ModuleCat R) x).map f.hom).hom.comp (LinearMap.proj x))) := by
  apply (cancel_mono (ModuleCat.piIsoPi _).inv).mp
  apply Pi.hom_ext
  intro x
  simp only [Category.assoc, ModuleCat.piIsoPi_inv_kernel_ι,
    stalkProductSectionsIso_hom_comp_proj]
  rw [← Category.assoc, ← (rSections R T).map_comp]
  change (rSections R T).map (Limits.Pi.map _ ≫ Pi.π _ x) ≫ _ = _
  rw [Limits.Pi.map_π, (rSections R T).map_comp, Category.assoc,
    skyscraperSectionsIso_naturality]
  rw [← Category.assoc]
  erw [← stalkProductSectionsIso_hom_comp_proj R T M x]
  ext s
  rfl

private theorem comp_preservesHomology {C D E : Type*} [Category* C] [Category* D]
    [Category* E] [Abelian C] [Abelian D] [Abelian E]
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [F.PreservesHomology] [G.PreservesHomology] : (F ⋙ G).PreservesHomology := by
  have := F.preservesFiniteLimits_of_preservesHomology
  have := F.preservesFiniteColimits_of_preservesHomology
  have := G.preservesFiniteLimits_of_preservesHomology
  have := G.preservesFiniteColimits_of_preservesHomology
  infer_instance

instance iterate_preservesHomology (k : Nat) :
    (MonadResolution.iterate (stalkMonad (ModuleCat R) T) k).PreservesHomology := by
  induction k with
  | zero => exact inferInstanceAs (𝟭 (RSheaf R T)).PreservesHomology
  | succ k ih =>
    have : (stalkMonad (ModuleCat R) T).toFunctor.PreservesHomology :=
      stalkProduct_preservesHomology R T
    exact comp_preservesHomology _ _

instance stalkProductSections_preservesHomology :
    (stalkProduct (ModuleCat R) T ⋙ rSections R T).PreservesHomology := by
  have : PreservesFiniteLimits (rSections R T) := by
    unfold rSections
    have : PreservesLimits ((evaluation _ (ModuleCat R)).obj (op (⊤ : Opens T))) :=
      evaluationPreservesLimits _
    exact comp_preservesFiniteLimits _ _
  have : (stalkProduct (ModuleCat R) T ⋙ rSections R T).PreservesEpimorphisms :=
    ⟨fun f _ => stalkProduct_map_app_epi R T f (op ⊤)⟩
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

instance sectionIterate_preservesHomology (r : Nat) :
    (MonadResolution.iterate (stalkMonad (ModuleCat R) T) (r + 1) ⋙
      rSections R T).PreservesHomology :=
  comp_preservesHomology (MonadResolution.iterate (stalkMonad (ModuleCat R) T) r)
    (stalkProduct (ModuleCat R) T ⋙ rSections R T)

theorem godementBicomplex_map_column {K L : RSheafComplex R T} (f : K ⟶ L) (r : Nat) :
    ((HomologicalComplex₂.flipFunctor _ _ _).map
      (((sectionResolutionFunctor R T).mapHomologicalComplex _).map f)).f r =
    ((MonadResolution.iterate (stalkMonad (ModuleCat R) T) (r + 1) ⋙
      rSections R T).mapHomologicalComplex _).map f := rfl

theorem godementBicomplex_map_column_quasiIso {K L : RSheafComplex R T}
    (f : K ⟶ L) [QuasiIso f] (r : Nat) :
    QuasiIso (((HomologicalComplex₂.flipFunctor _ _ _).map
      (((sectionResolutionFunctor R T).mapHomologicalComplex _).map f)).f r) := by
  rw [godementBicomplex_map_column]
  infer_instance

end Projective.GeometricCohomology.Godement
