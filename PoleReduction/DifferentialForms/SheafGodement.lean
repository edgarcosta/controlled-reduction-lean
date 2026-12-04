import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.Single
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Topology.Sheaves.Flasque
import PoleReduction.DifferentialForms.SheafInterfaces

/-!
# The stalk/skyscraper adjunction and flasque acyclicity

The product of the skyscraper sheaves of the stalks is flasque.
Its augmentation splits on every stalk, and an injective sheaf is a retract of this product.
The long exact sequence then gives positive-degree flasque cohomology vanishing.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat.Presheaf

namespace Projective.GeometricCohomology

def degreeZero {R : Type} [CommRing R] {T : TopCat.{0}} (M : RSheaf R T) :
    RSheafComplex R T :=
  (CochainComplex.single₀ _).obj M

namespace Godement

variable (C : Type*) [Category.{0} C] [HasLimits C] [HasColimits C] (T : TopCat.{0})

def stalkFamily : TopCat.Sheaf C T ⥤ (T → C) where
  obj M x := (stalkFunctor C x).obj M.obj
  map f x := (stalkFunctor C x).map f.hom
  map_id M := by
    funext x
    change (stalkFunctor C x).map (𝟙 M.obj) = 𝟙 _
    exact CategoryTheory.Functor.map_id _ _
  map_comp f g := by
    funext x
    change (stalkFunctor C x).map (f.hom ≫ g.hom) = _
    exact CategoryTheory.Functor.map_comp _ _ _

def skyscraperProduct : (T → C) ⥤ TopCat.Sheaf C T where
  obj A := by
    classical
    exact ∏ᶜ fun x : T => skyscraperSheaf x (A x)
  map f := by
    classical
    exact Limits.Pi.map fun x => (skyscraperSheafFunctor x).map (f x)
  map_id A := by
    classical
    change Limits.Pi.map (fun x : T => (skyscraperSheafFunctor x).map (𝟙 (A x))) = 𝟙 _
    simp
  map_comp f g := by
    classical
    change Limits.Pi.map (fun x : T => (skyscraperSheafFunctor x).map (f x ≫ g x)) = _
    simp only [CategoryTheory.Functor.map_comp, Limits.Pi.map_comp_map]

def stalkProduct : TopCat.Sheaf C T ⥤ TopCat.Sheaf C T :=
  stalkFamily C T ⋙ skyscraperProduct C T

def homEquiv (M : TopCat.Sheaf C T) (A : T → C) :
    ((stalkFamily C T).obj M ⟶ A) ≃ (M ⟶ (skyscraperProduct C T).obj A) := by
  classical
  exact
    { toFun := fun f => Pi.lift fun x => (stalkSkyscraperSheafAdjunction x).homEquiv M (A x)
        (f x)
      invFun := fun g x => ((stalkSkyscraperSheafAdjunction x).homEquiv M (A x)).symm
        (g ≫ Pi.π (fun x : T => skyscraperSheaf x (A x)) x)
      left_inv := fun f => by
        funext x
        simp
      right_inv := fun g => by
        apply Pi.hom_ext
        intro x
        simp }

def adjunction : stalkFamily C T ⊣ skyscraperProduct C T :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv C T
      homEquiv_naturality_left_symm := fun f g => by
        classical
        funext x
        simpa [homEquiv, stalkFamily, Category.assoc, TopCat.Sheaf.forget,
          sheafToPresheaf, ObjectProperty.ι] using
          (stalkSkyscraperSheafAdjunction x).homEquiv_naturality_left_symm f (g ≫ Pi.π _ x)
      homEquiv_naturality_right := fun f g => by
        classical
        apply Pi.hom_ext
        intro x
        simp only [homEquiv, Equiv.coe_fn_mk, Category.assoc, skyscraperProduct,
          Pi.lift_comp_π, Limits.Pi.map_π, Pi.lift_comp_π_assoc]
        exact (stalkSkyscraperSheafAdjunction x).homEquiv_naturality_right (f x) (g x) }

def stalkMonad : Monad (TopCat.Sheaf C T) :=
  (adjunction C T).toMonad

variable {C}

def unit : 𝟭 (TopCat.Sheaf C T) ⟶ stalkProduct C T where
  app M := by
    classical
    exact Pi.lift fun x => (stalkSkyscraperSheafAdjunction x).unit.app M
  naturality M N f := by
    classical
    apply Pi.hom_ext
    intro x
    simp only [Functor.id_map, stalkProduct, stalkFamily, skyscraperProduct,
      Functor.comp_map, Category.assoc, Pi.lift_comp_π,
      Limits.Pi.map_π, Pi.lift_comp_π_assoc]
    exact (stalkSkyscraperSheafAdjunction x).unit.naturality f

theorem adjunction_unit : (adjunction C T).unit = unit T := by
  classical
  ext M
  rw [← Adjunction.homEquiv_id]
  simp only [adjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change (homEquiv C T M _ (𝟙 _)) = _
  apply Pi.hom_ext
  intro x
  simp only [homEquiv, unit, Equiv.coe_fn_mk, Pi.lift_comp_π]
  simpa [stalkFamily, TopCat.Sheaf.forget, sheafToPresheaf, ObjectProperty.ι] using
    (stalkSkyscraperSheafAdjunction x).homEquiv_id M

def stalkRetraction (M : TopCat.Sheaf C T) (x : T) :
    (stalkFunctor C x).obj ((stalkProduct C T).obj M).obj ⟶ (stalkFunctor C x).obj M.obj := by
  classical
  exact (TopCat.Sheaf.forget C T ⋙ TopCat.Presheaf.stalkFunctor C x).map
    (Pi.π (fun y : T => skyscraperSheaf y ((stalkFunctor C y).obj M.obj)) x) ≫
      (stalkSkyscraperSheafAdjunction x).counit.app ((stalkFunctor C x).obj M.obj)

theorem stalk_unit_retraction (M : TopCat.Sheaf C T) (x : T) :
    (TopCat.Presheaf.stalkFunctor C x).map ((unit T).app M).hom ≫
      stalkRetraction T M x = 𝟙 _ := by
  classical
  change (TopCat.Sheaf.forget C T ⋙ TopCat.Presheaf.stalkFunctor C x).map _ ≫ _ = _
  rw [stalkRetraction, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
  simp only [unit]
  erw [Pi.lift_comp_π]
  exact (stalkSkyscraperSheafAdjunction x).left_triangle_components M

instance stalk_unit_mono (M : TopCat.Sheaf C T) (x : T) :
    Mono ((TopCat.Presheaf.stalkFunctor C x).map ((unit T).app M).hom) :=
  mono_of_mono_fac (stalk_unit_retraction T M x)

variable [Abelian C] [AB4Star C]

omit [HasColimits C] in
theorem product_isFlasque (F : T → TopCat.Sheaf C T) [∀ x, TopCat.Sheaf.IsFlasque (F x)] :
    TopCat.Sheaf.IsFlasque (∏ᶜ F) where
  epi {U V} i := by
    let evU := TopCat.Sheaf.forget C T ⋙ (evaluation _ C).obj U
    let evV := TopCat.Sheaf.forget C T ⋙ (evaluation _ C).obj V
    have : PreservesLimitsOfShape (Discrete T) (TopCat.Sheaf.forget C T) := by
      infer_instance
    have : PreservesLimitsOfShape (Discrete T) evU := by
      dsimp [evU]
      have : PreservesLimitsOfShape (Discrete T) ((evaluation _ C).obj U) :=
        evaluation_preservesLimitsOfShape U
      exact comp_preservesLimitsOfShape _ _
    have : PreservesLimitsOfShape (Discrete T) evV := by
      dsimp [evV]
      have : PreservesLimitsOfShape (Discrete T) ((evaluation _ C).obj V) :=
        evaluation_preservesLimitsOfShape V
      exact comp_preservesLimitsOfShape _ _
    have eq : (∏ᶜ F).obj.map i ≫ piComparison evV F =
        piComparison evU F ≫ Limits.Pi.map (fun x => (F x).obj.map i) := by
      apply Pi.hom_ext
      intro x
      simp only [Category.assoc, piComparison_comp_π]
      erw [Limits.Pi.map_π, piComparison_comp_π_assoc]
      exact (Pi.π F x).hom.naturality i
    let α : Discrete.functor (fun x : T => (F x).obj.obj U) ⟶
        Discrete.functor (fun x : T => (F x).obj.obj V) :=
      Discrete.natTrans fun x => (F x.as).obj.map i
    have : ∀ x, Epi (α.app x) := fun x => by
      change Epi ((F x.as).obj.map i)
      exact TopCat.Presheaf.IsFlasque.epi i
    have : Epi α := NatTrans.epi_of_epi_app _
    have : Epi (Limits.Pi.map (fun x => (F x).obj.map i)) := by
      change Epi ((lim : (Discrete T ⥤ C) ⥤ C).map α)
      exact Functor.map_epi _ _
    have : Epi ((∏ᶜ F).obj.map i ≫ piComparison evV F) := by
      rw [eq]
      infer_instance
    exact (epi_comp_iff_of_isIso _ (piComparison evV F)).mp inferInstance

theorem stalkProduct_isFlasque (M : TopCat.Sheaf C T) :
    TopCat.Sheaf.IsFlasque ((stalkProduct C T).obj M) := by
  classical
  let (x : T) : TopCat.Sheaf.IsFlasque (skyscraperSheaf x ((stalkFunctor C x).obj M.obj)) :=
    isFlasque_skyscraperSheaf_of_hasZeroObject x _
  change TopCat.Sheaf.IsFlasque (∏ᶜ fun x : T =>
    skyscraperSheaf x ((stalkFunctor C x).obj M.obj))
  exact product_isFlasque T _

omit [HasLimits C] [HasColimits C] [Abelian C] [AB4Star C] in
theorem flasque_of_retract {M N : TopCat.Sheaf C T} (i : M ⟶ N) (r : N ⟶ M)
    (h : i ≫ r = 𝟙 M) [TopCat.Sheaf.IsFlasque N] : TopCat.Sheaf.IsFlasque M where
  epi {U V} j := by
    have hV : i.hom.app V ≫ r.hom.app V = 𝟙 _ := by
      change ((TopCat.Sheaf.forget C T ⋙ (evaluation _ C).obj V).map i) ≫
        ((TopCat.Sheaf.forget C T ⋙ (evaluation _ C).obj V).map r) = _
      rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id]
      rfl
    have : Epi (r.hom.app V) := epi_of_epi_fac hV
    have : Epi (r.hom.app U ≫ M.obj.map j) := by
      rw [← r.hom.naturality j]
      have : Epi (N.obj.map j) := TopCat.Presheaf.IsFlasque.epi j
      infer_instance
    exact epi_of_epi (r.hom.app U) (M.obj.map j)

instance abelian_unit_mono (M : TopCat.Sheaf AddCommGrpCat.{0} T) :
    Mono ((unit T).app M) :=
  TopCat.Presheaf.mono_of_stalk_mono _

instance injective_isFlasque (M : TopCat.Sheaf AddCommGrpCat.{0} T) [Injective M] :
    TopCat.Sheaf.IsFlasque M := by
  have : TopCat.Sheaf.IsFlasque ((stalkProduct AddCommGrpCat T).obj M) :=
    stalkProduct_isFlasque T M
  exact flasque_of_retract T ((unit T).app M)
    (Injective.factorThru (𝟙 M) ((unit T).app M)) (Injective.comp_factorThru _ _)

end Godement

variable {R : Type} [CommRing R] {T : TopCat.{0}}

instance godementUnit_mono (M : RSheaf R T) :
    Mono ((Godement.unit T).app M) :=
  TopCat.Presheaf.mono_of_stalk_mono _

theorem flasque_sheafH_subsingleton
    [HasExt.{0} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})]
    (M : TopCat.Sheaf AddCommGrpCat.{0} T) [TopCat.Sheaf.IsFlasque M] (n : Nat) :
    Subsingleton (Sheaf.H M (n + 1)) := by
  induction n generalizing M with
  | zero =>
    apply subsingleton_of_forall_eq 0
    intro x
    let S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} T) :=
      ShortComplex.mk (Injective.ι M) (cokernel.π (Injective.ι M)) (by simp)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel _)
    obtain ⟨y, hy⟩ := Sheaf.H.longSequence_exact₁ hS x (Subsingleton.elim _ _) rfl
    have : Epi (S.g.hom.app (op ⊤)) := TopCat.Sheaf.IsFlasque.epi_of_shortExact hS
    obtain ⟨s, hs⟩ := (AddCommGrpCat.epi_iff_surjective (S.g.hom.app (op ⊤))).mp inferInstance
      (Sheaf.H.equiv₀ S.X₃ isTerminalTop y)
    have heq : Sheaf.H.map S.g 0 ((Sheaf.H.equiv₀ S.X₂ isTerminalTop).symm s) = y := by
      apply (Sheaf.H.equiv₀ S.X₃ isTerminalTop).injective
      rw [← Sheaf.H.equiv₀_naturality, AddEquiv.apply_symm_apply, hs]
    rw [← hy, ← heq]
    exact ConcreteCategory.congr_hom ((Sheaf.H.longSequence_exact hS 0 1 rfl).zero 1) _
  | succ n ih =>
    apply subsingleton_of_forall_eq 0
    intro x
    let S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} T) :=
      ShortComplex.mk (Injective.ι M) (cokernel.π (Injective.ι M)) (by simp)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel _)
    have : TopCat.Sheaf.IsFlasque S.X₂ := Godement.injective_isFlasque T _
    have : TopCat.Sheaf.IsFlasque S.X₃ :=
      TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS
    have := ih S.X₃
    obtain ⟨y, hy⟩ := Sheaf.H.longSequence_exact₁ hS x (Subsingleton.elim _ _) rfl
    rw [← hy, Subsingleton.elim y 0, map_zero]

instance rSheafToAbelian_isFlasque (M : RSheaf R T) [TopCat.Sheaf.IsFlasque M] :
    TopCat.Sheaf.IsFlasque ((rSheafToAbelian R T).obj M) where
  epi {U V} i := by
    change Epi ((forget₂ (ModuleCat R) AddCommGrpCat).map (M.obj.map i))
    have : Epi (M.obj.map i) := TopCat.Presheaf.IsFlasque.epi i
    exact Functor.map_epi _ _

theorem flasque_rSheafH_subsingleton
    [HasExt.{0} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})]
    (M : RSheaf R T) [TopCat.Sheaf.IsFlasque M] (n : Nat) :
    Subsingleton (Sheaf.H ((rSheafToAbelian R T).obj M) (n + 1)) :=
  flasque_sheafH_subsingleton _ n

end Projective.GeometricCohomology
