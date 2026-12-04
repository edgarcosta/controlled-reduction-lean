import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
import Mathlib.Topology.Sheaves.Flasque
import PoleReduction.DifferentialForms.SheafInterfaces

/-!
# The Godement cochain resolution and section totalization

The stalk/skyscraper adjunction gives iterated terms, cofaces, and codegeneracies.
Their simplex identities define a functor on the simplex category's generator presentation.
The alternating-coface augmentation contracts on stalks and is a sheaf quasi-isomorphism.
Its terms are flasque, and positive-degree flasque Ext cohomology vanishes.

For nonnegative complexes, global sections form a bicomplex.
Its totalization uses finite diagonals and differential d_G + (-1)^r d_K.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite TopologicalSpace
  TopCat.Presheaf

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

namespace Projective.GeometricCohomology.Godement.MonadResolution
variable {D : Type*} [Category* D] (A : Monad D)

/-- Iteration by the underlying functor of the monad, starting with the identity. -/
def iterate : Nat → D ⥤ D
  | 0 => 𝟭 D
  | n + 1 => iterate n ⋙ (A : D ⥤ D)

/-- The cofaces insert the monad unit into each possible position. -/
def coface : (n : Nat) → Fin (n + 1) → (iterate A n ⟶ iterate A (n + 1))
  | 0, _ => A.η
  | n + 1, i => Fin.cases (whiskerLeft (iterate A (n + 1)) A.η)
      (fun j => whiskerRight (coface n j) (A : D ⥤ D)) i

/-- The codegeneracies multiply successive monad factors. -/
def codegeneracy : (n : Nat) → Fin (n + 1) → (iterate A (n + 2) ⟶ iterate A (n + 1))
  | 0, _ => A.μ
  | n + 1, i => Fin.cases (whiskerLeft (iterate A (n + 1)) A.μ)
      (fun j => whiskerRight (codegeneracy n j) (A : D ⥤ D)) i

@[simp] theorem coface_zero (n : Nat) (X : D) :
    (coface A n 0).app X = A.η.app ((iterate A n).obj X) := by
  cases n <;> rfl

@[simp] theorem coface_succ (n : Nat) (i : Fin (n + 1)) (X : D) :
    (coface A (n + 1) i.succ).app X = A.map ((coface A n i).app X) := rfl

@[simp] theorem codegeneracy_zero (n : Nat) (X : D) :
    (codegeneracy A n 0).app X = A.μ.app ((iterate A n).obj X) := by
  cases n <;> rfl

@[simp] theorem codegeneracy_succ (n : Nat) (i : Fin (n + 1)) (X : D) :
    (codegeneracy A (n + 1) i.succ).app X =
      A.map ((codegeneracy A n i).app X) := rfl

theorem coface_comp_coface {n : Nat} (i j : Fin (n + 1)) (h : i ≤ j) :
    coface A n i ≫ coface A (n + 1) j.succ =
      coface A n j ≫ coface A (n + 1) i.castSucc := by
  induction n with
  | zero =>
    have hi : i = 0 := by apply Fin.ext; omega
    have hj : j = 0 := by apply Fin.ext; omega
    subst hi; subst hj
    ext X
    change A.η.app X ≫ A.map (A.η.app X) = A.η.app X ≫ A.η.app (A.obj X)
    exact (A.η.naturality (A.η.app X)).symm
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      ext X
      simpa using (A.η.naturality ((coface A (n + 1) j).app X)).symm
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at h
      | succ j =>
        ext X
        simpa only [NatTrans.comp_app, coface_succ, Fin.castSucc_succ,
          Functor.map_comp] using congrArg (fun f => A.map (f.app X))
            (ih i j (Fin.succ_le_succ_iff.mp h))

theorem coface_comp_codegeneracy_self {n : Nat} (i : Fin (n + 1)) :
    coface A (n + 1) i.castSucc ≫ codegeneracy A n i = 𝟙 _ := by
  induction n with
  | zero =>
    have hi : i = 0 := by apply Fin.ext; omega
    subst hi
    ext X
    exact A.left_unit X
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      ext X
      exact A.left_unit _
    | succ i =>
      ext X
      simpa only [NatTrans.comp_app, coface_succ, codegeneracy_succ,
        Fin.castSucc_succ, Functor.map_comp, NatTrans.id_app, A.map_id, iterate,
          Functor.comp_obj] using
        congrArg (fun f => A.map (f.app X)) (ih i)

theorem coface_comp_codegeneracy_succ {n : Nat} (i : Fin (n + 1)) :
    coface A (n + 1) i.succ ≫ codegeneracy A n i = 𝟙 _ := by
  induction n with
  | zero =>
    have hi : i = 0 := by apply Fin.ext; omega
    subst hi
    ext X
    exact A.right_unit X
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      ext X
      exact A.right_unit _
    | succ i =>
      ext X
      simpa only [NatTrans.comp_app, coface_succ, codegeneracy_succ,
        Functor.map_comp, NatTrans.id_app, A.map_id, iterate, Functor.comp_obj] using
        congrArg (fun f => A.map (f.app X)) (ih i)

theorem coface_comp_codegeneracy_of_le {n : Nat} (i : Fin (n + 2))
    (j : Fin (n + 1)) (h : i ≤ j.castSucc) :
    coface A (n + 2) i.castSucc ≫ codegeneracy A (n + 1) j.succ =
      codegeneracy A n j ≫ coface A (n + 1) i := by
  induction n with
  | zero =>
    have hj : j = 0 := by apply Fin.ext; omega
    subst hj
    have hi : i = 0 := by apply Fin.ext; simpa using h
    subst hi
    ext X
    exact (A.η.naturality (A.μ.app X)).symm
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      ext X
      simpa using (A.η.naturality ((codegeneracy A (n + 1) j).app X)).symm
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at h
      | succ j =>
        ext X
        simpa only [NatTrans.comp_app, coface_succ, codegeneracy_succ,
          Fin.castSucc_succ, Functor.map_comp] using
          congrArg (fun f => A.map (f.app X)) (ih i j (Fin.succ_le_succ_iff.mp h))

theorem coface_comp_codegeneracy_of_gt {n : Nat} (i : Fin (n + 2))
    (j : Fin (n + 1)) (h : j.castSucc < i) :
    coface A (n + 2) i.succ ≫ codegeneracy A (n + 1) j.castSucc =
      codegeneracy A n j ≫ coface A (n + 1) i := by
  induction n with
  | zero =>
    have hj : j = 0 := by apply Fin.ext; omega
    subst hj
    have hi : i = (0 : Fin 1).succ := by
      apply Fin.ext
      have := i.isLt
      change 0 < i.val at h
      change i.val = 1
      omega
    subst hi
    ext X
    exact A.μ.naturality (A.η.app X)
  | succ n ih =>
    induction j using Fin.cases with
    | zero =>
      obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero (i := i) (Fin.ne_zero_of_lt h)
      ext X
      exact A.μ.naturality ((coface A (n + 1) i).app X)
    | succ j =>
      induction i using Fin.cases with
      | zero => simp at h
      | succ i =>
        ext X
        simpa only [NatTrans.comp_app, coface_succ, codegeneracy_succ,
          Fin.castSucc_succ, Functor.map_comp] using
          congrArg (fun f => A.map (f.app X)) (ih i j (Fin.succ_lt_succ_iff.mp h))

theorem codegeneracy_comp_codegeneracy {n : Nat} (i j : Fin (n + 1)) (h : i ≤ j) :
    codegeneracy A (n + 1) i.castSucc ≫ codegeneracy A n j =
      codegeneracy A (n + 1) j.succ ≫ codegeneracy A n i := by
  induction n with
  | zero =>
    have hi : i = 0 := by apply Fin.ext; omega
    have hj : j = 0 := by apply Fin.ext; omega
    subst hi; subst hj
    ext X
    exact (A.assoc X).symm
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        ext X
        exact (A.assoc _).symm
      | succ j =>
        ext X
        exact (A.μ.naturality ((codegeneracy A n j).app X)).symm
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at h
      | succ j =>
        ext X
        simpa only [NatTrans.comp_app, codegeneracy_succ, Fin.castSucc_succ,
          Functor.map_comp] using
          congrArg (fun f => A.map (f.app X)) (ih i j (Fin.succ_le_succ_iff.mp h))

end Projective.GeometricCohomology.Godement.MonadResolution

namespace Projective.GeometricCohomology.Godement.MonadResolution
open CategoryTheory.Preadditive
variable {D : Type*} [Category* D] [Preadditive D] (A : CategoryTheory.Monad D)

/-- The alternating coface differential, including the augmentation at degree zero. -/
def differential : (n : Nat) → (iterate A n ⟶ iterate A (n + 1))
  | 0 => A.η
  | n + 1 =>
    let eta : iterate A (n + 1) ⟶ iterate A (n + 2) :=
      whiskerLeft (iterate A (n + 1)) A.η
    let delta : iterate A (n + 1) ⟶ iterate A (n + 2) :=
      whiskerRight (differential n) A.toFunctor
    eta - delta

@[simp] theorem differential_zero (X : D) : (differential A 0).app X = A.η.app X := rfl

@[simp] theorem differential_succ (n : Nat) (X : D) :
    (differential A (n + 1)).app X =
      Sub.sub (α := (iterate A (n + 1)).obj X ⟶ (iterate A (n + 2)).obj X)
        (A.η.app ((iterate A (n + 1)).obj X))
        (A.map ((differential A n).app X)) := rfl

variable [A.toFunctor.Additive]

theorem differential_squared (n : Nat) : differential A n ≫ differential A (n + 1) = 0 := by
  induction n with
  | zero =>
    ext X
    change A.η.app X ≫ Sub.sub (α := A.obj X ⟶ A.obj (A.obj X))
      (A.η.app (A.obj X)) (A.map (A.η.app X)) = 0
    erw [comp_sub, ← A.η.naturality (A.η.app X), sub_self]
  | succ n ih =>
    ext X
    have hi := congrArg (fun f => f.app X) ih
    change (differential A n).app X ≫ (differential A (n + 1)).app X = 0 at hi
    change (differential A (n + 1)).app X ≫ (differential A (n + 2)).app X = 0
    have hh := congrArg (fun f => f ≫ A.map ((differential A (n + 1)).app X))
      (differential_succ A n X)
    conv_rhs at hh =>
      erw [sub_comp, ← Functor.map_comp, hi, Functor.map_zero, sub_zero]
    erw [differential_succ A (n + 1), comp_sub, hh,
      ← A.η.naturality ((differential A (n + 1)).app X), sub_self]

/-- The unnormalized cochain complex with term A^(n+1)(X) in degree n. -/
def complex (X : D) : CochainComplex D Nat :=
  CochainComplex.of (fun n => (iterate A (n + 1)).obj X)
    (fun n => (differential A (n + 1)).app X)
    (fun n => congrArg (fun f => f.app X) (differential_squared A (n + 1)))

/-- The monad unit as a map from the complex concentrated in degree zero. -/
def augmentation [HasZeroObject D] (X : D) :
    (CochainComplex.single₀ D).obj X ⟶ complex A X :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨A.η.app X, by
      dsimp [complex, CochainComplex.of]
      erw [CochainComplex.of_d]
      exact congrArg (fun f => f.app X) (differential_squared A 0)⟩

end Projective.GeometricCohomology.Godement.MonadResolution

namespace Projective.GeometricCohomology.Godement.MonadResolution
variable {D : Type*} [Category* D] (A : CategoryTheory.Monad D)

/-- The cosimplicial diagram on the simplex category presented by generators and relations. -/
def cosimplicialPresentation (X : D) : SimplexCategoryGenRel ⥤ D :=
  CategoryTheory.Quotient.lift _
    (Paths.lift
      { obj := fun n => (iterate A (n.len + 1)).obj X
        map := fun f => match f with
          | FreeSimplexQuiver.Hom.δ (n := n) i => (coface A (n + 1) i).app X
          | FreeSimplexQuiver.Hom.σ (n := n) i => (codegeneracy A n i).app X })
    (by
      intro _ _ _ _ h
      cases h with
      | δ_comp_δ H =>
        simpa [Paths.lift, Paths.of, Quiver.Hom.toPath, FreeSimplexQuiver.len,
          FreeSimplexQuiver.mk] using
          congrArg (fun f => f.app X) (coface_comp_coface A _ _ H)
      | δ_comp_σ_of_le H =>
        simpa [Paths.lift, Paths.of, Quiver.Hom.toPath, FreeSimplexQuiver.len,
          FreeSimplexQuiver.mk] using
          congrArg (fun f => f.app X) (coface_comp_codegeneracy_of_le A _ _ H)
      | @δ_comp_σ_self n i =>
        simpa [Paths.lift, Paths.of, Quiver.Hom.toPath, FreeSimplexQuiver.len,
          FreeSimplexQuiver.mk] using
          congrArg (fun f => f.app X) (coface_comp_codegeneracy_self A i)
      | @δ_comp_σ_succ n i =>
        simpa [Paths.lift, Paths.of, Quiver.Hom.toPath, FreeSimplexQuiver.len,
          FreeSimplexQuiver.mk] using
          congrArg (fun f => f.app X) (coface_comp_codegeneracy_succ A i)
      | δ_comp_σ_of_gt H =>
        simpa [Paths.lift, Paths.of, Quiver.Hom.toPath, FreeSimplexQuiver.len,
          FreeSimplexQuiver.mk] using
          congrArg (fun f => f.app X) (coface_comp_codegeneracy_of_gt A _ _ H)
      | σ_comp_σ H =>
        simpa [Paths.lift, Paths.of, Quiver.Hom.toPath, FreeSimplexQuiver.len,
          FreeSimplexQuiver.mk] using
          congrArg (fun f => f.app X) (codegeneracy_comp_codegeneracy A _ _ H))

@[simp] theorem cosimplicialPresentation_obj (X : D) (n : Nat) :
    (cosimplicialPresentation A X).obj (.mk n) = (iterate A (n + 1)).obj X := rfl

@[simp] theorem cosimplicialPresentation_map_coface (X : D) {n : Nat} (i : Fin (n + 2)) :
    (cosimplicialPresentation A X).map (SimplexCategoryGenRel.δ i) =
      (coface A (n + 1) i).app X := by
  simp [cosimplicialPresentation, SimplexCategoryGenRel.δ, CategoryTheory.Quotient.lift,
    Paths.lift, Paths.of, Quiver.Hom.toPath, CategoryTheory.Quotient.functor,
    SimplexCategoryGenRel.mk, FreeSimplexQuiver.len]

@[simp] theorem cosimplicialPresentation_map_codegeneracy (X : D) {n : Nat}
    (i : Fin (n + 1)) :
    (cosimplicialPresentation A X).map (SimplexCategoryGenRel.σ i) =
      (codegeneracy A n i).app X := by
  simp [cosimplicialPresentation, SimplexCategoryGenRel.σ, CategoryTheory.Quotient.lift,
    Paths.lift, Paths.of, Quiver.Hom.toPath, CategoryTheory.Quotient.functor,
    SimplexCategoryGenRel.mk, FreeSimplexQuiver.len]

variable [Preadditive D] [A.toFunctor.Additive]

theorem differential_eq_sum (n : Nat) (X : D) :
    (differential A n).app X =
      ∑ i : Fin (n + 1), (-1 : Int) ^ i.val • (coface A n i).app X := by
  induction n with
  | zero => simp [coface, differential]
  | succ n ih =>
    erw [differential_succ A n, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [coface_zero, coface_succ, Fin.val_zero, Fin.val_succ, pow_zero, one_zsmul,
      pow_succ, mul_neg, mul_one, neg_smul]
    change _ - A.toFunctor.map _ = _
    erw [Functor.map_sum]
    simp only [Functor.map_zsmul, Finset.sum_neg_distrib, sub_eq_add_neg]

open CategoryTheory.Preadditive
variable {E : Type*} [Category* E] [Preadditive E]
  {L : D ⥤ E} {U : E ⥤ D} [L.Additive] [U.Additive] (adj : L ⊣ U)

/-- The adjunction counit contracts the augmented complex after applying the left adjoint. -/
def contraction (X : D) (n : Nat) :
    L.obj ((iterate adj.toMonad (n + 1)).obj X) ⟶
      L.obj ((iterate adj.toMonad n).obj X) :=
  adj.counit.app (L.obj ((iterate adj.toMonad n).obj X))

omit [U.Additive] in
theorem differential_contraction (X : D) (n : Nat) :
    L.map ((differential adj.toMonad (n + 1)).app X) ≫ contraction adj X (n + 1) +
      contraction adj X n ≫ L.map ((differential adj.toMonad n).app X) = 𝟙 _ := by
  erw [differential_succ, Functor.map_sub, sub_comp]
  erw [adj.left_triangle_components]
  have h := adj.counit.naturality (L.map ((differential adj.toMonad n).app X))
  change L.map (U.map (L.map ((differential adj.toMonad n).app X))) ≫
    contraction adj X (n + 1) =
      contraction adj X n ≫ L.map ((differential adj.toMonad n).app X) at h
  erw [h, sub_add_cancel]

end Projective.GeometricCohomology.Godement.MonadResolution

namespace Projective.GeometricCohomology.Godement
open CategoryTheory.Preadditive
variable {D : Type*} [Category* D] [Abelian D]

theorem exact_of_contraction (S : ShortComplex D) (h₁ : S.X₂ ⟶ S.X₁)
    (h₂ : S.X₃ ⟶ S.X₂) (h : S.g ≫ h₂ + h₁ ≫ S.f = 𝟙 _) : S.Exact := by
  rw [S.exact_iff_kernel_ι_comp_cokernel_π_zero]
  calc
    kernel.ι S.g ≫ cokernel.π S.f =
        kernel.ι S.g ≫ (S.g ≫ h₂ + h₁ ≫ S.f) ≫ cokernel.π S.f := by rw [h]; simp
    _ = 0 := by simp [add_comp, Category.assoc]

instance family_preadditive (I : Type*) (C : Type*) [Category* C] [Preadditive C] :
    Preadditive (I → C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp X Y Z f f' g := by funext i; exact Preadditive.add_comp _ _ _ (f i) (f' i) (g i)
  comp_add X Y Z f g g' := by funext i; exact Preadditive.comp_add _ _ _ (f i) (g i) (g' i)

variable (R : Type) [CommRing R] (T : TopCat.{0})
instance stalkFamily_additive : (stalkFamily (ModuleCat R) T).Additive where
  map_add := by
    intro M N f g
    funext x
    exact (TopCat.Sheaf.forget (ModuleCat R) T ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat R) x).map_add

instance skyscraperProduct_additive : (skyscraperProduct (ModuleCat R) T).Additive := by
  exact (adjunction (ModuleCat R) T).right_adjoint_additive

instance stalkMonad_additive : (stalkMonad (ModuleCat R) T).toFunctor.Additive :=
  inferInstanceAs (stalkFamily (ModuleCat R) T ⋙ skyscraperProduct (ModuleCat R) T).Additive

end Projective.GeometricCohomology.Godement

namespace Projective.GeometricCohomology.Godement
variable {R : Type} [CommRing R] {T : TopCat.{0}}
open MonadResolution

/-- Consecutive differentials of the augmented Godement complex. -/
def augmentedShortComplex (M : RSheaf R T) (n : Nat) : ShortComplex (RSheaf R T) :=
  ShortComplex.mk ((differential (stalkMonad (ModuleCat R) T) n).app M)
    ((differential (stalkMonad (ModuleCat R) T) (n + 1)).app M)
    (congrArg (fun f => f.app M) (differential_squared (stalkMonad (ModuleCat R) T) n))

theorem augmented_exact (M : RSheaf R T) (n : Nat) : (augmentedShortComplex M n).Exact := by
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro x
  apply exact_of_contraction _
    (contraction (adjunction (ModuleCat R) T) M n x)
    (contraction (adjunction (ModuleCat R) T) M (n + 1) x)
  exact congrArg (fun f => f x) (differential_contraction (adjunction (ModuleCat R) T) M n)

end Projective.GeometricCohomology.Godement

namespace Projective.GeometricCohomology.Godement.MonadResolution
variable {D : Type*} [Category* D] [Preadditive D] (A : CategoryTheory.Monad D)
  [A.toFunctor.Additive]

/-- The alternating-coface complex depends functorially on the initial object. -/
def complexFunctor : D ⥤ CochainComplex D Nat where
  obj := complex A
  map f := CochainComplex.ofHom (fun n => (iterate A (n + 1)).map f) (by
    intro n
    dsimp only [complex, CochainComplex.of]
    erw [CochainComplex.of_d, CochainComplex.of_d]
    exact (differential A (n + 1)).naturality f)
  map_id X := by ext n; exact (iterate A (n + 1)).map_id X
  map_comp f g := by ext n; exact (iterate A (n + 1)).map_comp f g

instance iterate_additive (n : Nat) : (iterate A n).Additive := by
  induction n with
  | zero => exact inferInstanceAs (𝟭 D).Additive
  | succ n ih => exact inferInstanceAs (iterate A n ⋙ A.toFunctor).Additive

instance complexFunctor_additive : (complexFunctor A).Additive where
  map_add := by intros; ext n; exact Functor.map_add (iterate A (n + 1))

end Projective.GeometricCohomology.Godement.MonadResolution

namespace Projective.GeometricCohomology.Godement
variable {R : Type} [CommRing R] {T : TopCat.{0}}
open MonadResolution

/-- The alternating-coface resolution of an R-module sheaf. -/
def resolution (M : RSheaf R T) : RSheafComplex R T := complex (stalkMonad (ModuleCat R) T) M

/-- The germ map gives the augmentation of the sheaf resolution. -/
def resolutionAugmentation (M : RSheaf R T) : degreeZero M ⟶ resolution M :=
  augmentation (stalkMonad (ModuleCat R) T) M

@[simp] theorem resolution_d (M : RSheaf R T) (n : Nat) :
    (resolution M).d n (n + 1) = (differential (stalkMonad (ModuleCat R) T) (n + 1)).app M := by
  dsimp only [resolution, complex, CochainComplex.of]
  erw [CochainComplex.of_d]

theorem resolution_isFlasque (M : RSheaf R T) (n : Nat) :
    TopCat.Sheaf.IsFlasque ((resolution M).X n) :=
  stalkProduct_isFlasque T ((iterate (stalkMonad (ModuleCat R) T) n).obj M)

theorem resolution_exactAt (M : RSheaf R T) (n : Nat) : (resolution M).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
  let e : augmentedShortComplex M (n + 1) ≅ (resolution M).sc' n (n + 1) (n + 2) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
        resolution_d, Iso.refl_hom, Category.id_comp, Category.comp_id, augmentedShortComplex])
      (by simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
        resolution_d, Iso.refl_hom, Category.id_comp, Category.comp_id, augmentedShortComplex])
  exact ShortComplex.exact_of_iso e (augmented_exact M (n + 1))

end Projective.GeometricCohomology.Godement

namespace Projective.GeometricCohomology.Godement
variable {R : Type} [CommRing R] {T : TopCat.{0}}
open MonadResolution

@[simp] theorem resolutionAugmentation_f_zero (M : RSheaf R T) :
    (resolutionAugmentation M).f 0 = (unit T).app M := by
  rw [resolutionAugmentation, augmentation, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  exact congrArg (fun f => f.app M) (adjunction_unit T)

instance resolutionAugmentation_quasiIso (M : RSheaf R T) :
    QuasiIso (resolutionAugmentation M) := by
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff]
    apply (ShortComplex.quasiIso_iff_of_zeros _
      (by simp [degreeZero]) (by simp [degreeZero]) (by simp)).mpr
    constructor
    · let e : augmentedShortComplex M 0 ≅
          ShortComplex.mk ((resolutionAugmentation M).f 0) ((resolution M).d 0 1)
            (by simpa [degreeZero] using (resolutionAugmentation M).comm 0 1) :=
        ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [augmentedShortComplex, differential, stalkMonad, adjunction_unit])
          (by simp only [resolution_d, Iso.refl_hom, Category.id_comp, Category.comp_id,
            augmentedShortComplex])
      exact ShortComplex.exact_of_iso e (augmented_exact M 0)
    · change Mono ((resolutionAugmentation M).f 0)
      rw [resolutionAugmentation_f_zero]
      infer_instance
  | succ n =>
    apply (quasiIsoAt_iff_exactAt _ _ ?_).mpr (resolution_exactAt M n)
    exact HomologicalComplex.ExactAt.of_isZero
      (HomologicalComplex.isZero_single_obj_X _ 0 M (n + 1) (by omega))

end Projective.GeometricCohomology.Godement

namespace Projective.GeometricCohomology
open Godement.MonadResolution Opposite
variable (R : Type) [CommRing R] (T : TopCat.{0})

/-- Global sections of an R-module sheaf, with their R-module structure. -/
def rSections : RSheaf R T ⥤ ModuleCat R :=
  TopCat.Sheaf.forget (ModuleCat R) T ⋙ (evaluation _ (ModuleCat R)).obj (op ⊤)

instance rSections_additive : (rSections R T).Additive where
  map_add := rfl

/-- Global sections applied degreewise to the Godement cochain resolution. -/
def sectionResolutionFunctor : RSheaf R T ⥤ CochainComplex (ModuleCat R) Nat :=
  complexFunctor (Godement.stalkMonad (ModuleCat R) T) ⋙
    (rSections R T).mapHomologicalComplex (ComplexShape.up Nat)

instance sectionResolutionFunctor_additive : (sectionResolutionFunctor R T).Additive := by
  unfold sectionResolutionFunctor
  infer_instance

instance nonnegativeTensorSigns : (ComplexShape.up Nat).TensorSigns where
  ε' := MonoidHom.mk' (fun (i : Nat) => (-1 : Intˣ) ^ i) (pow_add (-1 : Intˣ))
  rel_add p q r (h : p + 1 = q) := by change p + r + 1 = q + r; omega
  add_rel p q r (h : p + 1 = q) := by change r + p + 1 = r + q; omega
  ε'_succ := by
    rintro p _ rfl
    change (-1 : Intˣ) ^ (p + 1) = -(-1 : Intˣ) ^ p
    rw [pow_succ, mul_neg, mul_one]

variable {R T}

/-- Resolution degree is horizontal, and the original complex degree is vertical. -/
def godementBicomplex (K : RSheafComplex R T) :
    HomologicalComplex₂ (ModuleCat R) (ComplexShape.up Nat) (ComplexShape.up Nat) :=
  HomologicalComplex₂.flip
    (((sectionResolutionFunctor R T).mapHomologicalComplex (ComplexShape.up Nat)).obj K)

/-- The total section complex, with differential d_G + (-1)^r d_K. -/
def RGammaFunctor (R : Type) [CommRing R] (T : TopCat.{0}) :
    RSheafComplex R T ⥤ CochainComplex (ModuleCat R) Nat :=
  (sectionResolutionFunctor R T).mapHomologicalComplex (ComplexShape.up Nat) ⋙
    HomologicalComplex₂.flipFunctor _ _ _ ⋙
    HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up Nat)

instance finite_totalDiagonal (n : Nat) : Finite {p : Nat × Nat // p.1 + p.2 = n} := by
  apply Finite.of_injective (fun p => (⟨p.val.1, by have := p.property; omega⟩ : Fin (n + 1)))
  intro p q h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Fin.val h
  · have h₁ : p.val.1 = q.val.1 := congrArg Fin.val h
    have hp := p.property
    have hq := q.property
    omega

/-- The finite-diagonal totalization of the Godement section bicomplex. -/
def RGamma (K : RSheafComplex R T) : CochainComplex (ModuleCat R) Nat :=
  (RGammaFunctor R T).obj K

/-- Cohomology of the total Godement section complex as an R-module. -/
def HyperH (K : RSheafComplex R T) (n : Nat) : ModuleCat R := (RGamma K).homology n

/-- The Godement section cohomology of a sheaf concentrated in degree zero. -/
def SheafH (M : RSheaf R T) (n : Nat) : ModuleCat R := HyperH (degreeZero M) n

end Projective.GeometricCohomology
