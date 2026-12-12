import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import PoleReduction.DifferentialForms.SheafGodement.Core

/-!
# Cross-space maps on the Godement total complex

Projection at each image point and stalk pushforward compare the two stalk monads.
The comparison preserves cofaces and codegeneracies, and induces the actual total and homology maps.
In degree zero, the augmentation identifies cohomology with closed global sections.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat.Presheaf

open scoped AlgebraicGeometry

namespace Projective.GeometricCohomology.Godement

variable {R : Type} [CommRing R] {T S U : TopCat.{0}}

open Classical in
/-- A skyscraper pushed forward is supported at the image point. -/
def pushforwardSkyscraperIso (g : T ⟶ S) (x : T) (A : ModuleCat R) :
    skyscraperSheaf (g x) A ≅
      (TopCat.Sheaf.pushforward (ModuleCat R) g).obj (skyscraperSheaf x A) := by
  classical
  exact Iso.refl _

/-- Projection to a stalk component on an open containing its point. -/
def stalkProductEvaluation (M : RSheaf R T) (V : Opens T) (x : T) (hx : x ∈ V) :
    ((stalkProduct (ModuleCat R) T).obj M).obj.obj (op V) ⟶
      (stalkFunctor (ModuleCat R) x).obj M.obj := by
  classical
  exact (Pi.π (fun y : T =>
    skyscraperSheaf y ((stalkFunctor (ModuleCat R) y).obj M.obj)) x).hom.app (op V) ≫
      eqToHom (ite_eq_left hx)

/-- Each target component uses the source component at the image point and stalk pushforward. -/
def godementPushforwardStepApp (g : T ⟶ S) (N : RSheaf R T) :
    (stalkProduct (ModuleCat R) S).obj ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat R) g).obj
        ((stalkProduct (ModuleCat R) T).obj N) := by
  classical
  let P := TopCat.Sheaf.pushforward (ModuleCat R) g
  exact (Pi.lift fun x : T =>
    Pi.π (fun y : S => skyscraperSheaf y
      ((stalkFunctor (ModuleCat R) y).obj (P.obj N).obj)) (g x) ≫
    (skyscraperSheafFunctor (g x)).map
      (TopCat.Presheaf.stalkPushforward (ModuleCat R) g N.obj x) ≫
    (pushforwardSkyscraperIso g x _).hom) ≫
      inv (piComparison P (fun x : T =>
        skyscraperSheaf x ((stalkFunctor (ModuleCat R) x).obj N.obj)))

open Classical in
@[reassoc (attr := simp)]
theorem godementPushforwardStepApp_projection (g : T ⟶ S) (N : RSheaf R T) (x : T) :
    godementPushforwardStepApp g N ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g).map
        (Pi.π (fun y : T => skyscraperSheaf y
          ((stalkFunctor (ModuleCat R) y).obj N.obj)) x) =
      Pi.π (fun y : S => skyscraperSheaf y
        ((stalkFunctor (ModuleCat R) y).obj
          ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N).obj)) (g x) ≫
      (skyscraperSheafFunctor (g x)).map
        (TopCat.Presheaf.stalkPushforward (ModuleCat R) g N.obj x) ≫
      (pushforwardSkyscraperIso g x _).hom := by
  classical
  simp [godementPushforwardStepApp, Category.assoc]

@[reassoc (attr := simp)]
theorem godementPushforwardStepApp_evaluation (g : T ⟶ S) (N : RSheaf R T)
    (V : Opens S) (x : T) (hx : g x ∈ V) :
    (godementPushforwardStepApp g N).hom.app (op V) ≫
      stalkProductEvaluation N ((Opens.map g).obj V) x hx =
      stalkProductEvaluation ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) V (g x) hx ≫
        TopCat.Presheaf.stalkPushforward (ModuleCat R) g N.obj x := by
  classical
  have h := congrArg (fun f => f.hom.app (op V))
    (godementPushforwardStepApp_projection g N x)
  change (godementPushforwardStepApp g N).hom.app (op V) ≫
    (Pi.π (fun y : T => skyscraperSheaf y
      ((stalkFunctor (ModuleCat R) y).obj N.obj)) x).hom.app
        (op ((Opens.map g).obj V)) =
    (Pi.π (fun y : S => skyscraperSheaf y
      ((stalkFunctor (ModuleCat R) y).obj
        ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N).obj)) (g x)).hom.app (op V) ≫
      ((skyscraperSheafFunctor (g x)).map
        (TopCat.Presheaf.stalkPushforward (ModuleCat R) g N.obj x)).hom.app (op V) at h
  dsimp [stalkProductEvaluation]
  erw [← Category.assoc, h]
  simp [skyscraperSheafFunctor, SkyscraperPresheafFunctor.map', hx,
    Category.assoc]

@[reassoc]
theorem stalkPushforward_naturality (g : T ⟶ S) {M N : RSheaf R T} (f : M ⟶ N) (x : T) :
    (stalkFunctor (ModuleCat R) (g x)).map
        ((TopCat.Sheaf.pushforward (ModuleCat R) g).map f).hom ≫
      TopCat.Presheaf.stalkPushforward (ModuleCat R) g N.obj x =
    TopCat.Presheaf.stalkPushforward (ModuleCat R) g M.obj x ≫
      (stalkFunctor (ModuleCat R) x).map f.hom := by
  apply stalk_hom_ext
  intro V hx
  rw [stalkFunctor_map_germ_assoc]
  change f.hom.app (op ((Opens.map g).obj V)) ≫
    (g _* N.obj).germ V (g x) hx ≫ stalkPushforward (ModuleCat R) g N.obj x = _
  erw [stalkPushforward_germ, stalkPushforward_germ_assoc, stalkFunctor_map_germ]

/-- The cross-space comparison between the actual stalk-product functors. -/
def godementPushforwardStep (g : T ⟶ S) :
    TopCat.Sheaf.pushforward (ModuleCat R) g ⋙ stalkProduct (ModuleCat R) S ⟶
      stalkProduct (ModuleCat R) T ⋙ TopCat.Sheaf.pushforward (ModuleCat R) g where
  app := godementPushforwardStepApp g
  naturality M N f := by
    classical
    apply (cancel_mono (piComparison (TopCat.Sheaf.pushforward (ModuleCat R) g)
      (fun x : T => skyscraperSheaf x
        ((stalkFunctor (ModuleCat R) x).obj N.obj)))).mp
    apply Pi.hom_ext
    intro x
    simp only [Functor.comp_map, Category.assoc, piComparison_comp_π,
      godementPushforwardStepApp_projection, ← Functor.map_comp]
    simp only [stalkProduct, stalkFamily, skyscraperProduct, Functor.comp_map,
      Limits.Pi.map_π_assoc]
    simp only [Limits.Pi.map_π, Functor.map_comp,
      godementPushforwardStepApp_projection_assoc]
    rw [← Functor.map_comp_assoc, stalkPushforward_naturality]
    simp only [Functor.map_comp, Category.assoc]
    rfl

@[reassoc (attr := simp)]
theorem stalkProductEvaluation_map {M N : RSheaf R T} (f : M ⟶ N)
    (V : Opens T) (x : T) (hx : x ∈ V) :
    ((stalkProduct (ModuleCat R) T).map f).hom.app (op V) ≫
      stalkProductEvaluation N V x hx =
    stalkProductEvaluation M V x hx ≫ (stalkFunctor (ModuleCat R) x).map f.hom := by
  classical
  have h := congrArg (fun k => k.hom.app (op V))
    (Limits.Pi.map_π (fun y : T => (skyscraperSheafFunctor y).map
      ((stalkFunctor (ModuleCat R) y).map f.hom)) x)
  change ((stalkProduct (ModuleCat R) T).map f).hom.app (op V) ≫
    (Pi.π (fun y : T => skyscraperSheaf y
      ((stalkFunctor (ModuleCat R) y).obj N.obj)) x).hom.app (op V) =
    (Pi.π (fun y : T => skyscraperSheaf y
      ((stalkFunctor (ModuleCat R) y).obj M.obj)) x).hom.app (op V) ≫
      ((skyscraperSheafFunctor x).map ((stalkFunctor (ModuleCat R) x).map f.hom)).hom.app
        (op V) at h
  dsimp only [stalkProductEvaluation]
  erw [← Category.assoc, h]
  simp [skyscraperSheafFunctor, SkyscraperPresheafFunctor.map', hx, Category.assoc]

@[reassoc (attr := simp)]
theorem germ_stalkRetraction (M : RSheaf R T) (V : Opens T) (x : T) (hx : x ∈ V) :
    TopCat.Presheaf.germ (((stalkProduct (ModuleCat R) T).obj M).obj) V x hx ≫
      stalkRetraction T M x = stalkProductEvaluation M V x hx := by
  classical
  dsimp only [stalkRetraction, Functor.comp_map, TopCat.Sheaf.forget]
  erw [stalkFunctor_map_germ_assoc]
  simp only [stalkProductEvaluation, stalkSkyscraperSheafAdjunction,
    StalkSkyscraperPresheafAdjunctionAuxs.counit, stalkFunctor_obj, ObjectProperty.ι_obj,
    ObjectProperty.ι_map]
  erw [germ_skyscraperPresheafStalkOfSpecializes_hom]

theorem pushforward_stalkProduct_hom_ext (g : T ⟶ S) {M : RSheaf R S} {N : RSheaf R T}
    {f k : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj
      ((stalkProduct (ModuleCat R) T).obj N)}
    (h : ∀ (V : Opens S) (x : T) (hx : g x ∈ V),
      f.hom.app (op V) ≫ stalkProductEvaluation N ((Opens.map g).obj V) x hx =
      k.hom.app (op V) ≫ stalkProductEvaluation N ((Opens.map g).obj V) x hx) : f = k := by
  classical
  apply (cancel_mono (piComparison (TopCat.Sheaf.pushforward (ModuleCat R) g)
    (fun x : T => skyscraperSheaf x ((stalkFunctor (ModuleCat R) x).obj N.obj)))).mp
  apply Pi.hom_ext
  intro x
  simp only [Category.assoc, piComparison_comp_π]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  induction V with | op V =>
  by_cases hx : g x ∈ V
  · apply (cancel_mono (eqToHom (ite_eq_left hx))).mp
    exact h V x hx
  · exact ((ite_eq_right hx).symm.ndrec terminalIsTerminal).hom_ext _ _

/-- Global sections of a pushforward are sections on the inverse image of the whole space. -/
def pushforwardSectionsIso (g : T ⟶ S) (N : RSheaf R T) :
    (rSections R S).obj ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) ≅
      (rSections R T).obj N :=
  N.obj.mapIso (eqToIso (show (Opens.map g).obj ⊤ = ⊤ from rfl)).op

@[reassoc]
theorem pushforwardSectionsIso_naturality (g : T ⟶ S) {M N : RSheaf R T} (f : M ⟶ N) :
    (rSections R S).map ((TopCat.Sheaf.pushforward (ModuleCat R) g).map f) ≫
      (pushforwardSectionsIso g N).hom =
    (pushforwardSectionsIso g M).hom ≫ (rSections R T).map f := by
  change f.hom.app (op ⊤) ≫ N.obj.map (𝟙 _) = M.obj.map (𝟙 _) ≫ f.hom.app (op ⊤)
  simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

@[reassoc (attr := simp)]
theorem unit_stalkProductEvaluation (M : RSheaf R T) (V : Opens T) (x : T) (hx : x ∈ V) :
    ((unit T).app M).hom.app (op V) ≫ stalkProductEvaluation M V x hx =
      TopCat.Presheaf.germ M.obj V x hx := by
  classical
  have h := congrArg (fun f => f.hom.app (op V))
    (Pi.lift_comp_π (fun y : T => (stalkSkyscraperSheafAdjunction y).unit.app M) x)
  change ((unit T).app M).hom.app (op V) ≫
    (Pi.π (fun y : T => skyscraperSheaf y
      ((stalkFunctor (ModuleCat R) y).obj M.obj)) x).hom.app (op V) =
    ((stalkSkyscraperSheafAdjunction x).unit.app M).hom.app (op V) at h
  dsimp only [stalkProductEvaluation]
  rw [← Category.assoc, h]
  simp [stalkSkyscraperSheafAdjunction, StalkSkyscraperPresheafAdjunctionAuxs.unit,
    StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf, hx]

theorem godementPushforwardStep_unit (g : T ⟶ S) (N : RSheaf R T) :
    (stalkMonad (ModuleCat R) S).η.app ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) ≫
      (godementPushforwardStep g).app N =
    (TopCat.Sheaf.pushforward (ModuleCat R) g).map ((stalkMonad (ModuleCat R) T).η.app N) := by
  apply pushforward_stalkProduct_hom_ext g
  intro V x hx
  change (((adjunction (ModuleCat R) S).unit.app _).hom.app (op V) ≫
      (godementPushforwardStepApp g N).hom.app (op V)) ≫ _ = _
  rw [adjunction_unit, Category.assoc, godementPushforwardStepApp_evaluation,
    ← Category.assoc, unit_stalkProductEvaluation]
  change (g _* N.obj).germ V (g x) hx ≫ stalkPushforward (ModuleCat R) g N.obj x =
    ((adjunction (ModuleCat R) T).unit.app N).hom.app _ ≫ _
  erw [adjunction_unit, unit_stalkProductEvaluation]
  exact stalkPushforward_germ _ _ _ _ _ _

theorem stalkCounit_component (N : RSheaf R T) (x : T) :
    (adjunction (ModuleCat R) T).counit.app ((stalkFamily (ModuleCat R) T).obj N) x =
      stalkRetraction T N x := by
  classical
  rw [← Adjunction.homEquiv_symm_id]
  simp only [adjunction, Adjunction.mkOfHomEquiv_homEquiv, homEquiv, Equiv.coe_fn_symm_mk,
    Category.id_comp]
  rw [Adjunction.homEquiv_counit]
  rfl

@[reassoc (attr := simp)]
theorem multiplication_stalkProductEvaluation (N : RSheaf R T)
    (V : Opens T) (x : T) (hx : x ∈ V) :
    ((stalkMonad (ModuleCat R) T).μ.app N).hom.app (op V) ≫
      stalkProductEvaluation N V x hx =
    stalkProductEvaluation ((stalkProduct (ModuleCat R) T).obj N) V x hx ≫
      stalkRetraction T N x := by
  classical
  have h := congrArg (fun f => f.hom.app (op V))
    (Limits.Pi.map_π (fun y : T => (skyscraperSheafFunctor y).map
      ((adjunction (ModuleCat R) T).counit.app ((stalkFamily (ModuleCat R) T).obj N) y)) x)
  change ((stalkMonad (ModuleCat R) T).μ.app N).hom.app (op V) ≫
    (Pi.π (fun y : T => skyscraperSheaf y
      ((stalkFunctor (ModuleCat R) y).obj N.obj)) x).hom.app (op V) =
    (Pi.π (fun y : T => skyscraperSheaf y
      ((stalkFunctor (ModuleCat R) y).obj ((stalkProduct (ModuleCat R) T).obj N).obj))
        x).hom.app (op V) ≫
      ((skyscraperSheafFunctor x).map
        ((adjunction (ModuleCat R) T).counit.app ((stalkFamily (ModuleCat R) T).obj N) x)
        ).hom.app (op V) at h
  dsimp only [stalkProductEvaluation]
  erw [← Category.assoc, h]
  simp [skyscraperSheafFunctor, SkyscraperPresheafFunctor.map', hx,
    Category.assoc, stalkCounit_component]

@[reassoc]
theorem godementPushforwardStep_stalkRetraction (g : T ⟶ S) (N : RSheaf R T) (x : T) :
    (stalkFunctor (ModuleCat R) (g x)).map ((godementPushforwardStep g).app N).hom ≫
      stalkPushforward (ModuleCat R) g ((stalkProduct (ModuleCat R) T).obj N).obj x ≫
        stalkRetraction T N x =
    stalkRetraction S ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) (g x) ≫
      stalkPushforward (ModuleCat R) g N.obj x := by
  apply stalk_hom_ext
  intro V hx
  rw [stalkFunctor_map_germ_assoc]
  erw [stalkPushforward_germ_assoc, germ_stalkRetraction,
    germ_stalkRetraction_assoc]
  exact godementPushforwardStepApp_evaluation g N V x hx

theorem godementPushforwardStep_multiplication (g : T ⟶ S) (N : RSheaf R T) :
    (stalkMonad (ModuleCat R) S).μ.app ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) ≫
      (godementPushforwardStep g).app N =
    (stalkProduct (ModuleCat R) S).map ((godementPushforwardStep g).app N) ≫
      (godementPushforwardStep g).app ((stalkProduct (ModuleCat R) T).obj N) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map
          ((stalkMonad (ModuleCat R) T).μ.app N) := by
  apply pushforward_stalkProduct_hom_ext g
  intro V x hx
  change (((stalkMonad (ModuleCat R) S).μ.app _).hom.app (op V) ≫
      (godementPushforwardStepApp g N).hom.app (op V)) ≫ _ = _
  rw [Category.assoc, godementPushforwardStepApp_evaluation,
    ← Category.assoc, multiplication_stalkProductEvaluation]
  change _ = (((stalkProduct (ModuleCat R) S).map ((godementPushforwardStep g).app N)
    ).hom.app (op V) ≫ (godementPushforwardStepApp g _).hom.app (op V) ≫
      ((stalkMonad (ModuleCat R) T).μ.app N).hom.app _) ≫ _
  simp only [Category.assoc]
  erw [multiplication_stalkProductEvaluation N ((Opens.map g).obj V) x hx]
  rw [godementPushforwardStepApp_evaluation_assoc]
  erw [stalkProductEvaluation_map_assoc]
  exact congrArg (stalkProductEvaluation
    ((stalkProduct (ModuleCat R) S).obj ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N))
      V (g x) hx ≫ ·) (godementPushforwardStep_stalkRetraction g N x).symm

theorem godementPushforwardStep_id (N : RSheaf R T) :
    (godementPushforwardStep (𝟙 T)).app N = 𝟙 _ := by
  apply pushforward_stalkProduct_hom_ext (𝟙 T)
  intro V x hx
  change (godementPushforwardStepApp (𝟙 T) N).hom.app (op V) ≫ _ = _
  rw [godementPushforwardStepApp_evaluation]
  simp only [stalkPushforward.id, Pushforward.id, Iso.refl_hom, CategoryTheory.Functor.map_id]
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
  simp
  rfl

theorem godementPushforwardStep_comp (h : U ⟶ T) (g : T ⟶ S) (N : RSheaf R U) :
    (godementPushforwardStep (h ≫ g)).app N =
    (godementPushforwardStep g).app ((TopCat.Sheaf.pushforward (ModuleCat R) h).obj N) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g).map ((godementPushforwardStep h).app N) := by
  apply pushforward_stalkProduct_hom_ext (h ≫ g)
  intro V x hx
  change (godementPushforwardStepApp (h ≫ g) N).hom.app (op V) ≫ _ =
    ((godementPushforwardStepApp g _).hom.app (op V) ≫
      (godementPushforwardStepApp h N).hom.app (op ((Opens.map g).obj V))) ≫ _
  rw [godementPushforwardStepApp_evaluation, Category.assoc]
  erw [godementPushforwardStepApp_evaluation h N ((Opens.map g).obj V) x hx]
  rw [godementPushforwardStepApp_evaluation_assoc, stalkPushforward.comp]
  rfl

open MonadResolution

namespace MonadResolution

variable {D E : Type*} [Category* D] [Category* E]
  (A : Monad D) (B : Monad E) (P : D ⥤ E)
  (b : P ⋙ B.toFunctor ⟶ A.toFunctor ⋙ P)

/-- Iteration of a comparison between the underlying monad functors. -/
def iterateComparison : (k : Nat) → P ⋙ iterate B k ⟶ iterate A k ⋙ P
  | 0 => 𝟙 _
  | k + 1 => CategoryTheory.Functor.whiskerRight (iterateComparison k) B.toFunctor ≫
      CategoryTheory.Functor.whiskerLeft (iterate A k) b

@[simp] theorem iterateComparison_zero (X : D) :
    (iterateComparison A B P b 0).app X = 𝟙 _ := rfl

@[simp] theorem iterateComparison_succ (k : Nat) (X : D) :
    (iterateComparison A B P b (k + 1)).app X =
      B.map ((iterateComparison A B P b k).app X) ≫ b.app ((iterate A k).obj X) := rfl

@[reassoc]
theorem iterateComparison_coface
    (hunit : ∀ X, B.η.app (P.obj X) ≫ b.app X = P.map (A.η.app X))
    (n : Nat) (i : Fin (n + 1)) (X : D) :
    (coface B n i).app (P.obj X) ≫ (iterateComparison A B P b (n + 1)).app X =
    (iterateComparison A B P b n).app X ≫ P.map ((coface A n i).app X) := by
  induction n with
  | zero =>
    have hi : i = 0 := by apply Fin.ext; omega
    subst hi
    simpa [coface, iterateComparison, iterate] using hunit X
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      rw [coface_zero, coface_zero, iterateComparison_succ A B P b (n + 1),
        ← Category.assoc, ← B.η.naturality, Functor.id_map, Category.assoc]
      erw [hunit ((iterate A (n + 1)).obj X)]
    | succ i =>
      rw [coface_succ, coface_succ, iterateComparison_succ A B P b (n + 1),
        ← Category.assoc, ← Functor.map_comp, ih i, Functor.map_comp, Category.assoc,
        ]
      erw [b.naturality ((coface A n i).app X)]
      rw [← Category.assoc]
      rfl

@[reassoc]
theorem iterateComparison_codegeneracy
    (hmul : ∀ X, B.μ.app (P.obj X) ≫ b.app X =
      B.map (b.app X) ≫ b.app (A.obj X) ≫ P.map (A.μ.app X))
    (n : Nat) (i : Fin (n + 1)) (X : D) :
    (codegeneracy B n i).app (P.obj X) ≫ (iterateComparison A B P b (n + 1)).app X =
    (iterateComparison A B P b (n + 2)).app X ≫ P.map ((codegeneracy A n i).app X) := by
  induction n with
  | zero =>
    have hi : i = 0 := by apply Fin.ext; omega
    subst hi
    simpa [codegeneracy, iterateComparison, iterate, Category.assoc] using hmul X
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      rw [codegeneracy_zero, codegeneracy_zero,
        iterateComparison_succ A B P b (n + 1), ← Category.assoc,
        ← B.μ.naturality, Category.assoc]
      erw [hmul ((iterate A (n + 1)).obj X)]
      rw [iterateComparison_succ A B P b (n + 2),
        iterateComparison_succ A B P b (n + 1), Functor.map_comp]
      simp only [Category.assoc]
      rfl
    | succ i =>
      rw [codegeneracy_succ, codegeneracy_succ,
        iterateComparison_succ A B P b (n + 1), ← Category.assoc,
        ← Functor.map_comp, ih i, Functor.map_comp, Category.assoc]
      erw [b.naturality ((codegeneracy A n i).app X)]
      rw [← Category.assoc]
      rfl

variable {F : Type*} [Category* F] (C : Monad F) (Q : E ⥤ F)
  (c : Q ⋙ C.toFunctor ⟶ B.toFunctor ⋙ Q)

/-- The comparison for a composite functor applies the two comparisons in order. -/
def comparisonComp : (P ⋙ Q) ⋙ C.toFunctor ⟶ A.toFunctor ⋙ (P ⋙ Q) :=
  CategoryTheory.Functor.whiskerLeft P c ≫ CategoryTheory.Functor.whiskerRight b Q

theorem iterateComparison_comp (n : Nat) (X : D) :
    (iterateComparison A C (P ⋙ Q) (comparisonComp A B P b C Q c) n).app X =
    (iterateComparison B C Q c n).app (P.obj X) ≫
      Q.map ((iterateComparison A B P b n).app X) := by
  induction n with
  | zero => simp [iterateComparison]
  | succ n ih =>
    rw [iterateComparison_succ, iterateComparison_succ, iterateComparison_succ, ih]
    dsimp only [comparisonComp, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app]
    simp only [Functor.map_comp, Category.assoc]
    have hn := c.naturality ((iterateComparison A B P b n).app X)
    change C.map (Q.map ((iterateComparison A B P b n).app X)) ≫
      c.app (P.obj ((iterate A n).obj X)) =
      c.app ((iterate B n).obj (P.obj X)) ≫
        Q.map (B.map ((iterateComparison A B P b n).app X)) at hn
    rw [← Category.assoc (C.map (Q.map ((iterateComparison A B P b n).app X))), hn]
    simp only [Category.assoc]

variable [Preadditive D] [Preadditive E] [A.toFunctor.Additive] [B.toFunctor.Additive]
  [P.Additive]

@[reassoc]
theorem iterateComparison_differential
    (hunit : ∀ X, B.η.app (P.obj X) ≫ b.app X = P.map (A.η.app X))
    (n : Nat) (X : D) :
    (differential B n).app (P.obj X) ≫ (iterateComparison A B P b (n + 1)).app X =
    (iterateComparison A B P b n).app X ≫ P.map ((differential A n).app X) := by
  rw [differential_eq_sum, differential_eq_sum, Functor.map_sum]
  simp only [CategoryTheory.Preadditive.sum_comp, CategoryTheory.Preadditive.zsmul_comp,
    CategoryTheory.Preadditive.comp_sum, Functor.map_zsmul,
    CategoryTheory.Preadditive.comp_zsmul]
  exact Finset.sum_congr rfl (fun i _ => congrArg ((_ : Int) • ·)
    (iterateComparison_coface A B P b hunit n i X))

end MonadResolution

/-- Iterate the cross-space comparison in the fixed order of monad iteration. -/
def godementPushforwardIterate (g : T ⟶ S) (k : Nat) :
    TopCat.Sheaf.pushforward (ModuleCat R) g ⋙ iterate (stalkMonad (ModuleCat R) S) k ⟶
      iterate (stalkMonad (ModuleCat R) T) k ⋙ TopCat.Sheaf.pushforward (ModuleCat R) g :=
  iterateComparison (stalkMonad (ModuleCat R) T) (stalkMonad (ModuleCat R) S)
    (TopCat.Sheaf.pushforward (ModuleCat R) g) (godementPushforwardStep g) k

@[simp] theorem godementPushforwardIterate_zero (g : T ⟶ S) (N : RSheaf R T) :
    (godementPushforwardIterate g 0).app N = 𝟙 _ := rfl

@[simp] theorem godementPushforwardIterate_succ (g : T ⟶ S) (k : Nat) (N : RSheaf R T) :
    (godementPushforwardIterate g (k + 1)).app N =
      (stalkProduct (ModuleCat R) S).map ((godementPushforwardIterate g k).app N) ≫
        (godementPushforwardStep g).app ((iterate (stalkMonad (ModuleCat R) T) k).obj N) := rfl

@[reassoc]
theorem godementPushforwardIterate_coface (g : T ⟶ S) (n : Nat) (i : Fin (n + 1))
    (N : RSheaf R T) :
    (coface (stalkMonad (ModuleCat R) S) n i).app
        ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) ≫
      (godementPushforwardIterate g (n + 1)).app N =
    (godementPushforwardIterate g n).app N ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g).map
        ((coface (stalkMonad (ModuleCat R) T) n i).app N) :=
  iterateComparison_coface _ _ _ _ (godementPushforwardStep_unit g) n i N

@[reassoc]
theorem godementPushforwardIterate_codegeneracy (g : T ⟶ S) (n : Nat) (i : Fin (n + 1))
    (N : RSheaf R T) :
    (codegeneracy (stalkMonad (ModuleCat R) S) n i).app
        ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) ≫
      (godementPushforwardIterate g (n + 1)).app N =
    (godementPushforwardIterate g (n + 2)).app N ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g).map
        ((codegeneracy (stalkMonad (ModuleCat R) T) n i).app N) :=
  iterateComparison_codegeneracy _ _ _ _ (godementPushforwardStep_multiplication g) n i N

instance pushforward_additive (g : T ⟶ S) :
    (TopCat.Sheaf.pushforward (ModuleCat R) g).Additive where
  map_add := rfl

@[reassoc]
theorem godementPushforwardIterate_differential (g : T ⟶ S) (n : Nat) (N : RSheaf R T) :
    (differential (stalkMonad (ModuleCat R) S) n).app
        ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) ≫
      (godementPushforwardIterate g (n + 1)).app N =
    (godementPushforwardIterate g n).app N ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g).map
        ((differential (stalkMonad (ModuleCat R) T) n).app N) :=
  iterateComparison_differential _ _ _ _ (godementPushforwardStep_unit g) n N

theorem godementPushforwardIterate_id (k : Nat) (N : RSheaf R T) :
    (godementPushforwardIterate (𝟙 T) k).app N = 𝟙 _ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [godementPushforwardIterate_succ, ih, CategoryTheory.Functor.map_id,
      godementPushforwardStep_id, Category.id_comp]
    rfl

theorem godementPushforwardIterate_comp (h : U ⟶ T) (g : T ⟶ S) (k : Nat)
    (N : RSheaf R U) :
    (godementPushforwardIterate (h ≫ g) k).app N =
    (godementPushforwardIterate g k).app ((TopCat.Sheaf.pushforward (ModuleCat R) h).obj N) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g).map
        ((godementPushforwardIterate h k).app N) := by
  have hs : godementPushforwardStep (h ≫ g) =
      comparisonComp (stalkMonad (ModuleCat R) U) (stalkMonad (ModuleCat R) T)
        (TopCat.Sheaf.pushforward (ModuleCat R) h) (godementPushforwardStep h)
        (stalkMonad (ModuleCat R) S) (TopCat.Sheaf.pushforward (ModuleCat R) g)
        (godementPushforwardStep g) := by
    apply NatTrans.ext
    funext M
    exact godementPushforwardStep_comp h g M
  dsimp only [godementPushforwardIterate]
  rw [hs]
  exact iterateComparison_comp (stalkMonad (ModuleCat R) U) (stalkMonad (ModuleCat R) T)
    (TopCat.Sheaf.pushforward (ModuleCat R) h) (godementPushforwardStep h)
    (stalkMonad (ModuleCat R) S) (TopCat.Sheaf.pushforward (ModuleCat R) g)
    (godementPushforwardStep g) k N

/-- The section-resolution comparison before applying it to a complex. -/
def sectionResolutionPushforwardApp (g : T ⟶ S) (N : RSheaf R T) :
    (sectionResolutionFunctor R S).obj ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) ⟶
      (sectionResolutionFunctor R T).obj N where
  f r := (rSections R S).map ((godementPushforwardIterate g (r + 1)).app N) ≫
    (pushforwardSectionsIso g ((iterate (stalkMonad (ModuleCat R) T) (r + 1)).obj N)).hom
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    dsimp only [sectionResolutionFunctor, Functor.comp_obj, Functor.mapHomologicalComplex,
      complexFunctor, complex]
    erw [CochainComplex.of_d, CochainComplex.of_d]
    rw [Category.assoc, ← pushforwardSectionsIso_naturality]
    simp only [← Category.assoc, ← Functor.map_comp]
    rw [godementPushforwardIterate_differential]

/-- Naturality of the cross-space comparison in the input sheaf. -/
def sectionResolutionPushforward (g : T ⟶ S) :
    TopCat.Sheaf.pushforward (ModuleCat R) g ⋙ sectionResolutionFunctor R S ⟶
      sectionResolutionFunctor R T where
  app := sectionResolutionPushforwardApp g
  naturality M N f := by
    apply HomologicalComplex.hom_ext
    intro r
    change (rSections R S).map
      ((iterate (stalkMonad (ModuleCat R) S) (r + 1)).map
        ((TopCat.Sheaf.pushforward (ModuleCat R) g).map f)) ≫
      ((rSections R S).map ((godementPushforwardIterate g (r + 1)).app N) ≫ _) =
      ((rSections R S).map ((godementPushforwardIterate g (r + 1)).app M) ≫ _) ≫
        (rSections R T).map ((iterate (stalkMonad (ModuleCat R) T) (r + 1)).map f)
    rw [Category.assoc, ← pushforwardSectionsIso_naturality]
    simp only [← Category.assoc, ← Functor.map_comp]
    congr 2
    exact (godementPushforwardIterate g (r + 1)).naturality f

/-- The bicomplex comparison retains resolution degree horizontally. -/
def godementBicomplexPullback (g : T ⟶ S) {K : RSheafComplex R S} {L : RSheafComplex R T}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    godementBicomplex K ⟶ godementBicomplex L :=
  (HomologicalComplex₂.flipFunctor _ _ _).map
    (((sectionResolutionFunctor R S).mapHomologicalComplex (ComplexShape.up Nat)).map alpha ≫
      ((NatTrans.mapHomologicalComplex (sectionResolutionPushforward g)
        (ComplexShape.up Nat)).app L))

@[simp]
theorem godementBicomplexPullback_f_f (g : T ⟶ S) {K : RSheafComplex R S}
    {L : RSheafComplex R T} (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) (r q : Nat) :
    ((godementBicomplexPullback g alpha).f r).f q =
    (rSections R S).map
      ((iterate (stalkMonad (ModuleCat R) S) (r + 1)).map (alpha.f q) ≫
        (godementPushforwardIterate g (r + 1)).app (L.X q)) ≫
      (pushforwardSectionsIso g
        ((iterate (stalkMonad (ModuleCat R) T) (r + 1)).obj (L.X q))).hom := by
  change _ ≫ (_ ≫ _) = _
  rw [Functor.map_comp, Category.assoc]
  rfl

/-- The identity pushforward identification uses the presheaf identity components. -/
def pushforwardComplexIdIso (R : Type) [CommRing R] (S : TopCat.{0}) :
    rSheafComplexPushforward R (𝟙 S) ≅ 𝟭 (RSheafComplex R S) := Iso.refl _

/-- The composition identification uses the presheaf composition components. -/
def pushforwardComplexCompIso (R : Type) [CommRing R] (h : U ⟶ T) (g : T ⟶ S) :
    rSheafComplexPushforward R (h ≫ g) ≅
      rSheafComplexPushforward R h ⋙ rSheafComplexPushforward R g := Iso.refl _

@[simp]
theorem godementBicomplexPullback_id (K : RSheafComplex R S) :
    godementBicomplexPullback (𝟙 S) ((pushforwardComplexIdIso R S).inv.app K) =
      𝟙 (godementBicomplex K) := by
  apply HomologicalComplex.hom_ext
  intro r
  apply HomologicalComplex.hom_ext
  intro q
  rw [godementBicomplexPullback_f_f]
  change (rSections R S).map
    ((iterate (stalkMonad (ModuleCat R) S) (r + 1)).map (𝟙 _) ≫
      (godementPushforwardIterate (𝟙 S) (r + 1)).app (K.X q)) ≫
        (pushforwardSectionsIso (𝟙 S) _).hom = 𝟙 _
  rw [CategoryTheory.Functor.map_id, godementPushforwardIterate_id, Category.id_comp]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  simp [pushforwardSectionsIso]
  rfl

@[reassoc]
theorem godementBicomplexPullback_comp (h : U ⟶ T) (g : T ⟶ S)
    {K : RSheafComplex R S} {L : RSheafComplex R T} {P : RSheafComplex R U}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (beta : L ⟶ (rSheafComplexPushforward R h).obj P) :
    godementBicomplexPullback (h ≫ g)
      (alpha ≫ (rSheafComplexPushforward R g).map beta ≫
        (pushforwardComplexCompIso R h g).inv.app P) =
    godementBicomplexPullback g alpha ≫ godementBicomplexPullback h beta := by
  apply HomologicalComplex.hom_ext
  intro r
  apply HomologicalComplex.hom_ext
  intro q
  simp only [HomologicalComplex.comp_f, godementBicomplexPullback_f_f]
  change (rSections R S).map
    ((iterate (stalkMonad (ModuleCat R) S) (r + 1)).map
      (alpha.f q ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map (beta.f q) ≫ 𝟙 _) ≫
      (godementPushforwardIterate (h ≫ g) (r + 1)).app (P.X q)) ≫ _ = _
  rw [Category.comp_id, godementPushforwardIterate_comp]
  simp only [Functor.map_comp, Category.assoc]
  erw [← pushforwardSectionsIso_naturality_assoc g
    ((iterate (stalkMonad (ModuleCat R) T) (r + 1)).map (beta.f q))]
  erw [← pushforwardSectionsIso_naturality_assoc g
    ((godementPushforwardIterate h (r + 1)).app (P.X q))]
  have hn := (godementPushforwardIterate g (r + 1)).naturality (beta.f q)
  change (iterate (stalkMonad (ModuleCat R) S) (r + 1)).map
      ((TopCat.Sheaf.pushforward (ModuleCat R) g).map (beta.f q)) ≫
      (godementPushforwardIterate g (r + 1)).app
        ((TopCat.Sheaf.pushforward (ModuleCat R) h).obj (P.X q)) =
    (godementPushforwardIterate g (r + 1)).app (L.X q) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g).map
        ((iterate (stalkMonad (ModuleCat R) T) (r + 1)).map (beta.f q)) at hn
  rw [← Category.assoc ((rSections R S).map
    ((iterate (stalkMonad (ModuleCat R) S) (r + 1)).map
      ((TopCat.Sheaf.pushforward (ModuleCat R) g).map (beta.f q)))),
    ← Functor.map_comp, hn, Functor.map_comp]
  simp only [Category.assoc]
  congr 4
  change ((iterate (stalkMonad (ModuleCat R) U) (r + 1)).obj (P.X q)).obj.map (𝟙 _) =
    ((iterate (stalkMonad (ModuleCat R) U) (r + 1)).obj (P.X q)).obj.map (𝟙 _) ≫
      ((iterate (stalkMonad (ModuleCat R) U) (r + 1)).obj (P.X q)).obj.map (𝟙 _)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]

/-- Totalization of the actual bicomplex comparison. -/
def rGammaPullback (g : T ⟶ S) {K : RSheafComplex R S} {L : RSheafComplex R T}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) : RGamma K ⟶ RGamma L :=
  HomologicalComplex₂.total.map (godementBicomplexPullback g alpha) (ComplexShape.up Nat)

@[simp]
theorem rGammaPullback_id (K : RSheafComplex R S) :
    rGammaPullback (𝟙 S) ((pushforwardComplexIdIso R S).inv.app K) = 𝟙 (RGamma K) := by
  rw [rGammaPullback, godementBicomplexPullback_id]
  exact HomologicalComplex₂.total.map_id _ _

@[reassoc]
theorem rGammaPullback_comp (h : U ⟶ T) (g : T ⟶ S)
    {K : RSheafComplex R S} {L : RSheafComplex R T} {P : RSheafComplex R U}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (beta : L ⟶ (rSheafComplexPushforward R h).obj P) :
    rGammaPullback (h ≫ g)
      (alpha ≫ (rSheafComplexPushforward R g).map beta ≫
        (pushforwardComplexCompIso R h g).inv.app P) =
    rGammaPullback g alpha ≫ rGammaPullback h beta := by
  rw [rGammaPullback, godementBicomplexPullback_comp, HomologicalComplex₂.total.map_comp]
  rfl

@[simp]
theorem godementBicomplexPullback_add (g : T ⟶ S) {K : RSheafComplex R S}
    {L : RSheafComplex R T} (alpha beta : K ⟶ (rSheafComplexPushforward R g).obj L) :
    godementBicomplexPullback g (alpha + beta) =
      godementBicomplexPullback g alpha + godementBicomplexPullback g beta := by
  apply HomologicalComplex.hom_ext
  intro r
  apply HomologicalComplex.hom_ext
  intro q
  simp only [godementBicomplexPullback_f_f, HomologicalComplex.add_f_apply,
    Functor.map_add, CategoryTheory.Preadditive.add_comp]

@[simp]
theorem rGammaPullback_add (g : T ⟶ S) {K : RSheafComplex R S}
    {L : RSheafComplex R T} (alpha beta : K ⟶ (rSheafComplexPushforward R g).obj L) :
    rGammaPullback g (alpha + beta) = rGammaPullback g alpha + rGammaPullback g beta := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext
  intro r q h
  simp only [rGammaPullback, HomologicalComplex.add_f_apply,
    CategoryTheory.Preadditive.comp_add, HomologicalComplex₂.ιTotal_map,
    godementBicomplexPullback_add, HomologicalComplex.add_f_apply,
    CategoryTheory.Preadditive.add_comp]

@[reassoc]
theorem rGammaPullback_precomp (g : T ⟶ S) {K' K : RSheafComplex R S}
    {L : RSheafComplex R T} (f : K' ⟶ K)
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    rGammaPullback g (f ≫ alpha) = (RGammaFunctor R S).map f ≫ rGammaPullback g alpha := by
  dsimp only [rGammaPullback, godementBicomplexPullback, RGammaFunctor, Functor.comp_map]
  simp only [Functor.map_comp, Category.assoc]
  erw [HomologicalComplex₂.total.map_comp]
  rfl

@[reassoc]
theorem rGammaPullback_postcomp (g : T ⟶ S) {K : RSheafComplex R S}
    {L L' : RSheafComplex R T} (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (f : L ⟶ L') :
    rGammaPullback g (alpha ≫ (rSheafComplexPushforward R g).map f) =
      rGammaPullback g alpha ≫ (RGammaFunctor R T).map f := by
  dsimp only [rGammaPullback, godementBicomplexPullback, RGammaFunctor, Functor.comp_map]
  rw [((sectionResolutionFunctor R S).mapHomologicalComplex (ComplexShape.up Nat)).map_comp]
  rw [Category.assoc]
  erw [NatTrans.mapHomologicalComplex_naturality (sectionResolutionPushforward g) f]
  simp only [Functor.map_comp, ← Category.assoc]
  erw [HomologicalComplex₂.total.map_comp]
  rfl

@[simp]
theorem rGammaPullback_sameSpace {K L : RSheafComplex R S} (f : K ⟶ L) :
    rGammaPullback (𝟙 S) (f ≫ (pushforwardComplexIdIso R S).inv.app L) =
      (RGammaFunctor R S).map f := by
  rw [rGammaPullback_precomp, rGammaPullback_id]
  exact Category.comp_id _

end Projective.GeometricCohomology.Godement

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T S : TopCat.{0}}

/-- Pullback on hypercohomology is the linear map of the induced module homology morphism. -/
def hyperHPullback (g : T ⟶ S) {K : RSheafComplex R S} {L : RSheafComplex R T}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) (n : Nat) :
    HyperH K n →ₗ[R] HyperH L n :=
  (HomologicalComplex.homologyMap (Godement.rGammaPullback g alpha) n).hom

@[simp]
theorem hyperHPullback_id (K : RSheafComplex R S) (n : Nat) :
    hyperHPullback (𝟙 S) ((Godement.pushforwardComplexIdIso R S).inv.app K) n = LinearMap.id := by
  simp [hyperHPullback, Godement.rGammaPullback_id]

theorem hyperHPullback_comp {U : TopCat.{0}} (h : U ⟶ T) (g : T ⟶ S)
    {K : RSheafComplex R S} {L : RSheafComplex R T} {P : RSheafComplex R U}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (beta : L ⟶ (rSheafComplexPushforward R h).obj P) (n : Nat) :
    hyperHPullback (h ≫ g)
      (alpha ≫ (rSheafComplexPushforward R g).map beta ≫
        (Godement.pushforwardComplexCompIso R h g).inv.app P) n =
    (hyperHPullback h beta n).comp (hyperHPullback g alpha n) := by
  simp [hyperHPullback, Godement.rGammaPullback_comp, HomologicalComplex.homologyMap_comp]

@[simp]
theorem hyperHPullback_add (g : T ⟶ S) {K : RSheafComplex R S} {L : RSheafComplex R T}
    (alpha beta : K ⟶ (rSheafComplexPushforward R g).obj L) (n : Nat) :
    hyperHPullback g (alpha + beta) n = hyperHPullback g alpha n + hyperHPullback g beta n := by
  simp [hyperHPullback, Godement.rGammaPullback_add, HomologicalComplex.homologyMap_add]

@[simp]
theorem hyperHPullback_sameSpace {K L : RSheafComplex R S} (f : K ⟶ L) (n : Nat) :
    hyperHPullback (𝟙 S) (f ≫ (Godement.pushforwardComplexIdIso R S).inv.app L) n =
      (HomologicalComplex.homologyMap ((RGammaFunctor R S).map f) n).hom := by
  rw [hyperHPullback, Godement.rGammaPullback_sameSpace]

theorem hyperHPullback_precomp (g : T ⟶ S) {K' K : RSheafComplex R S}
    {L : RSheafComplex R T} (f : K' ⟶ K)
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) (n : Nat) :
    hyperHPullback g (f ≫ alpha) n = (hyperHPullback g alpha n).comp
      (HomologicalComplex.homologyMap ((RGammaFunctor R S).map f) n).hom := by
  rw [hyperHPullback, Godement.rGammaPullback_precomp, HomologicalComplex.homologyMap_comp]
  rfl

theorem hyperHPullback_postcomp (g : T ⟶ S) {K : RSheafComplex R S}
    {L L' : RSheafComplex R T} (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (f : L ⟶ L') (n : Nat) :
    hyperHPullback g (alpha ≫ (rSheafComplexPushforward R g).map f) n =
      (HomologicalComplex.homologyMap ((RGammaFunctor R T).map f) n).hom.comp
        (hyperHPullback g alpha n) := by
  rw [hyperHPullback, Godement.rGammaPullback_postcomp, HomologicalComplex.homologyMap_comp]
  rfl

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology.Godement
open MonadResolution
variable {R : Type} [CommRing R] {T : TopCat.{0}}

abbrev BC := HomologicalComplex₂ (ModuleCat R) (ComplexShape.up Nat) (ComplexShape.up Nat)

def totalZeroIso (B : BC (R := R)) : (B.X 0).X 0 ≅ (B.total (ComplexShape.up Nat)).X 0 where
  hom := B.ιTotal _ 0 0 0 rfl
  inv := B.totalDesc fun r q h =>
    (B.XXIsoOfEq _ _ _ (by change r + q = 0 at h; omega)
      (by change r + q = 0 at h; omega)).hom
  hom_inv_id := by simp
  inv_hom_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro r q h
    have hr : r = 0 := by change r + q = 0 at h; omega
    have hq : q = 0 := by change r + q = 0 at h; omega
    subst r; subst q
    simp

def totalProjection (B : BC (R := R)) (r q n : Nat) :
    (B.total (ComplexShape.up Nat)).X n ⟶ (B.X r).X q := by
  classical
  exact B.totalDesc fun i j _ => if h : i = r ∧ j = q then
    (B.XXIsoOfEq _ _ _ h.1 h.2).hom else 0

@[reassoc (attr := simp)]
theorem totalProjection_same (B : BC (R := R)) (r q n : Nat) (h : r + q = n) :
    B.ιTotal _ r q n h ≫ totalProjection B r q n = 𝟙 _ := by
  simp [totalProjection]

@[reassoc (attr := simp)]
theorem totalProjection_ne (B : BC (R := R)) (i j r q n : Nat)
    (h : i + j = n) (hne : ¬ (i = r ∧ j = q)) :
    B.ιTotal _ i j n h ≫ totalProjection B r q n = 0 := by
  simp [totalProjection, hne]

lemma totalZero_d (B : BC (R := R)) :
    (totalZeroIso B).hom ≫ (B.total (ComplexShape.up Nat)).d 0 1 =
      (B.d 0 1).f 0 ≫ B.ιTotal _ 1 0 1 rfl +
        (B.X 0).d 0 1 ≫ B.ιTotal _ 0 1 1 rfl := by
  dsimp only [totalZeroIso]
  rw [HomologicalComplex₂.total_d, CategoryTheory.Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    B.d₁_eq (ComplexShape.up Nat) (show (ComplexShape.up Nat).Rel 0 1 from rfl) 0 1 (by rfl),
    B.d₂_eq (ComplexShape.up Nat) 0 (show (ComplexShape.up Nat).Rel 0 1 from rfl) 1 (by rfl)]
  change (1 : Intˣ) • _ + (1 : Intˣ) • _ = _
  simp

lemma totalZero_d_left (B : BC (R := R)) :
    (totalZeroIso B).hom ≫ (B.total (ComplexShape.up Nat)).d 0 1 ≫
      totalProjection B 1 0 1 = (B.d 0 1).f 0 := by
  rw [← Category.assoc, totalZero_d]
  simp [Category.assoc, CategoryTheory.Preadditive.add_comp]

lemma totalZero_d_right (B : BC (R := R)) :
    (totalZeroIso B).hom ≫ (B.total (ComplexShape.up Nat)).d 0 1 ≫
      totalProjection B 0 1 1 = (B.X 0).d 0 1 := by
  rw [← Category.assoc, totalZero_d]
  simp [Category.assoc, CategoryTheory.Preadditive.add_comp]

def zeroSectionCycles (K : RSheafComplex R T) :
    Submodule R ((rSections R T).obj (K.X 0)) :=
  LinearMap.ker (((rSections R T).map (K.d 0 1)).hom)

instance rSections_preservesLimitsOfShape (J : Type) [SmallCategory J] :
    PreservesLimitsOfShape J (rSections R T) := by
  have : PreservesLimitsOfShape J (TopCat.Sheaf.forget (ModuleCat R) T) := inferInstance
  have : PreservesLimitsOfShape J ((evaluation _ (ModuleCat R)).obj (op (⊤ : Opens T))) :=
    evaluation_preservesLimitsOfShape _
  exact comp_preservesLimitsOfShape _ _

lemma section_augmented_exact (M : RSheaf R T) :
    ((augmentedShortComplex M 0).map (rSections R T)).Exact :=
  (augmented_exact M 0).map_of_mono_of_preservesKernel (rSections R T)
    (by change Mono ((stalkMonad (ModuleCat R) T).η.app M)
        change Mono ((adjunction (ModuleCat R) T).unit.app M)
        rw [adjunction_unit]
        infer_instance) inferInstance

instance section_unit_mono (M : RSheaf R T) :
    Mono ((rSections R T).map ((unit T).app M)) := by
  exact Functor.map_mono _ _

lemma godementBicomplex_horizontal_zero (K : RSheafComplex R T) :
    ((godementBicomplex K).d 0 1).f 0 =
      (rSections R T).map ((differential (stalkMonad (ModuleCat R) T) 1).app (K.X 0)) := by
  dsimp [godementBicomplex, sectionResolutionFunctor, HomologicalComplex₂.flip,
    Functor.mapHomologicalComplex, complexFunctor, complex]
  erw [CochainComplex.of_d]
  rfl

lemma godementBicomplex_vertical_zero (K : RSheafComplex R T) :
    ((godementBicomplex K).X 0).d 0 1 =
      (rSections R T).map ((iterate (stalkMonad (ModuleCat R) T) 1).map (K.d 0 1)) := rfl

/-- The closed-section augmentation occupies the actual (0,0) summand. -/
def zeroSectionsToTotal (K : RSheafComplex R T) :
    ModuleCat.of R (zeroSectionCycles K) ⟶ (RGamma K).X 0 :=
  ModuleCat.ofHom (zeroSectionCycles K).subtype ≫
    (rSections R T).map ((unit T).app (K.X 0)) ≫ (totalZeroIso (godementBicomplex K)).hom

lemma zeroSectionsToTotal_closed (K : RSheafComplex R T) :
    zeroSectionsToTotal K ≫ (RGamma K).d 0 1 = 0 := by
  dsimp only [zeroSectionsToTotal]
  simp only [Category.assoc]
  erw [totalZero_d]
  rw [CategoryTheory.Preadditive.comp_add, CategoryTheory.Preadditive.comp_add,
    godementBicomplex_horizontal_zero, godementBicomplex_vertical_zero]
  have hG : (rSections R T).map ((unit T).app (K.X 0)) ≫
      (rSections R T).map ((differential (stalkMonad (ModuleCat R) T) 1).app (K.X 0)) = 0 := by
    have h := congrArg (fun f => (rSections R T).map (f.app (K.X 0)))
      (differential_squared (stalkMonad (ModuleCat R) T) 0)
    change (rSections R T).map
      ((adjunction (ModuleCat R) T).unit.app (K.X 0) ≫
        (differential (stalkMonad (ModuleCat R) T) 1).app (K.X 0)) =
      (rSections R T).map 0 at h
    rw [adjunction_unit, Functor.map_comp, Functor.map_zero] at h
    exact h
  have hK : ModuleCat.ofHom (zeroSectionCycles K).subtype ≫
      (rSections R T).map (K.d 0 1) = 0 := by
    ext s
    exact s.property
  erw [← Category.assoc ((rSections R T).map ((unit T).app (K.X 0)))
    ((rSections R T).map ((differential (stalkMonad (ModuleCat R) T) 1).app (K.X 0))), hG]
  simp only [zero_comp, comp_zero, zero_add]
  erw [← Category.assoc ((rSections R T).map ((unit T).app (K.X 0)))
    ((rSections R T).map ((iterate (stalkMonad (ModuleCat R) T) 1).map (K.d 0 1))),
    ← Functor.map_comp]
  erw [← (unit T).naturality (K.d 0 1)]
  rw [Functor.id_map, Functor.map_comp, ← Category.assoc, ← Category.assoc, hK,
    zero_comp, zero_comp]

lemma section_augmentation_lifts (M : RSheaf R T)
    (a : (rSections R T).obj ((stalkProduct (ModuleCat R) T).obj M))
    (ha : (rSections R T).map
      ((differential (stalkMonad (ModuleCat R) T) 1).app M) a = 0) :
    ∃ s : (rSections R T).obj M, (rSections R T).map ((unit T).app M) s = a := by
  obtain ⟨s, hs⟩ := (ShortComplex.moduleCat_exact_iff _).mp (section_augmented_exact M) a ha
  refine ⟨s, ?_⟩
  change (rSections R T).map ((adjunction (ModuleCat R) T).unit.app M) s = a at hs
  rw [adjunction_unit] at hs
  exact hs

instance zeroSectionsToTotal_mono (K : RSheafComplex R T) : Mono (zeroSectionsToTotal K) := by
  have : Mono (ModuleCat.ofHom (zeroSectionCycles K).subtype) :=
    (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  dsimp only [zeroSectionsToTotal]
  infer_instance

lemma zeroSectionsTotal_exact (K : RSheafComplex R T) :
    (ShortComplex.mk (zeroSectionsToTotal K) ((RGamma K).d 0 1)
      (zeroSectionsToTotal_closed K)).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro a ha
  let v := (totalZeroIso (godementBicomplex K)).inv a
  have hv : (totalZeroIso (godementBicomplex K)).hom v = a :=
    (totalZeroIso (godementBicomplex K)).toLinearEquiv.apply_symm_apply a
  have hleft : ((godementBicomplex K).d 0 1).f 0 v = 0 := by
    have h := congrArg (fun f => f v) (totalZero_d_left (godementBicomplex K))
    change totalProjection (godementBicomplex K) 1 0 1
      ((RGamma K).d 0 1 ((totalZeroIso (godementBicomplex K)).hom v)) =
      ((godementBicomplex K).d 0 1).f 0 v at h
    rw [hv, ha, map_zero] at h
    exact h.symm
  rw [godementBicomplex_horizontal_zero] at hleft
  obtain ⟨s, hs⟩ := section_augmentation_lifts (K.X 0) v hleft
  have hright : ((godementBicomplex K).X 0).d 0 1 v = 0 := by
    have h := congrArg (fun f => f v) (totalZero_d_right (godementBicomplex K))
    change totalProjection (godementBicomplex K) 0 1 1
      ((RGamma K).d 0 1 ((totalZeroIso (godementBicomplex K)).hom v)) =
      ((godementBicomplex K).X 0).d 0 1 v at h
    rw [hv, ha, map_zero] at h
    exact h.symm
  rw [godementBicomplex_vertical_zero, ← hs] at hright
  have hclosed : (rSections R T).map (K.d 0 1) s = 0 := by
    apply (ModuleCat.mono_iff_injective ((rSections R T).map ((unit T).app (K.X 1)))).mp
      inferInstance
    rw [map_zero]
    have hn := congrArg (fun f => (rSections R T).map f)
      ((unit T).naturality (K.d 0 1))
    simp only [Functor.id_map, Functor.map_comp] at hn
    have hh := congrArg (fun f => f s) hn
    exact hh.trans hright
  refine ⟨⟨s, hclosed⟩, ?_⟩
  change (totalZeroIso (godementBicomplex K)).hom
    ((rSections R T).map ((unit T).app (K.X 0)) s) = a
  rw [hs, hv]

def zeroSectionsToCycles (K : RSheafComplex R T) :
    ModuleCat.of R (zeroSectionCycles K) ⟶ (RGamma K).cycles 0 :=
  (RGamma K).liftCycles (zeroSectionsToTotal K) 1 (by simp) (zeroSectionsToTotal_closed K)

instance zeroSectionsToCycles_isIso (K : RSheafComplex R T) : IsIso (zeroSectionsToCycles K) := by
  apply (CochainComplex.isIso_liftCycles_iff _ _ _).mpr
  exact ⟨zeroSectionsTotal_exact K, inferInstance⟩

/-- Degree-zero total cohomology is the module of closed global sections. -/
def hyperHZeroCyclesEquiv (K : RSheafComplex R T) : HyperH K 0 ≃ₗ[R] zeroSectionCycles K :=
  ((asIso (zeroSectionsToCycles K)) ≪≫ (RGamma K).isoHomologyπ₀).toLinearEquiv.symm

variable {S : TopCat.{0}}

@[reassoc]
lemma sectionsPullback_comm (g : T ⟶ S) {K : RSheafComplex R S} {L : RSheafComplex R T}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) (q j : Nat) :
    (rSections R S).map (alpha.f q) ≫ (pushforwardSectionsIso g (L.X q)).hom ≫
      (rSections R T).map (L.d q j) =
    (rSections R S).map (K.d q j) ≫ (rSections R S).map (alpha.f j) ≫
      (pushforwardSectionsIso g (L.X j)).hom := by
  rw [← pushforwardSectionsIso_naturality, ← Category.assoc, ← Functor.map_comp]
  change (rSections R S).map (alpha.f q ≫ ((rSheafComplexPushforward R g).obj L).d q j) ≫ _ = _
  rw [alpha.comm, Functor.map_comp, Category.assoc]

/-- The map on closed sections is the degree-zero component of the given complex map. -/
def zeroSectionCyclesMap (g : T ⟶ S) {K : RSheafComplex R S} {L : RSheafComplex R T}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    zeroSectionCycles K →ₗ[R] zeroSectionCycles L :=
  ((((pushforwardSectionsIso g (L.X 0)).hom.hom).comp
    ((rSections R S).map (alpha.f 0)).hom).comp (zeroSectionCycles K).subtype).codRestrict
      (zeroSectionCycles L) (by
        intro s
        have h := congrArg (fun f => f s.val) (sectionsPullback_comm g alpha 0 1)
        change (rSections R T).map (L.d 0 1)
            ((pushforwardSectionsIso g (L.X 0)).hom ((rSections R S).map (alpha.f 0) s.val)) =
          (pushforwardSectionsIso g (L.X 1)).hom
            ((rSections R S).map (alpha.f 1) ((rSections R S).map (K.d 0 1) s.val)) at h
        rw [s.property, map_zero, map_zero] at h
        exact h)

@[simp]
lemma zeroSectionCyclesMap_val (g : T ⟶ S) {K : RSheafComplex R S} {L : RSheafComplex R T}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) (s : zeroSectionCycles K) :
    (zeroSectionCyclesMap g alpha s).val =
      (pushforwardSectionsIso g (L.X 0)).hom ((rSections R S).map (alpha.f 0) s.val) := rfl

@[reassoc]
lemma zeroSectionsToTotal_naturality (g : T ⟶ S) {K : RSheafComplex R S}
    {L : RSheafComplex R T} (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    zeroSectionsToTotal K ≫ (rGammaPullback g alpha).f 0 =
      ModuleCat.ofHom (zeroSectionCyclesMap g alpha) ≫ zeroSectionsToTotal L := by
  have hu := (unit S).naturality (alpha.f 0)
  change alpha.f 0 ≫ (unit S).app _ = (unit S).app _ ≫
    (iterate (stalkMonad (ModuleCat R) S) 1).map (alpha.f 0) at hu
  have hb := godementPushforwardStep_unit g (L.X 0)
  change (adjunction (ModuleCat R) S).unit.app _ ≫
    (godementPushforwardStep g).app (L.X 0) =
      (TopCat.Sheaf.pushforward (ModuleCat R) g).map
        ((adjunction (ModuleCat R) T).unit.app (L.X 0)) at hb
  rw [adjunction_unit, adjunction_unit] at hb
  have h1 : (godementPushforwardIterate g 1).app (L.X 0) =
      (godementPushforwardStep g).app (L.X 0) := by
    simp [godementPushforwardIterate_succ, iterate]
  have hs : (unit S).app (K.X 0) ≫
      ((iterate (stalkMonad (ModuleCat R) S) 1).map (alpha.f 0) ≫
        (godementPushforwardIterate g 1).app (L.X 0)) =
      alpha.f 0 ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map ((unit T).app (L.X 0)) := by
    rw [← Category.assoc, ← hu, Category.assoc, h1, hb]
  dsimp only [zeroSectionsToTotal, totalZeroIso]
  simp only [Category.assoc, rGammaPullback, HomologicalComplex₂.ιTotal_map,
    godementBicomplexPullback_f_f]
  rw [← Category.assoc ((rSections R S).map ((unit S).app (K.X 0))), ← Functor.map_comp, hs,
    Functor.map_comp]
  simp only [Category.assoc]
  erw [pushforwardSectionsIso_naturality_assoc]
  simp only [← Category.assoc]
  congr 2

@[reassoc]
lemma zeroSectionsToCycles_naturality (g : T ⟶ S) {K : RSheafComplex R S}
    {L : RSheafComplex R T} (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    zeroSectionsToCycles K ≫ HomologicalComplex.cyclesMap (rGammaPullback g alpha) 0 =
      ModuleCat.ofHom (zeroSectionCyclesMap g alpha) ≫ zeroSectionsToCycles L := by
  rw [← cancel_mono ((RGamma L).iCycles 0)]
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
    zeroSectionsToCycles, HomologicalComplex.liftCycles_i,
    HomologicalComplex.liftCycles_i_assoc, zeroSectionsToTotal_naturality]

@[simp]
lemma hyperHZeroCyclesEquiv_symm (K : RSheafComplex R T) (s : zeroSectionCycles K) :
    (hyperHZeroCyclesEquiv K).symm s =
      (RGamma K).homologyπ 0 (zeroSectionsToCycles K s) := rfl

@[reassoc]
lemma zeroSectionsToHyperH_naturality (g : T ⟶ S) {K : RSheafComplex R S}
    {L : RSheafComplex R T} (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    zeroSectionsToCycles K ≫ (RGamma K).homologyπ 0 ≫
      HomologicalComplex.homologyMap (rGammaPullback g alpha) 0 =
    ModuleCat.ofHom (zeroSectionCyclesMap g alpha) ≫
      zeroSectionsToCycles L ≫ (RGamma L).homologyπ 0 := by
  rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    zeroSectionsToCycles_naturality, Category.assoc]

/-- On a sheaf concentrated in degree zero, every global section is closed. -/
def degreeZeroClosedSectionsEquiv (M : RSheaf R T) :
    zeroSectionCycles (degreeZero M) ≃ₗ[R] (rSections R T).obj M where
  toFun := Subtype.val
  invFun s := ⟨s, by simp [zeroSectionCycles, degreeZero]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Projective.GeometricCohomology.Godement

namespace Projective.GeometricCohomology
open Godement
variable {R : Type} [CommRing R] {T S : TopCat.{0}}

theorem hyperHPullback_zero_sections (g : T ⟶ S) {K : RSheafComplex R S}
    {L : RSheafComplex R T} (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (x : HyperH K 0) :
    hyperHZeroCyclesEquiv L (hyperHPullback g alpha 0 x) =
      zeroSectionCyclesMap g alpha (hyperHZeroCyclesEquiv K x) := by
  obtain ⟨s, rfl⟩ := (hyperHZeroCyclesEquiv K).symm.surjective x
  apply (hyperHZeroCyclesEquiv L).symm.injective
  simp only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  rw [hyperHZeroCyclesEquiv_symm, hyperHZeroCyclesEquiv_symm]
  exact congrArg (fun f => f s) (zeroSectionsToHyperH_naturality g alpha)

theorem hyperHPullback_degreeZero_sections (g : T ⟶ S) {M : RSheaf R S} {N : RSheaf R T}
    (alpha : degreeZero M ⟶ (rSheafComplexPushforward R g).obj (degreeZero N))
    (x : SheafH M 0) :
    degreeZeroClosedSectionsEquiv N
      (hyperHZeroCyclesEquiv (degreeZero N) (hyperHPullback g alpha 0 x)) =
    (pushforwardSectionsIso g N).hom ((rSections R S).map (alpha.f 0)
      (degreeZeroClosedSectionsEquiv M (hyperHZeroCyclesEquiv (degreeZero M) x))) :=
  congrArg Subtype.val (hyperHPullback_zero_sections g alpha x)

end Projective.GeometricCohomology
