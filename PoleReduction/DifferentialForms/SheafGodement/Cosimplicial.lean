import PoleReduction.DifferentialForms.SheafGodement.Core
import PoleReduction.HomologicalAlgebra.SimplexPresentation
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# The ordinary Godement cosimplicial object

The simplex presentation equivalence transports the monad resolution to ordinary simplices.
The terms, unit cofaces, multiplication codegeneracies, and maps are the existing ones.
The alternating complex has the same signed differential as the cochain resolution.
Their identity component maps form a natural isomorphism preserving the germ augmentation.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open scoped Simplicial

namespace Projective.GeometricCohomology

namespace Godement.MonadResolution

variable {D : Type*} [Category* D] (A : Monad D)

lemma presentation_naturality {X Y : D} (f : X ⟶ Y)
    {x y : SimplexCategoryGenRel} (g : x ⟶ y) :
    (cosimplicialPresentation A X).map g ≫ (iterate A (y.len + 1)).map f =
      (iterate A (x.len + 1)).map f ≫ (cosimplicialPresentation A Y).map g := by
  induction g with
  | id => simp
  | @comp_δ n m g i ih =>
    simp only [Functor.map_comp, cosimplicialPresentation_map_coface, Category.assoc]
    erw [← (coface A (m + 1) i).naturality f, ← Category.assoc, ih, Category.assoc]
  | @comp_σ n m g i ih =>
    simp only [Functor.map_comp, cosimplicialPresentation_map_codegeneracy, Category.assoc]
    erw [← (codegeneracy A m i).naturality f, ← Category.assoc, ih, Category.assoc]

def presentationMap {X Y : D} (f : X ⟶ Y) :
    cosimplicialPresentation A X ⟶ cosimplicialPresentation A Y where
  app n := (iterate A (n.len + 1)).map f
  naturality _ _ g := presentation_naturality A f g

end Godement.MonadResolution

variable {R : Type} [CommRing R] {T : TopCat.{0}}

open Godement Godement.MonadResolution

def godement (M : RSheaf R T) : CosimplicialObject (RSheaf R T) :=
  SimplexPresentation.fromSimplex ⋙ cosimplicialPresentation (stalkMonad (ModuleCat R) T) M

def godementFunctor : RSheaf R T ⥤ CosimplicialObject (RSheaf R T) where
  obj := godement
  map f := whiskerLeft SimplexPresentation.fromSimplex (presentationMap _ f)
  map_id M := by
    ext n
    exact (iterate (stalkMonad (ModuleCat R) T) (n.len + 1)).map_id M
  map_comp f g := by
    ext n
    exact (iterate (stalkMonad (ModuleCat R) T) (n.len + 1)).map_comp f g

@[simp] theorem godement_obj (M : RSheaf R T) (n : Nat) :
    (godement M).obj ⦋n⦌ = (iterate (stalkMonad (ModuleCat R) T) (n + 1)).obj M := rfl

@[simp] theorem godementFunctor_map_app {M N : RSheaf R T} (f : M ⟶ N) (n : Nat) :
    (godementFunctor.map f).app ⦋n⦌ =
      (iterate (stalkMonad (ModuleCat R) T) (n + 1)).map f := rfl

@[simp] theorem godement_coface (M : RSheaf R T) {n : Nat} (i : Fin (n + 2)) :
    (godement M).δ i = (coface (stalkMonad (ModuleCat R) T) (n + 1) i).app M := by
  simp [CosimplicialObject.δ, godement]

@[simp] theorem godement_codegeneracy (M : RSheaf R T) {n : Nat} (i : Fin (n + 1)) :
    (godement M).σ i = (codegeneracy (stalkMonad (ModuleCat R) T) n i).app M := by
  simp [CosimplicialObject.σ, godement]

@[simp] theorem godement_coface_zero (M : RSheaf R T) (n : Nat) :
    (godement M).δ (0 : Fin (n + 2)) =
      (unit T).app ((iterate (stalkMonad (ModuleCat R) T) (n + 1)).obj M) := by
  rw [godement_coface, coface_zero]
  have hunit : (stalkMonad (ModuleCat R) T).η = unit T := adjunction_unit T
  rw [hunit]

@[simp] theorem godement_codegeneracy_zero (M : RSheaf R T) (n : Nat) :
    (godement M).σ (0 : Fin (n + 1)) =
      (stalkMonad (ModuleCat R) T).μ.app ((iterate (stalkMonad (ModuleCat R) T) n).obj M) := by
  rw [godement_codegeneracy, codegeneracy_zero]

theorem godement_alternating_d (M : RSheaf R T) (n : Nat) :
    ((AlgebraicTopology.alternatingCofaceMapComplex (RSheaf R T)).obj (godement M)).d
      n (n + 1) = (resolution M).d n (n + 1) := by
  change (AlgebraicTopology.AlternatingCofaceMapComplex.obj (godement M)).d _ _ = _
  dsimp only [AlgebraicTopology.AlternatingCofaceMapComplex.obj]
  rw [CochainComplex.of_d,
    resolution_d, differential_eq_sum]
  simp only [AlgebraicTopology.AlternatingCofaceMapComplex.objD, godement_coface]

def godementAlternatingIso (M : RSheaf R T) :
    (AlgebraicTopology.alternatingCofaceMapComplex (RSheaf R T)).obj (godement M) ≅
      resolution M :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    obtain rfl : j = i + 1 := hij.symm
    simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id] using
      (godement_alternating_d M i).symm)

@[simp] theorem godementAlternatingIso_hom_f (M : RSheaf R T) (n : Nat) :
    (godementAlternatingIso M).hom.f n = 𝟙 _ := rfl

@[simp] theorem godementAlternatingIso_inv_f (M : RSheaf R T) (n : Nat) :
    (godementAlternatingIso M).inv.f n = 𝟙 _ := rfl

theorem godementAlternatingIso_naturality {M N : RSheaf R T} (f : M ⟶ N) :
    (AlgebraicTopology.alternatingCofaceMapComplex (RSheaf R T)).map (godementFunctor.map f) ≫
      (godementAlternatingIso N).hom =
    (godementAlternatingIso M).hom ≫ (complexFunctor (stalkMonad (ModuleCat R) T)).map f := by
  ext n
  change (iterate (stalkMonad (ModuleCat R) T) (n + 1)).map f ≫ 𝟙 _ =
    𝟙 _ ≫ (iterate (stalkMonad (ModuleCat R) T) (n + 1)).map f
  simp

def godementAlternatingNatIso :
    godementFunctor ⋙ AlgebraicTopology.alternatingCofaceMapComplex (RSheaf R T) ≅
      complexFunctor (stalkMonad (ModuleCat R) T) :=
  NatIso.ofComponents godementAlternatingIso (fun f => godementAlternatingIso_naturality f)

def godementAugmentation (M : RSheaf R T) :
    degreeZero M ⟶
      (AlgebraicTopology.alternatingCofaceMapComplex (RSheaf R T)).obj (godement M) :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨(unit T).app M, by
      rw [godement_alternating_d, resolution_d]
      have hunit : (stalkMonad (ModuleCat R) T).η = unit T := adjunction_unit T
      rw [← hunit]
      exact congrArg (fun f => f.app M) (differential_squared (stalkMonad (ModuleCat R) T) 0)⟩

@[simp] theorem godementAugmentation_f_zero (M : RSheaf R T) :
    (godementAugmentation M).f 0 = (unit T).app M :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

@[simp] theorem godementAugmentation_alternatingIso (M : RSheaf R T) :
    godementAugmentation M ≫ (godementAlternatingIso M).hom = resolutionAugmentation M := by
  apply HomologicalComplex.from_single_hom_ext
  simp

theorem godementAugmentation_naturality {M N : RSheaf R T} (f : M ⟶ N) :
    (CochainComplex.single₀ _).map f ≫ godementAugmentation N =
      godementAugmentation M ≫
        (AlgebraicTopology.alternatingCofaceMapComplex (RSheaf R T)).map
          (godementFunctor.map f) := by
  apply HomologicalComplex.from_single_hom_ext
  change f ≫ (unit T).app N = (unit T).app M ≫ (stalkProduct (ModuleCat R) T).map f
  exact (unit T).naturality f

end Projective.GeometricCohomology
