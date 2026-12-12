import PoleReduction.DifferentialForms.SheafGodement.Cosimplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory
open Projective.GeometricCohomology
open scoped Simplicial

example : SimplexCategoryGenRel ≌ SimplexCategory := Godement.SimplexPresentation.equivalence
example : Godement.SimplexPresentation.equivalence.functor =
    SimplexCategoryGenRel.toSimplexCategory := rfl
example (n : Nat) : Godement.SimplexPresentation.fromSimplex.obj ⦋n⦌ =
    SimplexCategoryGenRel.mk n := rfl
example {n : Nat} (i : Fin (n + 2)) :
    Godement.SimplexPresentation.fromSimplex.map (SimplexCategory.δ i) =
      SimplexCategoryGenRel.δ i := Godement.SimplexPresentation.fromSimplex_map_δ i
example {n : Nat} (i : Fin (n + 1)) :
    Godement.SimplexPresentation.fromSimplex.map (SimplexCategory.σ i) =
      SimplexCategoryGenRel.σ i := Godement.SimplexPresentation.fromSimplex_map_σ i

variable {R : Type} [CommRing R] {T : TopCat.{0}} (M : RSheaf R T)

example : CosimplicialObject (RSheaf R T) := godement M
example (n : Nat) : (godement M).obj ⦋n⦌ =
    (Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) (n + 1)).obj M :=
  godement_obj M n
example {n : Nat} (i : Fin (n + 2)) : (godement M).δ i =
    (Godement.MonadResolution.coface (Godement.stalkMonad (ModuleCat R) T) (n + 1) i).app M :=
  godement_coface M i
example {n : Nat} (i : Fin (n + 1)) : (godement M).σ i =
    (Godement.MonadResolution.codegeneracy (Godement.stalkMonad (ModuleCat R) T) n i).app M :=
  godement_codegeneracy M i
example : (AlgebraicTopology.alternatingCofaceMapComplex (RSheaf R T)).obj (godement M) ≅
    Godement.resolution M := godementAlternatingIso M

example : Godement.SimplexPresentation.equivalence.inverse =
    Godement.SimplexPresentation.fromSimplex := rfl
example {x y : SimplexCategory} (f : x ⟶ y) :
    SimplexCategoryGenRel.toSimplexCategory.map (Godement.SimplexPresentation.fromSimplex.map f) =
      f := Godement.SimplexPresentation.map_fromSimplex f
example {x y : SimplexCategoryGenRel} (f : x ⟶ y) :
    Godement.SimplexPresentation.fromSimplex.map (SimplexCategoryGenRel.toSimplexCategory.map f) =
      f := Godement.SimplexPresentation.fromSimplex_map f
example : godement M = Godement.SimplexPresentation.fromSimplex ⋙
    Godement.MonadResolution.cosimplicialPresentation (Godement.stalkMonad (ModuleCat R) T) M := rfl

example {N : RSheaf R T} (f : M ⟶ N) (n : Nat) :
    (godementFunctor.map f).app ⦋n⦌ =
      (Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) (n + 1)).map f :=
  godementFunctor_map_app f n
example {N : RSheaf R T} (f : M ⟶ N) {x y : SimplexCategory} (a : x ⟶ y) :
    (godement M).map a ≫ (godementFunctor.map f).app y =
      (godementFunctor.map f).app x ≫ (godement N).map a := (godementFunctor.map f).naturality a
example {N : RSheaf R T} (f : M ⟶ N) {n : Nat} (i : Fin (n + 2)) :
    (godement M).δ i ≫ (godementFunctor.map f).app ⦋n + 1⦌ =
      (godementFunctor.map f).app ⦋n⦌ ≫ (godement N).δ i :=
  CosimplicialObject.δ_naturality _ _
example {N : RSheaf R T} (f : M ⟶ N) {n : Nat} (i : Fin (n + 1)) :
    (godement M).σ i ≫ (godementFunctor.map f).app ⦋n⦌ =
      (godementFunctor.map f).app ⦋n + 1⦌ ≫ (godement N).σ i :=
  CosimplicialObject.σ_naturality _ _

example {n : Nat} (i j : Fin (n + 2)) (h : i ≤ j) :
    (godement M).δ i ≫ (godement M).δ j.succ =
      (godement M).δ j ≫ (godement M).δ i.castSucc := (godement M).δ_comp_δ h
example {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)) (h : i ≤ j.castSucc) :
    (godement M).δ i.castSucc ≫ (godement M).σ j.succ =
      (godement M).σ j ≫ (godement M).δ i := (godement M).δ_comp_σ_of_le h
example {n : Nat} (i : Fin (n + 1)) :
    (godement M).δ i.castSucc ≫ (godement M).σ i = 𝟙 _ := (godement M).δ_comp_σ_self
example {n : Nat} (i : Fin (n + 1)) :
    (godement M).δ i.succ ≫ (godement M).σ i = 𝟙 _ := (godement M).δ_comp_σ_succ
example {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)) (h : j.castSucc < i) :
    (godement M).δ i.succ ≫ (godement M).σ j.castSucc =
      (godement M).σ j ≫ (godement M).δ i := (godement M).δ_comp_σ_of_gt h
example {n : Nat} (i j : Fin (n + 1)) (h : i ≤ j) :
    (godement M).σ i.castSucc ≫ (godement M).σ j =
      (godement M).σ j.succ ≫ (godement M).σ i := (godement M).σ_comp_σ h

example (n : Nat) : (godement M).δ (0 : Fin (n + 2)) =
    (Godement.unit T).app
      ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) (n + 1)).obj M) :=
  godement_coface_zero M n
example (n : Nat) : (godement M).σ (0 : Fin (n + 1)) =
    (Godement.stalkMonad (ModuleCat R) T).μ.app
      ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) n).obj M) :=
  godement_codegeneracy_zero M n
example (n : Nat) :
    ((AlgebraicTopology.alternatingCofaceMapComplex (RSheaf R T)).obj (godement M)).d n (n + 1) =
      ∑ i : Fin (n + 2), (-1 : Int) ^ i.val •
        (Godement.MonadResolution.coface
          (Godement.stalkMonad (ModuleCat R) T) (n + 1) i).app M := by
  rw [godement_alternating_d, Godement.resolution_d, Godement.MonadResolution.differential_eq_sum]
example (n : Nat) : (godementAlternatingIso M).hom.f n = 𝟙 _ :=
  godementAlternatingIso_hom_f M n
example (n : Nat) : (godementAlternatingIso M).inv.f n = 𝟙 _ :=
  godementAlternatingIso_inv_f M n
example : godementFunctor ⋙ AlgebraicTopology.alternatingCofaceMapComplex (RSheaf R T) ≅
    Godement.MonadResolution.complexFunctor (Godement.stalkMonad (ModuleCat R) T) :=
  godementAlternatingNatIso
example {N : RSheaf R T} (f : M ⟶ N) :
    (AlgebraicTopology.alternatingCofaceMapComplex (RSheaf R T)).map (godementFunctor.map f) ≫
      (godementAlternatingIso N).hom = (godementAlternatingIso M).hom ≫
        (Godement.MonadResolution.complexFunctor (Godement.stalkMonad (ModuleCat R) T)).map f :=
  godementAlternatingIso_naturality f
example : (godementAugmentation M).f 0 = (Godement.unit T).app M :=
  godementAugmentation_f_zero M
example : godementAugmentation M ≫ (godementAlternatingIso M).hom =
    Godement.resolutionAugmentation M := godementAugmentation_alternatingIso M
example {N : RSheaf R T} (f : M ⟶ N) :
    (CochainComplex.single₀ _).map f ≫ godementAugmentation N = godementAugmentation M ≫
      (AlgebraicTopology.alternatingCofaceMapComplex (RSheaf R T)).map (godementFunctor.map f) :=
  godementAugmentation_naturality f
