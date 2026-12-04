import PoleReduction.DifferentialForms.SheafGodement

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat} (M : RSheaf R T)

example : RSheafComplex R T := degreeZero M

example : (degreeZero M).X 0 = M := rfl

example : Mono ((Godement.unit (C := ModuleCat R) T).app M) := inferInstance

example : TopCat.Sheaf.IsFlasque ((Godement.stalkProduct (ModuleCat R) T).obj M) :=
  Godement.stalkProduct_isFlasque T M

variable (A : TopCat.Sheaf AddCommGrpCat T)
  [HasExt.{0} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})]
  [TopCat.Sheaf.IsFlasque A]

example (n : Nat) : Subsingleton (Sheaf.H A (n + 1)) := flasque_sheafH_subsingleton A n

example : Godement.stalkFamily (ModuleCat R) T ⊣ Godement.skyscraperProduct (ModuleCat R) T :=
  Godement.adjunction (ModuleCat R) T

example [TopCat.Sheaf.IsFlasque M] (n : Nat) :
    Subsingleton (Sheaf.H ((rSheafToAbelian R T).obj M) (n + 1)) :=
  flasque_rSheafH_subsingleton M n

example : (Godement.adjunction (ModuleCat R) T).unit = Godement.unit T :=
  Godement.adjunction_unit T

example (x : T) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat R) x).map ((Godement.unit T).app M).hom ≫
      Godement.stalkRetraction T M x = 𝟙 _ :=
  Godement.stalk_unit_retraction T M x

example {N : RSheaf R T} (f : M ⟶ N) :
    f ≫ (Godement.unit T).app N =
      (Godement.unit T).app M ≫ (Godement.stalkProduct (ModuleCat R) T).map f :=
  (Godement.unit T).naturality f

example (U : (TopologicalSpace.Opens T)ᵒᵖ) (r : R) (s : M.obj.obj U) :
    (((Godement.unit T).app M).hom.app U) (r • s) =
      r • (((Godement.unit T).app M).hom.app U) s :=
  ((((Godement.unit T).app M).hom.app U).hom).map_smul r s
