import PoleReduction.DifferentialForms.SheafInterfaces

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology

variable (R : Type) [CommRing R] (T S : TopCat)

example : RSheaf R T = TopCat.Sheaf (ModuleCat.{0} R) T := rfl

example : RSheafComplex R T = CochainComplex (RSheaf R T) Nat := rfl

example (X : Scheme) :
    moduleSheafToAbelian X = SheafOfModules.toSheaf X.ringCatSheaf := rfl

example : rSheafToAbelian R T =
    sheafCompose _ (forget₂ (ModuleCat R) AddCommGrpCat) := rfl

example (g : T ⟶ S) : rSheafComplexPushforward R g =
    (TopCat.Sheaf.pushforward (ModuleCat R) g).mapHomologicalComplex
      (ComplexShape.up Nat) := rfl

example {X : Scheme} (pX : X ⟶ Spec (CommRingCat.of R)) (M : X.Modules)
    (V : X.Opens) : SecR pX M V = ((baseLinear pX).obj M).obj.obj (op V) := rfl

example (X : Scheme) (M : X.Modules) : TopCat.Sheaf AddCommGrpCat (TopCat.of X) :=
  (moduleSheafToAbelian X).obj M

example (M : RSheaf R T) : TopCat.Sheaf AddCommGrpCat T :=
  (rSheafToAbelian R T).obj M

example {X : Scheme} (pX : X ⟶ Spec (CommRingCat.of R)) (M : X.Modules)
    (V : X.Opens) : ModuleCat R := SecR pX M V

example (g : T ⟶ S) (K : RSheafComplex R T) : RSheafComplex R S :=
  (rSheafComplexPushforward R g).obj K

example (g : T ⟶ S) (K : RSheafComplex R T) (n : Nat) :
    ((rSheafComplexPushforward R g).obj K).X n =
      (TopCat.Sheaf.pushforward (ModuleCat R) g).obj (K.X n) := rfl
