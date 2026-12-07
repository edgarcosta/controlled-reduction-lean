import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Abelian
import PoleReduction.DifferentialForms.SheafBaseLinear

/-! Shared interfaces for module sheaves, their sections, and cochain complexes. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace Projective.GeometricCohomology

/-- Sheaves of modules over the base ring on a topological space. -/
abbrev RSheaf (R : Type) [CommRing R] (T : TopCat) :=
  TopCat.Sheaf (ModuleCat.{0} R) T

/-- Cochain complexes of base-ring module sheaves in nonnegative degrees. -/
abbrev RSheafComplex (R : Type) [CommRing R] (T : TopCat) :=
  CochainComplex (RSheaf R T) Nat

/-- Sections of a module sheaf with scalars restricted along the scheme's base map. -/
abbrev SecR {R : Type} [CommRing R] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (M : X.Modules) (V : X.Opens) : ModuleCat R :=
  ((baseLinear pX).obj M).obj.obj (op V)

/-- The functor forgetting the structure sheaf's action on a module sheaf. -/
def moduleSheafToAbelian (X : Scheme) :
    X.Modules ⥤ TopCat.Sheaf AddCommGrpCat (TopCat.of X) :=
  SheafOfModules.toSheaf X.ringCatSheaf

/-- The functor forgetting the base ring's action on a sheaf of modules. -/
def rSheafToAbelian (R : Type) [CommRing R] (T : TopCat) :
    RSheaf R T ⥤ TopCat.Sheaf AddCommGrpCat T :=
  sheafCompose _ (forget₂ (ModuleCat R) AddCommGrpCat)

/-- Pushforward of nonnegative cochain complexes of base-ring module sheaves. -/
def rSheafComplexPushforward (R : Type) [CommRing R] {T S : TopCat} (g : T ⟶ S) :
    RSheafComplex R T ⥤ RSheafComplex R S :=
  (TopCat.Sheaf.pushforward (ModuleCat R) g).mapHomologicalComplex (ComplexShape.up Nat)

end Projective.GeometricCohomology
