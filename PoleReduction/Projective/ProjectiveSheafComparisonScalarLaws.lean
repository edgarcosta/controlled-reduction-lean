import PoleReduction.DifferentialForms.SheafCechComparison

/-!
# Pointwise scalar-restriction laws for projective comparisons

Restriction of scalars preserves the additive carrier of each complex component.
These opaque implications certify the two presentations while the complex is
abstract, before substituting the larger geometric Cech complexes. Their sole
compatibility hypothesis identifies the chosen additive map with the additive
map underlying the restricted linear map.
-/

open CategoryTheory

namespace Projective.GeometricCohomology.ComparisonEvaluation

variable {R S : Type} [CommRing R] [CommRing S] (rho : R →+* S)

theorem restrictedComplexApply_to_native
    {M : ModuleCat R} (C : CochainComplex (ModuleCat S) Nat) (m : Nat)
    (f : M ⟶ ((CechCoefficients.resComplex rho).obj C).X m)
    (g : M →+ C.X m)
    (hg : g = (show M →+ C.X m from f.hom.toAddMonoidHom))
    (x : M) (y : C.X m) (h : f x = y) : g x = y := by
  subst g
  exact h

theorem native_to_restrictedComplexApply
    {M : ModuleCat R} (C : CochainComplex (ModuleCat S) Nat) (m : Nat)
    (f : M ⟶ ((CechCoefficients.resComplex rho).obj C).X m)
    (g : M →+ C.X m)
    (hg : g = (show M →+ C.X m from f.hom.toAddMonoidHom))
    (x : M) (y : C.X m) (h : g x = y) : f x = y := by
  subst g
  exact h

end Projective.GeometricCohomology.ComparisonEvaluation
