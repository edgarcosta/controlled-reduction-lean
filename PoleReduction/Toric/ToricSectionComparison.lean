import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! # Cohomology transfer along a comparison isomorphism

The homology functor sends the supplied comparison to an isomorphism in each degree.
-/

open CategoryTheory

namespace CochainComplex

/-- An isomorphism of cochain complexes transfers vanishing of cohomology in each degree. -/
theorem subsingleton_homology_of_iso {R : Type*} [CommRing R]
    (C D : CochainComplex (ModuleCat R) Nat) (e : C ≅ D) (a : Nat)
    (h : Subsingleton (D.homology a)) : Subsingleton (C.homology a) := by
  let eH : C.homology a ≅ D.homology a :=
    (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up Nat) a).mapIso e
  exact eH.toLinearEquiv.toEquiv.subsingleton_congr.mpr h

end CochainComplex
