import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Transport of module morphisms across equal schemes

These lemmas identify morphisms in the module categories of equal schemes
without unfolding the schemes or their module objects.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

namespace Projective.ToricLogSchemeIsoTransport

/-- Forward projections agree after identifying schemes, objects, and isomorphisms. -/
theorem iso_hom_heq {S T : Scheme.{u}} (hST : S = T)
    {M N : S.Modules} {M' N' : T.Modules}
    (hM : HEq M M') (hN : HEq N N')
    (e : M ≅ N) (e' : M' ≅ N') (he : HEq e e') :
    HEq e.hom e'.hom := by
  cases hST
  cases hM
  cases hN
  cases he
  rfl

/-- Composition respects heterogeneous equality across equal schemes. -/
theorem comp_heq {S T : Scheme.{u}} (hST : S = T)
    {M N P : S.Modules} {M' N' P' : T.Modules}
    (hM : HEq M M') (hN : HEq N N') (hP : HEq P P')
    (f : M ⟶ N) (g : N ⟶ P) (f' : M' ⟶ N') (g' : N' ⟶ P')
    (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  cases hST
  cases hM
  cases hN
  cases hP
  cases hf
  cases hg
  rfl

#print axioms iso_hom_heq
#print axioms comp_heq

end Projective.ToricLogSchemeIsoTransport
