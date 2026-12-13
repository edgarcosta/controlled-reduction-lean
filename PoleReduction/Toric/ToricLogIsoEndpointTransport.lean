import Mathlib.CategoryTheory.Iso

/-!
# Transport of isomorphism projections between equal endpoints

These lemmas compare projections through equality of the endpoint objects.
They keep the isomorphisms abstract while eliminating the endpoint equalities.
-/

set_option autoImplicit false

open CategoryTheory

universe u v

namespace Projective.ToricLogIsoEndpointTransport

/-- Forward projections agree heterogeneously when the whole isomorphisms do. -/
theorem hom_heq {C : Type u} [Category.{v} C] {X Y X' Y' : C}
    (e : X ≅ Y) (e' : X' ≅ Y') (hX : X = X') (hY : Y = Y')
    (he : HEq e e') : HEq e.hom e'.hom := by
  cases hX
  cases hY
  cases he
  rfl

/-- Inverse projections agree heterogeneously when the whole isomorphisms do. -/
theorem inv_heq {C : Type u} [Category.{v} C] {X Y X' Y' : C}
    (e : X ≅ Y) (e' : X' ≅ Y') (hX : X = X') (hY : Y = Y')
    (he : HEq e e') : HEq e.inv e'.inv := by
  cases hX
  cases hY
  cases he
  rfl

/-- Composition respects heterogeneous equality of the objects and morphisms. -/
theorem comp_heq {C : Type u} [Category.{v} C] {X Y Z X' Y' Z' : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y') (g' : Y' ⟶ Z')
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  cases hX
  cases hY
  cases hZ
  cases hf
  cases hg
  rfl

#print axioms hom_heq
#print axioms inv_heq
#print axioms comp_heq

end Projective.ToricLogIsoEndpointTransport
