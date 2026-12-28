import Mathlib.CategoryTheory.Iso

/-!
# Projections of three composed isomorphisms

These identities keep the ambient objects and isomorphisms abstract.  Their
specializations expose the factors of an affine logarithmic comparison without
simplifying its constituent sheaf constructions.
-/

set_option autoImplicit false

open CategoryTheory

universe u v u' v'

namespace Projective.ToricLogIsoProjections

/-- The inverse of three composed isomorphisms, with composition associated
to the right. -/
theorem trans_three_inv {C : Type u} [Category.{v} C] {W X Y Z : C}
    (a : W ≅ X) (b : X ≅ Y) (c : Y ≅ Z) :
    (a ≪≫ b ≪≫ c).inv = c.inv ≫ b.inv ≫ a.inv := by
  change (c.inv ≫ b.inv) ≫ a.inv = c.inv ≫ b.inv ≫ a.inv
  exact Category.assoc _ _ _

/-- The forward map of three composed isomorphisms. -/
theorem trans_three_hom {C : Type u} [Category.{v} C] {W X Y Z : C}
    (a : W ≅ X) (b : X ≅ Y) (c : Y ≅ Z) :
    (a ≪≫ b ≪≫ c).hom = a.hom ≫ b.hom ≫ c.hom := rfl

/-- Expose an inverse projection only after identifying the whole isomorphism.
The equality premise can be reflexive when a named isomorphism is defined as
the displayed composition. -/
theorem inv_of_eq_trans_three {C : Type u} [Category.{v} C] {W X Y Z : C}
    (e : W ≅ Z) (a : W ≅ X) (b : X ≅ Y) (c : Y ≅ Z)
    (h : e = a ≪≫ b ≪≫ c) :
    e.inv = c.inv ≫ b.inv ≫ a.inv := by
  rw [h]
  exact trans_three_inv a b c

/-- Expose a forward projection from an equality of whole isomorphisms. -/
theorem hom_of_eq_trans_three {C : Type u} [Category.{v} C] {W X Y Z : C}
    (e : W ≅ Z) (a : W ≅ X) (b : X ≅ Y) (c : Y ≅ Z)
    (h : e = a ≪≫ b ≪≫ c) :
    e.hom = a.hom ≫ b.hom ≫ c.hom := by
  rw [h]
  exact trans_three_hom a b c

/-- Expose a comparison followed by the image of an isomorphism, using a
separate formula for the functor on its forward morphism. -/
theorem hom_of_eq_trans_mapIso
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (G : D ⥤ C) {X : C} {Y Z : D}
    (e : X ≅ G.obj Z) (a : X ≅ G.obj Y) (b : Y ≅ Z)
    (h : e = a ≪≫ G.mapIso b)
    (t : G.obj Y ⟶ G.obj Z) (ht : G.map b.hom = t) :
    e.hom = a.hom ≫ t := by
  rw [h, Iso.trans_hom, Functor.mapIso_hom, ht]

#print axioms trans_three_inv
#print axioms trans_three_hom
#print axioms inv_of_eq_trans_three
#print axioms hom_of_eq_trans_three
#print axioms hom_of_eq_trans_mapIso

end Projective.ToricLogIsoProjections
