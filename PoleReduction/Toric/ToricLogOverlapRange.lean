import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Ranges of specified open-immersion overlaps

The range calculation is proved for abstract schemes before it is specialized
to the fan gluing.  In particular, elaborating this calculation never unfolds
the concrete gluing construction or its chosen pullback isomorphism.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Projective.ToricLogOverlapRange

private theorem range_iso_comp {W V X : Scheme} (e : W ≅ V) (g : V ⟶ X) :
    Set.range (e.hom ≫ g) = Set.range g := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨e.hom w, rfl⟩
  · rintro ⟨v, rfl⟩
    refine ⟨e.inv v, ?_⟩
    change g (e.hom (e.inv v)) = g v
    apply congrArg g
    exact congrArg (fun k : V ⟶ V => k v) e.inv_hom_id

/-- A specified scheme isomorphic to the pullback of two open immersions has
the intersection of their images as the range of its structural morphism. -/
theorem range_overlap {W U V X : Scheme}
    (i : U ⟶ X) (j : V ⟶ X) [IsOpenImmersion i] [IsOpenImmersion j]
    (e : W ≅ pullback i j) (a : W ⟶ U)
    (ha : e.hom ≫ pullback.fst i j = a) :
    Set.range (a ≫ i) = Set.range i ∩ Set.range j := by
  rw [← ha, Category.assoc, range_iso_comp,
    IsOpenImmersion.range_pullback_to_base_of_left]

#print axioms range_overlap

end Projective.ToricLogOverlapRange
