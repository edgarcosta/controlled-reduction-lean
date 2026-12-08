import PoleReduction.DifferentialForms.CommonResidue.RelativeStrictSNCPair

/-!
# Adaptedness of the actual atlas intersections

The opens are the intersections already defined by `inter`.  The inherited
adapted chart on any member restricts to each nonempty finite intersection.
The argument also permits an intersection with empty underlying space.
-/

noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry

variable {R : Type} [CommRing R] {n : Nat}
  (G : RelativeStrictSNCPair R n) (A : FiniteAdaptedAtlas G)

/-- Every actual nonempty finite intersection of an adapted atlas is adapted. -/
theorem inter_good (s : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)) :
    Good (beta G) G.boundary G.transverse (inter G A.toFiniteAffineCover s) := by
  classical
  letI : Nonempty s.val := s.property.to_subtype
  obtain ⟨V, hV, hgood⟩ := good_nonempty_intersections (beta G) G.boundary G.transverse
    (fun i : s.val => A.member i.val) (fun i => A.adapted i.val)
  have heq : V = inter G A.toFiniteAffineCover s := Subtype.ext hV
  exact heq ▸ hgood

end Projective.CommonResidue.GeometricSNC
