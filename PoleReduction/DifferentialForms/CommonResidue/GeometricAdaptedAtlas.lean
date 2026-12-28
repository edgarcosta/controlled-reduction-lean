import PoleReduction.DifferentialForms.CommonResidue.SNCFiniteAtlas
import PoleReduction.DifferentialForms.CommonResidue.StrictSNCCoordinates

/-! Finite ordered adapted atlases and their actual affine intersections for strict SNC pairs. -/

open AlgebraicGeometry

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

/-- Properness makes the adapted affine cover finite; its members keep the original labels. -/
theorem exists_finiteAdaptedAtlas : Nonempty (FiniteAdaptedAtlas G) := by
  classical
  let := QuasiCompact.compactSpace_of_compactSpace G.toBase
  have h := snc_finite_adapted_atlas (beta G) G.boundary G.transverse
    (relativeStrictSNC_SNCAt G)
  let s := h.choose
  refine Nonempty.intro
    { card := s.card
      member := fun i => (s.equivFin.symm i).val
      covers := ?_
      adapted := fun i => h.choose_spec.2 _ (s.equivFin.symm i).property }
  intro x
  have hx := h.choose_spec.1 x
  refine Exists.intro (s.equivFin (Subtype.mk hx.choose hx.choose_spec.1)) ?_
  simpa only [Equiv.symm_apply_apply] using hx.choose_spec.2

/-- Adaptedness persists on nonempty index families, including spatially empty intersections. -/
theorem inter_good (A : FiniteAdaptedAtlas G)
    (s : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)) :
    Good (beta G) G.boundary G.transverse (inter G A.toFiniteAffineCover s) := by
  let : Nonempty s.val := s.property.to_subtype
  have h := good_nonempty_intersections (beta G) G.boundary G.transverse
    (fun i : s.val => A.member i.val) (fun i => A.adapted i.val)
  have hV : h.choose = inter G A.toFiniteAffineCover s :=
    Subtype.ext (h.choose_spec.1.trans (inter_val G A.toFiniteAffineCover s).symm)
  rw [<- hV]
  exact h.choose_spec.2

end Projective.CommonResidue.GeometricSNC
