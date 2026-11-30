import PoleReduction.Projective.StandardIntersectionAnchorBasis

/-! # Actual intersection differential forms above the projective dimension -/

noncomputable section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

/-- The original intersection form module vanishes above its actual coordinate-basis rank. -/
theorem standardIntersectionForm_eq_zero_of_dim_lt (I : StandardIntersectionIndex n)
    (q : Nat) (hq : n < q) (w : Forms R (StandardIntersectionRing R n I.val) q) : w = 0 := by
  let b := (standardIntersectionAnchorBasis R n I I.anchor I.anchor_mem).exteriorPower q
  apply b.repr.injective
  apply Finsupp.ext
  intro s
  have hc := Finset.card_le_univ s.val
  rw [s.property, Fintype.card_fin] at hc
  omega

end Projective.Hypersurface
