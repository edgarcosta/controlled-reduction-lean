import PoleReduction.Projective.ExteriorAnchorIntegralCoefficients

/-!
# Exterior coefficients of supported wedges of basis vectors

These lemmas record the literal determinant coefficients and their support.
No linear independence or field assumption on the original coefficient ring
is needed beyond the given module basis.
-/

noncomputable section
open scoped BigOperators

namespace Projective.DifferentialForms

universe u v w z
variable (R : Type u) (A : Type v) (M : Type w)
  [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]
  {sigma : Type z} [LinearOrder sigma]

/-- Exterior coefficients of arbitrary wedges of basis vectors come from the base ring. -/
theorem exteriorCoefficient_basis_integral (b : Module.Basis sigma A M) (q : Nat)
    (v : Fin q → sigma) (s : Set.powersetCard sigma q) :
    ∃ c : R, (b.exteriorPower q).repr
      (exteriorPower.ιMulti A q (fun k => b (v k))) s = algebraMap R A c := by
  classical
  let m : Matrix (Fin q) (Fin q) R := fun k l =>
    if Set.powersetCard.ofFinEmbEquiv.symm s l = v k then 1 else 0
  refine ⟨m.det, ?_⟩
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti, RingHom.map_det]
  congr 1
  ext k l
  change b.coord (Set.powersetCard.ofFinEmbEquiv.symm s l) (b (v k)) = algebraMap R A (m k l)
  simp [m, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]

omit [Algebra R A] [CommRing R] in
/-- A wedge of supported basis vectors has no exterior coordinate outside that support. -/
theorem exteriorCoefficient_basis_supported (b : Module.Basis sigma A M) (q : Nat)
    (I : Finset sigma) (v : Fin q → sigma) (hv : ∀ k, v k ∈ I)
    (s : Set.powersetCard sigma q) (hs : ¬s.val ⊆ I) :
    (b.exteriorPower q).repr (exteriorPower.ιMulti A q (fun k => b (v k))) s = 0 := by
  classical
  obtain ⟨j, hjs, hj⟩ := Finset.not_subset.mp hs
  obtain ⟨l, hl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s j).mpr hjs
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  apply Matrix.det_eq_zero_of_column_eq_zero l
  intro k
  have hne : Set.powersetCard.ofFinEmbEquiv.symm s l ≠ v k := by
    intro he
    exact hj ((he.symm.trans hl) ▸ hv k)
  simp [Module.Basis.coord_apply, hne]

end Projective.DifferentialForms
