import Mathlib.AlgebraicGeometry.AffineScheme

/-! Compactness gives a finite affine cover satisfying any locally available predicate. -/

set_option autoImplicit false

open AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

theorem exists_finite_affine_cover_of_locally_good (X : Scheme) [CompactSpace X]
    (Good : X.affineOpens -> Prop)
    (hlocal : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧ Good U) :
    ∃ s : Finset X.affineOpens,
      (∀ x : X, ∃ U ∈ s, x ∈ U.val) ∧ ∀ U ∈ s, Good U := by
  classical
  obtain ⟨s, hsGood, hsFinite, hsCover⟩ :=
    isCompact_univ.elim_finite_subcover_image
      (b := {U : X.affineOpens | Good U}) (c := fun U => (U.val : Set X))
      (fun U _ => U.val.isOpen) (by
        intro x _
        obtain ⟨U, hxU, hGood⟩ := hlocal x
        exact Set.mem_iUnion₂.mpr ⟨U, hGood, hxU⟩)
  refine ⟨hsFinite.toFinset, ?_, ?_⟩
  · intro x
    simpa using Set.mem_iUnion₂.mp (hsCover (Set.mem_univ x))
  · intro U hU
    exact hsGood (hsFinite.mem_toFinset.mp hU)

end AlgebraicGeometry.Scheme
