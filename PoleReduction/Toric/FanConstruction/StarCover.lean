import PoleReduction.Toric.FanConstruction.LocalStar

/-! # Completeness and parent containment for star subdivisions -/

set_option autoImplicit false
noncomputable section
universe u

namespace Projective.ToricChart.FanConstruction

private theorem children_cover {I : Type u} [Fintype I] [DecidableEq I]
    (b : LatticeBasis I) (r s w : Lattice I) :
    InCone b w <-> exists c, Membership.mem (children b r s) c /\ InCone c w := by
  classical
  by_cases hrs : HasRays b r s
  · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hrs⟩ := hrs
    have hij : i ≠ j := fun h => hrs (hi.symm.trans ((congrArg b h).trans hj))
    rw [← hi, ← hj, children_pair b i j hij]
    simpa only [Finset.mem_insert, Finset.mem_singleton, or_and_right, exists_or,
      exists_eq_left] using local_star_cover I b i j hij w
  · simp [children, hrs]

theorem star_cover (I : Type u) [Fintype I] [DecidableEq I] :
  forall (F : Fan I) (r s : Lattice I) (w : Lattice I),
    exists b, Membership.mem (starCones F r s) b /\ InCone b w := by
  classical
  intro F r s w
  obtain ⟨c, hc, hw⟩ := F.complete w
  obtain ⟨b, hb, hw⟩ := (children_cover c r s w).mp hw
  exact ⟨b, Finset.mem_biUnion.mpr ⟨c, hc, hb⟩, hw⟩

theorem star_refinement (I : Type u) [Fintype I] [DecidableEq I] :
  forall (F : Fan I) (r s : Lattice I),
    forall b, Membership.mem (starCones F r s) b ->
      exists c, Membership.mem F.cones c /\ forall w, InCone b w -> InCone c w := by
  classical
  intro F r s b hb
  obtain ⟨c, hc, hb⟩ := Finset.mem_biUnion.mp hb
  exact ⟨c, hc, fun w hw => (children_cover c r s w).mpr ⟨b, hb, hw⟩⟩

end Projective.ToricChart.FanConstruction
