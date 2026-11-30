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
  · rw [children, ite_eq_left hrs]
    constructor
    · intro hw
      obtain ⟨i, hi⟩ := hrs.1
      obtain ⟨j, hj⟩ := hrs.2.1
      have hij : i ≠ j := fun h => hrs.2.2 (hi.symm.trans ((congrArg b h).trans hj))
      have hmem : (i, j) ∈ (Finset.univ : Finset (I × I)).filter
          (fun ij => b ij.1 = r ∧ b ij.2 = s ∧ ij.1 ≠ ij.2) := by
        simp [hi, hj, hij]
      rcases (local_star_cover I b i j hij w).mp hw with hw | hw
      · exact ⟨addRay b i j, Finset.mem_biUnion.mpr ⟨(i, j), hmem, by simp⟩, hw⟩
      · exact ⟨addRay b j i, Finset.mem_biUnion.mpr ⟨(i, j), hmem, by simp⟩, hw⟩
    · rintro ⟨c, hc, hw⟩
      obtain ⟨⟨i, j⟩, hij, hc⟩ := Finset.mem_biUnion.mp hc
      have hne := (Finset.mem_filter.mp hij).2.2.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact (local_star_cover I b i j hne w).mpr (Or.inl hw)
      · exact (local_star_cover I b i j hne w).mpr (Or.inr hw)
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
