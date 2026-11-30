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
  next =>
    rw [children, ite_eq_left hrs]
    constructor
    next =>
      intro hw
      cases hrs.1 with
      | intro i hi =>
        cases hrs.2.1 with
        | intro j hj =>
          have hij : Not (i = j) := by
            intro h
            apply hrs.2.2
            rw [<- hi, <- hj, h]
          have hmem : Membership.mem ((Finset.univ : Finset (Prod I I)).filter
              (fun ij => b ij.1 = r /\ b ij.2 = s /\ Not (ij.1 = ij.2))) (i, j) := by
            simp [hi, hj, hij]
          rcases (local_star_cover I b i j hij w).mp hw with hw | hw
          next =>
            refine Exists.intro (addRay b i j) (And.intro ?_ hw)
            exact Finset.mem_biUnion.mpr (Exists.intro (i, j) (And.intro hmem (by simp)))
          next =>
            refine Exists.intro (addRay b j i) (And.intro ?_ hw)
            exact Finset.mem_biUnion.mpr (Exists.intro (i, j) (And.intro hmem (by simp)))
    next =>
      intro h
      cases h with
      | intro c hc =>
        cases Finset.mem_biUnion.mp hc.1 with
        | intro ij hij =>
          have hne : Not (ij.1 = ij.2) := (Finset.mem_filter.mp hij.1).2.2.2
          rcases Finset.mem_insert.mp hij.2 with h | h
          next =>
            rw [h] at hc
            exact (local_star_cover I b ij.1 ij.2 hne w).mpr (Or.inl hc.2)
          next =>
            rw [Finset.mem_singleton.mp h] at hc
            exact (local_star_cover I b ij.1 ij.2 hne w).mpr (Or.inr hc.2)
  next =>
    simp [children, hrs]

theorem star_cover (I : Type u) [Fintype I] [DecidableEq I] :
  forall (F : Fan I) (r s : Lattice I) (w : Lattice I),
    exists b, Membership.mem (starCones F r s) b /\ InCone b w := by
  classical
  intro F r s w
  cases F.complete w with
  | intro c hc =>
    cases (children_cover c r s w).mp hc.2 with
    | intro b hb =>
      refine Exists.intro b (And.intro ?_ hb.2)
      exact Finset.mem_biUnion.mpr (Exists.intro c (And.intro hc.1 hb.1))

theorem star_refinement (I : Type u) [Fintype I] [DecidableEq I] :
  forall (F : Fan I) (r s : Lattice I),
    forall b, Membership.mem (starCones F r s) b ->
      exists c, Membership.mem F.cones c /\ forall w, InCone b w -> InCone c w := by
  classical
  intro F r s b hb
  cases Finset.mem_biUnion.mp hb with
  | intro c hc =>
    refine Exists.intro c (And.intro hc.1 ?_)
    intro w hw
    exact (children_cover c r s w).mpr (Exists.intro b (And.intro hc.2 hw))

end Projective.ToricChart.FanConstruction
