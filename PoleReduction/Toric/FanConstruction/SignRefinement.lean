import PoleReduction.Toric.FanConstruction.GlobalDescent

/-!
Refine a fan until finitely many integral functionals have coherent signs.
For a nonempty finite support, coherence of its differences gives a point
that minimizes the pairing with every ray of a cone at once.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u

namespace Projective.ToricChart.FanConstruction

theorem coherent_refinement (I : Type u) [Fintype I] [DecidableEq I] :
  forall (F : Fan I) (u : Lattice I),
    exists G : Fan I, Refines G F /\ Adapted G {u} := by
  classical
  intro F u
  induction hn : cost F u using Nat.strong_induction_on generalizing F with
  | h n ih =>
    by_cases ha : Adapted F {u}
    next =>
      exact Exists.intro F (And.intro (fun b hb =>
        Exists.intro b (And.intro hb (fun _ hw => hw))) ha)
    next =>
      have hbad : exists b, Membership.mem F.cones b /\ Not (Coherent b u) := by
        by_contra hbad
        apply ha
        intro b hb v hv
        have hv : v = u := Finset.mem_singleton.mp hv
        subst v
        by_contra hnot
        exact hbad (Exists.intro b (And.intro hb hnot))
      obtain hG := improving_refinement I F u hbad
      cases hG
      rename_i G hG
      cases hG
      rename_i hGF hcost
      obtain hH := ih (cost G u) (by omega) G rfl
      cases hH
      rename_i H hH
      cases hH
      rename_i hHG hH
      exact Exists.intro H (And.intro (refines_trans I F G H hHG hGF) hH)

theorem finite_sign_refinement (I : Type u) [Fintype I] [DecidableEq I] :
  forall (F : Fan I) (U : Finset (Lattice I)),
    exists G : Fan I, Refines G F /\ Adapted G U := by
  classical
  intro F U
  induction U using Finset.induction_on generalizing F with
  | empty =>
    refine Exists.intro F (And.intro ?_ ?_)
    next => exact fun b hb => Exists.intro b (And.intro hb (fun _ hw => hw))
    next => simp [Adapted]
  | @insert u U hu ih =>
    obtain hG := ih F
    cases hG
    rename_i G hG
    cases hG
    rename_i hGF hGU
    obtain hH := coherent_refinement I G u
    cases hH
    rename_i H hH
    cases hH
    rename_i hHG hHu
    refine Exists.intro H (And.intro (refines_trans I F G H hHG hGF) ?_)
    have hHU := adapted_of_refines I G H U hHG hGU
    intro b hb v hv
    rcases Finset.mem_insert.mp hv with hv | hv
    next =>
      subst v
      exact hHu b hb u (Finset.mem_singleton_self u)
    next => exact hHU b hb v hv

theorem common_minimizer (I : Type u) [Fintype I] [DecidableEq I] :
  forall (S : Finset (Lattice I)), S.Nonempty ->
    forall (b : LatticeBasis I),
      (forall u, Membership.mem (Differences S) u -> Coherent b u) ->
      exists v, Membership.mem S v /\
        forall u, Membership.mem S u -> forall i, 0 <= dotProduct (u - v) (b i) := by
  classical
  intro S hS b hcoh
  obtain hm := Finset.exists_min_image S
    (fun v => dotProduct v (Finset.univ.sum b)) hS
  cases hm
  rename_i v hm
  cases hm
  rename_i hv hmin
  refine Exists.intro v (And.intro hv ?_)
  intro u hu
  have hd : Membership.mem (Differences S) (u - v) :=
    Finset.mem_image.mpr (Exists.intro (u, v)
      (And.intro (Finset.mem_product.mpr (And.intro hu hv)) rfl))
  rcases hcoh (u - v) hd with hpos | hneg
  next => exact hpos
  next =>
    have hsum : 0 <= Finset.univ.sum (fun i => dotProduct (u - v) (b i)) := by
      have hm := hmin u hu
      rw [<- dotProduct_sum, sub_dotProduct]
      exact sub_nonneg.mpr hm
    intro i
    have hle := Finset.sum_le_sum_of_subset_of_nonpos
      (s := {i}) (f := fun j => dotProduct (u - v) (b j))
      (Finset.subset_univ _) (fun j _ _ => hneg j)
    simpa only [Finset.sum_singleton] using le_trans hsum hle

end Projective.ToricChart.FanConstruction
