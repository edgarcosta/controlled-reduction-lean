import PoleReduction.Toric.FanConstruction.StarIntersections
import PoleReduction.Toric.FanConstruction.StarCover
import PoleReduction.Toric.FanConstruction.WeightDescent

/-!
A mixed cone of greatest width supplies two rays that remain extrema in every
cone containing them. Each affected parent contributes two children of smaller
score, so the sum of powers of three strictly decreases after subdivision.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u

namespace Projective.ToricChart.FanConstruction

variable {I : Type u} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem mixed_of_not_coherent (b : LatticeBasis I) (u : Lattice I)
    (h : Not (Coherent b u)) : Mixed (weights b u) := by
  simp only [Coherent, not_or, not_forall, not_le] at h
  cases h
  rename_i hj hi
  cases hj
  rename_i j hj
  cases hi
  rename_i i hi
  exact Exists.intro i (Exists.intro j (And.intro hi hj))

omit [Fintype I] [DecidableEq I] in
private theorem extreme_indices [Finite I] (a : I -> Int) (h : Mixed a) :
    exists i j, 0 < a i /\ a j < 0 /\ forall k, a j <= a k /\ a k <= a i := by
  let := Fintype.ofFinite I
  cases h
  rename_i p hp
  cases hp
  rename_i n hn
  cases hn
  rename_i hp hn
  have hne : (Finset.univ : Finset I).Nonempty := Exists.intro p (Finset.mem_univ p)
  obtain hm := Finset.exists_max_image Finset.univ a hne
  cases hm
  rename_i i hi
  have hi := hi.2
  obtain hm := Finset.exists_max_image Finset.univ (fun k => -a k) hne
  cases hm
  rename_i j hj
  have hj := hj.2
  refine Exists.intro i (Exists.intro j (And.intro ?_ (And.intro ?_ ?_)))
  next => exact lt_of_lt_of_le hp (hi p (Finset.mem_univ p))
  next =>
    have := hj n (Finset.mem_univ n)
    omega
  next =>
    intro k
    have := hj k (Finset.mem_univ k)
    exact And.intro (by omega) (hi k (Finset.mem_univ k))

omit [DecidableEq I] in
private theorem width_of_extremes (a : I -> Int) (i j : I)
    (h : forall k, a j <= a k /\ a k <= a i) :
    width a = (a i).toNat + (-a j).toNat := by
  have hp : positivePeak a = (a i).toNat := by
    apply le_antisymm
    next => exact Finset.sup_le (fun k _ => Int.toNat_le_toNat (h k).2)
    next => exact Finset.le_sup (f := fun k => (a k).toNat) (Finset.mem_univ i)
  have hn : negativePeak a = (-a j).toNat := by
    apply le_antisymm
    next =>
      apply Finset.sup_le
      intro k _
      exact Int.toNat_le_toNat (by have := (h k).1; omega)
    next => exact Finset.le_sup (f := fun k => (-a k).toNat) (Finset.mem_univ j)
  simp only [width, hp, hn]

theorem maximal_pair_exists (I : Type u) [Fintype I] [DecidableEq I] :
  forall (F : Fan I) (u : Lattice I),
    (exists b, Membership.mem F.cones b /\ Not (Coherent b u)) ->
    exists r s, MaximalPair F u r s := by
  classical
  intro F u h
  cases h
  rename_i b hb
  cases hb
  rename_i hb hnot
  let mixedCones := F.cones.filter (fun c => Mixed (weights c u))
  have hne : mixedCones.Nonempty :=
    Exists.intro b (Finset.mem_filter.mpr (And.intro hb (mixed_of_not_coherent b u hnot)))
  obtain hm := Finset.exists_max_image mixedCones (fun c => width (weights c u)) hne
  cases hm
  rename_i c hc
  cases hc
  rename_i hc hmax
  have hc' := Finset.mem_filter.mp hc
  obtain he := extreme_indices (weights c u) hc'.2
  cases he
  rename_i i he
  cases he
  rename_i j he
  cases he
  rename_i hi he
  cases he
  rename_i hj hbounds
  refine Exists.intro (c i) (Exists.intro (c j)
    (And.intro (Exists.intro c (And.intro hc'.1 ?_)) (And.intro hi (And.intro hj ?_))))
  next =>
    refine And.intro (Exists.intro i rfl) (And.intro (Exists.intro j rfl) ?_)
    intro heq
    have : weights c u i = weights c u j := congrArg (dotProduct u) heq
    omega
  next =>
    intro d hd hm
    simpa only [width_of_extremes (weights c u) i j hbounds, weights] using
      hmax d (Finset.mem_filter.mpr (And.intro hd hm))

omit [DecidableEq I] in
private theorem affected_extremes (F : Fan I) (u r s : Lattice I)
    (h : MaximalPair F u r s) (b : LatticeBasis I) (hb : Membership.mem F.cones b)
    (i j : I) (hi : b i = r) (hj : b j = s) :
    forall k, weights b u j <= weights b u k /\ weights b u k <= weights b u i := by
  have hpos : 0 < weights b u i := by simpa only [weights, hi] using h.2.1
  have hneg : weights b u j < 0 := by simpa only [weights, hj] using h.2.2.1
  have hw := h.2.2.2 b hb (Exists.intro i (Exists.intro j (And.intro hpos hneg)))
  have hp : (weights b u i).toNat <= positivePeak (weights b u) :=
    Finset.le_sup (f := fun k => (weights b u k).toNat) (Finset.mem_univ i)
  have hn : (-weights b u j).toNat <= negativePeak (weights b u) :=
    Finset.le_sup (f := fun k => (-weights b u k).toNat) (Finset.mem_univ j)
  have hw' : positivePeak (weights b u) + negativePeak (weights b u) <=
      (weights b u i).toNat + (-weights b u j).toNat := by
    simpa only [width, weights, hi, hj] using hw
  intro k
  have hpk : (weights b u k).toNat <= positivePeak (weights b u) :=
    Finset.le_sup (f := fun l => (weights b u l).toNat) (Finset.mem_univ k)
  have hnk : (-weights b u k).toNat <= negativePeak (weights b u) :=
    Finset.le_sup (f := fun l => (-weights b u l).toNat) (Finset.mem_univ k)
  constructor <;> omega

private theorem weights_addRay (b : LatticeBasis I) (u : Lattice I) (i j : I)
    (hij : Not (i = j)) : weights (addRay b i j) u =
      Function.update (weights b u) i (weights b u i + weights b u j) := by
  funext k
  rw [weights, (addRay_coordinates I b i j hij).1]
  by_cases hk : k = i
  next =>
    subst k
    simp [Function.update_self, weights, dotProduct_add]
  next => simp [hk, weights]

open scoped Classical in
private theorem children_pair (b : LatticeBasis I) (i j : I) (hij : Not (i = j)) :
    children b (b i) (b j) = {addRay b i j, addRay b j i} := by
  classical
  have h : HasRays b (b i) (b j) :=
    And.intro (Exists.intro i rfl) (And.intro (Exists.intro j rfl) (b.injective.ne hij))
  rw [children, ite_eq_left h]
  ext c
  constructor
  next =>
    intro hc
    obtain hm := Finset.mem_biUnion.mp hc
    cases hm
    rename_i ij hm
    cases hm
    rename_i hij' hc
    have hp := (Finset.mem_filter.mp hij').2
    have hi := b.injective hp.1
    have hj := b.injective hp.2.1
    simpa only [hi, hj] using hc
  next =>
    intro hc
    apply Finset.mem_biUnion.mpr
    exact Exists.intro (i, j) (And.intro (by simp [hij]) hc)

private theorem affected_cost_lt (F : Fan I) (u r s : Lattice I)
    (h : MaximalPair F u r s) (b : LatticeBasis I) (hb : Membership.mem F.cones b)
    (hrays : HasRays b r s) :
    (children b r s).sum (fun c => 3 ^ score (weights c u)) < 3 ^ score (weights b u) := by
  classical
  cases hrays.1
  rename_i i hi
  cases hrays.2.1
  rename_i j hj
  have hij : Not (i = j) := fun heq => hrays.2.2 (hi.symm.trans ((congrArg b heq).trans hj))
  have hs := score_decreases I (weights b u) i j
    (by simpa only [weights, hi] using h.2.1)
    (by simpa only [weights, hj] using h.2.2.1)
    (affected_extremes F u r s h b hb i j hi hj)
  have hs1 : score (weights (addRay b i j) u) < score (weights b u) := by
    simpa only [weights_addRay b u i j hij] using hs.1
  have hs2 : score (weights (addRay b j i) u) < score (weights b u) := by
    simpa only [weights_addRay b u j i (Ne.symm hij), add_comm] using hs.2
  have hc := two_powers_lt _ _ _ hs1 hs2
  rw [<- hi, <- hj, children_pair b i j hij]
  have hsum : ({addRay b i j, addRay b j i} : Finset (LatticeBasis I)).sum
      (fun c => 3 ^ score (weights c u)) <=
      3 ^ score (weights (addRay b i j) u) + 3 ^ score (weights (addRay b j i) u) := by
    by_cases heq : addRay b i j = addRay b j i
    next => simp [heq]
    next => rw [Finset.sum_pair heq]
  exact lt_of_le_of_lt hsum hc

private theorem sum_biUnion_bound {A B : Type*} [DecidableEq B]
    (s : Finset A) (t : A -> Finset B) (f : B -> Nat) :
    (s.biUnion t).sum f <= s.sum (fun a => (t a).sum f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := @Finset.sum_union_inter B Nat (t a) (s.biUnion t) _ f _
    change (Union.union (t a) (s.biUnion t)).sum f +
      (Inter.inter (t a) (s.biUnion t)).sum f = (t a).sum f + (s.biUnion t).sum f at h
    omega

theorem star_cost_decreases (I : Type u) [Fintype I] [DecidableEq I] :
  forall (F : Fan I) (u r s : Lattice I), MaximalPair F u r s ->
    (starCones F r s).sum (fun b => 3 ^ score (weights b u)) < cost F u := by
  classical
  intro F u r s h
  apply lt_of_le_of_lt (sum_biUnion_bound F.cones (fun b => children b r s)
    (fun b => 3 ^ score (weights b u)))
  apply Finset.sum_lt_sum
  next =>
    intro b hb
    by_cases hrays : HasRays b r s
    next => exact (affected_cost_lt F u r s h b hb hrays).le
    next => simp [children, hrays]
  next =>
    cases h.1
    rename_i b hb
    cases hb
    rename_i hb hrays
    exact Exists.intro b (And.intro hb (affected_cost_lt F u r s h b hb hrays))

theorem improving_refinement (I : Type u) [Fintype I] [DecidableEq I] :
  forall (F : Fan I) (u : Lattice I),
    (exists b, Membership.mem F.cones b /\ Not (Coherent b u)) ->
    exists G : Fan I, Refines G F /\ cost G u < cost F u := by
  intro F u h
  obtain hp := maximal_pair_exists I F u h
  cases hp
  rename_i r hp
  cases hp
  rename_i s hp
  let G : Fan I := {
    cones := starCones F r s
    inter := star_intersections I F r s hp.1
    complete := star_cover I F r s
  }
  exact Exists.intro G (And.intro (star_refinement I F r s)
    (star_cost_decreases I F u r s hp))

end Projective.ToricChart.FanConstruction
