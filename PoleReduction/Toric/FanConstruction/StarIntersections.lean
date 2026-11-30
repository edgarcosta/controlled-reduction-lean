import PoleReduction.Toric.FanConstruction.LocalStar

/-! # Common faces after subdivision along a two-ray face -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u

namespace Projective.ToricChart.FanConstruction

variable {I : Type u} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem repr_eq_on_common_ray (b c : LatticeBasis I)
    (hbc : Compatible b c) (w : Lattice I) (hb : InCone b w) (hc : InCone c w)
    (i j : I) (hij : b i = c j) : b.repr w i = c.repr w j := by
  classical
  rw [<- c.sum_repr_mul_repr b w j]
  simp_rw [mul_comm]
  rw [Finset.sum_eq_single i]
  next => simp [hij]
  next =>
    intro k _ hki
    by_cases hk : Membership.mem (Set.range c) (b k)
    next =>
      cases hk with
      | intro l hl =>
        have hlj : Not (l = j) := by
          intro h
          subst l
          exact hki (b.injective (hl.symm.trans hij.symm))
        simp [<- hl, hlj]
    next => rw [hbc w hb hc k hk, zero_mul]
  next => simp

private theorem parent_cone (b : LatticeBasis I) (i j : I) (hij : Not (i = j))
    (w : Lattice I) (hw : InCone (addRay b i j) w) : InCone b w :=
  (local_star_cover I b i j hij w).mpr (Or.inl hw)

private theorem child_coord_zero (b : LatticeBasis I) (i j : I) (hij : Not (i = j))
    (w : Lattice I) (hw : InCone (addRay b i j) w) (k : I)
    (hk : b.repr w k = 0) : (addRay b i j).repr w k = 0 := by
  have hc := (addRay_coordinates I b i j hij).2
  rw [hc]
  by_cases hkj : k = j
  next =>
    subst k
    have hi := parent_cone b i j hij w hw i
    have hj := hw j
    rw [hc] at hj
    simp only [ite_true] at hj
    simp only [ite_true]
    omega
  next => simp [hkj, hk]

omit [DecidableEq I] in
private theorem sum_cone (b : LatticeBasis I) (i j : I) :
    InCone b (b i + b j) := by
  classical
  intro k
  simpa only [map_add, Finsupp.add_apply] using
    add_nonneg (inCone_basis b i k) (inCone_basis b j k)

omit [DecidableEq I] in
private theorem rays_of_sum_in_cone (F : Fan I) (b c : LatticeBasis I)
    (hb : Membership.mem F.cones b) (hc : Membership.mem F.cones c)
    (i j : I) (hij : Not (i = j)) (hw : InCone c (b i + b j)) :
    Membership.mem (Set.range c) (b i) /\ Membership.mem (Set.range c) (b j) := by
  have hz := F.inter b hb c hc (b i + b j) (sum_cone b i j) hw
  constructor
  next =>
    by_contra h
    have hzero := hz i h
    simp [hij] at hzero
  next =>
    by_contra h
    have hzero := hz j h
    simp [Ne.symm hij] at hzero

theorem sum_ray_not_old (I : Type u) [Fintype I] [DecidableEq I] :
  forall (F : Fan I) (r s : Lattice I),
    (exists b, Membership.mem F.cones b /\ HasRays b r s) ->
    forall c, Membership.mem F.cones c -> Not (Membership.mem (Set.range c) (r + s)) := by
  intro F r s h c hc hsum
  cases h with
  | intro b hb =>
    cases hb.2.1 with
    | intro i hi =>
      cases hb.2.2.1 with
      | intro j hj =>
        subst r s
        have hrs := hb.2.2.2
        have hij : Not (i = j) := fun h => hrs (congrArg b h)
        cases hsum with
        | intro k hk =>
          have hw : InCone c (b i + b j) := by
            rw [<- hk]
            exact inCone_basis c k
          have hrays := rays_of_sum_in_cone F b c hb.1 hc i j hij hw
          cases hrays.1 with
          | intro l hl =>
            cases hrays.2 with
            | intro m hm =>
              have hlm : Not (l = m) := fun h =>
                hrs (hl.symm.trans ((congrArg c h).trans hm))
              have he : c.repr (c k) = c.repr (c l + c m) := by
                rw [hl, hm]
                exact congrArg c.repr hk
              have hel := congrArg (fun v => v l) he
              have hem := congrArg (fun v => v m) he
              simp only [map_add, Finsupp.add_apply, Module.Basis.repr_self_apply] at hel hem
              have hkl : k = l := by
                by_contra h
                simp [h, Ne.symm hlm] at hel
              subst k
              simp [hlm] at hem

omit [DecidableEq I] in
private theorem compatible_symm (b c : LatticeBasis I) (hbc : Compatible b c) :
    Compatible c b := by
  classical
  intro w hc hb j hj
  rw [<- c.sum_repr_mul_repr b w j]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : Membership.mem (Set.range c) (b i)
  next =>
    cases hi with
    | intro k hk =>
      have hkj : Not (k = j) := by
        intro h
        subst k
        exact hj (Exists.intro i hk.symm)
      simp [<- hk, hkj]
  next => rw [hbc w hb hc i hi, mul_zero]

private theorem compatible_child_unchanged (b c : LatticeBasis I)
    (hbc : Compatible b c) (i j : I) (hij : Not (i = j))
    (hunchanged : Not (HasRays c (b i) (b j))) : Compatible (addRay b i j) c := by
  intro w hw hc k hk
  have hb := parent_cone b i j hij w hw
  have hcoord := (addRay_coordinates I b i j hij).2
  by_cases hki : k = i
  next =>
    subst k
    have hmissing : Not (Membership.mem (Set.range c) (b i)) \/
        Not (Membership.mem (Set.range c) (b j)) := by
      by_contra h
      push Not at h
      exact hunchanged (And.intro h.1 (And.intro h.2 (b.injective.ne hij)))
    have hzero : b.repr w i = 0 := by
      rcases hmissing with hi | hj
      next => exact hbc w hb hc i hi
      next =>
        have hz := hbc w hb hc j hj
        have hle := hw j
        rw [hcoord] at hle
        simp only [ite_true] at hle
        have hnonneg := hb i
        omega
    simpa [hcoord, hij] using hzero
  next =>
    apply child_coord_zero b i j hij w hw k
    apply hbc w hb hc k
    simpa [((addRay_coordinates I b i j hij).1 k), hki] using hk

private theorem compatible_children_same (b c : LatticeBasis I)
    (hbc : Compatible b c) (i j l m : I) (hij : Not (i = j)) (hlm : Not (l = m))
    (hi : b i = c l) (hj : b j = c m) :
    Compatible (addRay b i j) (addRay c l m) := by
  intro w hw hv k hk
  have hb := parent_cone b i j hij w hw
  have hc := parent_cone c l m hlm w hv
  have hray := (addRay_coordinates I b i j hij).1
  have hsray := (addRay_coordinates I c l m hlm).1
  by_cases hki : k = i
  next =>
    exfalso
    apply hk
    apply Exists.intro l
    simp [hsray, hray, hki, hi, hj]
  next =>
    apply child_coord_zero b i j hij w hw k
    apply hbc w hb hc k
    intro h
    cases h with
    | intro t ht =>
      have htl : Not (t = l) := by
        intro h
        subst t
        exact hki (b.injective (ht.symm.trans hi.symm))
      apply hk
      exact Exists.intro t (by simp [hsray, hray, hki, htl, ht])

private theorem compatible_children_opposite (b c : LatticeBasis I)
    (hbc : Compatible b c) (i j l m : I) (hij : Not (i = j)) (hlm : Not (l = m))
    (hi : b i = c m) (hj : b j = c l) :
    Compatible (addRay b i j) (addRay c l m) := by
  intro w hw hv k hk
  have hb := parent_cone b i j hij w hw
  have hc := parent_cone c l m hlm w hv
  have hray := (addRay_coordinates I b i j hij).1
  have hsray := (addRay_coordinates I c l m hlm).1
  have hcoord := (addRay_coordinates I b i j hij).2
  by_cases hki : k = i
  next =>
    exfalso
    apply hk
    exact Exists.intro l (by simp [hsray, hray, hki, hi, hj, add_comm])
  next =>
    by_cases hkj : k = j
    next =>
      subst k
      have heqi := repr_eq_on_common_ray b c hbc w hb hc i m hi
      have heqj := repr_eq_on_common_ray b c hbc w hb hc j l hj
      have hle := hv m
      rw [(addRay_coordinates I c l m hlm).2] at hle
      simp only [ite_true] at hle
      have hnonneg := hw j
      rw [hcoord] at hnonneg
      rw [hcoord]
      simp only [ite_true] at hnonneg
      simp only [ite_true]
      omega
    next =>
      apply child_coord_zero b i j hij w hw k
      apply hbc w hb hc k
      intro h
      cases h with
      | intro t ht =>
        have htl : Not (t = l) := by
          intro h
          subst t
          exact hkj (b.injective (ht.symm.trans hj.symm))
        apply hk
        exact Exists.intro t (by simp [hsray, hray, hki, htl, ht])

private theorem children_cases (b : LatticeBasis I) (r s : Lattice I)
    (d : LatticeBasis I) (hd : Membership.mem (children b r s) d) :
    (d = b /\ Not (HasRays b r s)) \/
      exists i j, Not (i = j) /\ ((b i = r /\ b j = s) \/ (b i = s /\ b j = r)) /\
        d = addRay b i j := by
  classical
  by_cases h : HasRays b r s
  next =>
    rw [children, ite_eq_left h] at hd
    cases Finset.mem_biUnion.mp hd with
    | intro ij hd =>
      have hp := (Finset.mem_filter.mp hd.1).2
      rcases Finset.mem_insert.mp hd.2 with hd | hd
      next =>
        exact Or.inr (Exists.intro ij.1 (Exists.intro ij.2
          (And.intro hp.2.2 (And.intro (Or.inl (And.intro hp.1 hp.2.1)) hd))))
      next =>
        exact Or.inr (Exists.intro ij.2 (Exists.intro ij.1
          (And.intro (Ne.symm hp.2.2) (And.intro (Or.inr (And.intro hp.2.1 hp.1))
            (Finset.mem_singleton.mp hd)))))
  next => exact Or.inl (And.intro (by simpa [children, h] using hd) h)

omit [DecidableEq I] in
private theorem hasRays_of_pair (b c : LatticeBasis I) (r s : Lattice I)
    (i j : I) (hp : (b i = r /\ b j = s) \/ (b i = s /\ b j = r))
    (hc : HasRays c (b i) (b j)) : HasRays c r s := by
  rcases hp with hp | hp
  next => simpa only [hp.1, hp.2] using hc
  next =>
    rw [hp.1, hp.2] at hc
    exact And.intro hc.2.1 (And.intro hc.1 (Ne.symm hc.2.2))

private theorem children_compatible (b c : LatticeBasis I) (hbc : Compatible b c)
    (r s : Lattice I) (d e : LatticeBasis I)
    (hd : Membership.mem (children b r s) d) (he : Membership.mem (children c r s) e) :
    Compatible d e := by
  rcases children_cases b r s d hd with hd | hd
  next =>
    rw [hd.1]
    rcases children_cases c r s e he with he | he
    next => simpa only [he.1] using hbc
    next =>
      cases he with
      | intro l he =>
        cases he with
        | intro m he =>
          rw [he.2.2]
          apply compatible_symm
          apply compatible_child_unchanged c b (compatible_symm b c hbc) l m he.1
          exact fun h => hd.2 (hasRays_of_pair c b r s l m he.2.1 h)
  next =>
    cases hd with
    | intro i hd =>
      cases hd with
      | intro j hd =>
        rw [hd.2.2]
        rcases children_cases c r s e he with he | he
        next =>
          rw [he.1]
          apply compatible_child_unchanged b c hbc i j hd.1
          exact fun h => he.2 (hasRays_of_pair b c r s i j hd.2.1 h)
        next =>
          cases he with
          | intro l he =>
            cases he with
            | intro m he =>
              rw [he.2.2]
              rcases hd.2.1 with hp | hp <;> rcases he.2.1 with hq | hq
              next =>
                exact compatible_children_same b c hbc i j l m hd.1 he.1
                  (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm)
              next =>
                exact compatible_children_opposite b c hbc i j l m hd.1 he.1
                  (hp.1.trans hq.2.symm) (hp.2.trans hq.1.symm)
              next =>
                exact compatible_children_opposite b c hbc i j l m hd.1 he.1
                  (hp.1.trans hq.2.symm) (hp.2.trans hq.1.symm)
              next =>
                exact compatible_children_same b c hbc i j l m hd.1 he.1
                  (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm)

theorem star_intersections (I : Type u) [Fintype I] [DecidableEq I] :
  forall (F : Fan I) (r s : Lattice I),
    (exists b, Membership.mem F.cones b /\ HasRays b r s) ->
    forall b, Membership.mem (starCones F r s) b ->
      forall c, Membership.mem (starCones F r s) c -> Compatible b c := by
  classical
  intro F r s _ b hb c hc
  cases Finset.mem_biUnion.mp hb with
  | intro d hd =>
    cases Finset.mem_biUnion.mp hc with
    | intro e he =>
      exact children_compatible d e (F.inter d hd.1 e he.1) r s b c hd.2 he.2

end Projective.ToricChart.FanConstruction
