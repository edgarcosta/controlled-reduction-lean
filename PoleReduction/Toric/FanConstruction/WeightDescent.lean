import PoleReduction.Toric.FanConstruction.Basic

/-!
The score records both width and the number of extreme coordinates, so a split
still decreases it when repeated extrema keep the width fixed.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u
namespace Projective.ToricChart.FanConstruction

variable {I : Type u} [Fintype I]

private theorem weight_bounds (a : I -> Int) (k : I) :
    -(negativePeak a : Int) <= a k /\ a k <= (positivePeak a : Int) := by
  have hp : (a k).toNat <= positivePeak a :=
    Finset.le_sup (f := fun l => (a l).toNat) (Finset.mem_univ k)
  have hn : (-a k).toNat <= negativePeak a :=
    Finset.le_sup (f := fun l => (-a l).toNat) (Finset.mem_univ k)
  omega

theorem peaks_of_extremes (a : I → Int) (i j : I)
    (h : ∀ k, a j ≤ a k ∧ a k ≤ a i) :
    positivePeak a = (a i).toNat ∧ negativePeak a = (-a j).toNat := by
  constructor
  · exact le_antisymm (Finset.sup_le fun k _ => Int.toNat_le_toNat (h k).2)
      (Finset.le_sup (f := fun k => (a k).toNat) (Finset.mem_univ i))
  · exact le_antisymm (Finset.sup_le fun k _ => Int.toNat_le_toNat (neg_le_neg (h k).1))
      (Finset.le_sup (f := fun k => (-a k).toNat) (Finset.mem_univ j))

variable [DecidableEq I]

private theorem score_update_lt (a : I -> Int) (k : I) (x : Int)
    (hx : -(negativePeak a : Int) < x /\ x < (positivePeak a : Int))
    (hk : a k = (positivePeak a : Int) \/ a k = -(negativePeak a : Int)) :
    score (Function.update a k x) < score a := by
  classical
  let b := Function.update a k x
  have hb (l : I) : -(negativePeak a : Int) <= b l /\
      b l <= (positivePeak a : Int) := by
    by_cases hl : l = k
    case pos =>
      subst l
      simpa [b] using And.intro (le_of_lt hx.1) (le_of_lt hx.2)
    case neg =>
      simpa [b, Function.update_of_ne hl] using weight_bounds a l
  have hp : positivePeak b <= positivePeak a := by
    apply Finset.sup_le
    intro l _
    have := (hb l).2
    omega
  have hn : negativePeak b <= negativePeak a := by
    apply Finset.sup_le
    intro l _
    have := (hb l).1
    omega
  have hw : width b <= width a := Nat.add_le_add hp hn
  have hc : extremeCount b <= Fintype.card I := by
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  by_cases heq : width b = width a
  case pos =>
    have hp_eq : positivePeak b = positivePeak a := by
      unfold width at heq
      omega
    have hn_eq : negativePeak b = negativePeak a := by
      unfold width at heq
      omega
    have hcount : extremeCount b < extremeCount a := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_exists_subset_erase.mpr
      refine Exists.intro k (And.intro (by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hk) ?_)
      intro l hl
      have hl' : b l = (positivePeak a : Int) \/ b l = -(negativePeak a : Int) := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hp_eq, hn_eq] using hl
      have hlk : Not (l = k) := by
        intro h
        subst l
        simp only [b, Function.update_self] at hl'
        omega
      apply Finset.mem_erase.mpr
      refine And.intro hlk ?_
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, b,
        Function.update_of_ne hlk] using hl'
    change width b * (Fintype.card I + 1) + extremeCount b <
      width a * (Fintype.card I + 1) + extremeCount a
    rw [heq]
    omega
  case neg =>
    have hstep : (width b + 1) * (Fintype.card I + 1) <=
        width a * (Fintype.card I + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    change width b * (Fintype.card I + 1) + extremeCount b <
      width a * (Fintype.card I + 1) + extremeCount a
    nlinarith

theorem score_decreases (I : Type u) [Fintype I] [DecidableEq I] :
    forall (a : I -> Int) (i j : I), 0 < a i -> a j < 0 ->
      (forall k, a j <= a k /\ a k <= a i) ->
      score (Function.update a i (a i + a j)) < score a /\
      score (Function.update a j (a i + a j)) < score a := by
  intro a i j hi hj hbounds
  obtain ⟨hp, hn⟩ := peaks_of_extremes a i j hbounds
  have hpi : (positivePeak a : Int) = a i := by rw [hp]; omega
  have hnj : -(negativePeak a : Int) = a j := by rw [hn]; omega
  have hx : -(negativePeak a : Int) < a i + a j /\
      a i + a j < (positivePeak a : Int) := by
    rw [hpi, hnj]
    omega
  exact And.intro (score_update_lt a i _ hx (Or.inl hpi.symm))
    (score_update_lt a j _ hx (Or.inr hnj.symm))

theorem two_powers_lt :
    forall a b c : Nat, a < c -> b < c -> 3 ^ a + 3 ^ b < 3 ^ c := by
  intro a b c ha hb
  cases c with
  | zero => omega
  | succ c =>
    have ha' : a <= c := by omega
    have hb' : b <= c := by omega
    have hpa : 3 ^ a <= 3 ^ c := Nat.pow_le_pow_right (by decide) ha'
    have hpb : 3 ^ b <= 3 ^ c := Nat.pow_le_pow_right (by decide) hb'
    have hpos : 0 < 3 ^ c := by positivity
    rw [pow_succ]
    omega

end Projective.ToricChart.FanConstruction
