import PoleReduction.Arithmetic.PoleDenominators
import Mathlib.Data.Finset.Max
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Attaining the pole exponent

Selecting the largest valuations attains every capped prime-power count at once.
This proves sharpness for products of distinct pole indices.
-/

open scoped BigOperators
open Projective

namespace Projective

private theorem exists_top_subset (U : Finset Nat) (w : Nat → Nat) (c : Nat) :
    ∃ S : Finset Nat, S ⊆ U ∧ S.card ≤ c ∧
      ∀ j, (S.filter fun k => j ≤ w k).card =
        min c ((U.filter fun k => j ≤ w k).card) := by
  induction c generalizing U with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ c ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    obtain ⟨a, ha, hmax⟩ := U.exists_max_image w hU
    obtain ⟨S, hS, hcard, hcount⟩ := ih (U.erase a)
    have haS : a ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
    have hsub : insert a S ⊆ U :=
      Finset.insert_subset ha (hS.trans (Finset.erase_subset _ _))
    refine ⟨insert a S, hsub, ?_, ?_⟩
    · simpa only [Finset.card_insert_of_notMem haS] using Nat.succ_le_succ hcard
    intro j
    by_cases hj : j ≤ w a
    · have heq : U.filter (fun k => j ≤ w k) =
          insert a ((U.erase a).filter fun k => j ≤ w k) := by
        calc
          _ = (insert a (U.erase a)).filter (fun k => j ≤ w k) := by
            rw [Finset.insert_erase ha]
          _ = _ := by rw [Finset.filter_insert, ite_eq_left hj]
      rw [Finset.filter_insert, ite_eq_left hj,
        Finset.card_insert_of_notMem (fun h => haS (Finset.mem_filter.mp h).1),
        hcount, heq, Finset.card_insert_of_notMem (by simp)]
      omega
    · have hzero : U.filter (fun k => j ≤ w k) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        obtain ⟨hkU, hjk⟩ := Finset.mem_filter.mp hk
        exact hj (hjk.trans (hmax k hkU))
      have hzeroS : (insert a S).filter (fun k => j ≤ w k) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        have hkU : k ∈ U.filter (fun k => j ≤ w k) := Finset.mem_filter.mpr
          ⟨hsub (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩
        simp [hzero] at hkU
      simp [hzero, hzeroS]

/-- For a prime and a positive pole order, some product of at most `N - 1`
distinct positive pole indices attains the capped exponent. -/
theorem pole_exponent_attained (p N m : Nat) (hp : p.Prime) (hm : 1 <= m) :
    ∃ S : Finset Nat, S ⊆ Finset.Ico 1 m ∧ S.card <= N-1 ∧
      padicValNat p (∏ k ∈ S, k) = poleExponent p N m := by
  obtain ⟨S, hS, hcard, hcount⟩ :=
    exists_top_subset (Finset.Ico 1 m) (padicValNat p) (N - 1)
  refine ⟨S, hS, hcard, ?_⟩
  have hpos : ∀ k ∈ Finset.Ico 1 m, 0 < k ∧ k < m := by
    intro k hk
    obtain ⟨hk, hkm⟩ := Finset.mem_Ico.mp hk
    omega
  rw [padicValNat_prod_eq_sum_card p m S hp (fun k hk => hpos k (hS hk)),
    poleExponent]
  apply Finset.sum_congr rfl
  intro j _
  have hfilter (A : Finset Nat) (hA : A ⊆ Finset.Ico 1 m) :
      A.filter (fun k => p ^ j ∣ k) = A.filter (fun k => j ≤ padicValNat p k) := by
    apply Finset.filter_congr
    intro k hk
    exact padicValNat_dvd_iff_le_of_ne_one hp.ne_one (hpos k (hA hk)).1.ne'
  rw [hfilter S hS, hcount, ← hfilter (Finset.Ico 1 m) (fun _ h => h)]
  have hinterval : Finset.Ico 1 m = Finset.Ioc 0 (m - 1) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  rw [hinterval, Nat.Ioc_filter_dvd_card_eq_div]

end Projective
