import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega

/-!
# Valuations of finite pole denominators

For each positive power of a prime, count the selected pole indices divisible by it.
There are at most `n - 1` selected indices and at most `(m - 1) / p ^ j` available.
This is the arithmetic bound in Appendix A.1 of `appendix-pole-denominators.tex`.
-/

namespace Projective

open scoped BigOperators

/-- The finite exponent from the projective pole reduction blueprint. -/
def poleExponent (p n m : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico 1 m, min (n - 1) ((m - 1) / p ^ j)

/-- Count the available positive multiples below `m`. -/
theorem card_filter_dvd_le (S : Finset ℕ) (m d : ℕ)
    (hS : ∀ k ∈ S, 0 < k ∧ k < m) :
    (S.filter fun k => d ∣ k).card ≤ (m - 1) / d := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hkS, hdk⟩ := Finset.mem_filter.mp hk
  obtain ⟨hk0, hkm⟩ := hS k hkS
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hk0, by omega⟩, hdk⟩

/-- A valuation counts the positive prime powers dividing the index. -/
theorem padicValNat_eq_sum_dvd (p m k : ℕ) (hp : p.Prime)
    (hk : 0 < k) (hkm : k < m) :
    padicValNat p k = ∑ j ∈ Finset.Ico 1 m, if p ^ j ∣ k then 1 else 0 := by
  rw [Finset.sum_boole, ← Nat.factorization_def k hp]
  exact Nat.factorization_eq_card_pow_dvd_of_lt hp hk
    (hkm.trans (Nat.lt_pow_self hp.one_lt))

/-- Sum valuations by counting the selected multiples of each prime power. -/
theorem padicValNat_prod_eq_sum_card (p m : ℕ) (S : Finset ℕ) (hp : p.Prime)
    (hS : ∀ k ∈ S, 0 < k ∧ k < m) :
    padicValNat p (∏ k ∈ S, k) =
      ∑ j ∈ Finset.Ico 1 m, (S.filter fun k => p ^ j ∣ k).card := by
  calc
    padicValNat p (∏ k ∈ S, k) = ∑ k ∈ S, padicValNat p k := by
      simp_rw [← Nat.factorization_def _ hp]
      exact Nat.factorization_prod_apply fun k hk => (hS k hk).1.ne'
    _ = ∑ k ∈ S, ∑ j ∈ Finset.Ico 1 m, if p ^ j ∣ k then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      exact padicValNat_eq_sum_dvd p m k hp (hS k hk).1 (hS k hk).2
    _ = ∑ j ∈ Finset.Ico 1 m, ∑ k ∈ S, if p ^ j ∣ k then 1 else 0 :=
      Finset.sum_comm
    _ = _ := by simp only [Finset.sum_boole, Nat.cast_id]

/-- A product of at most `n - 1` distinct positive indices below `m` has
valuation bounded by the projective pole exponent, for every prime `p`. -/
theorem padicValNat_prod_le_poleExponent (p n m : ℕ) (S : Finset ℕ) (hp : p.Prime)
    (hS : ∀ k ∈ S, 0 < k ∧ k < m) (hcard : S.card ≤ n - 1) :
    padicValNat p (∏ k ∈ S, k) ≤ poleExponent p n m := by
  rw [padicValNat_prod_eq_sum_card p m S hp hS, poleExponent]
  apply Finset.sum_le_sum
  intro j _
  exact le_min ((Finset.card_filter_le S _).trans hcard)
    (card_filter_dvd_le S m (p ^ j) hS)

end Projective
