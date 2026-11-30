import PoleReduction.Arithmetic.PoleExponentFrobenius
import PoleReduction.Arithmetic.FrobeniusWorkingPrecision
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Arithmetic certificates for Costa's precision tables

We check Tables 1.1, 1.2 and 1.3 of Edgar Costa's 2015 thesis, Chapter 1.
`N` below is the projective dimension, so `workingPrecision` receives `N - 1`.
The table's truncation parameters `N_m` are called `cutoff`, to avoid confusing them
with the projective dimension.

For every requested row with `N < p`, the capped exponent certifies the printed
cutoff: the guaranteed gap is exactly the printed relative precision. The common
working modulus is also exactly the printed `M`. The two unbounded prime ranges
are proved uniformly. No sharper geometric precision function is assumed.

The surface row at `p = 3` is also checked arithmetically, but it is outside the
hypothesis `N < p` of `column_precision`; its endpoint checks alone do not justify
applying that theorem. The tables' assertion that their relative precisions suffice
to recover the zeta function uses Newton identities and Mazur's inequality in the
thesis. That assertion is not an input to, or a consequence of, these certificates;
it is checked in `ThesisRecoveryTables`.
-/

namespace Projective.ThesisPrecisionTables

open FrobeniusColumn

/-- A two-entry table, indexed by pole orders one and two, and zero elsewhere. -/
def pair (a b : ℕ) : ℕ → ℕ
  | 1 => a
  | 2 => b
  | _ => 0

/-- A three-entry table, indexed by pole orders one through three, and zero elsewhere. -/
def triple (a b c : ℕ) : ℕ → ℕ
  | 1 => a
  | 2 => b
  | 3 => c
  | _ => 0

/-- Exact gap and working-modulus certificates for one row, with actual dimension `N`.
In particular, the first conjunct is stronger than the required cutoff inequality. -/
def Row (p N M : ℕ) (r cutoff : ℕ → ℕ) : Prop :=
  (∀ m ∈ Finset.Icc 1 N, frobeniusGap p N (m + cutoff m) = r m) ∧
    workingPrecision p (N - 1) r cutoff = M

/-- An exact table certificate supplies the inequality needed by `column_precision`. -/
theorem Row.cutoff_le {p N M : ℕ} {r cutoff : ℕ → ℕ}
    (h : Row p N M r cutoff) {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    r m ≤ frobeniusGap p N (m + cutoff m) :=
  (h.1 m (Finset.mem_Icc.mpr ⟨hm, hmN⟩)).ge

private theorem factorialVal_pred_prime_mul {p s : ℕ}
    (hp : p.Prime) (hs : 1 ≤ s) :
    padicValNat p (p * s - 1).factorial =
      padicValNat p (s - 1).factorial + (s - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdiv : (p * s - 1) / p = s - 1 := by
    simpa using Nat.mul_sub_div 0 p s (Nat.mul_pos hp.pos hs)
  have hval := padicValNat_mul_div_factorial (p := p) (p * s - 1)
  rw [hdiv, padicValNat_factorial_mul] at hval
  exact hval.symm

private theorem factorialVal_pred_prime_mul_of_le {p s : ℕ}
    (hp : p.Prime) (hs : 1 ≤ s) (hsp : s ≤ p) :
    padicValNat p (p * s - 1).factorial = s - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hzero : padicValNat p (s - 1).factorial = 0 := by
    have hval := padicValNat_mul_div_factorial (p := p) (s - 1)
    rw [Nat.div_eq_of_lt (by omega : s - 1 < p)] at hval
    simpa using hval.symm
  rw [factorialVal_pred_prime_mul hp hs, hzero, Nat.zero_add]

/-- Legendre's formula with a summation range long enough for every `n`. -/
private theorem factorialVal_eq_sum (p n : ℕ) [Fact p.Prime] :
    padicValNat p n.factorial = ∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i :=
  padicValNat_factorial (Nat.lt_succ_of_le (Nat.log_le_self p n))

private theorem workingPrecision_reduced {p n : ℕ} (hp : p.Prime)
    (r cutoff : ℕ → ℕ) (hcutoff : ∀ m ∈ Finset.Icc 1 (n + 1), 1 ≤ cutoff m) :
    workingPrecision p n r cutoff =
      (Finset.Icc 1 (n + 1)).sup fun m =>
        r m + (padicValNat p (cutoff m + m - 1 - 1).factorial +
          (cutoff m + m - 1 - 1)) + 1 - m := by
  unfold workingPrecision
  apply Finset.sup_congr rfl
  intro m hm
  have hm1 := (Finset.mem_Icc.mp hm).1
  have hk := hcutoff m hm
  rw [factorialVal_pred_prime_mul hp (by omega)]

private theorem workingPrecision_small {p n : ℕ} (hp : p.Prime)
    (r cutoff : ℕ → ℕ) (hcutoff : ∀ m ∈ Finset.Icc 1 (n + 1), 1 ≤ cutoff m)
    (hsmall : ∀ m ∈ Finset.Icc 1 (n + 1), cutoff m + m - 1 ≤ p) :
    workingPrecision p n r cutoff =
      (Finset.Icc 1 (n + 1)).sup fun m => r m + cutoff m - 1 := by
  unfold workingPrecision
  apply Finset.sup_congr rfl
  intro m hm
  have hm1 := (Finset.mem_Icc.mp hm).1
  have hk := hcutoff m hm
  rw [factorialVal_pred_prime_mul_of_le hp (by omega) (hsmall m hm)]
  omega

private theorem gap_small {p N t : ℕ} (hp : 1 < p) (hN : 1 ≤ N)
    (ht : 1 ≤ t) (htp : t ≤ p) : frobeniusGap p N t = t - N := by
  rw [frobeniusGap, poleExponent_prime_mul hp ht,
    poleExponent_eq_zero_of_le hp htp, Nat.add_zero]
  omega

private theorem row_of_small {p N M : ℕ} (hp : p.Prime) (hN : 1 ≤ N)
    (r cutoff : ℕ → ℕ) (hcutoff : ∀ m ∈ Finset.Icc 1 N, 1 ≤ cutoff m)
    (hsmall : ∀ m ∈ Finset.Icc 1 N, m + cutoff m ≤ p)
    (hgap : ∀ m ∈ Finset.Icc 1 N, m + cutoff m - N = r m)
    (hM : (Finset.Icc 1 N).sup (fun m => r m + cutoff m - 1) = M) :
    Row p N M r cutoff := by
  constructor
  · intro m hm
    have hm1 := (Finset.mem_Icc.mp hm).1
    rw [gap_small hp.one_lt hN (by omega) (hsmall m hm)]
    exact hgap m hm
  · rw [workingPrecision_small hp r cutoff]
    · simpa only [Nat.sub_add_cancel hN] using hM
    · simpa only [Nat.sub_add_cancel hN] using hcutoff
    · intro m hm
      have hm' : m ∈ Finset.Icc 1 N := by
        simpa only [Nat.sub_add_cancel hN] using hm
      have hs := hsmall m hm'
      omega

/-- Table 1.2, `p = 3`: gaps `(2, 3)` and common working precision seven. -/
theorem table12_p3 : Row 3 2 7 (pair 2 3) (fun _ => 4) := by
  constructor
  · decide
  · rw [workingPrecision_reduced (p := 3) (n := 1) (by decide)
        (pair 2 3) (fun _ => 4) (by decide)]
    simp only [factorialVal_eq_sum 3]
    decide

/-- Table 1.2, the row `p = 5, 7, 11, 13`; the same certificate holds for every
prime at least five. Its gaps are `(2, 3)` and its working precision is five. -/
theorem table12_middle {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Row p 2 5 (pair 2 3) (fun _ => 3) := by
  apply row_of_small (N := 2) (M := 5) hp (by decide)
    (pair 2 3) (fun _ => 3) (by decide)
  · intro m hm
    have hm2 := (Finset.mem_Icc.mp hm).2
    change m + 3 ≤ p
    omega
  · decide
  · decide

/-- Table 1.2, uniformly for every prime `p ≥ 17`: gaps `(1, 2)` and modulus three. -/
theorem table12_large {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) :
    Row p 2 3 (pair 1 2) (fun _ => 2) := by
  apply row_of_small (N := 2) (M := 3) hp (by decide)
    (pair 1 2) (fun _ => 2) (by decide)
  · intro m hm
    have hm2 := (Finset.mem_Icc.mp hm).2
    change m + 2 ≤ p
    omega
  · decide
  · decide

/-- Table 1.3, `p = 5`: gaps `(2, 3, 4)` and common working precision nine. -/
theorem table13_p5 : Row 5 3 9 (triple 2 3 4) (triple 4 5 5) := by
  constructor
  · decide
  · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    rw [workingPrecision_reduced (p := 5) (n := 2) (by decide)
        (triple 2 3 4) (triple 4 5 5) (by decide)]
    simp only [factorialVal_eq_sum 5]
    decide

/-- Table 1.3, the row `p = 7, 11, 13, 17, 19`; the certificate holds for every
prime at least seven. Its gaps are `(2, 3, 3)` and its working precision is six. -/
theorem table13_middle {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    Row p 3 6 (triple 2 3 3) (triple 4 4 3) := by
  apply row_of_small (N := 3) (M := 6) hp (by decide)
    (triple 2 3 3) (triple 4 4 3) (by decide)
  · intro m hm
    obtain ⟨hm1, hm3⟩ := Finset.mem_Icc.mp hm
    interval_cases m <;> norm_num [triple] <;> omega
  · decide
  · decide

/-- Table 1.3, the row `p = 23, 29, 31, 37, 41`; the certificate holds for every
prime at least 23. Its gaps are `(1, 2, 3)` and its working precision is five. -/
theorem table13_23_to_41 {p : ℕ} (hp : p.Prime) (hp23 : 23 ≤ p) :
    Row p 3 5 (triple 1 2 3) (fun _ => 3) := by
  apply row_of_small (N := 3) (M := 5) hp (by decide)
    (triple 1 2 3) (fun _ => 3) (by decide)
  · intro m hm
    have hm3 := (Finset.mem_Icc.mp hm).2
    change m + 3 ≤ p
    omega
  · decide
  · decide

/-- Table 1.3, uniformly for every prime `p ≥ 43`: gaps `(1, 2, 2)` and modulus four. -/
theorem table13_large {p : ℕ} (hp : p.Prime) (hp43 : 43 ≤ p) :
    Row p 3 4 (triple 1 2 2) (triple 3 3 2) := by
  apply row_of_small (N := 3) (M := 4) hp (by decide)
    (triple 1 2 2) (triple 3 3 2) (by decide)
  · intro m hm
    obtain ⟨hm1, hm3⟩ := Finset.mem_Icc.mp hm
    interval_cases m <;> norm_num [triple] <;> omega
  · decide
  · decide

/-- The arithmetic endpoint values of the surface row `p = 3` also agree with
Table 1.3. Since the dimension equals `p`, this does not meet the strict
hypothesis of `column_precision` or its tail-monotonicity theorem. -/
theorem table13_p3_arithmetic : Row 3 3 16 (triple 3 4 5) (triple 7 7 8) := by
  constructor
  · decide
  · rw [workingPrecision_reduced (p := 3) (n := 2) (by decide)
        (triple 3 4 5) (triple 7 7 8) (by decide)]
    simp only [factorialVal_eq_sum 3]
    decide

/-- Table 1.1 for every prime `p > 41`: the listed `r = (1, 2, 2)` and
`N_m = (3, 3, 2)` certify the tail; `s = (3, 4, 4)` equals `N_m + m - 1`
and pays for reduction of every retained coefficient. The common modulus is four.
This certifies the arithmetic truncation and coefficient bounds, without assuming
Example 1.11's Newton--Mazur assertion about recovery of the zeta function. -/
theorem table11 {p : ℕ} (hp : p.Prime) (hp41 : 41 < p) :
    Row p 3 4 (triple 1 2 2) (triple 3 3 2) ∧
      (∀ m ∈ Finset.Icc 1 3, triple 3 4 4 m = triple 3 3 2 m + m - 1) ∧
      (∀ m ∈ Finset.Icc 1 3, ∀ i < triple 3 3 2 m,
        triple 1 2 2 m + poleExponent p 3 (p * (m + i)) ≤ triple 3 4 4 m) := by
  have hp42 : p ≠ 42 := by
    intro h
    have hnot : ¬Nat.Prime 42 := by decide
    exact hnot (h ▸ hp)
  refine ⟨table13_large hp (by omega), by decide, ?_⟩
  intro m hm i hi
  obtain ⟨hm1, hm3⟩ := Finset.mem_Icc.mp hm
  have hk : triple 3 3 2 m ≤ 3 := by interval_cases m <;> decide
  have he : poleExponent p 3 (p * (m + i)) ≤ 2 := by
    rw [poleExponent_prime_mul hp.one_lt (by omega),
      poleExponent_eq_zero_of_le hp.one_lt (by omega), Nat.add_zero]
    exact min_le_left _ _
  have hrs : triple 1 2 2 m + 2 ≤ triple 3 4 4 m := by
    interval_cases m <;> decide
  omega

end Projective.ThesisPrecisionTables
