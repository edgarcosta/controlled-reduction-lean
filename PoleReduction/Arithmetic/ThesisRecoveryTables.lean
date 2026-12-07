import PoleReduction.Arithmetic.ThesisPrecisionTables
import PoleReduction.Arithmetic.FrobeniusNewtonPrecision

/-!
# The relative precisions of Costa's tables recover the zeta function

Section 1.6 of Costa's thesis says that the relative precisions `(r_1, ..., r_N)` of
Tables 1.2-1.5 suffice to compute the zeta function, by Newton identities and Mazur's
inequality. Each theorem below proves `RecoveryCertificate` for one row, using the Hodge
numbers of the example. The column-weighted precision `s i` given by the row's `r` meets
the Newton-identity bound for every coefficient `1 <= i <= h`, where `k <= 2 * h + 1`.
Each certificate holds for `q = p` and every `p` at least the first prime of its row.
Mazur's inequality is not used. The rows with `p = 3` in Tables 1.3-1.5 are checked
arithmetically only: the Frobenius-column theorem requires `p > N`.

The examples, with `N` the ambient dimension and the Hodge numbers by pole order, are:
quartic curves (`N = 2`, `(3, 3)`), quartic surfaces (`N = 3`, `(1, 19, 1)`), quintic surfaces
(`N = 3`, `(4, 44, 4)`), and the factor `R(t)` of quintic threefolds in the Dwork pencil
(`N = 4`, `(1, 1, 1, 1)`). Table 1.1 is the quartic-surface row for `p >= 43`.
-/

namespace Projective.ThesisPrecisionTables

open FrobeniusPrecision

/-- A four-entry table, indexed by pole orders one through four, and zero elsewhere. -/
def quadruple (a b c d : ℕ) : ℕ → ℕ
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | _ => 0

/-- The Newton-identity bound is monotone in `p` once `2 * s i >= a * (N - 1) * i`. -/
private theorem recoveryCertificate_of_le {N a h p₀ p : ℕ} {hodge r s : ℕ → ℕ}
    (hp₀ : 1 ≤ p₀) (hp : p₀ ≤ p)
    (hs : ∀ i ∈ Finset.Icc 1 h, a * (N - 1) * i ≤ 2 * s i)
    (hcert : RecoveryCertificate N a h p₀ hodge r s) :
    RecoveryCertificate N a h p hodge r s := by
  intro i hi
  refine ⟨(hcert i hi).1, ?_⟩
  have h₀ := (hcert i hi).2
  obtain ⟨e, he⟩ : ∃ e, 2 * s i = a * (N - 1) * i + e :=
    ⟨_, (Nat.add_sub_cancel' (hs i hi)).symm⟩
  rw [he, pow_add] at h₀ ⊢
  set K := 4 * (∑ l ∈ Finset.Icc 1 N, hodge l) ^ 2
  set w := a * (N - 1) * i
  have hw : 0 < p ^ w := Nat.pow_pos (by omega)
  have h₁ : K < i ^ 2 * p₀ ^ e := by
    refine lt_of_mul_lt_mul_right ?_ (Nat.zero_le (p₀ ^ w))
    calc K * p₀ ^ w < i ^ 2 * (p₀ ^ w * p₀ ^ e) := h₀
      _ = i ^ 2 * p₀ ^ e * p₀ ^ w := by ring
  have h₂ : i ^ 2 * p₀ ^ e ≤ i ^ 2 * p ^ e :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp e)
  calc K * p ^ w < i ^ 2 * p ^ e * p ^ w := Nat.mul_lt_mul_of_pos_right (by omega) hw
    _ = i ^ 2 * (p ^ w * p ^ e) := by ring

/-- Table 1.2, rows `p = 3` and `p = 5, 7, 11, 13`: `r = (2, 3)` gives every coefficient
precision three, which suffices for every `p >= 3`. -/
theorem table12_recovery_middle {p : ℕ} (hp : 3 ≤ p) :
    RecoveryCertificate 2 1 3 p (pair 3 3) (pair 2 3) (fun _ => 3) :=
  recoveryCertificate_of_le (p₀ := 3) (by norm_num) hp (by decide)
    (by unfold RecoveryCertificate; decide)

/-- Table 1.2, row `p >= 17`: `r = (1, 2)` gives every coefficient precision two. -/
theorem table12_recovery_large {p : ℕ} (hp : 17 ≤ p) :
    RecoveryCertificate 2 1 3 p (pair 3 3) (pair 1 2) (fun _ => 2) :=
  recoveryCertificate_of_le (p₀ := 17) (by norm_num) hp (by decide)
    (by unfold RecoveryCertificate; decide)

/-- Table 1.3, row `p = 3`: `r = (3, 4, 5)` gives coefficient `i` precision
`max 5 (i + 3)`, which suffices for every `p >= 3`. -/
theorem table13_recovery_p3 {p : ℕ} (hp : 3 ≤ p) :
    RecoveryCertificate 3 1 10 p (triple 1 19 1) (triple 3 4 5) (fun i => max 5 (i + 3)) :=
  recoveryCertificate_of_le (p₀ := 3) (by norm_num) hp (by decide)
    (by unfold RecoveryCertificate; decide)

/-- Table 1.3, row `p = 5`: `r = (2, 3, 4)` gives coefficient `i` precision
`max 4 (i + 2)`, which suffices for every `p >= 5`. -/
theorem table13_recovery_p5 {p : ℕ} (hp : 5 ≤ p) :
    RecoveryCertificate 3 1 10 p (triple 1 19 1) (triple 2 3 4) (fun i => max 4 (i + 2)) :=
  recoveryCertificate_of_le (p₀ := 5) (by norm_num) hp (by decide)
    (by unfold RecoveryCertificate; decide)

/-- Table 1.3, row `p = 7, ..., 19`: `r = (2, 3, 3)` gives coefficient `i` precision
`i + 2`, which suffices for every `p >= 7`. -/
theorem table13_recovery_middle {p : ℕ} (hp : 7 ≤ p) :
    RecoveryCertificate 3 1 10 p (triple 1 19 1) (triple 2 3 3) (fun i => i + 2) :=
  recoveryCertificate_of_le (p₀ := 7) (by norm_num) hp (by decide)
    (by unfold RecoveryCertificate; decide)

/-- Table 1.3, row `p = 23, ..., 41`: `r = (1, 2, 3)` gives coefficient `i` precision
`max 3 (i + 1)`, which suffices for every `p >= 23`. -/
theorem table13_recovery_23_to_41 {p : ℕ} (hp : 23 ≤ p) :
    RecoveryCertificate 3 1 10 p (triple 1 19 1) (triple 1 2 3) (fun i => max 3 (i + 1)) :=
  recoveryCertificate_of_le (p₀ := 23) (by norm_num) hp (by decide)
    (by unfold RecoveryCertificate; decide)

/-- Tables 1.1 and 1.3, row `p >= 43`: `r = (1, 2, 2)` gives coefficient `i` precision
`i + 1`. -/
theorem table13_recovery_large {p : ℕ} (hp : 43 ≤ p) :
    RecoveryCertificate 3 1 10 p (triple 1 19 1) (triple 1 2 2) (fun i => i + 1) :=
  recoveryCertificate_of_le (p₀ := 43) (by norm_num) hp (by decide)
    (by unfold RecoveryCertificate; decide)

/-- Table 1.4, row `p = 3`: `r = (6, 7, 7)` gives coefficient `i` precision
`max 7 (i + 3)`, which suffices for every `p >= 3`. -/
theorem table14_recovery_p3 {p : ℕ} (hp : 3 ≤ p) :
    RecoveryCertificate 3 1 26 p (triple 4 44 4) (triple 6 7 7) (fun i => max 7 (i + 3)) :=
  recoveryCertificate_of_le (p₀ := 3) (by norm_num) hp (by decide)
    (by unfold RecoveryCertificate; decide)

/-- Table 1.4, row `p = 5`: `r = (5, 6, 7)` gives coefficient `i` precision
`max 7 (i + 2)`, which suffices for every `p >= 5`. -/
theorem table14_recovery_p5 {p : ℕ} (hp : 5 ≤ p) :
    RecoveryCertificate 3 1 26 p (triple 4 44 4) (triple 5 6 7) (fun i => max 7 (i + 2)) :=
  recoveryCertificate_of_le (p₀ := 5) (by norm_num) hp (by decide)
    (by unfold RecoveryCertificate; decide)

/-- Table 1.4, rows `p = 7` and `p = 11, ..., 19`: `r = (5, 6, 6)` gives coefficient `i`
precision `max 6 (i + 2)`, which suffices for every `p >= 7`. -/
theorem table14_recovery_middle {p : ℕ} (hp : 7 ≤ p) :
    RecoveryCertificate 3 1 26 p (triple 4 44 4) (triple 5 6 6) (fun i => max 6 (i + 2)) :=
  recoveryCertificate_of_le (p₀ := 7) (by norm_num) hp (by decide)
    (by unfold RecoveryCertificate; decide)

/-- Table 1.4, row `p = 23`: `r = (4, 5, 6)` gives coefficient `i` precision
`max 6 (i + 1)`, which suffices for every `p >= 23`. -/
theorem table14_recovery_p23 {p : ℕ} (hp : 23 ≤ p) :
    RecoveryCertificate 3 1 26 p (triple 4 44 4) (triple 4 5 6) (fun i => max 6 (i + 1)) :=
  recoveryCertificate_of_le (p₀ := 23) (by norm_num) hp (by decide)
    (by unfold RecoveryCertificate; decide)

/-- Table 1.4, row `p >= 29`: `r = (4, 5, 5)` gives coefficient `i` precision
`max 5 (i + 1)`. -/
theorem table14_recovery_large {p : ℕ} (hp : 29 ≤ p) :
    RecoveryCertificate 3 1 26 p (triple 4 44 4) (triple 4 5 5) (fun i => max 5 (i + 1)) :=
  recoveryCertificate_of_le (p₀ := 29) (by norm_num) hp (by decide)
    (by unfold RecoveryCertificate; decide)

/-- Table 1.5, row `p = 3`: `r = (2, 3, 4, 4)` gives coefficient `i` of `R(t)` precision
`i + 3`, which suffices for every `p >= 3`. -/
theorem table15_recovery_p3 {p : ℕ} (hp : 3 ≤ p) :
    RecoveryCertificate 4 1 2 p (quadruple 1 1 1 1) (quadruple 2 3 4 4) (fun i => i + 3) :=
  recoveryCertificate_of_le (p₀ := 3) (by norm_num) hp (by decide)
    (by unfold RecoveryCertificate; decide)

/-- Table 1.5, rows `p = 5` and `p >= 7`: `r = (1, 2, 3, 3)` gives coefficient `i` of `R(t)`
precision `i + 2`, which suffices for every `p >= 5`. -/
theorem table15_recovery_large {p : ℕ} (hp : 5 ≤ p) :
    RecoveryCertificate 4 1 2 p (quadruple 1 1 1 1) (quadruple 1 2 3 3) (fun i => i + 2) :=
  recoveryCertificate_of_le (p₀ := 5) (by norm_num) hp (by decide)
    (by unfold RecoveryCertificate; decide)

end Projective.ThesisPrecisionTables
