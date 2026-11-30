import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Linarith

/-!
# Precision for the Frobenius polynomial from Newton identities and Hodge numbers

This is the arithmetic behind Costa's choice of relative precisions in Section 1.6 of
his thesis. Two estimates combine.

* Newton identities. For `P(t) = 1 + c_1 t + ...` with power sums `s_i` of its reciprocal
  roots, `i * c_i = -(s_i + c_1 * s_(i-1) + ... + c_(i-1) * s_1)`. If `c_1, ..., c_(i-1)`
  are known, a residue of `c_i` modulo `M` fixes `s_i` modulo `i * M`. The Weil bound
  `|s_i| <= k * q^(w * i / 2)` then fixes `c_i` once `2 * k * q^(w * i / 2) < i * M`.
  See `low_coeff_eq_of_powerSum_sq_le`, where the bounds are squared to stay in `Int`.
  `powerSum_prod_one_sub` identifies `powerSum` with the power sums of the reciprocal
  roots, and `powerSum_sq_le_of_roots` derives the squared bound from `|alpha| ^ 2 <= q ^ w`.
* Hodge numbers. If `hodge l` basis columns have pole order `l` and weight `N - l`, then
  `hodgeBudget` is a lower bound for the column-weighted precision of coefficient `i`
  required by `charpolyRev_coeff_congr_weighted`. See `hodgeBudget_le`.

`RecoveryCertificate` records both checks for one choice of relative precisions.
-/

namespace Projective.FrobeniusPrecision

open Polynomial
open scoped BigOperators

section PowerSum

variable {R : Type*} [CommRing R]

/-- The `i`-th coefficient of `-t P'(t) / P(t)`. When `P(0) = 1` and `P = prod (1 - alpha t)`,
this is the power sum `sum alpha ^ i` of the reciprocal roots, for `i >= 1`. -/
noncomputable def powerSum (P : R[X]) (i : ℕ) : R :=
  PowerSeries.coeff i
    (-((X * derivative P : R[X]) : PowerSeries R) * PowerSeries.invOfUnit (P : PowerSeries R) 1)

theorem powerSum_zero (P : R[X]) : powerSum P 0 = 0 := by
  simp [powerSum, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Newton's identities: `sum_(a + b = i) c_a * s_b = -i * c_i` when `c_0 = 1`. -/
theorem sum_antidiagonal_coeff_mul_powerSum {P : R[X]} (hP : P.coeff 0 = 1) (i : ℕ) :
    ∑ x ∈ Finset.antidiagonal i, P.coeff x.1 * powerSum P x.2 = -(i * P.coeff i) := by
  have hinv : (P : PowerSeries R) * PowerSeries.invOfUnit (P : PowerSeries R) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by rw [Polynomial.constantCoeff_coe, hP, Units.val_one])
  have hc := congrArg (PowerSeries.coeff i)
    (show (P : PowerSeries R) * (-((X * derivative P : R[X]) : PowerSeries R) *
        PowerSeries.invOfUnit (P : PowerSeries R) 1) =
        -((X * derivative P : R[X]) : PowerSeries R) by rw [mul_left_comm, hinv, mul_one])
  rw [PowerSeries.coeff_mul, map_neg, Polynomial.coeff_coe] at hc
  simp only [Polynomial.coeff_coe] at hc
  unfold powerSum
  rw [hc]
  cases i with
  | zero => simp
  | succ i =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

/-- `powerSum P` is the coefficient sequence of any `S` with `P * S = -t P'`, when `P(0) = 1`. -/
private theorem powerSum_eq_coeff_of_mul {P : R[X]} (hP : P.coeff 0 = 1) {S : PowerSeries R}
    (hS : (P : PowerSeries R) * S = -((X * derivative P : R[X]) : PowerSeries R)) (i : ℕ) :
    powerSum P i = PowerSeries.coeff i S := by
  have hinv : (P : PowerSeries R) * PowerSeries.invOfUnit (P : PowerSeries R) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by rw [Polynomial.constantCoeff_coe, hP, Units.val_one])
  unfold powerSum
  rw [← hS, mul_right_comm, hinv, one_mul]

/-- Power sums commute with ring homomorphisms. -/
theorem powerSum_map {S : Type*} [CommRing S] (f : R →+* S) {P : R[X]} (hP : P.coeff 0 = 1)
    (i : ℕ) : f (powerSum P i) = powerSum (P.map f) i := by
  have hP' : (P.map f).coeff 0 = 1 := by rw [Polynomial.coeff_map, hP, map_one]
  have hinv : (P : PowerSeries R) * PowerSeries.invOfUnit (P : PowerSeries R) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by rw [Polynomial.constantCoeff_coe, hP, Units.val_one])
  rw [powerSum_eq_coeff_of_mul hP' (S := PowerSeries.map f
    (-((X * derivative P : R[X]) : PowerSeries R) * PowerSeries.invOfUnit (P : PowerSeries R) 1))]
  · rw [PowerSeries.coeff_map]
    rfl
  · rw [Polynomial.polynomial_map_coe, ← map_mul, mul_left_comm, hinv, mul_one, map_neg,
      ← Polynomial.polynomial_map_coe, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.derivative_map]

/-- For `P = prod (1 - alpha t)` over a multiset `s`,
`powerSum P i = sum alpha ^ i` for `i >= 1`. -/
theorem powerSum_prod_one_sub (s : Multiset R) {i : ℕ} (hi : 1 ≤ i) :
    powerSum (s.map fun α => 1 - C α * X).prod i = (s.map fun α => α ^ i).sum := by
  let G : R → PowerSeries R := fun α =>
    PowerSeries.X * PowerSeries.C α * PowerSeries.mk fun n => α ^ n
  have hG : ∀ α : R, (1 - PowerSeries.C α * PowerSeries.X) * G α =
      PowerSeries.C α * PowerSeries.X := by
    intro α
    have h := congrArg (PowerSeries.rescale α) (PowerSeries.mk_one_mul_one_sub_eq_one R)
    simp only [PowerSeries.rescale_mk, Pi.one_apply, mul_one, map_mul, map_sub, map_one,
      PowerSeries.rescale_X] at h
    simp only [G]
    linear_combination (PowerSeries.C α * PowerSeries.X) * h
  let F : Multiset R → R[X] := fun t => (t.map fun α => (1 - C α * X : R[X])).prod
  have hmul : ∀ t : Multiset R, (F t : PowerSeries R) * (t.map G).sum =
      -((X * derivative (F t) : R[X]) : PowerSeries R) := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp [F]
    | cons α t ih =>
      have hd : derivative (1 - C α * X : R[X]) = -C α := by simp
      have hF : F (α ::ₘ t) = (1 - C α * X) * F t := by simp [F]
      rw [hF, Multiset.map_cons, Multiset.sum_cons, derivative_mul, hd]
      simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_neg] at ih ⊢
      linear_combination (1 - PowerSeries.C α * PowerSeries.X) * ih +
        (F t : PowerSeries R) * hG α
  have hP : (F s).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_multiset_prod]
    simp
  change powerSum (F s) i = _
  rw [powerSum_eq_coeff_of_mul hP (hmul s), map_multiset_sum, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro α _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp [G, mul_assoc, PowerSeries.coeff_succ_X_mul, pow_succ']

end PowerSum

/-- The Weil bound on power sums. If `P = prod (1 - alpha t)` over `Complex`, with `k`
reciprocal roots `alpha`, each satisfying `|alpha| ^ 2 <= q ^ w`, then
`powerSum P i ^ 2 <= k ^ 2 * q ^ (w * i)` for `i >= 1`. -/
theorem powerSum_sq_le_of_roots {P : ℤ[X]} (s : Multiset ℂ)
    (hP : P.map (Int.castRingHom ℂ) = (s.map fun α => 1 - C α * X).prod)
    {q w : ℕ} (hs : ∀ α ∈ s, ‖α‖ ^ 2 ≤ (q : ℝ) ^ w) {i : ℕ} (hi : 1 ≤ i) :
    powerSum P i ^ 2 ≤ (Multiset.card s : ℤ) ^ 2 * (q : ℤ) ^ (w * i) := by
  have hP0 : P.coeff 0 = 1 := by
    have h := congrArg (fun T : ℂ[X] => T.coeff 0) hP
    rw [Polynomial.coeff_map, coeff_zero_eq_eval_zero (s.map fun α => 1 - C α * X).prod,
      eval_multiset_prod, Multiset.map_map] at h
    simp only [Function.comp_def, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_zero,
      sub_zero, Multiset.map_const', Multiset.prod_replicate, one_pow, eq_intCast] at h
    exact_mod_cast h
  have hsum : ((powerSum P i : ℤ) : ℂ) = (s.map fun α => α ^ i).sum := by
    rw [← powerSum_prod_one_sub s hi, ← hP, ← powerSum_map (Int.castRingHom ℂ) hP0 i,
      eq_intCast]
  set B := Real.sqrt ((q : ℝ) ^ (w * i))
  have hα : ∀ z ∈ s.map fun α => α ^ i, ‖z‖ ≤ B := by
    intro z hz
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hz
    rw [norm_pow]
    apply Real.le_sqrt_of_sq_le
    calc (‖α‖ ^ i) ^ 2 = (‖α‖ ^ 2) ^ i := by ring
      _ ≤ ((q : ℝ) ^ w) ^ i := pow_le_pow_left₀ (by positivity) (hs α hα) i
      _ = (q : ℝ) ^ (w * i) := by rw [pow_mul]
  have hnorm : |((powerSum P i : ℤ) : ℝ)| ≤ Multiset.card s * B := by
    have h := (norm_multiset_sum_le _).trans
      (Multiset.sum_le_card_nsmul ((s.map fun α => α ^ i).map norm) B (by
        intro x hx
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
        exact hα z hz))
    rw [← hsum, Complex.norm_intCast] at h
    simpa using h
  have hsq : ((powerSum P i ^ 2 : ℤ) : ℝ) ≤
      (((Multiset.card s : ℤ) ^ 2 * (q : ℤ) ^ (w * i) : ℤ) : ℝ) := by
    push_cast
    calc ((powerSum P i : ℤ) : ℝ) ^ 2 = |((powerSum P i : ℤ) : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ (Multiset.card s * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hnorm 2
      _ = (Multiset.card s : ℝ) ^ 2 * B ^ 2 := by ring
      _ = (Multiset.card s : ℝ) ^ 2 * (q : ℝ) ^ (w * i) := by
        rw [Real.sq_sqrt (by positivity)]
  exact_mod_cast hsq

/-- Recover the low coefficients of an integral polynomial from residues, using Newton's
identities. Both polynomials have constant term one, and the squares of their power sums
are at most `V i`; for the Weil bound take `V i = k ^ 2 * q ^ (w * i)`. If
`4 * V i < (i * M i) ^ 2` and the coefficients agree modulo `M i` for `1 <= i <= h`, then
they agree for `i <= h`. The proof is by induction on `i`. -/
theorem low_coeff_eq_of_powerSum_sq_le {P Q : ℤ[X]} (h : ℕ) (M V : ℕ → ℤ)
    (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hP : ∀ i ∈ Finset.Icc 1 h, powerSum P i ^ 2 ≤ V i)
    (hQ : ∀ i ∈ Finset.Icc 1 h, powerSum Q i ^ 2 ≤ V i)
    (hM : ∀ i ∈ Finset.Icc 1 h, 4 * V i < ((i : ℤ) * M i) ^ 2)
    (hmod : ∀ i ∈ Finset.Icc 1 h, M i ∣ P.coeff i - Q.coeff i) :
    ∀ i, i ≤ h → P.coeff i = Q.coeff i := by
  suffices key : ∀ i, i ≤ h → ∀ j, j ≤ i →
      P.coeff j = Q.coeff j ∧ powerSum P j = powerSum Q j from
    fun i hi => (key i hi i le_rfl).1
  intro i
  induction i with
  | zero =>
    intro _ j hj
    obtain rfl : j = 0 := by omega
    exact ⟨hP0.trans hQ0.symm, (powerSum_zero P).trans (powerSum_zero Q).symm⟩
  | succ i ih =>
    intro hi
    have ih := ih (by omega)
    have hNP := sum_antidiagonal_coeff_mul_powerSum hP0 (i + 1)
    have hNQ := sum_antidiagonal_coeff_mul_powerSum hQ0 (i + 1)
    rw [Finset.Nat.sum_antidiagonal_succ, hP0, one_mul] at hNP
    rw [Finset.Nat.sum_antidiagonal_succ, hQ0, one_mul] at hNQ
    dsimp only at hNP hNQ
    have hrest : ∑ x ∈ Finset.antidiagonal i, P.coeff (x.1 + 1) * powerSum P x.2 =
        ∑ x ∈ Finset.antidiagonal i, Q.coeff (x.1 + 1) * powerSum Q x.2 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      rcases Nat.eq_zero_or_pos x.2 with h0 | hpos
      · rw [h0, powerSum_zero, powerSum_zero, mul_zero, mul_zero]
      · rw [(ih (x.1 + 1) (by omega)).1, (ih x.2 (by omega)).2]
    have hmem : i + 1 ∈ Finset.Icc 1 h := Finset.mem_Icc.mpr ⟨by omega, hi⟩
    have hdiff : ((i + 1 : ℕ) : ℤ) * (P.coeff (i + 1) - Q.coeff (i + 1)) =
        powerSum Q (i + 1) - powerSum P (i + 1) := by
      linear_combination hNP - hNQ - hrest
    have hcoeff : P.coeff (i + 1) = Q.coeff (i + 1) := by
      have hdvd : ((i + 1 : ℕ) : ℤ) * M (i + 1) ∣
          ((i + 1 : ℕ) : ℤ) * (P.coeff (i + 1) - Q.coeff (i + 1)) :=
        mul_dvd_mul_left _ (hmod _ hmem)
      have hlt : |((i + 1 : ℕ) : ℤ) * (P.coeff (i + 1) - Q.coeff (i + 1))| <
          |((i + 1 : ℕ) : ℤ) * M (i + 1)| := by
        rw [hdiff, ← sq_lt_sq]
        have h1 := hP _ hmem
        have h2 := hQ _ hmem
        have h3 := hM _ hmem
        nlinarith [sq_nonneg (powerSum P (i + 1) + powerSum Q (i + 1))]
      have hzero := Int.eq_zero_of_abs_lt_dvd ((abs_dvd _ _).mpr hdvd) hlt
      rcases mul_eq_zero.mp hzero with h0 | h0
      · omega
      · exact sub_eq_zero.mp h0
    have hsum : powerSum P (i + 1) = powerSum Q (i + 1) := by
      rw [hcoeff] at hdiff
      linarith
    intro j hj
    rcases Nat.lt_or_ge j (i + 1) with hlt | hge
    · exact ih j (by omega)
    · obtain rfl : j = i + 1 := by omega
      exact ⟨hcoeff, hsum⟩

section Hodge

/-- The number of basis columns of weight at most `v`, when `hodge l` columns have pole
order `l` and weight `N - l`, for `1 <= l <= N`. -/
def weightCount (N : ℕ) (hodge : ℕ → ℕ) (v : ℕ) : ℕ :=
  ∑ l ∈ (Finset.Icc 1 N).filter (fun l => N - l ≤ v), hodge l

/-- A lower bound for the precision of coefficient `i` of `det (1 - t A)` contributed by
the principal minors that contain a column of pole order `l`. It is that column's weight
plus its relative precision `r l`, plus the least total weight of `i - 1` further columns,
written as a sum over the weight levels `v`. -/
def hodgeBudget (N : ℕ) (hodge r : ℕ → ℕ) (i l : ℕ) : ℕ :=
  N - l + r l + ∑ v ∈ Finset.range N,
    (i - 1 - (weightCount N hodge v - if N - l ≤ v then 1 else 0))

variable {ι : Type*} [Fintype ι]

/-- The column-weighted precision condition holds with `hodgeBudget`. If `hodge l` of the
columns have pole order `l in [1, N]`, then for every set `t` of columns and every `j in t`,
`hodgeBudget` is at most the total weight of `t` plus the relative precision of `j`. -/
theorem hodgeBudget_le {N : ℕ} {m : ι → ℕ} {hodge : ℕ → ℕ}
    (hm : ∀ j, m j ∈ Finset.Icc 1 N)
    (hcard : ∀ l, (Finset.univ.filter fun j => m j = l).card = hodge l) (r : ℕ → ℕ)
    {t : Finset ι} {j : ι} (hj : j ∈ t) :
    hodgeBudget N hodge r t.card (m j) ≤ ∑ l ∈ t, (N - m l) + r (m j) := by
  classical
  have hcount : ∀ v, (Finset.univ.filter fun l => N - m l ≤ v).card = weightCount N hodge v := by
    intro v
    rw [Finset.card_eq_sum_card_fiberwise (f := m)
      (t := (Finset.Icc 1 N).filter (fun l => N - l ≤ v))]
    · apply Finset.sum_congr rfl
      intro l hl
      rw [← hcard l, Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro x _
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rw [h]
        exact (Finset.mem_filter.mp hl).2
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨hm x, hx⟩
  have hlayer : ∀ s : Finset ι, ∑ l ∈ s, (N - m l) =
      ∑ v ∈ Finset.range N, (s.filter fun l => v < N - m l).card := by
    intro s
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [← Finset.card_filter]
    have : (Finset.range N).filter (fun v => v < N - m l) = Finset.range (N - m l) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [this, Finset.card_range]
  have hlevel : ∀ v ∈ Finset.range N,
      t.card - 1 - (weightCount N hodge v - if N - m j ≤ v then 1 else 0) ≤
        ((t.erase j).filter fun l => v < N - m l).card := by
    intro v _
    have hsplit := Finset.card_filter_add_card_filter_not (s := t.erase j)
      (fun l => v < N - m l)
    have hsub : ((t.erase j).filter fun l => ¬v < N - m l) ⊆
        (Finset.univ.filter fun l => N - m l ≤ v).erase j := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1.1, by omega⟩
    have hle := Finset.card_le_card hsub
    have herase : ((Finset.univ.filter fun l => N - m l ≤ v).erase j).card =
        weightCount N hodge v - if N - m j ≤ v then 1 else 0 := by
      rw [← hcount v]
      split_ifs with hjv
      · exact Finset.card_erase_of_mem (by simpa using hjv)
      · rw [Finset.erase_eq_of_notMem (by simpa using hjv), Nat.sub_zero]
    rw [Finset.card_erase_of_mem hj] at hsplit
    omega
  rw [← Finset.add_sum_erase t _ hj, hlayer (t.erase j), hodgeBudget]
  have := Finset.sum_le_sum hlevel
  omega

end Hodge

/-- Costa's sufficient precision check for recovering the normalized Frobenius polynomial
over `F_q`, `q = p ^ a`, in ambient dimension `N`, for coefficients `1 <= i <= h`. The basis
has `hodge l` columns of pole order `l`, so `k = sum hodge l` and the weight is `N - 1`.
The relative precisions `r` give coefficient `i` the precision `s i` by `hodgeBudget`, and
`s i` meets the Newton-identity bound `2 * k * q ^ ((N - 1) * i / 2) < i * p ^ s i`. -/
def RecoveryCertificate (N a h p : ℕ) (hodge r s : ℕ → ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 h,
    (∀ l ∈ Finset.Icc 1 N, 1 ≤ hodge l → s i ≤ hodgeBudget N hodge r i l) ∧
      4 * (∑ l ∈ Finset.Icc 1 N, hodge l) ^ 2 * p ^ (a * (N - 1) * i) <
        i ^ 2 * p ^ (2 * s i)

end Projective.FrobeniusPrecision
