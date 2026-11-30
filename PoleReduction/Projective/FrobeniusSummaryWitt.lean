import PoleReduction.DifferentialForms.FrobeniusPrecisionSummary
import PoleReduction.DifferentialForms.CoarseNumeratorClearing
import PoleReduction.Projective.WittCharacteristicZero
import PoleReduction.Arithmetic.DivisibilityDescent
import PoleReduction.Arithmetic.FrobeniusNewtonPrecision

/-!
# Recovering the Frobenius polynomial over the Witt vectors

Over the Witt vectors `W(K)` of a field `K` of characteristic `p`, divisibility of an
integer by `p ^ s` descends from `W(K)` to `ℤ`: integers prime to `p` are units, `p` is
nonzero, and `p` is not a unit. So `end_to_end_precision` holds over `W(K)` without its
descent hypothesis. Perfectness of `K` is not needed here.

`witt_end_to_end_precision_newton` replaces the coefficient bounds by Costa's argument in
Section 1.6 of his thesis: Newton identities with the Weil bound on power sums, and the
column precision computed from the Hodge numbers by `hodgeBudget`. Its numerical
hypothesis `RecoveryCertificate` is proved for the rows of the thesis tables in
`Projective.ThesisPrecisionTables`.
-/

namespace Projective.DifferentialForms

open FrobeniusColumn FrobeniusPrecision FrobeniusSummary

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]

local notation "W" => WittVector p K

/-- Divisibility of an integer by `p ^ s` in `W(K)` implies divisibility in `ℤ`. -/
theorem witt_int_pow_dvd_of_cast_dvd {s : ℕ} {z : ℤ}
    (h : (p : W) ^ s ∣ (z : W)) : (p : ℤ) ^ s ∣ z := by
  exact int_pow_dvd_of_cast_dvd (Fact.out : p.Prime).one_lt
    (WittVector.p_nonzero (p := p) (R := K)) (WittVector.irreducible p).not_isUnit
    (fun n hn => witt_natCast_isUnit_of_not_dvd (K := K) n hn) h

/-- `end_to_end_precision` over `W(K)`, with the descent of divisibility to `ℤ` proved by
`witt_int_pow_dvd_of_cast_dvd`. Every other hypothesis is that of `end_to_end_precision`:
the column data, the comparison `hPmap`, the Weil envelopes, the functional equation
with its sign, the precision checks, and the computed residues. -/
theorem witt_end_to_end_precision {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup H] [Module W H] {L : Submodule W H} {n : ℕ}
    {m : ι → ℕ} {r : ℕ → ℕ} (data : ColumnApproximation L p n m r)
    (b : Module.Basis ι W L) (σ : W →+* W) (a e k h : ℕ) (s : ℕ → ℕ)
    (he : ∀ j, e ≤ n + 1 - m j + r (m j))
    (hbudget : ∀ i, i ≤ h →
      ∀ t ∈ (Finset.univ : Finset ι).powersetCard i, ∀ j : t,
        s i ≤ (∑ l : ↥t, (n + 1 - m l.1)) +
          if a ≤ 1 then r (m j.1) else min (r (m j.1)) e)
    {P Q : Polynomial ℤ} (bound D E : ℕ → ℤ)
    (hPmap : P.map (Int.castRingHom W) =
      (frobeniusProduct σ (data.matrix b) a).charpolyRev)
    (hcover : k ≤ 2 * h + 1) (hPdeg : P.natDegree ≤ k) (hQdeg : Q.natDegree ≤ k)
    (hD : ∀ i, i ≤ k → D i ≠ 0)
    (hPdual : ∀ i, i ≤ k → D i * P.coeff (k - i) = E i * P.coeff i)
    (hQdual : ∀ i, i ≤ k → D i * Q.coeff (k - i) = E i * Q.coeff i)
    (hPbound : ∀ i, i ≤ h → |P.coeff i| ≤ bound i)
    (hQbound : ∀ i, i ≤ h → |Q.coeff i| ≤ bound i)
    (hmodulus : ∀ i, i ≤ h → 2 * bound i < (p : ℤ) ^ s i)
    (hcomputed : ∀ i, i ≤ h → (p : W) ^ s i ∣ (Q.coeff i : W) -
      (frobeniusProduct σ (data.computedMatrix b) a).charpolyRev.coeff i) :
    PrecisionSummary p n m r σ (data.matrix b) (data.computedMatrix b) ∧ P = Q :=
  end_to_end_precision data b σ a e k h s he hbudget bound D E hPmap hcover hPdeg hQdeg
    hD hPdual hQdual hPbound hQbound hmodulus
    (fun _ _ _ hz => witt_int_pow_dvd_of_cast_dvd hz) hcomputed

/-- Recovery of the normalized Frobenius polynomial over `W(K)` with the precisions of
Costa's Section 1.6. The basis has `hodge l` columns of pole order `l`, and `hcert` is the
check proved for the thesis tables. `hPweil` and `hQweil` are the Weil bounds on power
sums, squared: `s_i ^ 2 ≤ k ^ 2 * q ^ (n * i)` with `k` the rank and `q = p ^ a`. The
comparison `hPmap`, the functional equation with its sign, and the computed residues are
as in `end_to_end_precision`. With `a ≥ 2` factors, `hr'` caps the relative precisions at
the common absolute precision `e`. -/
theorem witt_end_to_end_precision_newton {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup H] [Module W H] {L : Submodule W H} {n : ℕ}
    {m : ι → ℕ} {r : ℕ → ℕ} (data : ColumnApproximation L p n m r)
    (b : Module.Basis ι W L) (σ : W →+* W) (a e k h : ℕ) (s hodge r' : ℕ → ℕ)
    (he : ∀ j, e ≤ n + 1 - m j + r (m j))
    (hr' : ∀ l, r' l ≤ if a ≤ 1 then r l else min (r l) e)
    (hhodge : ∀ l, (Finset.univ.filter fun j => m j = l).card = hodge l)
    (hcert : RecoveryCertificate (n + 1) a h p hodge r' s)
    {P Q : Polynomial ℤ} (D E : ℕ → ℤ)
    (hPmap : P.map (Int.castRingHom W) =
      (frobeniusProduct σ (data.matrix b) a).charpolyRev)
    (hcover : k ≤ 2 * h + 1) (hPdeg : P.natDegree ≤ k) (hQdeg : Q.natDegree ≤ k)
    (hD : ∀ i, i ≤ k → D i ≠ 0)
    (hPdual : ∀ i, i ≤ k → D i * P.coeff (k - i) = E i * P.coeff i)
    (hQdual : ∀ i, i ≤ k → D i * Q.coeff (k - i) = E i * Q.coeff i)
    (hQ0 : Q.coeff 0 = 1)
    (hPweil : ∀ i ∈ Finset.Icc 1 h,
      powerSum P i ^ 2 ≤ (Fintype.card ι : ℤ) ^ 2 * (p : ℤ) ^ (a * n * i))
    (hQweil : ∀ i ∈ Finset.Icc 1 h,
      powerSum Q i ^ 2 ≤ (Fintype.card ι : ℤ) ^ 2 * (p : ℤ) ^ (a * n * i))
    (hcomputed : ∀ i ∈ Finset.Icc 1 h, (p : W) ^ s i ∣ (Q.coeff i : W) -
      (frobeniusProduct σ (data.computedMatrix b) a).charpolyRev.coeff i) :
    P = Q := by
  have hsummary := column_precision_summary data b σ
  have hm : ∀ j, m j ∈ Finset.Icc 1 (n + 1) :=
    fun j => Finset.mem_Icc.mpr ⟨data.pole_pos j, data.pole_le j⟩
  have hP0 : P.coeff 0 = 1 := by
    have hc := congrArg (fun T : Polynomial W => T.coeff 0) hPmap
    simp only [Polynomial.coeff_map] at hc
    rw [Polynomial.coeff_zero_eq_eval_zero (frobeniusProduct σ (data.matrix b) a).charpolyRev,
      Matrix.eval_charpolyRev] at hc
    have hz : ((P.coeff 0 - 1 : ℤ) : W) = 0 := by
      rw [Int.cast_sub, Int.cast_one, sub_eq_zero]
      exact hc
    let := wittVector_charZero (p := p) (k := K)
    exact sub_eq_zero.mp (Int.cast_eq_zero.mp hz)
  have hk : Fintype.card ι = ∑ l ∈ Finset.Icc 1 (n + 1), hodge l := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := m)
      (t := Finset.Icc 1 (n + 1)) (fun j _ => hm j)]
    exact Finset.sum_congr rfl fun l _ => hhodge l
  have hcongr : ∀ i ∈ Finset.Icc 1 h, (p : ℤ) ^ s i ∣ P.coeff i - Q.coeff i := by
    intro i hi
    have hb : ∀ t ∈ (Finset.univ : Finset ι).powersetCard i, ∀ j : t,
        s i ≤ (∑ l : ↥t, (n + 1 - m l.1)) +
          if a ≤ 1 then r (m j.1) else min (r (m j.1)) e := by
      intro t ht j
      have hpos : 1 ≤ hodge (m j.1) := by
        rw [← hhodge]
        exact Finset.card_pos.mpr ⟨j.1, by simp⟩
      have h1 := (hcert i hi).1 (m j.1) (hm j.1) hpos
      have h2 := hodgeBudget_le hm hhodge r' j.2
      rw [(Finset.mem_powersetCard.mp ht).2] at h2
      have h3 := hr' (m j.1)
      rw [Finset.sum_coe_sort t (fun l => n + 1 - m l)]
      generalize (if a ≤ 1 then r (m j.1) else min (r (m j.1)) e) = c at h3 ⊢
      omega
    have hprec := hsummary.coefficient_congruent a e (s i) i he hb
    have hcoeff := congrArg (fun T : Polynomial W => T.coeff i) hPmap
    simp only [Polynomial.coeff_map] at hcoeff
    rw [← hcoeff] at hprec
    apply witt_int_pow_dvd_of_cast_dvd (K := K)
    simpa only [eq_intCast, Int.cast_sub, sub_sub_sub_cancel_right] using
      dvd_sub hprec (hcomputed i hi)
  have hlow := low_coeff_eq_of_powerSum_sq_le h (fun i => (p : ℤ) ^ s i)
    (fun i => (Fintype.card ι : ℤ) ^ 2 * (p : ℤ) ^ (a * n * i)) hP0 hQ0 hPweil hQweil
    (by
      intro i hi
      have h2 := (hcert i hi).2
      rw [← hk, Nat.add_sub_cancel] at h2
      have h2' : ((4 * Fintype.card ι ^ 2 * p ^ (a * n * i) : ℕ) : ℤ) <
          ((i ^ 2 * p ^ (2 * s i) : ℕ) : ℤ) := by exact_mod_cast h2
      push_cast at h2'
      calc 4 * ((Fintype.card ι : ℤ) ^ 2 * (p : ℤ) ^ (a * n * i))
          = 4 * (Fintype.card ι : ℤ) ^ 2 * (p : ℤ) ^ (a * n * i) := by ring
        _ < (i : ℤ) ^ 2 * (p : ℤ) ^ (2 * s i) := h2'
        _ = ((i : ℤ) * (p : ℤ) ^ s i) ^ 2 := by rw [pow_mul]; ring)
    hcongr
  exact polynomial_eq_of_low_coeff_of_duality k h D E hcover hPdeg hQdeg hD hPdual hQdual hlow

end Projective.DifferentialForms
