import PoleReduction.DifferentialForms.FrobeniusPrecisionSummary
import PoleReduction.DifferentialForms.CoarseNumeratorClearing
import PoleReduction.Arithmetic.DivisibilityDescent

/-!
# Recovering the Frobenius polynomial over the Witt vectors

Over the Witt vectors `W(K)` of a field `K` of characteristic `p`, divisibility of an
integer by `p ^ s` descends from `W(K)` to `ℤ`: integers prime to `p` are units, `p` is
nonzero, and `p` is not a unit. So `end_to_end_precision` holds over `W(K)` without its
descent hypothesis. Perfectness of `K` is not needed here.
-/

namespace Projective.DifferentialForms

open FrobeniusColumn FrobeniusPrecision FrobeniusSummary

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]

local notation "W" => WittVector p K

/-- Divisibility of an integer by `p ^ s` in `W(K)` implies divisibility in `ℤ`. -/
theorem witt_int_pow_dvd_of_cast_dvd {s : ℕ} {z : ℤ}
    (h : (p : W) ^ s ∣ (z : W)) : (p : ℤ) ^ s ∣ z := by
  have hpunit : ¬IsUnit (p : W) := fun hu => by
    have h0 := hu.map (WittVector.constantCoeff : W →+* K)
    rw [map_natCast, CharP.cast_eq_zero] at h0
    exact not_isUnit_zero h0
  exact int_pow_dvd_of_cast_dvd (Fact.out : p.Prime).one_lt
    (WittVector.p_nonzero (p := p) (R := K)) hpunit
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

end Projective.DifferentialForms
