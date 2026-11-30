import PoleReduction.DifferentialForms.FrobeniusColumnPrecision
import PoleReduction.Arithmetic.FrobeniusProductPrecision
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# From column precision to the integral Frobenius polynomial

`ColumnApproximation` packages exactly the two conclusions of `column_precision`,
for basis columns with pole orders between one and the projective dimension `n + 1`.
Its columns initially live in an ambient module. Both columns are proved integral,
and an integral basis of the lattice gives the true and computed matrices.
`column_precision_summary` transfers lattice precision to matrix precision and then
reuses the twisted-product and column-weighted determinant estimates.
`end_to_end_precision` adds uniqueness of the recovered integral polynomial.

The literature inputs behind the column hypotheses are Costa's thesis, Chapter 1,
equation (1.7), the finite regrouping of Lemma 1.10, and the integral scaled reductions
of Lemma 1.7 and Propositions 1.15 and 1.18, including the final map of Section 1.5.3.
These enter through `column_precision`; this module does not construct Frobenius.
For polynomial recovery the cohomological comparison and integrality, Weil bounds,
and the functional equation with its fixed sign are separate hypotheses, as in
Chapter 1, equations (1.3)-(1.4) and the proof of Theorem 1.1. The coefficient-ring
divisibility reflection and the computed residue classes are also explicit inputs.

The matrices represent `p⁻¹ σ`; their product of `a` twists already represents
`q⁻¹ Frob_q`, where `q = p^a`. Consequently its `charpolyRev` is the desired normalized
polynomial, with no additional division by `q`. The theorems here check an explicitly
supplied sufficient coefficient-precision budget. The precision selection of Section 1.6,
by Newton identities and Hodge numbers, is `witt_end_to_end_precision_newton`.
-/

noncomputable section

namespace Projective.FrobeniusSummary

open FrobeniusColumn FrobeniusPrecision
open scoped BigOperators

variable {R H ι : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- Membership in a power of a lattice implies divisibility of each coordinate in
any integral basis of that lattice. No cancellation or domain assumption is needed. -/
theorem coordinate_dvd_of_mem_powerLattice {L : Submodule R H}
    (b : Module.Basis ι R L) {p c : ℕ} {x : L}
    (hx : (x : H) ∈ powerLattice L p c) (i : ι) :
    (p : R) ^ c ∣ b.repr x i := by
  obtain ⟨y, hy, heq⟩ := hx
  have heq' : (p : R) ^ c • (⟨y, hy⟩ : L) = x := Subtype.ext heq
  refine ⟨b.repr ⟨y, hy⟩ i, ?_⟩
  rw [← heq']
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- A family of the two conclusions of `column_precision`. The true and computed
columns remain ambient classes; integrality of both is a consequence of `precision`. -/
structure ColumnApproximation (L : Submodule R H) (p n : ℕ)
    (m : ι → ℕ) (r : ℕ → ℕ) where
  /-- The exact columns of the normalized semilinear operator. -/
  column : ι → H
  /-- The computed columns after the final normalization. -/
  computed : ι → H
  /-- Every column has positive pole order. -/
  pole_pos : ∀ j, 1 ≤ m j
  /-- The basis pole orders are at most the projective dimension. -/
  pole_le : ∀ j, m j ≤ n + 1
  /-- Exactly the weight and absolute-error assertions supplied by `column_precision`. -/
  precision : ∀ j, column j ∈ powerLattice L p (n + 1 - m j) ∧
    column j - computed j ∈ powerLattice L p (n + 1 - m j + r (m j))

namespace ColumnApproximation

variable {L : Submodule R H} {p n : ℕ} {m : ι → ℕ} {r : ℕ → ℕ}
variable (data : ColumnApproximation L p n m r)

/-- The exact normalized columns are integral in the specified lattice. -/
theorem column_mem (j : ι) : data.column j ∈ L :=
  powerLattice_le L p _ (data.precision j).1

/-- The computed columns are integral because their errors and exact values are integral. -/
theorem computed_mem (j : ι) : data.computed j ∈ L := by
  have herr := powerLattice_le L p _ (data.precision j).2
  simpa only [sub_sub_cancel] using L.sub_mem (data.column_mem j) herr

/-- The exact columns, now regarded as elements of the integral lattice. -/
def integralColumn (j : ι) : L := ⟨data.column j, data.column_mem j⟩

/-- The computed columns, now regarded as elements of the integral lattice. -/
def integralComputed (j : ι) : L := ⟨data.computed j, data.computed_mem j⟩

/-- The true matrix in a chosen integral basis of the lattice. -/
def matrix (b : Module.Basis ι R L) : Matrix ι ι R :=
  fun i j => b.repr (data.integralColumn j) i

/-- The computed matrix in the same integral basis. -/
def computedMatrix (b : Module.Basis ι R L) : Matrix ι ι R :=
  fun i j => b.repr (data.integralComputed j) i

/-- The lattice weight of each true column is the divisibility of all its entries. -/
theorem matrix_columnDivisible (b : Module.Basis ι R L) :
    ColumnDivisible (p : R) (fun j => n + 1 - m j) (data.matrix b) := by
  intro i j
  exact coordinate_dvd_of_mem_powerLattice b (x := data.integralColumn j)
    (data.precision j).1 i

/-- The lattice error gives the claimed absolute precision in every matrix entry. -/
theorem matrix_columnCongruent (b : Module.Basis ι R L) :
    ColumnCongruent (p : R) (fun j => n + 1 - m j + r (m j))
      (data.matrix b) (data.computedMatrix b) := by
  intro i j
  have herr : ((data.integralColumn j - data.integralComputed j : L) : H) ∈
      powerLattice L p (n + 1 - m j + r (m j)) := (data.precision j).2
  have h := coordinate_dvd_of_mem_powerLattice b
    (x := data.integralColumn j - data.integralComputed j) herr i
  change (p : R) ^ (n + 1 - m j + r (m j)) ∣
    b.repr (data.integralColumn j) i - b.repr (data.integralComputed j) i
  simpa only [map_sub, Finsupp.sub_apply] using h

end ColumnApproximation

section Finite

variable [Fintype ι] [DecidableEq ι]

/-- The matrix, twisted-product, and determinant consequences of a column certificate.
For at least two factors the relative precision becomes `min (r (m j)) e`, where
`e` is any common lower bound on the absolute input precisions. The one-factor case
retains the original relative precisions; the zero-factor product is exact. -/
structure PrecisionSummary (p n : ℕ) (m : ι → ℕ) (r : ℕ → ℕ)
    (σ : R →+* R) (A B : Matrix ι ι R) : Prop where
  /-- Each exact input column has its specified weight. -/
  column_divisible : ColumnDivisible (p : R) (fun j => n + 1 - m j) A
  /-- Each input column has its specified absolute precision. -/
  column_congruent : ColumnCongruent (p : R) (fun j => n + 1 - m j + r (m j)) A B
  /-- Each additional factor adds any common lower column weight. -/
  product_divisible : ∀ d, (∀ j, d ≤ n + 1 - m j) → ∀ a,
    ColumnDivisible (p : R) (fun j => n + 1 - m j + a * d)
      (frobeniusProduct σ A (a + 1))
  /-- The two sources of product error give the minimum of their precision bounds. -/
  product_congruent : ∀ d e, (∀ j, d ≤ n + 1 - m j) →
    (∀ j, e ≤ n + 1 - m j + r (m j)) → ∀ a,
    ColumnCongruent (p : R)
      (fun j => min (n + 1 - m j + r (m j) + (a + 1) * d)
        (n + 1 - m j + e + a * d))
      (frobeniusProduct σ A (a + 2)) (frobeniusProduct σ B (a + 2))
  /-- A common absolute precision is preserved at every product length. -/
  product_uniform : ∀ e, (∀ j, e ≤ n + 1 - m j + r (m j)) → ∀ a,
    ColumnCongruent (p : R) (fun _ => e)
      (frobeniusProduct σ A a) (frobeniusProduct σ B a)
  /-- The column-weighted principal-minor criterion bounds each determinant coefficient. -/
  coefficient_congruent : ∀ a e s k,
    (∀ j, e ≤ n + 1 - m j + r (m j)) →
    (∀ t ∈ (Finset.univ : Finset ι).powersetCard k, ∀ j : t,
      s ≤ (∑ l : ↥t, (n + 1 - m l.1)) +
        if a ≤ 1 then r (m j.1) else min (r (m j.1)) e) →
    (p : R) ^ s ∣ (frobeniusProduct σ A a).charpolyRev.coeff k -
      (frobeniusProduct σ B a).charpolyRev.coeff k

/-- Assemble all matrix and determinant precision statements from the conclusions
of `column_precision`. No matrix congruence is assumed: it is proved from the lattice
errors. A ring endomorphism automatically fixes the natural-number scalar `p`. -/
theorem column_precision_summary {L : Submodule R H} {p n : ℕ}
    {m : ι → ℕ} {r : ℕ → ℕ} (data : ColumnApproximation L p n m r)
    (b : Module.Basis ι R L) (σ : R →+* R) :
    PrecisionSummary p n m r σ (data.matrix b) (data.computedMatrix b) := by
  have hA := data.matrix_columnDivisible b
  have hAB := data.matrix_columnCongruent b
  have hσ : σ (p : R) = (p : R) := map_natCast σ p
  have hwc (j : ι) : n + 1 - m j ≤ n + 1 - m j + r (m j) := Nat.le_add_right _ _
  refine ⟨hA, hAB, ?_, ?_, ?_, ?_⟩
  · intro d hd a
    exact frobeniusProduct_column_divisible σ hσ hd hA a
  · intro d e hd he a
    exact frobeniusProduct_column_precision σ hσ hd he hwc hA hAB a
  · intro e he a
    exact frobeniusProduct_uniform_precision σ hσ he hAB a
  · intro a e s k he hs
    cases a with
    | zero =>
      simp only [frobeniusProduct, sub_self]
      exact dvd_zero _
    | succ a =>
      cases a with
      | zero =>
        simp only [Nat.zero_add, frobeniusProduct_one]
        apply charpolyRev_coeff_congr_weighted hA hwc hAB
        intro t ht j
        have h := hs t ht j
        simp only [Nat.zero_add, le_refl, ite_true] at h
        omega
      | succ a =>
        apply frobeniusProduct_charpolyRev_coeff_congr_relative σ hσ he hA hAB
        intro t ht j
        have h := hs t ht j
        simpa only [show ¬a + 1 + 1 ≤ 1 by omega, ite_false] using h

/-- End-to-end conditional correctness and unique recovery of the normalized polynomial.

`data.precision` is supplied column by column by `column_precision`: its literature
premises are the Frobenius expansion (Costa (1.7)), Lemma 1.10's finite regrouping,
and the integral reductions of Lemma 1.7 and Propositions 1.15/1.18. `hPmap` is the
cohomological comparison and integrality input; `hPbound` and `hQbound` are integer
envelopes for the Weil bounds. `hPdual` and `hQdual` specify the same functional
equation, including its sign. `hreflect` descends divisibility to the integers.
The inequalities `hbudget` and `hmodulus` are explicit sufficient precision checks;
`hcomputed` records the candidate's computed residues. None is silently inferred
from purity, or from the unformalized precision selection in Costa, Section 1.6.

The result contains all column, product, and coefficient precision certificates,
and says that any integral candidate satisfying those residues, bounds, and fixed
functional equation equals the true polynomial. It does not assert an algorithm
for selecting that candidate, or construct the semilinear Frobenius operator. -/
theorem end_to_end_precision {L : Submodule R H} {p n : ℕ}
    {m : ι → ℕ} {r : ℕ → ℕ} (data : ColumnApproximation L p n m r)
    (b : Module.Basis ι R L) (σ : R →+* R) (a e k h : ℕ) (s : ℕ → ℕ)
    (he : ∀ j, e ≤ n + 1 - m j + r (m j))
    (hbudget : ∀ i, i ≤ h →
      ∀ t ∈ (Finset.univ : Finset ι).powersetCard i, ∀ j : t,
        s i ≤ (∑ l : ↥t, (n + 1 - m l.1)) +
          if a ≤ 1 then r (m j.1) else min (r (m j.1)) e)
    {P Q : Polynomial ℤ} (bound D E : ℕ → ℤ)
    (hPmap : P.map (Int.castRingHom R) =
      (frobeniusProduct σ (data.matrix b) a).charpolyRev)
    (hcover : k ≤ 2 * h + 1) (hPdeg : P.natDegree ≤ k) (hQdeg : Q.natDegree ≤ k)
    (hD : ∀ i, i ≤ k → D i ≠ 0)
    (hPdual : ∀ i, i ≤ k → D i * P.coeff (k - i) = E i * P.coeff i)
    (hQdual : ∀ i, i ≤ k → D i * Q.coeff (k - i) = E i * Q.coeff i)
    (hPbound : ∀ i, i ≤ h → |P.coeff i| ≤ bound i)
    (hQbound : ∀ i, i ≤ h → |Q.coeff i| ≤ bound i)
    (hmodulus : ∀ i, i ≤ h → 2 * bound i < (p : ℤ) ^ s i)
    (hreflect : ∀ i, i ≤ h → ∀ z : ℤ,
      (p : R) ^ s i ∣ (z : R) → (p : ℤ) ^ s i ∣ z)
    (hcomputed : ∀ i, i ≤ h → (p : R) ^ s i ∣ (Q.coeff i : R) -
      (frobeniusProduct σ (data.computedMatrix b) a).charpolyRev.coeff i) :
    PrecisionSummary p n m r σ (data.matrix b) (data.computedMatrix b) ∧ P = Q := by
  have hsummary := column_precision_summary data b σ
  refine ⟨hsummary, ?_⟩
  apply polynomial_eq_of_common_residue (Int.castRingHom R)
    (frobeniusProduct σ (data.computedMatrix b) a).charpolyRev h bound
    (fun i => (p : ℤ) ^ s i)
    (polynomial_eq_of_low_coeff_of_duality k h D E hcover hPdeg hQdeg
      hD hPdual hQdual) hPbound hQbound hmodulus
  · intro i hi z hz
    exact hreflect i hi z (by simpa using hz)
  · intro i hi
    have hcoeff := congrArg (fun T : Polynomial R => T.coeff i) hPmap
    simp only [Polynomial.coeff_map] at hcoeff
    have hprec := hsummary.coefficient_congruent a e (s i) i he (hbudget i hi)
    simpa only [map_pow, map_natCast, hcoeff] using hprec
  · intro i hi
    simpa using hcomputed i hi

end Finite

end Projective.FrobeniusSummary
