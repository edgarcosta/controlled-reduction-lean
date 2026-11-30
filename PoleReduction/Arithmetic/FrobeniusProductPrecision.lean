import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Ring.Divisibility.Basic

/-!
# Frobenius product precision and recovery of the integral Frobenius polynomial

We use divisibility by powers of an arbitrary element of a commutative ring. A ring
endomorphism fixing that element preserves every stated precision. The estimates allow
different weights and different absolute precisions in different columns.

* `frobeniusProduct_column_precision` separates errors in the last factor from earlier errors.
* `frobeniusProduct_uniform_precision` preserves a common precision for every product length.
* `charpolyRev_coeff_congr_weighted` uses the weights of the columns of each principal minor.
* `polynomial_eq_of_low_coeff_of_duality` reconstructs from a fixed functional equation.
* `polynomial_eq_of_common_residue` recovers bounded integral coefficients from their residues.
* `frobeniusProduct_charpolyRev_coeff_congr_relative` accepts a relative precision vector.
* `frobeniusProduct_recovers_integer_polynomial` combines the uniform estimates and recovery.

## Normalization and geometric inputs

For Costa's algorithm put `w j = N - m j` and `c j = w j + rPole (m j)`, where `m j ≤ N`.
If `F` represents the normalized semilinear operator `p⁻¹ σ`, its product of `a` twists
already represents `q⁻¹ Frob_q`, for `q = p^a`. Thus `Q = (frobeniusProduct σ F a).charpolyRev`;
there is no further division by `q`. Mathlib's `Matrix.charpolyRev` is `det (1 - X * F)`.

Costa, *Effective computations of Hasse-Weil zeta functions*, Ph.D. thesis, NYU (2015),
Chapter 1, (1.3)-(1.4), the proof of Theorem 1.1 (p. 27), and Section 1.6 (pp. 27-28),
supplies the cohomological comparison, integrality, Weil bounds, and precision-selection
context. The proof on p. 27 uses unnormalized `F` and therefore includes `q⁻¹` explicitly.
For ambient dimension `N`, the normalized polynomial has weight `N - 1`: its coefficient
of degree `i` has bound `binom(k, i) * q^((N - 1) * i / 2)`. The thesis prints the weaker
uniform bound `binom(k, ceil(k/2)) * q^(N * ceil(k/2) / 2)` for the required low coefficients.

These geometric assertions are hypotheses here, not new axioms. Integer divisibility must
reflect from the chosen coefficient ring, and low-coefficient determination must include
any functional-equation sign data. Purity alone does not supply that sign. Section 1.6's
optimized choice of relative precisions using Newton identities and Mazur's inequality is
not formalized; the theorems provide explicit sufficient certificates for a chosen vector.
-/

namespace Projective.FrobeniusPrecision

section

open scoped BigOperators

variable {ι R : Type*} [CommRing R]

/-- Every entry in column `j` is divisible by `p ^ w j`. -/
def ColumnDivisible (p : R) (w : ι → ℕ) (A : Matrix ι ι R) : Prop :=
  ∀ i j, p ^ w j ∣ A i j

/-- The difference in column `j` is divisible by `p ^ c j`. -/
def ColumnCongruent (p : R) (c : ι → ℕ) (A B : Matrix ι ι R) : Prop :=
  ∀ i j, p ^ c j ∣ A i j - B i j

private theorem pow_dvd_weaken {p x : R} {u v : ℕ} (huv : u ≤ v)
    (hx : p ^ v ∣ x) : p ^ u ∣ x := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le huv
  exact (show p ^ u ∣ p ^ (u + s) from ⟨p ^ s, pow_add p u s⟩).trans hx

private theorem pow_dvd_mul {p x y : R} {u v : ℕ}
    (hx : p ^ u ∣ x) (hy : p ^ v ∣ y) : p ^ (u + v) ∣ x * y := by
  obtain ⟨x', hx⟩ := hx
  obtain ⟨y', hy⟩ := hy
  refine ⟨x' * y', ?_⟩
  rw [hx, hy, pow_add]
  ring

private theorem pow_dvd_map {p x : R} {u : ℕ} (σ : R →+* R)
    (hσ : σ p = p) (hx : p ^ u ∣ x) : p ^ u ∣ σ x := by
  obtain ⟨y, hy⟩ := hx
  refine ⟨σ y, ?_⟩
  rw [hy, map_mul, map_pow, hσ]

private theorem columnDivisible_of_congruent {p : R} {w c : ι → ℕ}
    {A B : Matrix ι ι R} (hwc : ∀ j, w j ≤ c j)
    (hA : ColumnDivisible p w A) (hAB : ColumnCongruent p c A B) :
    ColumnDivisible p w B := by
  intro i j
  have h : p ^ w j ∣ A i j - (A i j - B i j) :=
    dvd_sub (hA i j) (pow_dvd_weaken (hwc j) (hAB i j))
  have hEq : A i j - (A i j - B i j) = B i j := by ring
  rwa [hEq] at h

section Finite

variable [Fintype ι] [DecidableEq ι]

/-- The ordered product `A * σ(A) * ... * σ^(a-1)(A)`, with empty product `1`. -/
def frobeniusProduct (σ : R →+* R) (A : Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => 1
  | a + 1 => A * σ.mapMatrix (frobeniusProduct σ A a)

/-- A product with one Frobenius factor is the original matrix. -/
@[simp] theorem frobeniusProduct_one (σ : R →+* R) (A : Matrix ι ι R) :
    frobeniusProduct σ A 1 = A := by
  simp only [frobeniusProduct, map_one, mul_one]

private theorem columnDivisible_map {p : R} {w : ι → ℕ}
    {A : Matrix ι ι R} (σ : R →+* R) (hσ : σ p = p)
    (hA : ColumnDivisible p w A) : ColumnDivisible p w (σ.mapMatrix A) := by
  intro i j
  exact pow_dvd_map σ hσ (hA i j)

private theorem columnCongruent_map {p : R} {c : ι → ℕ}
    {A B : Matrix ι ι R} (σ : R →+* R) (hσ : σ p = p)
    (hAB : ColumnCongruent p c A B) :
    ColumnCongruent p c (σ.mapMatrix A) (σ.mapMatrix B) := by
  intro i j
  change p ^ c j ∣ σ (A i j) - σ (B i j)
  rw [← map_sub]
  exact pow_dvd_map σ hσ (hAB i j)

omit [DecidableEq ι] in
private theorem columnDivisible_mul {p : R} {d : ℕ} {v : ι → ℕ}
    {A C : Matrix ι ι R} (hA : ColumnDivisible p (fun _ => d) A)
    (hC : ColumnDivisible p v C) :
    ColumnDivisible p (fun j => d + v j) (A * C) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => pow_dvd_mul (hA i k) (hC k j)

omit [DecidableEq ι] in
private theorem columnCongruent_mul {p : R} {d e : ℕ} {v f t : ι → ℕ}
    {A B C D : Matrix ι ι R} (hB : ColumnDivisible p (fun _ => d) B)
    (hC : ColumnDivisible p v C) (hAB : ColumnCongruent p (fun _ => e) A B)
    (hCD : ColumnCongruent p f C D) (ht₁ : ∀ j, t j ≤ e + v j)
    (ht₂ : ∀ j, t j ≤ d + f j) : ColumnCongruent p t (A * C) (B * D) := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro k _
  have hterm : A i k * C k j - B i k * D k j =
      (A i k - B i k) * C k j + B i k * (C k j - D k j) := by ring
  rw [hterm]
  exact dvd_add
    (pow_dvd_weaken (ht₁ j) (pow_dvd_mul (hAB i k) (hC k j)))
    (pow_dvd_weaken (ht₂ j) (pow_dvd_mul (hB i k) (hCD k j)))

/-- Each additional Frobenius factor adds the uniform lower column weight `d`. -/
theorem frobeniusProduct_column_divisible {p : R} {w : ι → ℕ} {d : ℕ}
    {A : Matrix ι ι R} (σ : R →+* R) (hσ : σ p = p)
    (hd : ∀ j, d ≤ w j) (hA : ColumnDivisible p w A) (a : ℕ) :
    ColumnDivisible p (fun j => w j + a * d) (frobeniusProduct σ A (a + 1)) := by
  have hA' : ColumnDivisible p (fun _ => d) A :=
    fun i j => pow_dvd_weaken (hd j) (hA i j)
  induction a with
  | zero => simpa only [Nat.zero_mul, Nat.add_zero, Nat.zero_add, frobeniusProduct_one] using hA
  | succ a ih =>
      have h := columnDivisible_mul hA' (columnDivisible_map σ hσ ih)
      change ColumnDivisible p (fun j => w j + (a + 1) * d)
        (A * σ.mapMatrix (frobeniusProduct σ A (a + 1)))
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm] using h

/-- For two or more factors, distinguish an error in the last factor from an error
in an earlier factor. Here `d` and `e` are lower bounds on all column weights and
all absolute input precisions, respectively. -/
theorem frobeniusProduct_column_precision {p : R} {w c : ι → ℕ} {d e : ℕ}
    {A B : Matrix ι ι R} (σ : R →+* R) (hσ : σ p = p)
    (hd : ∀ j, d ≤ w j) (he : ∀ j, e ≤ c j) (hwc : ∀ j, w j ≤ c j)
    (hA : ColumnDivisible p w A) (hAB : ColumnCongruent p c A B) (a : ℕ) :
    ColumnCongruent p (fun j => min (c j + (a + 1) * d) (w j + e + a * d))
      (frobeniusProduct σ A (a + 2)) (frobeniusProduct σ B (a + 2)) := by
  have hB := columnDivisible_of_congruent hwc hA hAB
  have hB' : ColumnDivisible p (fun _ => d) B :=
    fun i j => pow_dvd_weaken (hd j) (hB i j)
  have hAB' : ColumnCongruent p (fun _ => e) A B :=
    fun i j => pow_dvd_weaken (he j) (hAB i j)
  induction a with
  | zero =>
      simp only [frobeniusProduct, map_one, mul_one, Nat.zero_add, Nat.one_mul,
        Nat.zero_mul, Nat.add_zero]
      apply columnCongruent_mul hB' (columnDivisible_map σ hσ hA) hAB'
        (columnCongruent_map σ hσ hAB)
      · intro j
        omega
      · intro j
        omega
  | succ a ih =>
      change ColumnCongruent p
        (fun j => min (c j + (a + 1 + 1) * d) (w j + e + (a + 1) * d))
        (A * σ.mapMatrix (frobeniusProduct σ A (a + 2)))
        (B * σ.mapMatrix (frobeniusProduct σ B (a + 2)))
      apply columnCongruent_mul hB'
        (columnDivisible_map σ hσ (frobeniusProduct_column_divisible σ hσ hd hA (a + 1)))
        hAB' (columnCongruent_map σ hσ ih)
      · intro j
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      · intro j
        simp only [Nat.add_mul, Nat.one_mul]
        omega

/-- A nonempty product has uniform absolute precision `e + a * d`, where it has
`a + 1` factors, each column has weight at least `d`, and each input column has
absolute precision at least `e`. -/
theorem frobeniusProduct_uniform_weighted_precision {p : R} {w c : ι → ℕ}
    {d e : ℕ} {A B : Matrix ι ι R} (σ : R →+* R) (hσ : σ p = p)
    (hd : ∀ j, d ≤ w j) (he : ∀ j, e ≤ c j) (hwc : ∀ j, w j ≤ c j)
    (hA : ColumnDivisible p w A) (hAB : ColumnCongruent p c A B) (a : ℕ) :
    ColumnCongruent p (fun _ => e + a * d)
      (frobeniusProduct σ A (a + 1)) (frobeniusProduct σ B (a + 1)) := by
  cases a with
  | zero =>
      simpa only [Nat.zero_mul, Nat.add_zero, Nat.zero_add, frobeniusProduct_one] using
        (show ColumnCongruent p (fun _ => e) A B from
          fun i j => pow_dvd_weaken (he j) (hAB i j))
  | succ a =>
      have h := frobeniusProduct_column_precision σ hσ hd he hwc hA hAB a
      intro i j
      apply pow_dvd_weaken (hx := h i j)
      have hdj := hd j
      have hej := he j
      simp only [Nat.add_mul, Nat.one_mul]
      omega

/-- Uniform absolute precision is preserved for every product length, including
zero. The input column precisions may differ and no weight hypothesis is needed. -/
theorem frobeniusProduct_uniform_precision {p : R} {c : ι → ℕ} {e : ℕ}
    {A B : Matrix ι ι R} (σ : R →+* R) (hσ : σ p = p)
    (he : ∀ j, e ≤ c j) (hAB : ColumnCongruent p c A B) (a : ℕ) :
    ColumnCongruent p (fun _ => e)
      (frobeniusProduct σ A a) (frobeniusProduct σ B a) := by
  cases a with
  | zero =>
      intro i j
      simp only [frobeniusProduct, sub_self]
      exact dvd_zero _
  | succ a =>
      have hA : ColumnDivisible p (fun _ => 0) A := by
        intro i j
        simp only [pow_zero]
        exact one_dvd _
      simpa only [Nat.mul_zero, Nat.add_zero] using
        frobeniusProduct_uniform_weighted_precision σ hσ
          (d := 0) (fun _ => le_rfl) he (fun _ => Nat.zero_le _) hA hAB a

end Finite

end

section

open scoped BigOperators
open Polynomial

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]

private theorem quotient_eq_iff_dvd_sub (d x y : R) :
    Ideal.Quotient.mk (Ideal.span {d}) x = Ideal.Quotient.mk (Ideal.span {d}) y ↔
      d ∣ x - y := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]

omit [Fintype ι] [DecidableEq ι] in
private theorem matrix_map_quotient_eq (d : R) {A B : Matrix ι ι R}
    (h : ∀ i j, d ∣ A i j - B i j) :
    A.map (Ideal.Quotient.mk (Ideal.span {d})) =
      B.map (Ideal.Quotient.mk (Ideal.span {d})) := by
  ext i j
  exact (quotient_eq_iff_dvd_sub d (A i j) (B i j)).2 (h i j)

private theorem det_dvd_sub_of_entrywise (d : R) {A B : Matrix ι ι R}
    (h : ∀ i j, d ∣ A i j - B i j) : d ∣ A.det - B.det := by
  apply (quotient_eq_iff_dvd_sub d A.det B.det).1
  rw [RingHom.map_det, RingHom.map_det]
  exact congrArg Matrix.det (matrix_map_quotient_eq d h)

/-- Entrywise congruence modulo `p ^ c` preserves every characteristic polynomial coefficient. -/
theorem charpoly_coeff_congr {p : R} {c : ℕ} {A B : Matrix ι ι R}
    (h : ∀ i j, p ^ c ∣ A i j - B i j) (k : ℕ) :
    p ^ c ∣ A.charpoly.coeff k - B.charpoly.coeff k := by
  let π := Ideal.Quotient.mk (Ideal.span {p ^ c})
  have hM : A.map π = B.map π := matrix_map_quotient_eq (p ^ c) h
  have hP : A.charpoly.map π = B.charpoly.map π := by
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, hM]
  apply (quotient_eq_iff_dvd_sub (p ^ c) _ _).1
  simpa only [Polynomial.coeff_map] using
    congrArg (fun P : Polynomial (R ⧸ Ideal.span {p ^ c}) => P.coeff k) hP

/-- The polynomial `det (1 - X * A)` commutes with arbitrary changes of coefficient ring. -/
theorem charpolyRev_map (f : R →+* S) (A : Matrix ι ι R) :
    (A.map f).charpolyRev = A.charpolyRev.map f := by
  unfold Matrix.charpolyRev
  change (1 - (X : S[X]) • (A.map f).map C).det =
    (Polynomial.mapRingHom f) (1 - (X : R[X]) • A.map C).det
  rw [RingHom.map_det]
  congr 1
  funext i j
  change (1 : Matrix ι ι S[X]) i j - X * C (f (A i j)) =
    Polynomial.map f ((1 : Matrix ι ι R[X]) i j - X * C (A i j))
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Entrywise congruence modulo `p ^ c` preserves every coefficient of `det (1 - X * A)`. -/
theorem charpolyRev_coeff_congr {p : R} {c : ℕ} {A B : Matrix ι ι R}
    (h : ∀ i j, p ^ c ∣ A i j - B i j) (k : ℕ) :
    p ^ c ∣ A.charpolyRev.coeff k - B.charpolyRev.coeff k := by
  let π := Ideal.Quotient.mk (Ideal.span {p ^ c})
  have hM : A.map π = B.map π := matrix_map_quotient_eq (p ^ c) h
  have hP : A.charpolyRev.map π = B.charpolyRev.map π := by
    rw [← charpolyRev_map, ← charpolyRev_map, hM]
  apply (quotient_eq_iff_dvd_sub (p ^ c) _ _).1
  simpa only [Polynomial.coeff_map] using
    congrArg (fun P : Polynomial (R ⧸ Ideal.span {p ^ c}) => P.coeff k) hP

private theorem det_congr_of_relative_columns {p : R} {w : ι → ℕ} {r : ℕ}
    {A B : Matrix ι ι R} (hA : ∀ i j, p ^ w j ∣ A i j)
    (hAB : ∀ i j, p ^ (w j + r) ∣ A i j - B i j) :
    p ^ (r + ∑ j, w j) ∣ A.det - B.det := by
  classical
  let U : Matrix ι ι R := fun i j => Classical.choose (hA i j)
  let E : Matrix ι ι R := fun i j => Classical.choose (hAB i j)
  let V : Matrix ι ι R := fun i j => U i j - p ^ r * E i j
  have hU (i j : ι) : A i j = p ^ w j * U i j := Classical.choose_spec (hA i j)
  have hE (i j : ι) : A i j - B i j = p ^ (w j + r) * E i j :=
    Classical.choose_spec (hAB i j)
  have hAm : A = Matrix.of (fun i j => p ^ w j * U i j) := by
    ext i j
    exact hU i j
  have hBm : B = Matrix.of (fun i j => p ^ w j * V i j) := by
    ext i j
    change B i j = p ^ w j * (U i j - p ^ r * E i j)
    calc
      B i j = A i j - (A i j - B i j) := by ring
      _ = _ := by rw [hE i j, hU i j, pow_add]; ring
  have hUV : ∀ i j, p ^ r ∣ U i j - V i j := by
    intro i j
    refine ⟨E i j, ?_⟩
    change U i j - (U i j - p ^ r * E i j) = p ^ r * E i j
    ring
  obtain ⟨t, ht⟩ := det_dvd_sub_of_entrywise (p ^ r) hUV
  refine ⟨t, ?_⟩
  rw [hAm, hBm, Matrix.det_mul_row, Matrix.det_mul_row, ← mul_sub,
    Finset.prod_pow_eq_pow_sum, ht, pow_add]
  ring

/-- A determinant error uses one column error and the divisibilities of all other columns. -/
theorem det_congr_weighted {p : R} {w c : ι → ℕ} {e : ℕ} {A B : Matrix ι ι R}
    (hA : ∀ i j, p ^ w j ∣ A i j) (hc : ∀ j, w j ≤ c j)
    (hAB : ∀ i j, p ^ c j ∣ A i j - B i j)
    (he : ∀ j, e + w j ≤ c j + ∑ l, w l) :
    p ^ e ∣ A.det - B.det := by
  let r := e - ∑ j, w j
  have hr (j : ι) : w j + r ≤ c j := by
    have := he j
    have := hc j
    dsimp [r]
    omega
  have hrel : ∀ i j, p ^ (w j + r) ∣ A i j - B i j :=
    fun i j => (pow_dvd_pow p (hr j)).trans (hAB i j)
  have hdet := det_congr_of_relative_columns hA hrel
  apply (pow_dvd_pow p ?_).trans hdet
  dsimp [r]
  omega

/-- Principal minors give a coefficientwise precision criterion for the characteristic polynomial.
For every `k`-element subset `s` and `j ∈ s`, the requested precision is at most the column
precision at `j` plus the sum of the other column weights in `s`. -/
theorem charpoly_coeff_congr_weighted {p : R} {w c : ι → ℕ} {e k : ℕ}
    {A B : Matrix ι ι R} (hA : ∀ i j, p ^ w j ∣ A i j)
    (hc : ∀ j, w j ≤ c j) (hAB : ∀ i j, p ^ c j ∣ A i j - B i j)
    (hk : k ≤ Fintype.card ι)
    (he : ∀ s ∈ (Finset.univ : Finset ι).powersetCard k, ∀ j : s,
      e + w j.1 ≤ c j.1 + ∑ l : s, w l.1) :
    p ^ e ∣ A.charpoly.coeff (Fintype.card ι - k) -
      B.charpoly.coeff (Fintype.card ι - k) := by
  rw [Matrix.charpoly_coeff_eq_sum_minors A k hk,
    Matrix.charpoly_coeff_eq_sum_minors B k hk, ← mul_sub, ← Finset.sum_sub_distrib]
  apply dvd_mul_of_dvd_right
  apply Finset.dvd_sum
  intro s hs
  exact det_congr_weighted (w := fun j : s => w j.1) (c := fun j : s => c j.1)
    (fun i j => hA i.1 j.1) (fun j => hc j.1) (fun i j => hAB i.1 j.1) (he s hs)

private theorem charpolyRev_coeff_eq_sum_minors_neg (A : Matrix ι ι R) (k : ℕ) :
    A.charpolyRev.coeff k = ∑ s ∈ Finset.univ.powersetCard k,
      ((-A).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  have h : A.charpolyRev = (1 + (X : R[X]) • (-A).map C).det := by
    simp only [Matrix.charpolyRev, sub_eq_add_neg]
    congr 2
    rw [Matrix.map_neg C (map_neg C) A, smul_neg]
  rw [h, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]

/-- Column weights refine the precision of every coefficient of `det (1 - X * A)`.
The condition is vacuous for the constant coefficient and for coefficients beyond the dimension,
which are therefore exact. -/
theorem charpolyRev_coeff_congr_weighted {p : R} {w c : ι → ℕ} {e k : ℕ}
    {A B : Matrix ι ι R} (hA : ∀ i j, p ^ w j ∣ A i j)
    (hc : ∀ j, w j ≤ c j) (hAB : ∀ i j, p ^ c j ∣ A i j - B i j)
    (he : ∀ s ∈ (Finset.univ : Finset ι).powersetCard k, ∀ j : s,
      e + w j.1 ≤ c j.1 + ∑ l : s, w l.1) :
    p ^ e ∣ A.charpolyRev.coeff k - B.charpolyRev.coeff k := by
  have hAn : ∀ i j, p ^ w j ∣ (-A) i j :=
    fun i j => dvd_neg.mpr (hA i j)
  have hABn : ∀ i j, p ^ c j ∣ (-A) i j - (-B) i j := by
    intro i j
    change p ^ c j ∣ -A i j - -B i j
    simpa only [neg_sub_neg, neg_sub] using (dvd_neg.mpr (hAB i j))
  rw [charpolyRev_coeff_eq_sum_minors_neg, charpolyRev_coeff_eq_sum_minors_neg,
    ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro s hs
  exact det_congr_weighted (w := fun j : s => w j.1) (c := fun j : s => c j.1)
    (fun i j => hAn i.1 j.1) (fun j => hc j.1) (fun i j => hABn i.1 j.1) (he s hs)

/-- If all entries have weight `d`, coefficient `k + 1` gains `k * d` digits of precision. -/
theorem charpolyRev_coeff_congr_uniform_weight {p : R} {d c : ℕ} {A B : Matrix ι ι R}
    (hA : ∀ i j, p ^ d ∣ A i j) (hdc : d ≤ c)
    (hAB : ∀ i j, p ^ c ∣ A i j - B i j) (k : ℕ) :
    p ^ (c + k * d) ∣ A.charpolyRev.coeff (k + 1) -
      B.charpolyRev.coeff (k + 1) := by
  apply charpolyRev_coeff_congr_weighted (w := fun _ => d) (c := fun _ => c)
    hA (fun _ => hdc) hAB
  intro s hs _j
  have hcard := (Finset.mem_powersetCard.mp hs).2
  simp [hcard, Nat.add_mul, Nat.add_assoc]

end

section

open Polynomial

/-- Two integers in `[-B, B]` with the same residue modulo `M > 2 * B` are equal. -/
theorem int_eq_of_dvd_sub_of_abs_le {x y B M : ℤ}
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hM : 2 * B < M) (hxy : M ∣ x - y) :
    x = y := by
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd hxy
  calc
    |x - y| = |x + -y| := rfl
    _ ≤ |x| + |-y| := abs_add_le _ _
    _ = |x| + |y| := by rw [abs_neg]
    _ ≤ B + B := add_le_add hx hy
    _ = 2 * B := (two_mul B).symm
    _ < M := hM

/-- The integer recovery criterion specialized to a power modulus; primality is unnecessary. -/
theorem int_eq_of_pow_dvd_sub_of_abs_le (p s : ℕ) {x y B : ℤ}
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hM : 2 * B < (p : ℤ) ^ s)
    (hxy : (p : ℤ) ^ s ∣ x - y) : x = y :=
  int_eq_of_dvd_sub_of_abs_le hx hy hM hxy

/-- A fixed functional equation reduces equality to the low coefficients.

The factors `D` and `E` encode the same functional equation, including its sign, for both
polynomials. One can take `h = (k + 1) / 2`; in fact `k ≤ 2 * h + 1` suffices.
-/
theorem polynomial_eq_of_low_coeff_of_duality {P Q : ℤ[X]} (k h : ℕ)
    (D E : ℕ → ℤ) (hcover : k ≤ 2 * h + 1)
    (hPdeg : P.natDegree ≤ k) (hQdeg : Q.natDegree ≤ k)
    (hD : ∀ i, i ≤ k → D i ≠ 0)
    (hPdual : ∀ i, i ≤ k → D i * P.coeff (k - i) = E i * P.coeff i)
    (hQdual : ∀ i, i ≤ k → D i * Q.coeff (k - i) = E i * Q.coeff i)
    (hlow : ∀ i, i ≤ h → P.coeff i = Q.coeff i) : P = Q := by
  apply Polynomial.ext
  intro i
  by_cases hik : i ≤ k
  · by_cases hih : i ≤ h
    · exact hlow i hih
    · have hjk : k - i ≤ k := Nat.sub_le _ _
      have hjh : k - i ≤ h := by omega
      have hji : k - (k - i) = i := by omega
      apply mul_left_cancel₀ (hD (k - i) hjk)
      calc
        D (k - i) * P.coeff i = E (k - i) * P.coeff (k - i) := by
          simpa only [hji] using hPdual (k - i) hjk
        _ = E (k - i) * Q.coeff (k - i) := by rw [hlow (k - i) hjh]
        _ = D (k - i) * Q.coeff i := by
          simpa only [hji] using (hQdual (k - i) hjk).symm
  · have hki : k < i := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hPdeg.trans_lt hki),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hQdeg.trans_lt hki)]

/-- Recover a polynomial from bounded low coefficients and their residues.

The hypothesis `hdet` supplies the geometric determination by low coefficients, including
any functional-equation sign data. The moduli may vary with the coefficient index.
-/
theorem polynomial_eq_of_low_coeff_dvd_sub {P Q : ℤ[X]} (h : ℕ)
    (B M : ℕ → ℤ)
    (hdet : (∀ i, i ≤ h → P.coeff i = Q.coeff i) → P = Q)
    (hP : ∀ i, i ≤ h → |P.coeff i| ≤ B i)
    (hQ : ∀ i, i ≤ h → |Q.coeff i| ≤ B i)
    (hM : ∀ i, i ≤ h → 2 * B i < M i)
    (hmod : ∀ i, i ≤ h → M i ∣ P.coeff i - Q.coeff i) : P = Q := by
  apply hdet
  intro i hi
  exact int_eq_of_dvd_sub_of_abs_le (hP i hi) (hQ i hi) (hM i hi) (hmod i hi)

/-- Recover an integral polynomial from a computed polynomial over another ring.

Both candidate integral polynomials have the same computed residues. The hypothesis
`hreflect` descends divisibility to the integers; injectivity of `f` alone is insufficient.
For an unramified Witt ring the needed specialization is
`p ^ s * R ∩ ℤ = p ^ s * ℤ`, with `M i = (p : ℤ) ^ s i`.
-/
theorem polynomial_eq_of_common_residue {R : Type*} [CommRing R]
    (f : ℤ →+* R) {P Q : ℤ[X]} (computed : R[X]) (h : ℕ) (B M : ℕ → ℤ)
    (hdet : (∀ i, i ≤ h → P.coeff i = Q.coeff i) → P = Q)
    (hP : ∀ i, i ≤ h → |P.coeff i| ≤ B i)
    (hQ : ∀ i, i ≤ h → |Q.coeff i| ≤ B i)
    (hM : ∀ i, i ≤ h → 2 * B i < M i)
    (hreflect : ∀ i, i ≤ h → ∀ z : ℤ, f (M i) ∣ f z → M i ∣ z)
    (hPC : ∀ i, i ≤ h → f (M i) ∣ f (P.coeff i) - computed.coeff i)
    (hQC : ∀ i, i ≤ h → f (M i) ∣ f (Q.coeff i) - computed.coeff i) : P = Q := by
  apply polynomial_eq_of_low_coeff_dvd_sub h B M hdet hP hQ hM
  intro i hi
  apply hreflect i hi (P.coeff i - Q.coeff i)
  simpa only [map_sub, sub_sub_sub_cancel_right] using dvd_sub (hPC i hi) (hQC i hi)

end

section

open scoped BigOperators
open Polynomial

variable {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Uniform input precision passes through the twisted product and `det (1 - X * A)`. -/
theorem frobeniusProduct_charpolyRev_coeff_congr {p : R} {c : ι → ℕ} {e : ℕ}
    {A B : Matrix ι ι R} (σ : R →+* R) (hσ : σ p = p)
    (he : ∀ j, e ≤ c j) (hAB : ColumnCongruent p c A B) (a i : ℕ) :
    p ^ e ∣ (frobeniusProduct σ A a).charpolyRev.coeff i -
      (frobeniusProduct σ B a).charpolyRev.coeff i :=
  charpolyRev_coeff_congr (frobeniusProduct_uniform_precision σ hσ he hAB a) i

/-- A relative precision vector gives a coefficientwise certificate after at least two factors.

For the pole-order application set `w j = N - m j` and `r j = rPole (m j)`.
The hypothesis `he` is a common lower bound on the absolute input precisions.
No lower bound stronger than zero is imposed on the weights.
-/
theorem frobeniusProduct_charpolyRev_coeff_congr_relative
    {p : R} {w r : ι → ℕ} {e s k : ℕ} {A B : Matrix ι ι R}
    (σ : R →+* R) (hσ : σ p = p) (he : ∀ j, e ≤ w j + r j)
    (hA : ColumnDivisible p w A)
    (hAB : ColumnCongruent p (fun j => w j + r j) A B)
    (hs : ∀ t ∈ Finset.univ.powersetCard k, ∀ j : t,
      s ≤ (∑ l : t, w l.1) + min (r j.1) e) (a : ℕ) :
    p ^ s ∣ (frobeniusProduct σ A (a + 2)).charpolyRev.coeff k -
      (frobeniusProduct σ B (a + 2)).charpolyRev.coeff k := by
  have hprec := frobeniusProduct_column_precision σ hσ
    (d := 0) (fun _ => Nat.zero_le _) he (fun j => Nat.le_add_right (w j) (r j))
    hA hAB a
  have hprec' : ColumnCongruent p (fun j => w j + min (r j) e)
      (frobeniusProduct σ A (a + 2)) (frobeniusProduct σ B (a + 2)) := by
    intro i j
    have h := hprec i j
    have heq : min (w j + r j + (a + 1) * 0) (w j + e + a * 0) =
        w j + min (r j) e := by omega
    simpa only [heq] using h
  have hweight : ColumnDivisible p w (frobeniusProduct σ A (a + 2)) := by
    simpa using frobeniusProduct_column_divisible σ hσ
      (d := 0) (fun _ => Nat.zero_le _) hA (a + 1)
  apply charpolyRev_coeff_congr_weighted hweight
    (fun j => Nat.le_add_right (w j) (min (r j) e)) hprec'
  intro t ht j
  have := hs t ht j
  omega

/-- Recover an integral Frobenius polynomial from a uniformly precise computed product.

`hPmap` is the cohomological integrality/comparison input. `hdet` supplies determination
by low coefficients, and `hP`, `hQ` supply integer envelopes for the Weil bounds.
`hreflect` is the integer divisibility reflection needed for the chosen coefficient ring.
The second candidate must satisfy these same bounds and the computed residues.
-/
theorem frobeniusProduct_recovers_integer_polynomial (p c a h : ℕ)
    (σ : R →+* R) (hσ : σ (p : R) = (p : R)) {A B : Matrix ι ι R}
    (hAB : ColumnCongruent (p : R) (fun _ => c) A B)
    {P Q : ℤ[X]} (bound : ℕ → ℤ)
    (hPmap : P.map (Int.castRingHom R) = (frobeniusProduct σ A a).charpolyRev)
    (hdet : (∀ i, i ≤ h → P.coeff i = Q.coeff i) → P = Q)
    (hP : ∀ i, i ≤ h → |P.coeff i| ≤ bound i)
    (hQ : ∀ i, i ≤ h → |Q.coeff i| ≤ bound i)
    (hbound : ∀ i, i ≤ h → 2 * bound i < (p : ℤ) ^ c)
    (hreflect : ∀ z : ℤ, (p : R) ^ c ∣ (z : R) → (p : ℤ) ^ c ∣ z)
    (hcomputed : ∀ i, i ≤ h → (p : R) ^ c ∣ (Q.coeff i : R) -
      (frobeniusProduct σ B a).charpolyRev.coeff i) : P = Q := by
  apply polynomial_eq_of_common_residue (Int.castRingHom R)
    (frobeniusProduct σ B a).charpolyRev h bound (fun _ => (p : ℤ) ^ c)
    hdet hP hQ hbound
  · intro i hi z hz
    exact hreflect z (by simpa using hz)
  · intro i hi
    have hcoeff := congrArg (fun T : R[X] => T.coeff i) hPmap
    simp only [Polynomial.coeff_map] at hcoeff
    have hprec := frobeniusProduct_charpolyRev_coeff_congr σ hσ
      (fun _ => le_rfl) hAB a i
    simpa only [map_pow, map_natCast, hcoeff] using hprec
  · intro i hi
    simpa using hcomputed i hi

end

end Projective.FrobeniusPrecision
