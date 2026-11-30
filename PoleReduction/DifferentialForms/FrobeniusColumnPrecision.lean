import PoleReduction.Arithmetic.PoleExponentFrobenius
import PoleReduction.Arithmetic.FrobeniusWorkingPrecision
import PoleReduction.DifferentialForms.ConditionalLeastExponent
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Precision of one normalized Frobenius column

This file separates the algebraic precision argument from the construction of Frobenius.
The projective dimension is `n + 1`, while `poleExponent p (n + 1) t` uses that dimension
as its second argument. The hypothesis `hclear` is the inclusion
`p ^ poleExponent p (n + 1) t • P t ⊆ L`; it does not use or define a least exponent.

`Expansion` records the input supplied by Costa's thesis, Chapter 1, equation (1.7),
and the Frobenius construction of Abbott--Kedlaya--Roe: the scaled class
`x = p ^ (m - (n + 1) - 1) σ(x^β Ω / f^m)` has terms in
`p ^ (m - 1 + i) P (p * (m + i))` and converges in the lattice filtration.
Negative powers in this explanatory identity are interpreted in the fraction field.
Frobenius itself is not defined here. The convergence hypothesis is cofinal in the
partial-sum index; merely requesting one partial sum for each precision is insufficient.

In the notation of (1.7), the terms are
`p^(m-1) binom(-m,i) x^(p(β+1)) Ω / (x^1 f^(pm)) * ((σ(f)-f^p)/f^p)^i`.
Their displayed numerator divisibility uses `p ∣ σ(f) - f^p`. The literature supplies this
formula; `Expansion` records its term membership and convergence in cohomology.

For a prime `p > n + 1`, the proved arithmetic bound pays for all reduction losses.
The truncation lemmas also accept any proved clearing function with the tail
condition of equation (1.8). For coefficient errors, monotonicity of that function
transfers the cutoff's bound to retained poles. Exact finite regrouping, as in
Lemma 1.10, is supplied separately as an equality of sums.

For the actual Witt cohomology, take `P` to be `complementNumeratorPoleSubmodule` and
`L` to be `wittGriffithsNumeratorLattice`. The inclusion `hclear` is obtained from
`complementNumeratorPoleSubmodule_all_poleExponent_clears` by rewriting its target
with `complementNumeratorPoleSubmodule_projectiveDimension`. These are proved results;
the new literature hypotheses are the expansion and integral scaled reduction maps.
The latter are recorded by `IntegralReduction`, with the factorial of the terminal
coordinate map included when forming the carried class.

References: Costa's thesis (2015), Chapter 1, equation (1.7), Lemmas 1.7 and 1.10,
Propositions 1.15 and 1.18, and Sections 1.5.1, 1.5.3 and 1.5.5; Abbott--Kedlaya--Roe,
Definitions 3.2.3 and 3.3.3 and Remarks 3.2.5 and 3.5.2.
-/

namespace Projective.FrobeniusColumn

open scoped BigOperators

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The submodule `p ^ r L`, with multiplication taken in the coefficient ring. -/
def powerLattice (L : Submodule R H) (p r : ℕ) : Submodule R H where
  carrier := {x | ∃ y ∈ L, (p : R) ^ r • y = x}
  zero_mem' := ⟨0, L.zero_mem, smul_zero _⟩
  add_mem' := by
    rintro x z ⟨y, hy, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨y + w, L.add_mem hy hw, smul_add _ _ _⟩
  smul_mem' := by
    rintro a x ⟨y, hy, rfl⟩
    refine ⟨a • y, L.smul_mem a hy, ?_⟩
    simp only [smul_smul, mul_comm]

/-- Precision zero means membership in the original lattice. -/
@[simp] theorem powerLattice_zero (L : Submodule R H) (p : ℕ) :
    powerLattice L p 0 = L := by
  ext x
  change (∃ y ∈ L, (p : R) ^ 0 • y = x) ↔ x ∈ L
  simp

/-- Every nonnegative power of a lattice is contained in the lattice. -/
theorem powerLattice_le (L : Submodule R H) (p r : ℕ) :
    powerLattice L p r ≤ L := by
  rintro x ⟨y, hy, rfl⟩
  exact L.smul_mem _ hy

/-- Increasing the exponent gives a smaller lattice. -/
theorem powerLattice_antitone (L : Submodule R H) (p : ℕ) {a b : ℕ}
    (hab : a ≤ b) : powerLattice L p b ≤ powerLattice L p a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rintro x ⟨y, hy, rfl⟩
  refine ⟨(p : R) ^ c • y, L.smul_mem _ hy, ?_⟩
  rw [pow_add, mul_smul]

/-- Scaling a class by `p ^ s` adds `s` to its absolute precision. -/
theorem powerLattice_smul {L : Submodule R H} {p r : ℕ} {x : H}
    (hx : x ∈ powerLattice L p r) (s : ℕ) :
    (p : R) ^ s • x ∈ powerLattice L p (s + r) := by
  rcases hx with ⟨y, hy, rfl⟩
  exact ⟨y, hy, by rw [pow_add, mul_smul]⟩

/-- A clearing exponent converts numerator precision to precision in the lattice. -/
theorem powerLattice_transfer {P : ℕ → Submodule R H} {L : Submodule R H}
    {p t e r a : ℕ} (hclear : Clears P L p t e) (hea : e + r ≤ a) :
    powerLattice (P t) p a ≤ powerLattice L p r := by
  intro x hx
  rcases powerLattice_antitone (P t) p hea hx with ⟨y, hy, hyx⟩
  refine ⟨(p : R) ^ e • y, hclear y hy, ?_⟩
  rw [← mul_smul, ← pow_add, Nat.add_comm r e]
  exact hyx

/-- The two inputs from Costa, equation (1.7), and Abbott--Kedlaya--Roe.
This is a hypothesis about a class and its terms, not a definition of Frobenius. -/
structure Expansion (P : ℕ → Submodule R H) (L : Submodule R H) (p m : ℕ)
    (x : H) (omega : ℕ → H) : Prop where
  /-- Integrality of the binomial coefficients and divisibility of `σ(f) - f ^ p`. -/
  terms : ∀ i, omega i ∈ powerLattice (P (p * (m + i))) p (m - 1 + i)
  /-- Cofinal convergence of the partial sums in the `p`-power lattice filtration. -/
  converges : ∀ r J, ∃ I, J ≤ I ∧
    x - ∑ i ∈ Finset.range I, omega i ∈ powerLattice L p r

variable {P : ℕ → Submodule R H} {L : Submodule R H} {p n m : ℕ}
variable {x : H} {omega : ℕ → H}

/-- A term of (1.7) retains the precision measured by `frobeniusGap` after reduction.
The only geometric input is the clearing inclusion `hclear`; `p > n + 1` is essential
in the arithmetic estimate used here. -/
theorem term_mem (hp : p.Prime) (hnp : n + 1 < p) (hm : 1 ≤ m)
    (hclear : ∀ t, 1 ≤ t → Clears P L p t (poleExponent p (n + 1) t))
    (hexp : Expansion P L p m x omega) (i : ℕ) :
    omega i ∈ powerLattice L p (frobeniusGap p (n + 1) (m + i)) := by
  have hmi : 1 ≤ m + i := by omega
  have hpi : 1 ≤ p * (m + i) := Nat.mul_pos hp.pos hmi
  have he := poleExponent_prime_mul_le hp hnp hmi
  apply powerLattice_transfer (hclear _ hpi) _ (hexp.terms i)
  unfold frobeniusGap
  omega

/-- Every scaled Frobenius class satisfying the cited expansion is integral.
This uses primality, `p > n + 1`, `m ≥ 1`, the proved clearing inclusion, and the
two fields of `Expansion`; it uses no closedness or completeness assertion about `L`. -/
theorem integral (hp : p.Prime) (hnp : n + 1 < p) (hm : 1 ≤ m)
    (hclear : ∀ t, 1 ≤ t → Clears P L p t (poleExponent p (n + 1) t))
    (hexp : Expansion P L p m x omega) : x ∈ L := by
  obtain ⟨I, _, hI⟩ := hexp.converges 0 0
  have hsum : (∑ i ∈ Finset.range I, omega i) ∈ L := by
    apply L.sum_mem
    intro i _
    exact powerLattice_le L p _ (term_mem hp hnp hm hclear hexp i)
  have hrem : x - ∑ i ∈ Finset.range I, omega i ∈ L := by
    simpa only [powerLattice_zero] using hI
  simpa only [sub_add_cancel] using L.add_mem hrem hsum

/-- The column of `p⁻¹ σ` is divisible by `p ^ (n + 1 - m)` for a basis pole order.
The equality `hcolumn` identifies the abstract column with the rescaled class of (1.7);
its interpretation in the fraction field uses `m ≤ n + 1`. -/
theorem normalizedColumn_divisible (hp : p.Prime) (hnp : n + 1 < p)
    (hm : 1 ≤ m) (_hmn : m ≤ n + 1)
    (hclear : ∀ t, 1 ≤ t → Clears P L p t (poleExponent p (n + 1) t))
    (hexp : Expansion P L p m x omega) (column : H)
    (hcolumn : column = (p : R) ^ (n + 1 - m) • x) :
    column ∈ powerLattice L p (n + 1 - m) := by
  exact ⟨x, integral hp hnp hm hclear hexp, hcolumn.symm⟩

private theorem sum_range_sub_mem (S : Submodule R H) (u : ℕ → H) {k I : ℕ}
    (hkI : k ≤ I) (hu : ∀ i, k ≤ i → u i ∈ S) :
    (∑ i ∈ Finset.range I, u i) - ∑ i ∈ Finset.range k, u i ∈ S := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkI
  clear hkI
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Nat.add_succ, Finset.sum_range_succ]
      convert S.add_mem ih (hu (k + j) (by omega)) using 1
      abel

/-- Costa's tail condition bounds the remainder for any proved clearing function. -/
theorem truncation_of_tail (hp : p.Prime) (hm : 1 ≤ m) (e : ℕ → ℕ)
    (hclear : ∀ t, 1 ≤ t → Clears P L p t (e t))
    (hexp : Expansion P L p m x omega) {k r : ℕ}
    (htail : ∀ i, k ≤ i → r + e (p * (m + i)) ≤ m - 1 + i) :
    x - ∑ i ∈ Finset.range k, omega i ∈ powerLattice L p r := by
  obtain ⟨I, hkI, hI⟩ := hexp.converges r k
  have hsum : (∑ i ∈ Finset.range I, omega i) -
      ∑ i ∈ Finset.range k, omega i ∈ powerLattice L p r := by
    apply sum_range_sub_mem _ _ hkI
    intro i hi
    apply powerLattice_transfer (hclear _ (Nat.mul_pos hp.pos (by omega)))
      (by have := htail i hi; omega) (hexp.terms i)
  convert (powerLattice L p r).add_mem hI hsum using 1
  abel

/-- The pole-exponent cutoff implies the tail condition for every smaller clearing bound. -/
theorem tail_bound_of_gap (hp : p.Prime) (hnp : n + 1 < p) (hm : 1 ≤ m)
    (e : ℕ → ℕ) (he : ∀ t, e t ≤ poleExponent p (n + 1) t) {k r : ℕ}
    (hgap : r ≤ frobeniusGap p (n + 1) (m + k)) :
    ∀ i, k ≤ i → r + e (p * (m + i)) ≤ m - 1 + i := by
  intro i hi
  have hri := hgap.trans (frobeniusGap_monotone hp hnp (Nat.add_le_add_left hi m))
  have hE := poleExponent_prime_mul_le hp hnp (show 1 ≤ m + i by omega)
  have he' := he (p * (m + i))
  unfold frobeniusGap at hri
  omega

/-- A single `frobeniusGap` check implies Costa's tail condition (1.8) and bounds
its infinite remainder modulo `p ^ r L`. The cofinal convergence field supplies a
sufficiently long partial sum, and all omitted finite terms have precision `r`. -/
theorem truncation (hp : p.Prime) (hnp : n + 1 < p) (hm : 1 ≤ m)
    (hclear : ∀ t, 1 ≤ t → Clears P L p t (poleExponent p (n + 1) t))
    (hexp : Expansion P L p m x omega) {k r : ℕ}
    (hgap : r ≤ frobeniusGap p (n + 1) (m + k)) :
    x - ∑ i ∈ Finset.range k, omega i ∈ powerLattice L p r :=
  truncation_of_tail hp hm (poleExponent p (n + 1)) hclear hexp
    (tail_bound_of_gap hp hnp hm _ (fun _ => le_rfl) hgap)

/-- The coefficient bound used in place of monotonicity of the least clearing exponent:
for `i < k` and `s = k + m - 1`, one has `r + e(p * (m + i)) ≤ s`.
It follows from the cutoff check and monotonicity of `poleExponent`. -/
theorem coefficient_bound (hp : p.Prime) (hnp : n + 1 < p) (hm : 1 ≤ m)
    {k r i : ℕ} (hgap : r ≤ frobeniusGap p (n + 1) (m + k)) (hi : i < k) :
    r + poleExponent p (n + 1) (p * (m + i)) ≤ k + m - 1 := by
  have he := poleExponent_prime_mul_le hp hnp (show 1 ≤ m + k by omega)
  have hmono := poleExponent_monotone p (n + 1)
    (Nat.mul_le_mul_left p (show m + i ≤ m + k by omega))
  unfold frobeniusGap at hgap
  omega

/-- Monotonicity of a clearing function transfers the cutoff's bound to retained poles. -/
theorem coefficient_bound_of_tail (hm : 1 ≤ m) (e : ℕ → ℕ) (he : Monotone e)
    {k r i : ℕ} (htail : ∀ j, k ≤ j → r + e (p * (m + j)) ≤ m - 1 + j)
    (hi : i < k) : r + e (p * (m + i)) ≤ k + m - 1 := by
  have hk := htail k le_rfl
  have hmono := he (Nat.mul_le_mul_left p (show m + i ≤ m + k by omega))
  omega

/-- Coefficient errors at modulus `p^(k+m-1)` retain precision under Costa's cutoff. -/
theorem kept_coefficients_of_tail (hp : p.Prime) (hm : 1 ≤ m) (e : ℕ → ℕ)
    (he : Monotone e) (hclear : ∀ t, 1 ≤ t → Clears P L p t (e t))
    {k r : ℕ} (htail : ∀ i, k ≤ i → r + e (p * (m + i)) ≤ m - 1 + i)
    (u v : ℕ → H)
    (herr : ∀ i, i < k → u i - v i ∈
      powerLattice (P (p * (m + i))) p (k + m - 1)) :
    (∑ i ∈ Finset.range k, u i) - ∑ i ∈ Finset.range k, v i ∈
      powerLattice L p r := by
  rw [← Finset.sum_sub_distrib]
  apply (powerLattice L p r).sum_mem
  intro i hi
  have hik := Finset.mem_range.mp hi
  apply powerLattice_transfer (hclear _ (Nat.mul_pos hp.pos (by omega)))
    (by have := coefficient_bound_of_tail hm e he htail hik; omega) (herr i hik)

/-- The sparse coefficient approximation satisfies Lemma 1.10's precision condition. -/
theorem coefficient_truncation_of_tail (hp : p.Prime) (hm : 1 ≤ m) (e : ℕ → ℕ)
    (he : Monotone e) (hclear : ∀ t, 1 ≤ t → Clears P L p t (e t))
    (hexp : Expansion P L p m x omega) {k r : ℕ}
    (htail : ∀ i, k ≤ i → r + e (p * (m + i)) ≤ m - 1 + i) (u v : ℕ → H)
    (hregroup : (∑ i ∈ Finset.range k, u i) = ∑ i ∈ Finset.range k, omega i)
    (herr : ∀ i, i < k → u i - v i ∈
      powerLattice (P (p * (m + i))) p (k + m - 1)) :
    x - ∑ i ∈ Finset.range k, v i ∈ powerLattice L p r := by
  have hrem := truncation_of_tail hp hm e hclear hexp htail
  have hcoeff := kept_coefficients_of_tail hp hm e he hclear htail u v herr
  rw [hregroup] at hcoeff
  convert (powerLattice L p r).add_mem hrem hcoeff using 1
  abel

/-- Changing each retained numerator coefficient modulo `p ^ (k + m - 1)` changes
the finite sum only modulo `p ^ r L`. The two families can be the exact sparse
regrouping and its coefficient approximations in Costa's Lemma 1.10. -/
theorem kept_coefficients (hp : p.Prime) (hnp : n + 1 < p) (hm : 1 ≤ m)
    (hclear : ∀ t, 1 ≤ t → Clears P L p t (poleExponent p (n + 1) t))
    {k r : ℕ} (hgap : r ≤ frobeniusGap p (n + 1) (m + k)) (u v : ℕ → H)
    (herr : ∀ i, i < k → u i - v i ∈
      powerLattice (P (p * (m + i))) p (k + m - 1)) :
    (∑ i ∈ Finset.range k, u i) - ∑ i ∈ Finset.range k, v i ∈
      powerLattice L p r :=
  kept_coefficients_of_tail hp hm (poleExponent p (n + 1))
    (poleExponent_monotone p (n + 1)) hclear
    (tail_bound_of_gap hp hnp hm _ (fun _ => le_rfl) hgap) u v herr

/-- The truncated, coefficient-approximated expansion is correct modulo `p ^ r L`.
Besides (1.7), the only extra input is exact finite regrouping (`hregroup`) and the
numerator coefficient congruences; the exponent bound is proved using `e`, not `φ`. -/
theorem coefficient_truncation (hp : p.Prime) (hnp : n + 1 < p) (hm : 1 ≤ m)
    (hclear : ∀ t, 1 ≤ t → Clears P L p t (poleExponent p (n + 1) t))
    (hexp : Expansion P L p m x omega) {k r : ℕ}
    (hgap : r ≤ frobeniusGap p (n + 1) (m + k)) (u v : ℕ → H)
    (hregroup : (∑ i ∈ Finset.range k, u i) = ∑ i ∈ Finset.range k, omega i)
    (herr : ∀ i, i < k → u i - v i ∈
      powerLattice (P (p * (m + i))) p (k + m - 1)) :
    x - ∑ i ∈ Finset.range k, v i ∈ powerLattice L p r :=
  coefficient_truncation_of_tail hp hm (poleExponent p (n + 1))
    (poleExponent_monotone p (n + 1)) hclear hexp
    (tail_bound_of_gap hp hnp hm _ (fun _ => le_rfl) hgap) u v hregroup herr

end Projective.FrobeniusColumn

/-! ## Integral reduction and working precision -/

namespace Projective.FrobeniusColumn

open scoped BigOperators

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- An integral scaled pole reduction, supplied by the literature rather than formalized here.
The class identity says that `reduce z` represents `(p * e - 1)! / (l - 1)!` times `z`.
For Griffiths--Dwork reduction see Costa, Lemma 1.7; for controlled reduction see
Propositions 1.15 and 1.18 and their proofs. Their iteration is used in Section 1.5.5,
Step V. The integral maps underlying Griffiths--Dwork reduction are also discussed by
Abbott--Kedlaya--Roe. -/
structure IntegralReduction (P : ℕ → Submodule R H) (p e l : ℕ) where
  /-- The scaled map on classes. -/
  reduce : H →ₗ[R] H
  /-- Integral input forms have integral output representatives at the lower pole order. -/
  integral : ∀ z ∈ P (p * e), reduce z ∈ P l
  /-- The reduction preserves the appropriately scaled cohomology class. -/
  represents : ∀ z ∈ P (p * e),
    (((l - 1).factorial : ℕ) : R) • reduce z =
      (((p * e - 1).factorial : ℕ) : R) • z

/-- Integral linear maps preserve congruences modulo every power of `p`. In particular,
compositions of the integral scaled reduction maps preserve the working precision. -/
theorem integral_map_precision {A : Type*} [AddCommGroup A] [Module R A]
    {U : Submodule R A} {L : Submodule R H} (f : A →ₗ[R] H)
    (hf : ∀ z ∈ U, f z ∈ L) {p M : ℕ} {a b : A}
    (hab : a - b ∈ powerLattice U p M) :
    f a - f b ∈ powerLattice L p M := by
  obtain ⟨z, hz, heq⟩ := hab
  refine ⟨f z, hf z hz, ?_⟩
  simpa only [map_smul, map_sub] using congrArg f heq

/-- The common factorial clears every earlier scaled reduction. Step V includes the final
integral coordinate map `T` of Section 1.5.3, which multiplies the pole-`n + 1` class by
`n!`; thus the carried class is `D * p^(-(n + 1)) * sigma`, with
`D = (p * s - 1)!`. -/
theorem IntegralReduction.carried_mem {P : ℕ → Submodule R H} {L : Submodule R H}
    {p e s n : ℕ} (red : IntegralReduction P p e (n + 1))
    (hcutoff : P (n + 1) ≤ L) (hes : e ≤ s) {z : H} (hz : z ∈ P (p * e)) :
    (((p * s - 1).factorial : ℕ) : R) • z ∈ L := by
  have hdiv : (p * e - 1).factorial ∣ (p * s - 1).factorial :=
    Nat.factorial_dvd_factorial (Nat.sub_le_sub_right (Nat.mul_le_mul_left p hes) 1)
  obtain ⟨q, hq⟩ := hdiv
  have hred := L.smul_mem (((n + 1 - 1).factorial : ℕ) : R)
    (hcutoff (red.integral z hz))
  rw [red.represents z hz] at hred
  have heq : (((p * s - 1).factorial : ℕ) : R) • z =
      (q : R) • ((((p * e - 1).factorial : ℕ) : R) • z) := by
    rw [hq, Nat.cast_mul, mul_smul]
    exact smul_comm _ _ _
  rw [heq]
  exact L.smul_mem (q : R) hred

/-- A common factorial carries coefficient errors at any retained pole to integral
errors of the same working precision. This is the only use of the literature hypothesis
`IntegralReduction` in the coefficient-to-carried-class transfer. -/
theorem IntegralReduction.carried_precision {P : ℕ → Submodule R H}
    {L : Submodule R H} {p e s n M : ℕ}
    (red : IntegralReduction P p e (n + 1)) (hcutoff : P (n + 1) ≤ L)
    (hes : e ≤ s) {a b : H} (hab : a - b ∈ powerLattice (P (p * e)) p M) :
    (((p * s - 1).factorial : ℕ) : R) • (a - b) ∈ powerLattice L p M := by
  obtain ⟨z, hz, heq⟩ := hab
  rw [← heq]
  refine ⟨(((p * s - 1).factorial : ℕ) : R) • z,
    red.carried_mem hcutoff hes hz, ?_⟩
  exact smul_comm _ _ _

/-- The common-factorial truncated class is integral, so it can be represented over the
working coefficient ring. This includes the final integral map `T` from Step III. -/
theorem carried_sum_mem {P : ℕ → Submodule R H} {L : Submodule R H}
    {p n m k : ℕ}
    (red : ∀ i, i < k → IntegralReduction P p (m + i) (n + 1))
    (hcutoff : P (n + 1) ≤ L) {a : ℕ → H}
    (ha : ∀ i, i < k → a i ∈ P (p * (m + i))) :
    (((p * (k + m - 1) - 1).factorial : ℕ) : R) •
      (∑ i ∈ Finset.range k, a i) ∈ L := by
  rw [Finset.smul_sum]
  apply L.sum_mem
  intro i hi
  have hik : i < k := Finset.mem_range.mp hi
  exact (red i hik).carried_mem hcutoff (by omega) (ha i hik)

/-- An integral carried class remains integral after errors in `p^M L`. -/
theorem carried_integral {P : ℕ → Submodule R H} {L : Submodule R H}
    {p n m k M : ℕ}
    (red : ∀ i, i < k → IntegralReduction P p (m + i) (n + 1))
    (hcutoff : P (n + 1) ≤ L) {b : ℕ → H} {carried : H}
    (hb : ∀ i, i < k → b i ∈ P (p * (m + i)))
    (hround : carried - (((p * (k + m - 1) - 1).factorial : ℕ) : R) •
      (∑ i ∈ Finset.range k, b i) ∈ powerLattice L p M) : carried ∈ L := by
  have hsum := carried_sum_mem red hcutoff hb
  exact (L.sub_mem_iff_left hsum).mp (powerLattice_le L p M hround)

/-- Coefficient errors modulo `p^M` survive the entire common-factorial reduction sum.
Here `k` is the truncation index and `k + m - 1` is the largest retained unscaled pole.
The family of integral reductions is the explicit input from Costa's Section 1.4. -/
theorem carried_sum_precision {P : ℕ → Submodule R H} {L : Submodule R H}
    {p n m k M : ℕ}
    (red : ∀ i, i < k → IntegralReduction P p (m + i) (n + 1))
    (hcutoff : P (n + 1) ≤ L) {a b : ℕ → H}
    (hab : ∀ i, i < k → a i - b i ∈ powerLattice (P (p * (m + i))) p M) :
    (((p * (k + m - 1) - 1).factorial : ℕ) : R) •
        ((∑ i ∈ Finset.range k, a i) - ∑ i ∈ Finset.range k, b i) ∈
      powerLattice L p M := by
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  apply (powerLattice L p M).sum_mem
  intro i hi
  have hik : i < k := Finset.mem_range.mp hi
  exact (red i hik).carried_precision hcutoff (by omega) (hab i hik)

section FractionField

variable {K : Type*} [Field K] [Algebra R K] [Module K H] [IsScalarTower R K H]

private theorem cast_power_smul (p a : ℕ) (z : H) :
    (p : R) ^ a • z = (p : K) ^ a • z := by
  simpa only [map_pow, map_natCast] using
    (algebraMap_smul K ((p : R) ^ a) z).symm

/-- Dividing by an element of valuation `v` loses `v` digits, and multiplying by `p^n`
gains `n` digits. The unit decomposition is algebraic data, not a Frobenius hypothesis.
For Witt vectors it is provided by `witt_natCast_factorization`. -/
theorem factorial_rescale_precision {L : Submodule R H} {p n M v q D : ℕ}
    (hp : (p : K) ≠ 0) (u : Rˣ)
    (hD : (D : K) = (p : K) ^ v * algebraMap R K (u : R))
    (hprecision : v + q ≤ M + n) {z : H} (hz : z ∈ powerLattice L p M) :
    ((p : K) ^ n / (D : K)) • z ∈ powerLattice L p q := by
  have hu : algebraMap R K (↑(u⁻¹) : R) * algebraMap R K (u : R) = 1 := by
    rw [← map_mul]
    simp
  have hu0 : algebraMap R K (u : R) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hu
    exact zero_ne_one hu
  have hD0 : (D : K) ≠ 0 := by
    rw [hD]
    exact mul_ne_zero (pow_ne_zero _ hp) hu0
  obtain ⟨w, hw, rfl⟩ := hz
  let b := M + n - (v + q)
  have hb : q + b + v = M + n := by dsimp only [b]; omega
  refine ⟨(p : R) ^ b • ((↑(u⁻¹) : R) • w),
    L.smul_mem _ (L.smul_mem _ hw), ?_⟩
  rw [cast_power_smul (K := K) p q, cast_power_smul (K := K) p b,
    cast_power_smul (K := K) p M,
    ← algebraMap_smul K (↑(u⁻¹) : R)]
  simp only [smul_smul]
  congr 1
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hD0).2
  rw [hD]
  calc
    _ = (p : K) ^ (q + b + v) *
        (algebraMap R K (↑(u⁻¹) : R) * algebraMap R K (u : R)) := by
      simp only [pow_add]
      ring
    _ = (p : K) ^ (M + n) := by rw [hb, hu, mul_one]
    _ = (p : K) ^ n * (p : K) ^ M := by rw [pow_add, mul_comm]

/-- Step V normalization gives absolute precision `p^(n + 1 - m + r)`. Its hypotheses
are a truncation error in `p^r L`, a carried-class error in `p^M L`, a unit decomposition
of the common factorial, and `r + v + 1 - m ≤ M`, where `1 ≤ m ≤ n + 1`.
The carried class is `D * p^(1-m)` times the truncated scaled expansion; hence it is
`D * p^(-(n + 1)) * sigma`. Multiplication by `p^n / D` is exactly the final
normalization in Costa, Section 1.5.5, Step V. -/
theorem working_precision {L : Submodule R H} {p n m r M v D : ℕ}
    (hp : (p : K) ≠ 0) (hm : 1 ≤ m) (hmn : m ≤ n + 1)
    (u : Rˣ) (hD : (D : K) = (p : K) ^ v * algebraMap R K (u : R))
    (hM : r + v + 1 - m ≤ M) {x approx carried : H}
    (htrunc : x - approx ∈ powerLattice L p r)
    (hcarry : carried - ((D : K) / (p : K) ^ (m - 1)) • approx ∈
      powerLattice L p M) :
    (p : R) ^ (n + 1 - m) • x - ((p : K) ^ n / (D : K)) • carried ∈
      powerLattice L p (n + 1 - m + r) := by
  have hscale := factorial_rescale_precision (n := n) hp u hD
    (q := n + 1 - m + r) (by omega) hcarry
  have htrunc' := powerLattice_smul htrunc (n + 1 - m)
  have hu : algebraMap R K (↑(u⁻¹) : R) * algebraMap R K (u : R) = 1 := by
    rw [← map_mul]
    simp
  have hu0 : algebraMap R K (u : R) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hu
    exact zero_ne_one hu
  have hD0 : (D : K) ≠ 0 := by
    rw [hD]
    exact mul_ne_zero (pow_ne_zero _ hp) hu0
  have hnormalize : (p : K) ^ n / (D : K) *
      ((D : K) / (p : K) ^ (m - 1)) = (p : K) ^ (n + 1 - m) := by
    calc
      _ = (p : K) ^ n / (p : K) ^ (m - 1) := by field_simp [hD0, hp]
      _ = (p : K) ^ (n + 1 - m) := by
        apply (div_eq_iff (pow_ne_zero _ hp)).2
        rw [← pow_add]
        congr 1
        omega
  have heq : (p : R) ^ (n + 1 - m) • x -
      ((p : K) ^ n / (D : K)) • carried =
      (p : R) ^ (n + 1 - m) • (x - approx) -
        ((p : K) ^ n / (D : K)) •
          (carried - ((D : K) / (p : K) ^ (m - 1)) • approx) := by
    rw [smul_sub, smul_sub, smul_smul, hnormalize,
      ← cast_power_smul (R := R) p (n + 1 - m)]
    abel
  rw [heq]
  exact (powerLattice L p (n + 1 - m + r)).sub_mem htrunc' hscale

/-- Working precision after integral reduction, coefficient rounding, and final normalization.
The hypotheses `red` are the literature input for the scaled reduction steps; `hround`
records the congruence class of the executed integral computation modulo `p^M`.
Its stability under every integral linear step is `integral_map_precision`.
The exact target is the normalized Frobenius column once `x` is the expansion (1.7).
No Frobenius lift is constructed. -/
theorem working_precision_of_reduction {P : ℕ → Submodule R H}
    {L : Submodule R H} {p n m k r M : ℕ}
    (hp : (p : K) ≠ 0) (hm : 1 ≤ m) (hmn : m ≤ n + 1)
    (red : ∀ i, i < k → IntegralReduction P p (m + i) (n + 1))
    (hcutoff : P (n + 1) ≤ L) (u : Rˣ)
    (hD : (((p * (k + m - 1) - 1).factorial : ℕ) : K) =
      (p : K) ^ padicValNat p (p * (k + m - 1) - 1).factorial *
        algebraMap R K (u : R))
    (hM : r + padicValNat p (p * (k + m - 1) - 1).factorial + 1 - m ≤ M)
    {x carried : H} {a b : ℕ → H}
    (htrunc : x - (p : R) ^ (m - 1) • (∑ i ∈ Finset.range k, a i) ∈
      powerLattice L p r)
    (hcoeff : ∀ i, i < k → b i - a i ∈ powerLattice (P (p * (m + i))) p M)
    (hround : carried - (((p * (k + m - 1) - 1).factorial : ℕ) : R) •
      (∑ i ∈ Finset.range k, b i) ∈ powerLattice L p M) :
    (p : R) ^ (n + 1 - m) • x -
        ((p : K) ^ n / (((p * (k + m - 1) - 1).factorial : ℕ) : K)) • carried ∈
      powerLattice L p (n + 1 - m + r) := by
  let D := (p * (k + m - 1) - 1).factorial
  have hcoeff' := carried_sum_precision red hcutoff hcoeff
  have hcarry : carried - (D : R) • (∑ i ∈ Finset.range k, a i) ∈
      powerLattice L p M := by
    have heq : carried - (D : R) • (∑ i ∈ Finset.range k, a i) =
        (carried - (D : R) • (∑ i ∈ Finset.range k, b i)) +
          (D : R) • ((∑ i ∈ Finset.range k, b i) - ∑ i ∈ Finset.range k, a i) := by
      rw [smul_sub]
      abel
    rw [heq]
    exact (powerLattice L p M).add_mem hround hcoeff'
  have hraw : ((D : K) / (p : K) ^ (m - 1)) •
      ((p : R) ^ (m - 1) • (∑ i ∈ Finset.range k, a i)) =
      (D : R) • (∑ i ∈ Finset.range k, a i) := by
    rw [cast_power_smul (K := K) p (m - 1), smul_smul,
      div_mul_cancel₀ _ (pow_ne_zero _ hp)]
    simpa only [map_natCast] using
      algebraMap_smul K (D : R) (∑ i ∈ Finset.range k, a i)
  apply working_precision hp hm hmn u hD hM htrunc
  rw [hraw]
  exact hcarry

end FractionField

end Projective.FrobeniusColumn

/-! ## Common working precision and the column theorem -/

namespace Projective.FrobeniusColumn

open scoped BigOperators

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
variable {K : Type*} [Field K] [Algebra R K] [Module K H] [IsScalarTower R K H]

/-- One column of the normalized Frobenius has the guaranteed divisibility and absolute
precision `p^(n + 1 - m + r m)` when computed at the common working precision.

The literature inputs are `hexp` (Costa, equation (1.7), and Abbott--Kedlaya--Roe),
`hregroup` (the exact finite rewrite in Lemma 1.10), and `red` (the integral scaled
reductions of Lemma 1.7 and Propositions 1.15/1.18). The carried-class lemmas also
incorporate the factorial multiplier of Step III's final map `T`.
The inclusion `hclear` is the previously proved all-pole bound, specialized to the
Griffiths lattice using `p > n + 1`; `hcutoff` is the corresponding cutoff inclusion.
The unit factorization `hD` is supplied over Witt vectors by `witt_natCast_factorization`.
The hypotheses `hcoeff` and `hround` specify the residue classes of the coefficients and
of the executed integral computation modulo the common modulus. They are computational
inputs; preservation of their precision is proved by the integral reduction lemmas.

The first conclusion concerns `p⁻¹ σ`, identified with `p^(n + 1 - m) • x` by (1.7).
The second gives `r m` digits after dividing by this guaranteed power of `p`; it does
not assert that the exact column has valuation equal to `n + 1 - m`. -/
theorem column_precision_of_tail {P : ℕ → Submodule R H} {L : Submodule R H}
    {p n m : ℕ} (hp : p.Prime) (hnp : n + 1 < p) (hpK : (p : K) ≠ 0)
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (r cutoff : ℕ → ℕ)
    (hclear : ∀ t, 1 ≤ t → Clears P L p t (poleExponent p (n + 1) t))
    {x : H} {omega : ℕ → H} (hexp : Expansion P L p m x omega)
    (e : ℕ → ℕ) (he : ∀ t, 1 ≤ t → Clears P L p t (e t))
    (htail : ∀ i, cutoff m ≤ i → r m + e (p * (m + i)) ≤ m - 1 + i)
    (red : ∀ i, i < cutoff m → IntegralReduction P p (m + i) (n + 1))
    (hcutoff : P (n + 1) ≤ L) (u : Rˣ)
    (hD : (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : K) =
      (p : K) ^ padicValNat p (p * (cutoff m + m - 1) - 1).factorial *
        algebraMap R K (u : R))
    {a b : ℕ → H} {carried : H}
    (hregroup : (p : R) ^ (m - 1) • (∑ i ∈ Finset.range (cutoff m), a i) =
      ∑ i ∈ Finset.range (cutoff m), omega i)
    (hcoeff : ∀ i, i < cutoff m → b i - a i ∈
      powerLattice (P (p * (m + i))) p (workingPrecision p n r cutoff))
    (hround : carried - (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : R) •
      (∑ i ∈ Finset.range (cutoff m), b i) ∈
        powerLattice L p (workingPrecision p n r cutoff)) :
    (p : R) ^ (n + 1 - m) • x ∈ powerLattice L p (n + 1 - m) ∧
      (p : R) ^ (n + 1 - m) • x -
          ((p : K) ^ n / (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : K)) •
            carried ∈ powerLattice L p (n + 1 - m + r m) := by
  constructor
  · exact ⟨x, integral hp hnp hm hclear hexp, rfl⟩
  · apply working_precision_of_reduction hpK hm hmn red hcutoff u hD
      (le_workingPrecision r cutoff hm hmn) ?_ hcoeff hround
    rw [hregroup]
    exact truncation_of_tail hp hm e he hexp htail

/-- The column theorem with the sufficient pole-exponent cutoff. -/
theorem column_precision {P : ℕ → Submodule R H} {L : Submodule R H}
    {p n m : ℕ} (hp : p.Prime) (hnp : n + 1 < p) (hpK : (p : K) ≠ 0)
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (r cutoff : ℕ → ℕ)
    (hclear : ∀ t, 1 ≤ t → Clears P L p t (poleExponent p (n + 1) t))
    {x : H} {omega : ℕ → H} (hexp : Expansion P L p m x omega)
    (hgap : r m ≤ frobeniusGap p (n + 1) (m + cutoff m))
    (red : ∀ i, i < cutoff m → IntegralReduction P p (m + i) (n + 1))
    (hcutoff : P (n + 1) ≤ L) (u : Rˣ)
    (hD : (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : K) =
      (p : K) ^ padicValNat p (p * (cutoff m + m - 1) - 1).factorial *
        algebraMap R K (u : R))
    {a b : ℕ → H} {carried : H}
    (hregroup : (p : R) ^ (m - 1) • (∑ i ∈ Finset.range (cutoff m), a i) =
      ∑ i ∈ Finset.range (cutoff m), omega i)
    (hcoeff : ∀ i, i < cutoff m → b i - a i ∈
      powerLattice (P (p * (m + i))) p (workingPrecision p n r cutoff))
    (hround : carried - (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : R) •
      (∑ i ∈ Finset.range (cutoff m), b i) ∈
        powerLattice L p (workingPrecision p n r cutoff)) :
    (p : R) ^ (n + 1 - m) • x ∈ powerLattice L p (n + 1 - m) ∧
      (p : R) ^ (n + 1 - m) • x -
          ((p : K) ^ n / (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : K)) •
            carried ∈ powerLattice L p (n + 1 - m + r m) :=
  column_precision_of_tail hp hnp hpK hm hmn r cutoff hclear hexp
    (poleExponent p (n + 1)) hclear
    (tail_bound_of_gap hp hnp hm _ (fun _ => le_rfl) hgap)
    red hcutoff u hD hregroup hcoeff hround

end Projective.FrobeniusColumn
