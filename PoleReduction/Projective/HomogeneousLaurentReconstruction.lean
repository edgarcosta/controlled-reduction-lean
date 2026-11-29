import PoleReduction.Projective.LaurentPolynomialEmbedding
import PoleReduction.DifferentialForms.KoszulGrading

/-! # Reconstructing homogeneous polynomials from projective Laurent regularity

On the homogeneous chart where coordinate `i` is inverted, a Laurent
polynomial may have negative exponents only in coordinate `i`. A single
homogeneous Laurent expression regular in every such chart therefore comes
from a unique homogeneous polynomial. This is the coefficient calculation
needed for the projective twisted-section comparison. It does not assume a
comparison with differential forms or with sheaf sections.
-/

noncomputable section
open scoped BigOperators
open MvPolynomial

namespace Projective

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (R : Type*) [CommRing R]

/-- Total homogeneous degree of every nonzero Laurent coefficient. -/
def LaurentHomogeneous (h : CHK.LaurentRing (ι := ι) R) (q : ℤ) : Prop :=
  ∀ v : ι → ℤ, h.coeff v ≠ 0 → ∑ i, v i = q

/-- Regularity on the homogeneous coordinate chart permits only its own inverse. -/
def LaurentChartRegular (h : CHK.LaurentRing (ι := ι) R) (i : ι) : Prop :=
  ∀ v : ι → ℤ, h.coeff v ≠ 0 → ∀ j : ι, j ≠ i → 0 ≤ v j

omit [Fintype ι] [DecidableEq ι] in
/-- With at least two coordinates, chartwise regularity removes every negative exponent. -/
theorem laurent_nonnegative_of_chart_regular [Nontrivial ι]
    (h : CHK.LaurentRing (ι := ι) R)
    (hreg : ∀ i, LaurentChartRegular R h i) :
    ∀ v : ι → ℤ, h.coeff v ≠ 0 → ∀ j : ι, 0 ≤ v j := by
  intro v hv j
  obtain ⟨i, hij⟩ := exists_ne j
  exact hreg i v hv j (Ne.symm hij)

omit [Fintype ι] [DecidableEq ι] in
/-- No monomial clearing is needed when all Laurent exponents are nonnegative. -/
theorem clearingShift_eq_zero_of_nonnegative (h : CHK.LaurentRing (ι := ι) R)
    (hpos : ∀ v : ι → ℤ, h.coeff v ≠ 0 → ∀ i : ι, 0 ≤ v i) :
    CHK.clearingShift R h = 0 := by
  funext i
  change ((∑ v ∈ h.coeff.support, (-v i).toNat : ℕ) : ℤ) = 0
  apply Int.ofNat_eq_zero.mpr
  apply Finset.sum_eq_zero
  intro v hv
  have hi := hpos v (Finsupp.mem_support_iff.mp hv) i
  omega

/-- A nonnegative Laurent expression has an explicit ordinary polynomial preimage. -/
theorem polynomialToLaurent_clearedPolynomial_of_nonnegative
    (h : CHK.LaurentRing (ι := ι) R)
    (hpos : ∀ v : ι → ℤ, h.coeff v ≠ 0 → ∀ i : ι, 0 ≤ v i) :
    CHK.polynomialToLaurent R (CHK.clearedPolynomial R h) = h := by
  have hs := CHK.clearedPolynomial_spec R h
  rw [clearingShift_eq_zero_of_nonnegative R h hpos] at hs
  change CHK.polynomialToLaurent R (CHK.clearedPolynomial R h) = 1 * h at hs
  simpa only [one_mul] using hs

/-- The recovered ordinary polynomial keeps the original integer homogeneous degree. -/
theorem clearedPolynomial_homogeneous_of_nonnegative
    (h : CHK.LaurentRing (ι := ι) R) (q : ℤ)
    (hhom : LaurentHomogeneous R h q)
    (hpos : ∀ v : ι → ℤ, h.coeff v ≠ 0 → ∀ i : ι, 0 ≤ v i) :
    (CHK.clearedPolynomial R h).IsWeightedHomogeneous (1 : ι → ℤ) q := by
  intro e he
  have hs := polynomialToLaurent_clearedPolynomial_of_nonnegative R h hpos
  have hc : h.coeff (fun i => (e i : ℤ)) ≠ 0 := by
    rw [← hs, CHK.polynomialToLaurent_coeff]
    exact he
  have ht := hhom (fun i => (e i : ℤ)) hc
  rw [Koszul.weight_one_int, Finsupp.degree_eq_sum, Nat.cast_sum]
  exact ht

/-- Every homogeneous Laurent section regular on all projective coordinate charts
comes from a unique homogeneous polynomial, over any commutative coefficient ring. -/
theorem existsUnique_homogeneous_polynomial_of_chart_regular [Nontrivial ι]
    (h : CHK.LaurentRing (ι := ι) R) (q : ℤ)
    (hhom : LaurentHomogeneous R h q)
    (hreg : ∀ i, LaurentChartRegular R h i) :
    ∃! b : MvPolynomial ι R,
      b.IsWeightedHomogeneous (1 : ι → ℤ) q ∧ CHK.polynomialToLaurent R b = h := by
  have hpos := laurent_nonnegative_of_chart_regular R h hreg
  refine ⟨CHK.clearedPolynomial R h,
    ⟨clearedPolynomial_homogeneous_of_nonnegative R h q hhom hpos,
      polynomialToLaurent_clearedPolynomial_of_nonnegative R h hpos⟩, ?_⟩
  intro b hb
  apply CHK.polynomialToLaurent_injective R
  exact hb.2.trans (polynomialToLaurent_clearedPolynomial_of_nonnegative R h hpos).symm

omit [DecidableEq ι] in
/-- Negative-degree homogeneous Laurent sections regular on all charts vanish. -/
theorem homogeneous_laurent_eq_zero_of_chart_regular_of_negative [Nontrivial ι]
    (h : CHK.LaurentRing (ι := ι) R) (q : ℤ) (hq : q < 0)
    (hhom : LaurentHomogeneous R h q)
    (hreg : ∀ i, LaurentChartRegular R h i) : h = 0 := by
  have hpos := laurent_nonnegative_of_chart_regular R h hreg
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro v
  change h.coeff v = 0
  by_contra hv
  have hs : 0 ≤ ∑ i, v i := Finset.sum_nonneg (fun i _ => hpos v hv i)
  have ht := hhom v hv
  omega

end Projective
