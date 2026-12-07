import PoleReduction.Projective.DworkFrobeniusSeries
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Monomial count in Costa's Lemma 1.10

The regrouped sum uses exponents of degree `d * j` for `j < N`.
For positive `d`, these degrees are distinct and at most `d * (N - 1)`.
Counting all monomials up to that degree gives a bound independent of `p`.
-/

noncomputable section

open MvPolynomial
open scoped BigOperators Pointwise

namespace Projective.DifferentialForms

/-- Costa, Lemma 1.10: the number of exponent indices in the regrouped sum is at most
`choose (d * (N - 1) + n + 2) (n + 2)`, for `n + 2` homogeneous coordinates and positive `d`.
The sum counts pairs `(j, alpha)` with `j < N` and `degree alpha = d * j`. -/
theorem lemma110_exponent_count_le (n d N : ℕ) (hd : 0 < d) :
    (∑ j ∈ Finset.range N,
      ((Finset.univ : Finset (Fin (n + 2))).finsuppAntidiag (d * j)).card) ≤
      (d * (N - 1) + n + 2).choose (n + 2) := by
  have hcard (q : ℕ) :
      ((Finset.univ : Finset (Fin (n + 2))).finsuppAntidiag q).card =
        (q + (n + 1)).choose (n + 1) := by
    rw [Finset.card_finsuppAntidiag_nat_eq_choose]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [show n + 2 + q - 1 = q + (n + 1) by omega]
    exact Nat.choose_symm_of_eq_add rfl
  simp_rw [hcard]
  calc
    _ = ∑ q ∈ (Finset.range N).image (d * ·), (q + (n + 1)).choose (n + 1) := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hd hab
    _ ≤ ∑ q ∈ Finset.range (d * (N - 1) + 1), (q + (n + 1)).choose (n + 1) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
        apply Finset.mem_range.mpr
        have hjN := Finset.mem_range.mp hj
        have := Nat.mul_le_mul_left d (show j ≤ N - 1 by omega)
        omega
      · intros
        exact Nat.zero_le _
    _ = _ := by
      simpa [Nat.add_assoc] using Nat.sum_range_add_choose (d * (N - 1)) (n + 1)

/-- The supports of `f ^ j`, the coefficient polynomials in Lemma 1.10, satisfy its count
bound whenever `f` is homogeneous of positive degree. -/
theorem lemma110_pow_support_count_le {R : Type*} [CommSemiring R] {n d : ℕ}
    (f : MvPolynomial (Fin (n + 2)) R) (hf : f.IsHomogeneous d) (hd : 0 < d) (N : ℕ) :
    (∑ j ∈ Finset.range N, (f ^ j).support.card) ≤
      (d * (N - 1) + n + 2).choose (n + 2) := by
  classical
  refine le_trans (Finset.sum_le_sum fun j _ => Finset.card_le_card ?_)
    (lemma110_exponent_count_le n d N hd)
  intro a ha
  rw [Finset.mem_finsuppAntidiag']
  exact ⟨(hf.pow j).degree_eq_sum_deg_support ha |>.symm, Finset.subset_univ _⟩

private theorem support_mul_card_le {R σ : Type*} [CommSemiring R]
    (a b : MvPolynomial σ R) : (a * b).support.card ≤ a.support.card * b.support.card := by
  classical
  exact (Finset.card_le_card (support_mul a b)).trans Finset.card_add_le

private theorem lift_support_card_le {p : ℕ} [Fact p.Prime] {k σ : Type*} [CommRing k]
    (a : MvPolynomial σ (WittVector p k)) :
    (DworkLift.lift a).support.card ≤ a.support.card := by
  classical
  change (expand p (MvPolynomial.map WittVector.frobenius a)).support.card ≤ _
  exact (Finset.card_le_card (support_expand_subset _)).trans
    ((Finset.card_image_le).trans (Finset.card_le_card (support_map_subset _ _)))

/-- Costa, Lemma 1.10: for a monomial numerator `b`, the regrouped numerator supports,
counted separately at each pole order, have at most `choose (d * (N - 1) + n + 2) (n + 2)`
terms. Arbitrary scalar coefficients `c j` include the factors `p^(m-1) D_{j,m}`.
The hypothesis on `b` also permits the zero polynomial. -/
theorem lemma110Numerator_support_count_le {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    {n d : ℕ} (f : MvPolynomial (Fin (n + 2)) (WittVector p k))
    (hf : f.IsHomogeneous d) (hd : 0 < d) (m N : ℕ)
    (b : complementNumeratorSpace (WittVector p k) n d m) (hb : b.val.support.card ≤ 1)
    (c : ℕ → WittVector p k) :
    (∑ j ∈ Finset.range N, (c j • (lemma110Numerator f hf m b j).val).support.card) ≤
      (d * (N - 1) + n + 2).choose (n + 2) := by
  classical
  have hX : (∏ i : Fin (n + 2),
      (X i : MvPolynomial (Fin (n + 2)) (WittVector p k)) ^ (p - 1)).support.card ≤ 1 := by
    apply Finset.prod_induction _ (fun q : MvPolynomial (Fin (n + 2)) (WittVector p k) =>
      q.support.card ≤ 1)
    · intro a b ha hb
      exact (support_mul_card_le a b).trans (by simpa using Nat.mul_le_mul ha hb)
    · simp
    · intro i _
      rw [X_pow_eq_monomial]
      exact (Finset.card_le_card support_monomial_subset).trans (by simp)
  have hU := (support_mul_card_le
    (∏ i : Fin (n + 2), (X i : MvPolynomial (Fin (n + 2)) (WittVector p k)) ^ (p - 1))
    (DworkLift.lift b.val)).trans
      (Nat.mul_le_mul hX ((lift_support_card_le b.val).trans hb))
  refine le_trans (Finset.sum_le_sum fun j _ => ?_)
    (lemma110_pow_support_count_le f hf hd N)
  calc
    _ ≤ (lemma110Numerator f hf m b j).val.support.card :=
      Finset.card_le_card support_smul
    _ ≤ _ := by
      change ((_ * DworkLift.lift f ^ j) : MvPolynomial _ _).support.card ≤ _
      have hj : (DworkLift.lift f ^ j).support.card ≤ (f ^ j).support.card := by
        rw [← map_pow]
        exact lift_support_card_le (f ^ j)
      exact (support_mul_card_le _ _).trans (by simpa using Nat.mul_le_mul hU hj)

end Projective.DifferentialForms
