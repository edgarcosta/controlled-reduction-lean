import PoleReduction.DifferentialForms.KoszulHilbertFunction
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The finite Hilbert-series polynomial of the homogeneous quotient -/

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace Projective.Koszul

/-- Bounded degree-q monomials are bounded exponent vectors of sum q. -/
def boundedMonomialEquivFunction {σ : Type*} [Fintype σ] (d q : ℕ) :
    boundedMonomials σ d (q : ℤ) ≃ {f : σ → Fin d | ∑ i, (f i).val = q} where
  toFun m := ⟨fun i => ⟨m.val i, m.property.2 i⟩, by
    change (∑ i, m.val i) = q
    have hdeg : m.val.degree = q := by exact_mod_cast m.property.1
    simpa only [Finsupp.degree_eq_sum] using hdeg⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm (fun i => (f.val i).val), ⟨by
    rw [Finsupp.degree_eq_sum]
    exact_mod_cast f.property, fun i => (f.val i).isLt⟩⟩
  left_inv m := Subtype.ext (Finsupp.ext fun _ => rfl)
  right_inv f := Subtype.ext (funext fun _ => Fin.ext rfl)

/-- The polynomial (1 + T + ... + T^(d-1))^n, including d=0 and n=0. -/
def hilbertPolynomial (n d : ℕ) : Polynomial ℤ :=
  (∑ j : Fin d, (Polynomial.X : Polynomial ℤ) ^ j.val) ^ n

theorem hilbertPolynomial_eq_sum (n d : ℕ) :
    hilbertPolynomial n d =
      ∑ f : Fin n → Fin d, (Polynomial.X : Polynomial ℤ) ^ (∑ i, (f i).val) := by
  calc
    hilbertPolynomial n d =
        ∏ _i : Fin n, ∑ j : Fin d, (Polynomial.X : Polynomial ℤ) ^ j.val := by
      simp [hilbertPolynomial]
    _ = ∑ f : Fin n → Fin d, ∏ i : Fin n, (Polynomial.X : Polynomial ℤ) ^ (f i).val :=
      Fintype.prod_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      exact Finset.prod_pow_eq_pow_sum _ _ _

theorem coeff_hilbertPolynomial (n d q : ℕ) :
    (hilbertPolynomial n d).coeff q = (Nat.card (boundedMonomials (Fin n) d (q : ℤ)) : ℤ) := by
  classical
  rw [hilbertPolynomial_eq_sum, Polynomial.finsetSum_coeff]
  calc
    ∑ f : Fin n → Fin d, ((Polynomial.X : Polynomial ℤ) ^ (∑ i, (f i).val)).coeff q =
        ∑ f : Fin n → Fin d, if (∑ i, (f i).val) = q then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      rw [Polynomial.coeff_X_pow]
      by_cases h : (∑ i, (f i).val) = q
      · simp [h]
      · simp [h, Ne.symm h]
    _ = _ := by
      rw [Finset.sum_boole,
        Nat.card_congr (boundedMonomialEquivFunction (σ := Fin n) d q),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl

theorem hilbertPolynomial_eval_one (n d : ℕ) :
    Polynomial.eval 1 (hilbertPolynomial n d) = (d : ℤ) ^ n := by
  rw [hilbertPolynomial, Polynomial.eval_pow]
  congr 1
  change (Polynomial.evalRingHom (1 : ℤ)) (∑ j : Fin d,
    (Polynomial.X : Polynomial ℤ) ^ j.val) = (d : ℤ)
  rw [map_sum]
  simp

variable {K : Type*} [Field K]

/-- The Hilbert-series identity, stated coefficient by coefficient for the actual quotient. -/
theorem hilbertFunction_eq_coeff_hilbertPolynomial {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) K)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d) (q : ℕ) :
    (hilbertFunction (Ideal.span (Set.range g)) (q : ℤ) : ℤ) =
      (hilbertPolynomial n d).coeff q := by
  rw [hilbertFunction_eq_card_boundedMonomials g hpowers d hg q, coeff_hilbertPolynomial]

/-- The sum of the graded quotient dimensions is d^n. -/
theorem sum_hilbertFunction {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) K)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d) :
    ∑ q ∈ Finset.range (n * (d - 1) + 1),
      hilbertFunction (Ideal.span (Set.range g)) (q : ℤ) = d ^ n := by
  classical
  have hs : (hilbertPolynomial n d).support ⊆ Finset.range (n * (d - 1) + 1) := by
    intro q hq
    apply Finset.mem_range.mpr
    by_contra h
    have hzero := hilbertFunction_eq_zero_above g hpowers d hg (q : ℤ) (by omega)
    apply Polynomial.mem_support_iff.mp hq
    rw [← hilbertFunction_eq_coeff_hilbertPolynomial g hpowers d hg q, hzero, Nat.cast_zero]
  have heval : Polynomial.eval 1 (hilbertPolynomial n d) =
      ∑ q ∈ Finset.range (n * (d - 1) + 1), (hilbertPolynomial n d).coeff q := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp only [one_pow, mul_one]
    exact Finset.sum_subset hs (fun q _ hq => Polynomial.notMem_support_iff.mp hq)
  rw [hilbertPolynomial_eval_one] at heval
  have heq : (∑ q ∈ Finset.range (n * (d - 1) + 1),
      (hilbertFunction (Ideal.span (Set.range g)) (q : ℤ) : ℤ)) = (d : ℤ) ^ n := by
    rw [heval]
    apply Finset.sum_congr rfl
    intro q _
    exact hilbertFunction_eq_coeff_hilbertPolynomial g hpowers d hg q
  exact_mod_cast heq

theorem jacobian_hilbertFunction_eq_coeff {n D : ℕ} (f : MvPolynomial (Fin n) K)
    (hf : f.IsHomogeneous D)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j f)) (q : ℕ) :
    (hilbertFunction (Ideal.span (Set.range fun j => pderiv j f)) (q : ℤ) : ℤ) =
      (hilbertPolynomial n (D - 1)).coeff q :=
  hilbertFunction_eq_coeff_hilbertPolynomial (fun j => pderiv j f) hpowers (D - 1)
    (fun _ => hf.pderiv) q

theorem sum_jacobian_hilbertFunction {n D : ℕ} (f : MvPolynomial (Fin n) K)
    (hf : f.IsHomogeneous D)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j f)) :
    ∑ q ∈ Finset.range (n * (D - 2) + 1),
      hilbertFunction (Ideal.span (Set.range fun j => pderiv j f)) (q : ℤ) = (D - 1) ^ n := by
  simpa only [Nat.sub_sub, Nat.reduceAdd] using
    sum_hilbertFunction (fun j => pderiv j f) hpowers (D - 1) (fun _ => hf.pderiv)

end Projective.Koszul
