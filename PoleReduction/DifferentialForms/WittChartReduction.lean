import PoleReduction.DifferentialForms.DehomogenizedPoleReduction
import PoleReduction.DifferentialForms.WittReductionExamples

/-! # Integral Witt pole reduction on actual dehomogenized charts -/

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace Projective.DifferentialForms

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
variable (A : Type*) [CommRing A] [Algebra (WittVector p K) A] {n d m : ℕ}
  [Algebra (MvPolynomial (Fin (n + 1)) (WittVector p K)) A]
  [IsScalarTower (WittVector p K) (MvPolynomial (Fin (n + 1)) (WittVector p K)) A]

/-- The integral residue criterion supplies reduction on each affine chart.
The new numerator is integral and has degree m-d; the pole-index factor is retained. -/
theorem witt_dehomogenized_reduction
    (i : Fin (n + 2)) (f : MvPolynomial (Fin (n + 2)) (WittVector p K))
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (hpowers : ∀ j, ∃ e : ℕ, X j ^ e ∈ Ideal.span (Set.range fun t =>
      pderiv t (map WittVector.constantCoeff f)))
    (b : MvPolynomial (Fin (n + 2)) (WittVector p K)) (hb : b.IsHomogeneous m)
    (hcut : (n + 2) * (d - 2) < m)
    (l : ℕ) (hm : m + (n + 2) = (l + 1) * d)
    (u : A) (hu : u * algebraMap (MvPolynomial (Fin (n + 1)) (WittVector p K)) A
      (dehomogenize (WittVector p K) i f) = 1) :
    ∃ b' : MvPolynomial (Fin (n + 2)) (WittVector p K),
      b'.IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) ((m : ℤ) - (d : ℤ)) ∧
      l • (exactDifferentialSpan (WittVector p K) A n).mkQ
          (poleForm (WittVector p K) A u (dehomogenize (WittVector p K) i b) (l + 1)) =
        (exactDifferentialSpan (WittVector p K) A n).mkQ
          (poleForm (WittVector p K) A u (dehomogenize (WittVector p K) i b') l) := by
  obtain ⟨s⟩ := Koszul.witt_homogeneousSplitting_nonempty f hf hpowers m hcut
  let b₀ : Koszul.coefficientSpace (WittVector p K) (Fin (n + 2)) (m : ℤ) :=
    ⟨b, Koszul.homogeneous_int_of_nat hb⟩
  refine ⟨s.reductionOperator b₀, ?_,
    dehomogenized_splitting_pole_reduction (WittVector p K) A i f hd hf s b₀ l hm u hu⟩
  have h := s.reductionOperator_homogeneous b₀
  convert h using 1
  omega

namespace Examples

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem quarticCoefficients_homogeneous (c : W3) (i : Fin 3) :
    (quarticCoefficients c i).IsWeightedHomogeneous (1 : Fin 3 → ℤ) 10 := by
  apply Koszul.homogeneous_int_of_nat
  by_cases hi : i = 0
  · subst hi
    simpa only [quarticCoefficients, Pi.single_eq_same] using
      (isHomogeneous_C_mul_X_pow c (0 : Fin 3) 10)
  · simpa only [quarticCoefficients, Pi.single_eq_of_ne hi] using
      (isHomogeneous_zero (Fin 3) W3 10)

def quarticChart : MvPolynomial (Fin 2) W3 := dehomogenize W3 (2 : Fin 3) quartic

theorem dehomogenize_quartic_X_zero :
    dehomogenize W3 (2 : Fin 3) (X (0 : Fin 3)) = X (0 : Fin 2) := by
  exact dehomogenize_X_succAbove W3 (2 : Fin 3) (0 : Fin 2)

theorem dehomogenize_quartic_X_one :
    dehomogenize W3 (2 : Fin 3) (X (1 : Fin 3)) = X (1 : Fin 2) := by
  exact dehomogenize_X_succAbove W3 (2 : Fin 3) (1 : Fin 2)

theorem quarticChart_eq : quarticChart = X 0 ^ 4 + X 1 ^ 4 + 1 := by
  simp [quarticChart, quartic, Koszul.Examples.fermatPolynomial, Fin.sum_univ_succ,
    dehomogenize_quartic_X_zero, dehomogenize_quartic_X_one, dehomogenize_X_self]
  ring

/-- An integral chart step whose pole-index factor 3 is a nonunit in W(F_3). -/
theorem quartic_nonunit_chart_step (A : Type*) [CommRing A] [Algebra W3 A]
    [Algebra (MvPolynomial (Fin 2) W3) A]
    [IsScalarTower W3 (MvPolynomial (Fin 2) W3) A]
    [IsLocalization.Away quarticChart A] (c : W3) (hc : 4 * c = 1) :
    3 • (exactDifferentialSpan W3 A 1).mkQ
        (poleForm W3 A (IsLocalization.Away.invSelf (S := A) quarticChart) (X 0 ^ 13) 4) =
      (exactDifferentialSpan W3 A 1).mkQ
        (poleForm W3 A (IsLocalization.Away.invSelf (S := A) quarticChart)
          (C (10 * c) * X 0 ^ 9) 3) := by
  have : IsLocalization.Away (dehomogenize W3 (2 : Fin 3) quartic) A :=
    ‹IsLocalization.Away quarticChart A›
  have h := dehomogenized_localized_pole_reduction W3 A (2 : Fin 3) quartic (X 0 ^ 13)
    4 quartic_homogeneous (quarticCoefficients c) (quartic_decomposition c hc) 3
    (quarticCoefficients_homogeneous c)
  have hC (z : W3) : dehomogenize W3 (2 : Fin 3) (C z) = C z := by
    simp only [dehomogenize, aeval_C]
    rfl
  simpa only [quarticChart, quartic_divergence, map_mul, map_pow,
    dehomogenize_quartic_X_zero, hC, Nat.reduceAdd]
    using h

end Examples
end Projective.DifferentialForms
