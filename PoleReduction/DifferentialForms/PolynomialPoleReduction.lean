import PoleReduction.DifferentialForms.KaehlerPoleReduction
import PoleReduction.DifferentialForms.KoszulHomogeneousReduction
import Mathlib.RingTheory.Localization.Away.Basic

/-! # Polynomial numerator reduction on Kähler forms

The Jacobian decomposition is evaluated in an actual algebra where f is a unit.
The result is an identity modulo the exact-wedge submodule in the top exterior
power of the Kähler differential module. No projective comparison is assumed.
-/

noncomputable section
open scoped BigOperators
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable {n : ℕ} [Algebra (MvPolynomial (Fin (n + 1)) R) A]
  [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A]

abbrev polynomialCoordinates : Fin (n + 1) → A :=
  fun i => algebraMap (MvPolynomial (Fin (n + 1)) R) A (X i)

def volumeForm : Forms R A (n + 1) :=
  exteriorPower.ιMulti A (n + 1) (fun i => D R A (polynomialCoordinates R A i))

/-- The universal polynomial differential after passage to any R-algebra. -/
theorem D_polynomial (p : MvPolynomial (Fin (n + 1)) R) :
    D R A (algebraMap (MvPolynomial (Fin (n + 1)) R) A p) =
      ∑ i, algebraMap (MvPolynomial (Fin (n + 1)) R) A (pderiv i p) •
        D R A (polynomialCoordinates R A i) := by
  have h := congrArg (KaehlerDifferential.map R R (MvPolynomial (Fin (n + 1)) R) A)
    ((KaehlerDifferential.mvPolynomialBasis R (Fin (n + 1))).sum_repr
      (D R (MvPolynomial (Fin (n + 1)) R) p))
  simp only [map_sum, map_smul, KaehlerDifferential.mvPolynomialBasis_repr_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D] at h
  simpa only [polynomialCoordinates, IsScalarTower.algebraMap_smul] using h.symm

omit [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A] in
theorem wedgeAt_coordinate_same (i : Fin (n + 1)) :
    wedgeAt R A (polynomialCoordinates R A) i (D R A (polynomialCoordinates R A i)) =
      volumeForm R A := by
  change exteriorPower.ιMulti A (n + 1)
    (Function.update (fun j => D R A (polynomialCoordinates R A j)) i
      (D R A (polynomialCoordinates R A i))) = _
  rw [Function.update_eq_self]
  rfl

omit [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A] in
theorem wedgeAt_coordinate_ne (i j : Fin (n + 1)) (hji : j ≠ i) :
    wedgeAt R A (polynomialCoordinates R A) i (D R A (polynomialCoordinates R A j)) = 0 := by
  change exteriorPower.ιMulti A (n + 1)
    (Function.update (fun l => D R A (polynomialCoordinates R A l)) i
      (D R A (polynomialCoordinates R A j))) = 0
  apply AlternatingMap.map_eq_zero_of_eq _ (i := i) (j := j)
  · simp [hji]
  · exact Ne.symm hji

/-- Replacing dx_i by dp selects precisely the i-th partial derivative. -/
theorem wedgeAt_D_polynomial (p : MvPolynomial (Fin (n + 1)) R) (i : Fin (n + 1)) :
    wedgeAt R A (polynomialCoordinates R A) i
      (D R A (algebraMap (MvPolynomial (Fin (n + 1)) R) A p)) =
      algebraMap (MvPolynomial (Fin (n + 1)) R) A (pderiv i p) • volumeForm R A := by
  rw [D_polynomial R A, map_sum, Finset.sum_eq_single i]
  · rw [map_smul, wedgeAt_coordinate_same]
  · intro j _ hji
    rw [map_smul, wedgeAt_coordinate_ne R A i j hji, smul_zero]
  · simp

/-- The divergence of the numerator coefficients. -/
def numeratorDivergence (a : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial (Fin (n + 1)) R := ∑ i, pderiv i (a i)

def poleForm (s : A) (p : MvPolynomial (Fin (n + 1)) R) (k : ℕ) : Forms R A (n + 1) :=
  (algebraMap (MvPolynomial (Fin (n + 1)) R) A p * s ^ k) • volumeForm R A

/-- A numerator decomposition gives the one-step reduction identity on forms.
The integer k is retained, so no invertibility assumption on k is needed. -/
theorem polynomial_pole_reduction
    (f p : MvPolynomial (Fin (n + 1)) R)
    (a : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)
    (ha : ∑ i, a i * pderiv i f = p)
    (s : A) (hs : s * algebraMap (MvPolynomial (Fin (n + 1)) R) A f = 1) (k : ℕ) :
    k • (exactDifferentialSpan R A n).mkQ (poleForm R A s p (k + 1)) =
      (exactDifferentialSpan R A n).mkQ (poleForm R A s (numeratorDivergence R a) k) := by
  have hi (i : Fin (n + 1)) := pole_reduction_class R A
    (polynomialCoordinates R A) i
    (algebraMap (MvPolynomial (Fin (n + 1)) R) A f) s
    (algebraMap (MvPolynomial (Fin (n + 1)) R) A (a i)) hs k
  simp only [wedgeAt_D_polynomial, smul_smul] at hi
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hi i)
  simp only [← Finset.smul_sum, ← map_sum, ← Finset.sum_smul] at hsum
  have hleft : ∑ i, (algebraMap (MvPolynomial (Fin (n + 1)) R) A (a i) * s ^ (k + 1)) *
      algebraMap (MvPolynomial (Fin (n + 1)) R) A (pderiv i f) =
        algebraMap (MvPolynomial (Fin (n + 1)) R) A p * s ^ (k + 1) := by
    rw [← ha, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul]
    ring
  have hright : ∑ i, s ^ k * algebraMap (MvPolynomial (Fin (n + 1)) R) A (pderiv i (a i)) =
      algebraMap (MvPolynomial (Fin (n + 1)) R) A (numeratorDivergence R a) * s ^ k := by
    rw [numeratorDivergence, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  simpa only [hleft, hright, poleForm] using hsum

/-- The same reduction in the localization away from the divisor equation. -/
theorem localized_polynomial_pole_reduction
    (f p : MvPolynomial (Fin (n + 1)) R) [IsLocalization.Away f A]
    (a : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)
    (ha : ∑ i, a i * pderiv i f = p) (k : ℕ) :
    k • (exactDifferentialSpan R A n).mkQ
        (poleForm R A (IsLocalization.Away.invSelf (S := A) f) p (k + 1)) =
      (exactDifferentialSpan R A n).mkQ
        (poleForm R A (IsLocalization.Away.invSelf (S := A) f) (numeratorDivergence R a) k) :=
  polynomial_pole_reduction R A f p a ha _
    (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf f) k

omit [Algebra (MvPolynomial (Fin (n + 1)) R) A]
    [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A] in
/-- Differentiation lowers the integer coefficient degree by one. -/
theorem pderiv_weighted_homogeneous {σ : Type*} {p : MvPolynomial σ R} {q : ℤ}
    (hp : p.IsWeightedHomogeneous (1 : σ → ℤ) q) (i : σ) :
    (pderiv i p).IsWeightedHomogeneous (1 : σ → ℤ) (q - 1) := by
  intro u hu
  rw [coeff_pderiv] at hu
  have h := hp (left_ne_zero_of_mul hu)
  rw [Koszul.weight_one_int, map_add, Finsupp.degree_single,
    Nat.cast_add, Nat.cast_one] at h
  rw [Koszul.weight_one_int]
  omega

omit [Algebra (MvPolynomial (Fin (n + 1)) R) A]
    [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A] in
theorem numeratorDivergence_homogeneous
    (a : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R) (q : ℤ)
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 1) → ℤ) q) :
    (numeratorDivergence R a).IsWeightedHomogeneous (1 : Fin (n + 1) → ℤ) (q - 1) := by
  apply Submodule.sum_mem (weightedHomogeneousSubmodule R (1 : Fin (n + 1) → ℤ) (q - 1))
  intro i _
  exact pderiv_weighted_homogeneous R (ha i) i

end Projective.DifferentialForms

namespace Projective.DifferentialForms

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] {n D : ℕ}
  [Algebra (MvPolynomial (Fin (n + 1)) K) A]
  [IsScalarTower K (MvPolynomial (Fin (n + 1)) K) A]

/-- Above the Jacobian cutoff, reduction lowers both numerator degree and pole
order, as an identity in exterior powers modulo exact wedges. -/
theorem homogeneous_localized_reduction
    (f : MvPolynomial (Fin (n + 1)) K) [IsLocalization.Away f A]
    (hD : 1 ≤ D) (hf : f.IsHomogeneous D)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j f))
    (p : MvPolynomial (Fin (n + 1)) K) (m : ℕ) (hp : p.IsHomogeneous m)
    (hm : (n + 1) * (D - 2) < m) (k : ℕ) :
    ∃ p' : MvPolynomial (Fin (n + 1)) K,
      p'.IsWeightedHomogeneous (1 : Fin (n + 1) → ℤ) ((m : ℤ) - (D : ℤ)) ∧
      k • (exactDifferentialSpan K A n).mkQ
          (poleForm K A (IsLocalization.Away.invSelf (S := A) f) p (k + 1)) =
        (exactDifferentialSpan K A n).mkQ
          (poleForm K A (IsLocalization.Away.invSelf (S := A) f) p' k) := by
  obtain ⟨a, ha, hsum⟩ := Koszul.homogeneous_jacobian_decomposition_above f hf hpowers p m hp hm
  refine ⟨numeratorDivergence K a, ?_, localized_polynomial_pole_reduction K A f p a hsum k⟩
  have h := numeratorDivergence_homogeneous K a ((m : ℤ) - ((D - 1 : ℕ) : ℤ)) ha
  convert h using 1
  omega

end Projective.DifferentialForms
