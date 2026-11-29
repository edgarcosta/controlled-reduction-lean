import PoleReduction.DifferentialForms.EulerFormTransition

/-! # An explicit primitive for homogeneous pole reduction

The earlier exact-span argument is refined to an equality under the actual
exterior derivative. The primitive is Euler contraction of the usual
Griffiths numerator form, with the integral factor k retained.
-/

noncomputable section
open scoped BigOperators
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

universe u v

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]
  {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]

/-- The derivative of a coefficient-weighted Euler form, as an explicit sum of slots. -/
theorem exteriorDerivative_coordinateEulerForm {q : ℕ} (t : Fin (q + 1) → A) (a : A) :
    exteriorDerivative R A f q (a • coordinateEulerForm R A t) =
      ∑ i : Fin (q + 1), wedgeAt R A t i (D R A (a * t i)) := by
  simp only [coordinateEulerForm, Finset.smul_sum,
    smul_comm a, smul_smul, map_sum, map_zsmul,
    exteriorDerivative_smul_exact_wedge, wedgeAt_eq_cons]
  simp only [mul_comm a]

/-- The weight-zero Cartan identity for the explicit primitive needed in reduction. -/
theorem exteriorDerivative_weighted_euler {q : ℕ}
    (e : Ω[A⁄R] →ₗ[A] A) (t : Fin (q + 1) → A)
    (ht : ∀ i, e (D R A (t i)) = t i) (a : A)
    (ha : e (D R A a) = -((q + 1 : ℕ) : A) * a) :
    exteriorDerivative R A f q (a • coordinateEulerForm R A t) =
      -contraction R A e (q + 1)
        (exteriorPower.ιMulti A (q + 2) (Fin.cons (D R A a) (fun i => D R A (t i)))) := by
  rw [exteriorDerivative_coordinateEulerForm, contraction_cons, ha]
  simp only [ht, Derivation.leibniz, map_add, map_smul, Finset.sum_add_distrib]
  have hs : ∑ i : Fin (q + 1), a • wedgeAt R A t i (D R A (t i)) =
      (q + 1) • (a • exteriorPower.ιMulti A (q + 1) (fun i => D R A (t i))) := by
    simp only [wedgeAt, MultilinearMap.toLinearMap_apply, Function.update_eq_self,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [hs, ← Nat.cast_smul_eq_nsmul A, smul_smul]
  module

/-- Euler contraction of the ordinary numerator primitive, without choosing an Euler field. -/
def eulerReductionPrimitive {n : ℕ} (t a : Fin (n + 2) → A) (u : A) (k : ℕ) :
    Forms R A n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    ((a i * u ^ k) • coordinateEulerForm R A (i.removeNth t))

/-- Each summand has the required derivative, including the integration-by-parts sign. -/
theorem exteriorDerivative_eulerPrimitive_slot {n : ℕ}
    (e : Ω[A⁄R] →ₗ[A] A) (t : Fin (n + 2) → A)
    (ht : ∀ i, e (D R A (t i)) = t i) (i : Fin (n + 2)) (a : A)
    (ha : e (D R A a) = -((n + 1 : ℕ) : A) * a) :
    exteriorDerivative R A f n
        ((-1 : ℤ) ^ (i : ℕ) • (a • coordinateEulerForm R A (i.removeNth t))) =
      -contraction R A e (n + 1) (wedgeAt R A t i (D R A a)) := by
  rw [map_zsmul, exteriorDerivative_weighted_euler R A f e (i.removeNth t)
      (fun j => ht (i.succAbove j)) a ha,
    wedgeAt_eq_cons, map_zsmul, smul_neg]

/-- The derivative of the displayed primitive is the negative contracted numerator differential. -/
theorem exteriorDerivative_eulerReductionPrimitive {n : ℕ}
    (e : Ω[A⁄R] →ₗ[A] A) (t a : Fin (n + 2) → A)
    (ht : ∀ i, e (D R A (t i)) = t i) (u : A) (k : ℕ)
    (ha : ∀ i, e (D R A (a i * u ^ k)) =
      -((n + 1 : ℕ) : A) * (a i * u ^ k)) :
    exteriorDerivative R A f n (eulerReductionPrimitive R A t a u k) =
      -∑ i : Fin (n + 2), contraction R A e (n + 1)
        (wedgeAt R A t i (D R A (a i * u ^ k))) := by
  simp only [eulerReductionPrimitive, map_sum,
    exteriorDerivative_eulerPrimitive_slot R A f e t ht _ _ (ha _), Finset.sum_neg_distrib]

/-- Pulling back the displayed primitive is substitution in its explicit formula. -/
theorem formMapOfHom_eulerReductionPrimitive {B : Type v} [CommRing B] [Algebra R B]
    (h : A →ₐ[R] B) {n : ℕ} (t a : Fin (n + 2) → A) (u : A) (k : ℕ) :
    formMapOfHom R A B h n (eulerReductionPrimitive R A t a u k) =
      eulerReductionPrimitive R B (fun i => h (t i)) (fun i => h (a i)) (h u) k := by
  simp only [eulerReductionPrimitive, map_sum, map_zsmul, formMapOfHom_smul,
    map_mul, map_pow, formMapOfHom_coordinateEulerForm, Fin.removeNth]
  rfl

/-- The displayed primitive is Euler contraction of the ordinary numerator primitive. -/
theorem eulerReductionPrimitive_eq_contraction {n : ℕ}
    (e : Ω[A⁄R] →ₗ[A] A) (t a : Fin (n + 2) → A)
    (ht : ∀ i, e (D R A (t i)) = t i) (u : A) (k : ℕ) :
    eulerReductionPrimitive R A t a u k =
      contraction R A e n
        (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          ((a i * u ^ k) • exteriorPower.ιMulti A (n + 1)
            (fun j => D R A (i.removeNth t j)))) := by
  simp only [eulerReductionPrimitive, map_sum, map_zsmul, map_smul,
    contraction_ιMulti, ht, coordinateEulerForm, Fin.removeNth]
  rfl

/-- In positive degree the primitive is horizontal because contraction squares to zero. -/
theorem eulerReductionPrimitive_horizontal {n : ℕ}
    (e : Ω[A⁄R] →ₗ[A] A) (t a : Fin (n + 3) → A)
    (ht : ∀ i, e (D R A (t i)) = t i) (u : A) (k : ℕ) :
    contraction R A e n (eulerReductionPrimitive R A t a u k) = 0 := by
  rw [eulerReductionPrimitive_eq_contraction R A e t a ht, contraction_contraction]

section Polynomial

variable {n : ℕ} [Algebra (MvPolynomial (Fin (n + 2)) R) A]
  [IsScalarTower R (MvPolynomial (Fin (n + 2)) R) A]

/-- The explicit homogeneous primitive differentiates to the integral reduction difference. -/
theorem eulerReductionPrimitive_derivative
    (f b : MvPolynomial (Fin (n + 2)) R) [IsLocalization.Away f A]
    (d : ℕ) (hf : f.IsHomogeneous d)
    (a : Fin (n + 2) → MvPolynomial (Fin (n + 2)) R)
    (hsum : ∑ i, a i * pderiv i f = b) (k : ℕ)
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ))) :
    exteriorDerivative R A f n
        (eulerReductionPrimitive R A (polynomialCoordinates R A)
          (fun i => algebraMap (MvPolynomial (Fin (n + 2)) R) A (a i))
          (IsLocalization.Away.invSelf (S := A) f) k) =
      k • eulerPoleForm R A (IsLocalization.Away.invSelf (S := A) f) b (k + 1) -
        eulerPoleForm R A (IsLocalization.Away.invSelf (S := A) f)
          (numeratorDivergence R a) k := by
  let e := eulerFunctional R A f
  let u := IsLocalization.Away.invSelf (S := A) f
  let φ := algebraMap (MvPolynomial (Fin (n + 2)) R) A
  have he : ∀ i, e (D R A (polynomialCoordinates R A i)) = polynomialCoordinates R A i :=
    eulerFunctional_D_coordinate R A f
  have hu : u * φ f = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf f
  have hweight (i : Fin (n + 2)) : e (D R A (φ (a i) * u ^ k)) =
      -((n + 1 : ℕ) : A) * (φ (a i) * u ^ k) := by
    have h := euler_D_pole R A e he f (a i) d
      ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ)) (Koszul.homogeneous_int_of_nat hf)
      (ha i) u hu k
    have hdeg : ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ)) - (k : ℤ) * (d : ℤ) =
        -((n + 1 : ℕ) : ℤ) := by ring
    simpa only [hdeg, Int.cast_neg, Int.cast_natCast] using h
  have hi (i : Fin (n + 2)) :
      -contraction R A e (n + 1)
          (wedgeAt R A (polynomialCoordinates R A) i (D R A (φ (a i) * u ^ k))) =
        k • ((φ (a i) * u ^ (k + 1) * φ (pderiv i f)) • eulerVolumeForm R A) -
          (u ^ k * φ (pderiv i (a i))) • eulerVolumeForm R A := by
    rw [D_pole R A (φ f) u (φ (a i)) hu k]
    dsimp only [φ]
    simp only [map_sub, map_smul, wedgeAt_D_polynomial,
      contraction_volumeForm R A e he, smul_smul]
    rw [← Nat.cast_smul_eq_nsmul A, smul_smul]
    module
  have hleft : ∑ i, φ (a i) * u ^ (k + 1) * φ (pderiv i f) = φ b * u ^ (k + 1) := by
    rw [← hsum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul]
    ring
  have hright : ∑ i, u ^ k * φ (pderiv i (a i)) = φ (numeratorDivergence R a) * u ^ k := by
    rw [numeratorDivergence, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [exteriorDerivative_eulerReductionPrimitive R A f e _ _ he u k hweight,
    ← Finset.sum_neg_distrib]
  simp only [hi, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul,
    hleft, hright, eulerPoleForm]
  rfl

/-- A fixed integral splitting supplies the displayed primitive before any choice of chart. -/
theorem euler_splitting_primitive_derivative {d m : ℕ}
    (f : MvPolynomial (Fin (n + 2)) R) [IsLocalization.Away f A]
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun i => pderiv i f) (d - 1) (fun _ => hf.pderiv) m)
    (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ))
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d) :
    exteriorDerivative R A f n
        (eulerReductionPrimitive R A (polynomialCoordinates R A)
          (fun i => algebraMap (MvPolynomial (Fin (n + 2)) R) A (s.coefficient i b))
          (IsLocalization.Away.invSelf (S := A) f) k) =
      k • eulerPoleForm R A (IsLocalization.Away.invSelf (S := A) f) b.val (k + 1) -
        eulerPoleForm R A (IsLocalization.Away.invSelf (S := A) f)
          (s.reductionOperator b) k := by
  have hdeg : (m : ℤ) - ((d - 1 : ℕ) : ℤ) =
      (k : ℤ) * (d : ℤ) - (n + 1 : ℕ) := by
    have hm' : (m : ℤ) + ((n : ℤ) + 2) = ((k : ℤ) + 1) * (d : ℤ) := by
      exact_mod_cast hm
    rw [Nat.cast_sub hd]
    push_cast
    nlinarith only [hm']
  have ha (i : Fin (n + 2)) :
      (s.coefficient i b).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
        ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ)) := by
    have hi : (s.coefficient i b).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
        ((m : ℤ) - ((d - 1 : ℕ) : ℤ)) := (s.sectionMap b i).property
    simpa only [hdeg] using hi
  simpa only [Koszul.HomogeneousSplitting.reductionOperator_apply, numeratorDivergence] using
    eulerReductionPrimitive_derivative R A f b.val d hf
      (fun i => s.coefficient i b) (s.equation b) k ha

end Polynomial

end Projective.DifferentialForms
