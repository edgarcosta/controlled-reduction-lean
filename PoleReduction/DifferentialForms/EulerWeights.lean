import PoleReduction.DifferentialForms.PolynomialPoleReduction
import PoleReduction.DifferentialForms.IntegralJacobianReduction
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Etale.Kaehler

/-! # The Euler functional on a localized polynomial differential module

The functional is obtained by actual base change of Kähler differentials.
Its eigenvalue on a fraction is its integer homogeneous degree. This includes
negative degrees and uses no inverse of the degree or of the pole index.
-/

noncomputable section
open scoped BigOperators TensorProduct
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable {n : ℕ} [Algebra (MvPolynomial (Fin (n + 1)) R) A]
  [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A]

/-- The Euler vector field, expressed as a functional on actual differentials. -/
def eulerFunctional (f : MvPolynomial (Fin (n + 1)) R) [IsLocalization.Away f A] :
    Ω[A⁄R] →ₗ[A] A := by
  letI : Algebra.FormallyEtale (MvPolynomial (Fin (n + 1)) R) A :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := A) (.powers f)
  exact (LinearMap.liftBaseChange A
      (MvPolynomial.mkDerivation R
        (polynomialCoordinates R A : Fin (n + 1) → A)).liftKaehlerDifferential).comp
    (tensorKaehlerEquivOfFormallyEtale R (MvPolynomial (Fin (n + 1)) R) A).symm.toLinearMap

theorem eulerFunctional_D_coordinate (f : MvPolynomial (Fin (n + 1)) R)
    [IsLocalization.Away f A] (i : Fin (n + 1)) :
    eulerFunctional R A f (D R A (polynomialCoordinates R A i)) =
      polynomialCoordinates R A i := by
  simp only [eulerFunctional, LinearMap.comp_apply, LinearEquiv.coe_coe,
    polynomialCoordinates, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D,
    MvPolynomial.mkDerivation_X]

omit [Algebra (MvPolynomial (Fin (n + 1)) R) A]
    [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A] in
/-- Euler's polynomial identity with an integer degree, including negative degrees. -/
theorem weighted_euler_identity {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ R) (q : ℤ)
    (hp : p.IsWeightedHomogeneous (1 : σ → ℤ) q) :
    ∑ i, X i * pderiv i p = q • p := by
  by_cases hq : 0 ≤ q
  · have hp' : p.IsHomogeneous q.toNat :=
      Koszul.homogeneous_nat_of_int (by simpa only [Int.toNat_of_nonneg hq] using hp)
    rw [← Int.toNat_of_nonneg hq, natCast_zsmul]
    exact hp'.sum_X_mul_pderiv
  · have hz : p = 0 := by
      ext u
      by_contra h
      have hdeg := hp (by simpa using h)
      rw [Koszul.weight_one_int] at hdeg
      omega
    simp [hz]

/-- Every functional taking dx_i to x_i has the expected homogeneous eigenvalue. -/
theorem euler_D_polynomial (e : Ω[A⁄R] →ₗ[A] A)
    (he : ∀ i : Fin (n + 1),
      e (D R A (polynomialCoordinates R A i)) = polynomialCoordinates R A i)
    (p : MvPolynomial (Fin (n + 1)) R) (q : ℤ)
    (hp : p.IsWeightedHomogeneous (1 : Fin (n + 1) → ℤ) q) :
    e (D R A (algebraMap (MvPolynomial (Fin (n + 1)) R) A p)) =
      (q : A) * algebraMap (MvPolynomial (Fin (n + 1)) R) A p := by
  rw [D_polynomial, map_sum]
  simp only [map_smul, he, smul_eq_mul, polynomialCoordinates]
  have h := congrArg (algebraMap (MvPolynomial (Fin (n + 1)) R) A)
    (weighted_euler_identity R p q hp)
  simp only [zsmul_eq_mul, map_sum, map_mul, map_intCast] at h
  rw [← h]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

/-- The homogeneous degree of a fraction is numerator degree minus pole degree. -/
theorem euler_D_pole (e : Ω[A⁄R] →ₗ[A] A)
    (he : ∀ i : Fin (n + 1),
      e (D R A (polynomialCoordinates R A i)) = polynomialCoordinates R A i)
    (f a : MvPolynomial (Fin (n + 1)) R) (d q : ℤ)
    (hf : f.IsWeightedHomogeneous (1 : Fin (n + 1) → ℤ) d)
    (ha : a.IsWeightedHomogeneous (1 : Fin (n + 1) → ℤ) q)
    (s : A) (hs : s * algebraMap (MvPolynomial (Fin (n + 1)) R) A f = 1) (k : ℕ) :
    e (D R A (algebraMap (MvPolynomial (Fin (n + 1)) R) A a * s ^ k)) =
      ((q - (k : ℤ) * d : ℤ) : A) *
        (algebraMap (MvPolynomial (Fin (n + 1)) R) A a * s ^ k) := by
  rw [D_pole R A _ s _ hs k, map_sub, map_smul, map_smul,
    euler_D_polynomial R A e he a q ha, euler_D_polynomial R A e he f d hf]
  simp only [smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast, pow_succ]
  calc
    _ = (q : A) * (algebraMap (MvPolynomial (Fin (n + 1)) R) A a * s ^ k) -
        ((k : A) * (d : A)) *
          (algebraMap (MvPolynomial (Fin (n + 1)) R) A a * s ^ k) *
            (s * algebraMap (MvPolynomial (Fin (n + 1)) R) A f) := by ring
    _ = _ := by rw [hs]; ring

end Projective.DifferentialForms
