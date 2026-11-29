import PoleReduction.DifferentialForms.ExteriorContraction
import PoleReduction.DifferentialForms.EulerWeights
import PoleReduction.DifferentialForms.IntegralReductionSplitting

/-! # Homogeneous pole reduction after Euler contraction

This is the identity for the usual homogeneous numerator form Omega on the
affine cone. It is proved in the actual exterior power of degree one less than
the number of variables, modulo exact wedges. Projective descent is a separate
comparison and is not assumed here.
-/

noncomputable section
open scoped BigOperators
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable {n : ℕ} [Algebra (MvPolynomial (Fin (n + 2)) R) A]
  [IsScalarTower R (MvPolynomial (Fin (n + 2)) R) A]

/-- The homogeneous numerator form Omega = sum_i (-1)^i x_i dx_0 ... omit dx_i. -/
def eulerVolumeForm : Forms R A (n + 1) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    (polynomialCoordinates R A i • exteriorPower.ιMulti A (n + 1)
      (fun j => D R A (i.removeNth (polynomialCoordinates R A) j)))

omit [IsScalarTower R (MvPolynomial (Fin (n + 2)) R) A] in
theorem contraction_volumeForm (e : Ω[A⁄R] →ₗ[A] A)
    (he : ∀ i : Fin (n + 2),
      e (D R A (polynomialCoordinates R A i)) = polynomialCoordinates R A i) :
    contraction R A e (n + 1) (volumeForm R A (n := n + 1)) = eulerVolumeForm R A := by
  simp only [volumeForm, contraction_ιMulti, he, eulerVolumeForm, Fin.removeNth]
  rfl

/-- A homogeneous rational numerator form on the affine cone. -/
def eulerPoleForm (u : A) (b : MvPolynomial (Fin (n + 2)) R) (k : ℕ) :
    Forms R A (n + 1) :=
  (algebraMap (MvPolynomial (Fin (n + 2)) R) A b * u ^ k) • eulerVolumeForm R A

omit [IsScalarTower R (MvPolynomial (Fin (n + 2)) R) A] in
theorem contraction_poleForm (e : Ω[A⁄R] →ₗ[A] A)
    (he : ∀ i : Fin (n + 2),
      e (D R A (polynomialCoordinates R A i)) = polynomialCoordinates R A i)
    (u : A) (b : MvPolynomial (Fin (n + 2)) R) (k : ℕ) :
    contraction R A e (n + 1) (poleForm R A u b k) = eulerPoleForm R A u b k := by
  simp only [poleForm, map_smul, contraction_volumeForm R A e he, eulerPoleForm]

omit [IsScalarTower R (MvPolynomial (Fin (n + 2)) R) A] in
/-- The numerator form is horizontal for the Euler vector field. -/
theorem eulerPoleForm_horizontal (e : Ω[A⁄R] →ₗ[A] A)
    (he : ∀ i : Fin (n + 2),
      e (D R A (polynomialCoordinates R A i)) = polynomialCoordinates R A i)
    (u : A) (b : MvPolynomial (Fin (n + 2)) R) (k : ℕ) :
    contraction R A e n (eulerPoleForm R A u b k) = 0 := by
  rw [← contraction_poleForm R A e he, contraction_contraction]

omit [Algebra (MvPolynomial (Fin (n + 2)) R) A]
    [IsScalarTower R (MvPolynomial (Fin (n + 2)) R) A] in
/-- One contracted slot identity, with exactness justified by the primitive's weight. -/
theorem contracted_pole_reduction_class
    (e : Ω[A⁄R] →ₗ[A] A)
    (t : Fin (n + 2) → A) (ht : ∀ i, e (D R A (t i)) = t i)
    (i : Fin (n + 2)) (f u a : A) (hu : u * f = 1) (k : ℕ)
    (ha : e (D R A (a * u ^ k)) = -((n + 1 : ℕ) : A) * (a * u ^ k)) :
    k • (exactDifferentialSpan R A n).mkQ
        ((a * u ^ (k + 1)) • contraction R A e (n + 1) (wedgeAt R A t i (D R A f))) =
      (exactDifferentialSpan R A n).mkQ
        (u ^ k • contraction R A e (n + 1) (wedgeAt R A t i (D R A a))) := by
  rw [← map_nsmul]
  apply (Submodule.Quotient.eq (exactDifferentialSpan R A n)).mpr
  have h := congrArg ((contraction R A e (n + 1)).comp (wedgeAt R A t i))
    (D_pole R A f u a hu k)
  simp only [LinearMap.comp_apply, map_sub, map_smul] at h
  have hm := (exactDifferentialSpan R A n).neg_mem
    (contraction_wedgeAt_D_mem R A e t ht i (a * u ^ k) ha)
  convert hm using 1
  rw [h, ← Nat.cast_smul_eq_nsmul A, smul_smul]
  module

/-- The homogeneous Griffiths numerator identity after Euler contraction.
No degree or pole-index integer is inverted. -/
theorem euler_polynomial_pole_reduction
    (e : Ω[A⁄R] →ₗ[A] A)
    (he : ∀ i : Fin (n + 2),
      e (D R A (polynomialCoordinates R A i)) = polynomialCoordinates R A i)
    (f b : MvPolynomial (Fin (n + 2)) R) (d : ℕ) (hf : f.IsHomogeneous d)
    (a : Fin (n + 2) → MvPolynomial (Fin (n + 2)) R)
    (hsum : ∑ i, a i * pderiv i f = b) (k : ℕ)
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ)))
    (u : A) (hu : u * algebraMap (MvPolynomial (Fin (n + 2)) R) A f = 1) :
    k • (exactDifferentialSpan R A n).mkQ (eulerPoleForm R A u b (k + 1)) =
      (exactDifferentialSpan R A n).mkQ
        (eulerPoleForm R A u (numeratorDivergence R a) k) := by
  have hweight (i : Fin (n + 2)) :
      e (D R A (algebraMap (MvPolynomial (Fin (n + 2)) R) A (a i) * u ^ k)) =
        -((n + 1 : ℕ) : A) *
          (algebraMap (MvPolynomial (Fin (n + 2)) R) A (a i) * u ^ k) := by
    have h := euler_D_pole R A e he f (a i) d
      ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ)) (Koszul.homogeneous_int_of_nat hf)
      (ha i) u hu k
    have hdeg : ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ)) - (k : ℤ) * (d : ℤ) =
        -((n + 1 : ℕ) : ℤ) := by ring
    simpa only [hdeg, Int.cast_neg, Int.cast_natCast] using h
  have hi (i : Fin (n + 2)) := contracted_pole_reduction_class R A e
    (polynomialCoordinates R A) he i
    (algebraMap (MvPolynomial (Fin (n + 2)) R) A f) u
    (algebraMap (MvPolynomial (Fin (n + 2)) R) A (a i)) hu k (hweight i)
  simp only [wedgeAt_D_polynomial, map_smul, contraction_volumeForm R A e he,
    smul_smul] at hi
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hi i)
  simp only [← Finset.smul_sum, ← map_sum, ← Finset.sum_smul] at h
  have hleft : ∑ i, (algebraMap (MvPolynomial (Fin (n + 2)) R) A (a i) * u ^ (k + 1)) *
      algebraMap (MvPolynomial (Fin (n + 2)) R) A (pderiv i f) =
        algebraMap (MvPolynomial (Fin (n + 2)) R) A b * u ^ (k + 1) := by
    rw [← hsum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul]
    ring
  have hright : ∑ i, u ^ k * algebraMap (MvPolynomial (Fin (n + 2)) R) A (pderiv i (a i)) =
      algebraMap (MvPolynomial (Fin (n + 2)) R) A (numeratorDivergence R a) * u ^ k := by
    rw [numeratorDivergence, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  simpa only [hleft, hright, eulerPoleForm] using h

/-- The contracted identity in the actual localization away from f. -/
theorem euler_localized_pole_reduction
    (f b : MvPolynomial (Fin (n + 2)) R) [IsLocalization.Away f A]
    (d : ℕ) (hf : f.IsHomogeneous d)
    (a : Fin (n + 2) → MvPolynomial (Fin (n + 2)) R)
    (hsum : ∑ i, a i * pderiv i f = b) (k : ℕ)
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ))) :
    k • (exactDifferentialSpan R A n).mkQ
        (eulerPoleForm R A (IsLocalization.Away.invSelf (S := A) f) b (k + 1)) =
      (exactDifferentialSpan R A n).mkQ
        (eulerPoleForm R A (IsLocalization.Away.invSelf (S := A) f)
          (numeratorDivergence R a) k) :=
  euler_polynomial_pole_reduction R A (eulerFunctional R A f)
    (eulerFunctional_D_coordinate R A f) f b d hf a hsum k ha _
    (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf f)

/-- A fixed integral splitting yields the contracted pole-reduction identity
at the projective homogeneous numerator degree. -/
theorem euler_splitting_pole_reduction {d m : ℕ}
    (f : MvPolynomial (Fin (n + 2)) R) [IsLocalization.Away f A]
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun i => pderiv i f) (d - 1) (fun _ => hf.pderiv) m)
    (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ))
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d) :
    k • (exactDifferentialSpan R A n).mkQ
        (eulerPoleForm R A (IsLocalization.Away.invSelf (S := A) f) b.val (k + 1)) =
      (exactDifferentialSpan R A n).mkQ
        (eulerPoleForm R A (IsLocalization.Away.invSelf (S := A) f)
          (s.reductionOperator b) k) := by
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
    euler_localized_pole_reduction R A f b.val d hf
      (fun i => s.coefficient i b) (s.equation b) k ha

end Projective.DifferentialForms
