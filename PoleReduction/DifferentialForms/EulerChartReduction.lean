import PoleReduction.DifferentialForms.KaehlerFormMaps

/-! # Homogeneous reduction on affine projective charts

The identity is pulled back from the homogeneous localization to any algebra
where f is invertible, then specialized to a chart with x_i = 1. The exactness
quotient is still explicitly the span of wedges of exact differentials.
-/

noncomputable section
open scoped BigOperators
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable {n : ℕ} [Algebra (MvPolynomial (Fin (n + 2)) R) A]
  [IsScalarTower R (MvPolynomial (Fin (n + 2)) R) A]

/-- The homogeneous numerator identity remains valid after any algebraic specialization.
The target need not itself carry an Euler vector field. -/
theorem euler_pole_reduction_in_algebra
    (f b : MvPolynomial (Fin (n + 2)) R) (d : ℕ) (hf : f.IsHomogeneous d)
    (a : Fin (n + 2) → MvPolynomial (Fin (n + 2)) R)
    (hsum : ∑ i, a i * pderiv i f = b) (k : ℕ)
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ)))
    (u : A) (hu : u * algebraMap (MvPolynomial (Fin (n + 2)) R) A f = 1) :
    k • (exactDifferentialSpan R A n).mkQ (eulerPoleForm R A u b (k + 1)) =
      (exactDifferentialSpan R A n).mkQ
        (eulerPoleForm R A u (numeratorDivergence R a) k) := by
  let P := MvPolynomial (Fin (n + 2)) R
  let L := Localization.Away f
  have hunit : IsUnit (algebraMap P A f) := by
    refine ⟨⟨algebraMap P A f, u, ?_, hu⟩, rfl⟩
    rw [mul_comm]
    exact hu
  let g : L →ₐ[R] A := IsLocalization.Away.liftAlgHom f
    (show IsUnit ((IsScalarTower.toAlgHom R P A) f) from hunit)
  let : Algebra L A := g.toRingHom.toAlgebra
  have : IsScalarTower R L A := IsScalarTower.of_algebraMap_eq (fun r => (g.commutes r).symm)
  have : IsScalarTower P L A := IsScalarTower.of_algebraMap_eq (fun p =>
    (IsLocalization.Away.lift_eq (S := L) f hunit p).symm)
  have hinv : algebraMap L A (IsLocalization.Away.invSelf (S := L) f) = u := by
    have hmul : algebraMap L A (IsLocalization.Away.invSelf (S := L) f) *
        algebraMap P A f = 1 := by
      rw [IsScalarTower.algebraMap_apply P L A, ← map_mul, mul_comm,
        IsLocalization.Away.mul_invSelf, map_one]
    calc
      _ = algebraMap L A (IsLocalization.Away.invSelf (S := L) f) *
          (u * algebraMap P A f) := by rw [hu, mul_one]
      _ = (algebraMap L A (IsLocalization.Away.invSelf (S := L) f) *
          algebraMap P A f) * u := by ring
      _ = u := by rw [hmul, one_mul]
  have h := congrArg (exactQuotientMap R L A n)
    (euler_localized_pole_reduction R L f b d hf a hsum k ha)
  simpa only [map_nsmul, exactQuotientMap_mkQ, formMap_eulerPoleForm, hinv] using h

omit [IsScalarTower R (MvPolynomial (Fin (n + 2)) R) A] in
/-- Setting x_i = 1 gives the coordinate chart volume, with its orientation sign. -/
theorem eulerVolumeForm_of_coordinate_eq_one (i : Fin (n + 2))
    (hi : polynomialCoordinates R A i = 1) :
    eulerVolumeForm R A = (-1 : ℤ) ^ (i : ℕ) •
      exteriorPower.ιMulti A (n + 1)
        (fun j => D R A (i.removeNth (polynomialCoordinates R A) j)) := by
  rw [eulerVolumeForm, Finset.sum_eq_single i]
  · rw [hi, one_smul]
  · intro j _ hji
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hji.symm
    have hz : exteriorPower.ιMulti A (n + 1)
        (fun t => D R A (j.removeNth (polynomialCoordinates R A) t)) = 0 := by
      apply AlternatingMap.map_coord_zero _ l
      simp only [Fin.removeNth, hl, hi, Derivation.map_one_eq_zero]
    rw [hz, smul_zero, smul_zero]
  · simp

/-- The rational top form in the coordinates of the chart x_i = 1. -/
def chartPoleForm (i : Fin (n + 2)) (u : A)
    (b : MvPolynomial (Fin (n + 2)) R) (k : ℕ) : Forms R A (n + 1) :=
  (algebraMap (MvPolynomial (Fin (n + 2)) R) A b * u ^ k) •
    exteriorPower.ιMulti A (n + 1)
      (fun j => D R A (i.removeNth (polynomialCoordinates R A) j))

omit [IsScalarTower R (MvPolynomial (Fin (n + 2)) R) A] in
theorem eulerPoleForm_eq_chartPoleForm (i : Fin (n + 2))
    (hi : polynomialCoordinates R A i = 1) (u : A)
    (b : MvPolynomial (Fin (n + 2)) R) (k : ℕ) :
    eulerPoleForm R A u b k = (-1 : ℤ) ^ (i : ℕ) • chartPoleForm R A i u b k := by
  rw [eulerPoleForm, eulerVolumeForm_of_coordinate_eq_one R A i hi, chartPoleForm]
  exact smul_comm _ _ _

/-- Homogeneous pole reduction on an affine projective chart. -/
theorem chart_pole_reduction
    (f b : MvPolynomial (Fin (n + 2)) R) (d : ℕ) (hf : f.IsHomogeneous d)
    (a : Fin (n + 2) → MvPolynomial (Fin (n + 2)) R)
    (hsum : ∑ i, a i * pderiv i f = b) (k : ℕ)
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ)))
    (u : A) (hu : u * algebraMap (MvPolynomial (Fin (n + 2)) R) A f = 1)
    (i : Fin (n + 2)) (hi : polynomialCoordinates R A i = 1) :
    k • (exactDifferentialSpan R A n).mkQ (chartPoleForm R A i u b (k + 1)) =
      (exactDifferentialSpan R A n).mkQ
        (chartPoleForm R A i u (numeratorDivergence R a) k) := by
  have h := euler_pole_reduction_in_algebra R A f b d hf a hsum k ha u hu
  rw [eulerPoleForm_eq_chartPoleForm R A i hi,
    eulerPoleForm_eq_chartPoleForm R A i hi] at h
  have hsign : ((-1 : ℤ) ^ (i : ℕ)) * ((-1 : ℤ) ^ (i : ℕ)) = 1 := by
    rw [← pow_add]
    exact (show Even ((i : ℕ) + (i : ℕ)) from ⟨(i : ℕ), rfl⟩).neg_one_pow
  have h' := congrArg (fun z : ExactQuotient R A n => ((-1 : ℤ) ^ (i : ℕ)) • z) h
  simpa only [map_zsmul, smul_comm k ((-1 : ℤ) ^ (i : ℕ)), smul_smul,
    hsign, one_smul] using h'

end Projective.DifferentialForms
