import PoleReduction.DifferentialForms.LocalizedDeRhamComplex
import PoleReduction.DifferentialForms.ExteriorContraction
import PoleReduction.DifferentialForms.PolynomialPoleReduction

/-! # Logarithmic pole reduction in an actual localized de Rham complex

The coordinate variables are units. The logarithmic volume and its explicit
slot primitives are constructed in the actual exterior powers of Kaehler
differentials. All identities retain the integer pole factor.
-/

noncomputable section
open scoped BigOperators
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] {n : ℕ}
  [Algebra (MvPolynomial (Fin (n + 1)) R) A]
  [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A]
  (F : MvPolynomial (Fin (n + 1)) R) [IsLocalization.Away F A]

/-- The ordinary primitive whose derivative replaces the indicated coordinate slot. -/
def coordinateSlotPrimitive (i : Fin (n + 1)) (a : A) : Forms R A n :=
  (-1 : ℤ) ^ (i : ℕ) •
    (a • exteriorPower.ιMulti A n
      (fun j => D R A (polynomialCoordinates R A (i.succAbove j))))

theorem exteriorDerivative_coordinateSlotPrimitive (i : Fin (n + 1)) (a : A) :
    exteriorDerivative R A F n (coordinateSlotPrimitive R A i a) =
      wedgeAt R A (polynomialCoordinates R A) i (D R A a) := by
  rw [coordinateSlotPrimitive, map_zsmul, exteriorDerivative_smul_exact_wedge,
    wedgeAt_eq_cons]
  rfl

/-- The ordinary coordinate slot selects the corresponding localized partial. -/
theorem wedgeAt_D_localized (i : Fin (n + 1)) (a : A) :
    wedgeAt R A (polynomialCoordinates R A) i (D R A a) =
      localizedPartial R A F i a • volumeForm R A := by
  rw [D_eq_sum_localizedPartial R A F a, map_sum]
  simp only [map_smul, localizedCoordinateBasis_apply]
  rw [Finset.sum_eq_single i]
  · rw [wedgeAt_coordinate_same]
  · intro j _ hji
    rw [wedgeAt_coordinate_ne R A i j hji, smul_zero]
  · simp

/-- Euler differentiation x_i*d/dx_i on the actual localization. -/
def logarithmicPartial (i : Fin (n + 1)) : Derivation R A A :=
  polynomialCoordinates R A i • localizedPartial R A F i

theorem logarithmicPartial_apply (i : Fin (n + 1)) (a : A) :
    logarithmicPartial R A F i a =
      polynomialCoordinates R A i * localizedPartial R A F i a := rfl

theorem logarithmicPartial_coordinate (i j : Fin (n + 1)) :
    logarithmicPartial R A F i (polynomialCoordinates R A j) =
      if i = j then polynomialCoordinates R A j else 0 := by
  simp only [logarithmicPartial_apply, polynomialCoordinates, localizedPartial_coordinate]
  split_ifs with h
  · subst j; simp
  · simp

variable (x : Fin (n + 1) → Aˣ)
  (hx : ∀ i, (x i : A) = polynomialCoordinates R A i)

/-- The reciprocal coordinate product multiplying dx_0 ... dx_n. -/
def logarithmicVolumeCoefficient : A := ∏ i, (((x i)⁻¹ : Aˣ) : A)

/-- The actual logarithmic top form dlog(x_0) ... dlog(x_n). -/
def logarithmicVolumeForm : Forms R A (n + 1) :=
  logarithmicVolumeCoefficient A x • volumeForm R A

omit [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A] in
include hx in
theorem logarithmicVolumeForm_eq_wedge :
    logarithmicVolumeForm R A x = exteriorPower.ιMulti A (n + 1)
      (fun i => (((x i)⁻¹ : Aˣ) : A) • D R A (x i : A)) := by
  rw [AlternatingMap.map_smul_univ]
  simp only [hx, logarithmicVolumeForm, logarithmicVolumeCoefficient, volumeForm]

/-- The coordinate product with the i-th reciprocal omitted. -/
def logarithmicSlotCoefficient (i : Fin (n + 1)) : A :=
  ∏ j ∈ Finset.univ.erase i, (((x j)⁻¹ : Aˣ) : A)

/-- A logarithmic slot with arbitrary coefficient, in actual relative forms. -/
def logarithmicSlotPrimitive (i : Fin (n + 1)) (a : A) : Forms R A n :=
  coordinateSlotPrimitive R A i (a * logarithmicSlotCoefficient A x i)

theorem logarithmicSlotCoefficient_eq (i : Fin (n + 1)) :
    logarithmicSlotCoefficient A x i = (x i : A) * logarithmicVolumeCoefficient A x := by
  have hp := Finset.mul_prod_erase (Finset.univ : Finset (Fin (n + 1)))
    (fun j => (((x j)⁻¹ : Aˣ) : A)) (Finset.mem_univ i)
  change _ = (x i : A) * ∏ j, (((x j)⁻¹ : Aˣ) : A)
  rw [← hp, ← mul_assoc, Units.mul_inv, one_mul]
  rfl

private theorem derivation_prod_zero {ι : Type*} (d : Derivation R A A)
    (s : Finset ι) (a : ι → A) (h : ∀ i ∈ s, d (a i) = 0) :
    d (∏ i ∈ s, a i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Derivation.leibniz,
      h i (Finset.mem_insert_self _ _), ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]
    simp

include hx in
theorem localizedPartial_logarithmicSlotCoefficient (i : Fin (n + 1)) :
    localizedPartial R A F i (logarithmicSlotCoefficient A x i) = 0 := by
  apply derivation_prod_zero
  intro j hj
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  rw [(localizedPartial R A F i).leibniz_of_mul_eq_one (Units.inv_mul (x j)), hx]
  simp [polynomialCoordinates, localizedPartial_coordinate, Ne.symm hji]

include hx in
theorem exteriorDerivative_logarithmicSlotPrimitive (i : Fin (n + 1)) (a : A) :
    exteriorDerivative R A F n (logarithmicSlotPrimitive R A x i a) =
      logarithmicPartial R A F i a • logarithmicVolumeForm R A x := by
  rw [logarithmicSlotPrimitive, exteriorDerivative_coordinateSlotPrimitive,
    wedgeAt_D_localized R A F, Derivation.leibniz,
    localizedPartial_logarithmicSlotCoefficient R A F x hx, smul_zero, zero_add,
    logarithmicSlotCoefficient_eq, logarithmicVolumeForm, logarithmicPartial_apply, ← hx i,
    smul_smul]
  change (((x i : A) * logarithmicVolumeCoefficient A x) * localizedPartial R A F i a) • _ = _
  congr 1
  ring

/-- The quotient rule for an arbitrary actual derivation, retaining the pole factor. -/
theorem derivation_pole (δ : Derivation R A A) (f u a : A)
    (hu : u * f = 1) (k : ℕ) :
    δ (a * u ^ k) = u ^ k * δ a - ((k : A) * a * u ^ (k + 1)) * δ f := by
  simpa only [map_sub, map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    using congrArg δ.liftKaehlerDifferential (D_pole R A f u a hu k)

/-- A pole form expressed in the actual logarithmic volume form. -/
def logarithmicPoleForm (u a : A) (k : ℕ) : Forms R A (n + 1) :=
  (a * u ^ k) • logarithmicVolumeForm R A x

/-- The geometric numerator for a fixed decomposition and a logarithmic monomial weight. -/
def logarithmicControlledNumerator (k : ℕ) (w : Fin (n + 1) → A)
    (a₀ : A) (a : Fin (n + 1) → A) : A :=
  (k : A) * a₀ + ∑ i, (logarithmicPartial R A F i (a i) + w i * a i)

/-- An explicit primitive for the controlled numerator identity. -/
def logarithmicReductionPrimitive (u z : A) (a : Fin (n + 1) → A) (k : ℕ) :
    Forms R A n :=
  -∑ i, logarithmicSlotPrimitive R A x i ((z * a i) * u ^ k)

include hx in
/-- A genuine numerator decomposition gives an exact difference of actual pole forms. -/
theorem logarithmicReductionPrimitive_derivative
    (f u p a₀ z : A) (a w : Fin (n + 1) → A)
    (hu : u * f = 1)
    (hsum : a₀ * f + ∑ i, a i * logarithmicPartial R A F i f = p)
    (hz : ∀ i, logarithmicPartial R A F i z = w i * z) (k : ℕ) :
    exteriorDerivative R A F n (logarithmicReductionPrimitive R A x u z a k) =
      k • logarithmicPoleForm R A x u (z * p) (k + 1) -
        logarithmicPoleForm R A x u
          (z * logarithmicControlledNumerator R A F k w a₀ a) k := by
  have hi (i : Fin (n + 1)) :
      logarithmicPartial R A F i ((z * a i) * u ^ k) =
        z * u ^ k * (logarithmicPartial R A F i (a i) + w i * a i) -
          (k : A) * z * u ^ (k + 1) * (a i * logarithmicPartial R A F i f) := by
    rw [derivation_pole R A _ f u (z * a i) hu k, Derivation.leibniz, hz]
    simp only [smul_eq_mul]
    ring
  have hsumD : (∑ i, logarithmicPartial R A F i ((z * a i) * u ^ k)) =
      z * u ^ k * ∑ i, (logarithmicPartial R A F i (a i) + w i * a i) -
        (k : A) * z * u ^ (k + 1) * ∑ i, a i * logarithmicPartial R A F i f := by
    simp only [hi, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hfu : f * u ^ (k + 1) = u ^ k := by
    calc
      _ = u ^ k * (u * f) := by rw [pow_succ]; ring
      _ = _ := by rw [hu, mul_one]
  have hc : (k : A) * (z * p * u ^ (k + 1)) -
        (z * logarithmicControlledNumerator R A F k w a₀ a) * u ^ k =
      -(∑ i, logarithmicPartial R A F i ((z * a i) * u ^ k)) := by
    rw [hsumD, ← hsum, logarithmicControlledNumerator]
    calc
      _ = ((k : A) * z * a₀) * (f * u ^ (k + 1) - u ^ k) -
          (z * u ^ k * ∑ i, (logarithmicPartial R A F i (a i) + w i * a i) -
            (k : A) * z * u ^ (k + 1) * ∑ i, a i * logarithmicPartial R A F i f) := by ring
      _ = _ := by rw [hfu, sub_self, mul_zero, zero_sub]
  rw [logarithmicReductionPrimitive, map_neg, map_sum]
  simp only [exteriorDerivative_logarithmicSlotPrimitive R A F x hx,
    ← Finset.sum_smul, ← neg_smul, ← hc, logarithmicPoleForm,
    ← Nat.cast_smul_eq_nsmul A, smul_smul, sub_smul]

include hx in
/-- The same stored-operator formula holds in actual top de Rham cohomology. -/
theorem logarithmic_pole_reduction
    (f u p a₀ z : A) (a w : Fin (n + 1) → A)
    (hu : u * f = 1)
    (hsum : a₀ * f + ∑ i, a i * logarithmicPartial R A F i f = p)
    (hz : ∀ i, logarithmicPartial R A F i z = w i * z) (k : ℕ) :
    k • topDeRhamClass R A F n (by simp)
        (logarithmicPoleForm R A x u (z * p) (k + 1)) =
      topDeRhamClass R A F n (by simp)
        (logarithmicPoleForm R A x u
          (z * logarithmicControlledNumerator R A F k w a₀ a) k) := by
  calc
    _ = topDeRhamClass R A F n (by simp)
        (k • logarithmicPoleForm R A x u (z * p) (k + 1)) :=
      (map_nsmul (topDeRhamClass R A F n (by simp)) k _).symm
    _ = _ := (topDeRhamClass_eq_iff R A F n (by simp) _ _).mpr (by
      rw [← range_exteriorDerivative R A F n]
      exact ⟨logarithmicReductionPrimitive R A x u z a k,
        logarithmicReductionPrimitive_derivative R A F x hx f u p a₀ z a w hu hsum hz k⟩)

include hx in
/-- Division by the pole factor is made only when an inverse in the base ring is supplied. -/
theorem logarithmic_pole_reduction_divided
    (f u p a₀ z : A) (a w : Fin (n + 1) → A)
    (hu : u * f = 1)
    (hsum : a₀ * f + ∑ i, a i * logarithmicPartial R A F i f = p)
    (hz : ∀ i, logarithmicPartial R A F i z = w i * z)
    (k : ℕ) (c : R) (hc : c * (k : R) = 1) :
    topDeRhamClass R A F n (by simp)
        (logarithmicPoleForm R A x u (z * p) (k + 1)) =
      c • topDeRhamClass R A F n (by simp)
        (logarithmicPoleForm R A x u
          (z * logarithmicControlledNumerator R A F k w a₀ a) k) := by
  have h := congrArg (fun v => c • v)
    (logarithmic_pole_reduction R A F x hx f u p a₀ z a w hu hsum hz k)
  simpa only [← Nat.cast_smul_eq_nsmul R, smul_smul, hc, one_smul] using h

end Projective.DifferentialForms
