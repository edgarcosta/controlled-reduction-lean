import PoleReduction.DifferentialForms.LaurentEvaluation
import PoleReduction.Toric.WittPrecision

/-! # The divided Laurent numerator and its exact coefficient errors

This is the actual Laurent representative used in the geometric pole formula.
Its coefficient is exactly the stored row divided once by the pole index.
The precision statement concerns this representative, before passage to de Rham
cohomology; it does not assert a valuation on a quotient cohomology class.
-/

noncomputable section
open scoped BigOperators

namespace CHK

variable {ι : Type*} [Fintype ι]
variable (R K : Type*) [CommRing R] [Field K] [Algebra R K]

/-- Coefficient extension for the finite Laurent arrays, as an R-linear map. -/
def laurentCoefficientMap : ((ι → ℤ) →₀ R) →ₗ[R] ((ι → ℤ) →₀ K) :=
  Finsupp.mapRange.linearMap (Algebra.linearMap R K)

omit [Fintype ι] in
@[simp] theorem laurentCoefficientMap_apply (g : (ι → ℤ) →₀ R) (v : ι → ℤ) :
    laurentCoefficientMap R K g v = algebraMap R K (g v) := rfl

omit [Fintype ι] in
@[simp] theorem laurentCoefficientMap_single (v : ι → ℤ) (c : R) :
    laurentCoefficientMap R K (Finsupp.single v c) = Finsupp.single v (algebraMap R K c) := by
  classical
  ext u
  by_cases h : v = u <;> simp [h]

/-- Extending the Laurent coefficients does not change their value in a coefficient algebra. -/
theorem eval_laurentCoefficientMap (A : Type*) [CommRing A]
    [Algebra K A] [Algebra R A] [IsScalarTower R K A]
    (x : ι → Aˣ) (g : (ι → ℤ) →₀ R) :
    eval K A x (laurentCoefficientMap R K g) = eval R A x g := by
  have h : ((eval K A x).restrictScalars R).comp (laurentCoefficientMap R K) =
      eval R A x := by
    apply Finsupp.lhom_ext
    intro v c
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      laurentCoefficientMap_single, eval_single]
    simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply R K A]
  exact LinearMap.congr_fun h g

variable {s t : Finset (ι → ℤ)}
  (k : ℕ) (w ν : ι → ℤ) (fits : ∀ v ∈ s, v + ν ∈ t)
  (A₀ : (t → R) →ₗ[R] (s → R))
  (As : ι → (t → R) →ₗ[R] (s → R))

/-- The stored integral numerator, extended to K and divided exactly once by k. -/
def dividedNumerator (g : s → R) : (ι → ℤ) →₀ K :=
  (k : K)⁻¹ • laurentCoefficientMap R K (numerator (k : R) w ν fits A₀ As g)

/-- The coefficient of the actual divided representative is the corresponding stored row / k. -/
theorem dividedNumerator_coeff (g : s → R) (v : s) :
    dividedNumerator R K k w ν fits A₀ As g v =
      algebraMap R K (storedRow (k : R) w ν fits A₀ As v g) / (k : K) := by
  simp only [dividedNumerator, Finsupp.smul_apply, laurentCoefficientMap_apply,
    smul_eq_mul, div_eq_mul_inv]
  exact mul_comm _ _

/-- Evaluation of the divided representative gives the same single scalar division in forms. -/
theorem eval_dividedNumerator (A : Type*) [CommRing A]
    [Algebra K A] [Algebra R A] [IsScalarTower R K A]
    (x : ι → Aˣ) (g : s → R) :
    eval K A x (dividedNumerator R K k w ν fits A₀ As g) =
      (k : K)⁻¹ • eval R A x (numerator (k : R) w ν fits A₀ As g) := by
  rw [dividedNumerator, map_smul, eval_laurentCoefficientMap]

end CHK

namespace CHKWitt

variable (p a : ℕ) [Fact p.Prime]
variable {ι : Type*} [Fintype ι] {s t : Finset (ι → ℤ)}
  (k : ℕ) (w ν : ι → ℤ) (fits : ∀ v ∈ s, v + ν ∈ t)
  (A₀ : (t → R p a) →ₗ[R p a] (s → R p a))
  (As : ι → (t → R p a) →ₗ[R p a] (s → R p a)) (v : s)

/-- Perturbing any starting input gives exactly the stored-row error set of the divided form. -/
theorem dividedNumerator_errors (N : ℕ) (g : s → R p a) :
    (Set.range fun e : s → R p a =>
      CHK.dividedNumerator (R p a) (K p a) k w ν fits A₀ As (g + (p : R p a) ^ N • e) v -
        CHK.dividedNumerator (R p a) (K p a) k w ν fits A₀ As g v) =
      CHK.storedErrors (K := K p a) (p : R p a)
        (CHK.storedRow (k : R p a) w ν fits A₀ As v) (k : R p a) N := by
  simpa only [CHK.dividedNumerator_coeff, map_natCast] using
    CHK.perturbation_range (K := K p a) (p : R p a)
      (CHK.storedRow (k : R p a) w ν fits A₀ As v) (k : R p a) N g

/-- Exact attained precision for coefficients of the actual divided Laurent representative. -/
theorem dividedNumerator_exact_all (hk : k ≠ 0)
    (hm : ∃ z, CHK.entry (CHK.storedRow (k : R p a) w ν fits A₀ As v) z ≠ 0) :
    ∃ b : ℕ, CHK.multMin (k : R p a) (CHK.shifts w v) ≤ b ∧
      (∀ z, (b : ℕ∞) ≤ IsDiscreteValuationRing.addVal (R p a)
        (CHK.entry (CHK.storedRow (k : R p a) w ν fits A₀ As v) z)) ∧
      (∃ z, IsDiscreteValuationRing.addVal (R p a)
        (CHK.entry (CHK.storedRow (k : R p a) w ν fits A₀ As v) z) = b) ∧
      ∀ (N : ℕ) (g : s → R p a),
        (Set.range fun e : s → R p a =>
          CHK.dividedNumerator (R p a) (K p a) k w ν fits A₀ As
            (g + (p : R p a) ^ N • e) v -
          CHK.dividedNumerator (R p a) (K p a) k w ν fits A₀ As g v) =
        CHK.fractionalPower (p : R p a) ((N : ℤ) + b - padicValNat p k) := by
  obtain ⟨b, hb, hmin, hatt, he⟩ := storedRow_exact_all p a k w ν fits A₀ As v hk hm
  refine ⟨b, hb, hmin, hatt, fun N g => ?_⟩
  rw [dividedNumerator_errors, he]

/-- A zero stored row gives no error in the corresponding coefficient of the pole numerator. -/
theorem dividedNumerator_zero_errors
    (hz : ∀ z, CHK.entry (CHK.storedRow (k : R p a) w ν fits A₀ As v) z = 0)
    (N : ℕ) (g : s → R p a) :
    (Set.range fun e : s → R p a =>
      CHK.dividedNumerator (R p a) (K p a) k w ν fits A₀ As (g + (p : R p a) ^ N • e) v -
        CHK.dividedNumerator (R p a) (K p a) k w ν fits A₀ As g v) = {0} := by
  rw [dividedNumerator_errors]
  exact storedRow_zero p a k w ν fits A₀ As v N hz

end CHKWitt
