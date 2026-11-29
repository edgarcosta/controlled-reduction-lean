import PoleReduction.DifferentialForms.LaurentEvaluation
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-! # Actual logarithmic derivatives of stored Laurent coefficients -/

noncomputable section
open scoped BigOperators

namespace CHK

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The logarithmic derivative rule for any signed power of a unit, over any base ring. -/
theorem deriv_unit_zpow (δ : Derivation R A A) (u : Aˣ) (c : A)
    (hu : δ (u : A) = c * (u : A)) (z : ℤ) :
    δ ((u ^ z : Aˣ) : A) = (z : A) * c * ((u ^ z : Aˣ) : A) := by
  have hinv : δ ((u⁻¹ : Aˣ) : A) = -c * ((u⁻¹ : Aˣ) : A) := by
    have h := δ.leibniz_of_mul_eq_one (show ((u⁻¹ : Aˣ) : A) * (u : A) = 1 by simp)
    rw [hu, smul_eq_mul] at h
    calc
      _ = -(c * ((u⁻¹ : Aˣ) : A) * (((u⁻¹ : Aˣ) : A) * (u : A))) := by
        rw [h]
        ring
      _ = _ := by simp
  induction z using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add, zpow_one, Units.val_mul, δ.leibniz, hu, ih]
    simp only [Int.cast_add, Int.cast_one, smul_eq_mul]
    ring
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, δ.leibniz, hinv, ih]
    simp only [Int.cast_add, Int.cast_neg, Int.cast_one, smul_eq_mul]
    ring

/-- Products of derivation eigenvectors have the sum of their logarithmic derivatives. -/
theorem deriv_prod_eigen {ι : Type*} (δ : Derivation R A A) (s : Finset ι)
    (a c : ι → A) (h : ∀ j ∈ s, δ (a j) = c j * a j) :
    δ (∏ j ∈ s, a j) = (∑ j ∈ s, c j) * ∏ j ∈ s, a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, δ.leibniz,
      h j (Finset.mem_insert_self _ _), ih (fun l hl => h l (Finset.mem_insert_of_mem hl))]
    simp only [smul_eq_mul]
    ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every actual logarithmic coordinate derivation differentiates the evaluated monomial correctly. -/
theorem deriv_monomial (δ : Derivation R A A) (x : ι → Aˣ) (i : ι)
    (hx : ∀ j, δ (x j : A) = if j = i then (x j : A) else 0) (v : ι → ℤ) :
    δ (monomial A x v) = (v i : A) * monomial A x v := by
  classical
  rw [monomial_eq_prod]
  have he (j : ι) : δ ((x j ^ v j : Aˣ) : A) =
      (if j = i then (v j : A) else 0) * ((x j ^ v j : Aˣ) : A) := by
    by_cases hji : j = i
    · simpa [hji] using deriv_unit_zpow δ (x j) 1 (by simpa [hji] using hx j) (v j)
    · simpa [hji] using deriv_unit_zpow δ (x j) 0 (by simpa [hji] using hx j) (v j)
  rw [deriv_prod_eigen δ Finset.univ (fun j => ((x j ^ v j : Aˣ) : A))
    (fun j => if j = i then (v j : A) else 0) (fun j _ => he j)]
  simp

/-- The stored exponent weights are the coefficients of actual logarithmic derivatives. -/
theorem eval_weighted (δ : Derivation R A A) (x : ι → Aˣ) (i : ι)
    (hx : ∀ j, δ (x j : A) = if j = i then (x j : A) else 0)
    (w : ι → ℤ) (g : (ι → ℤ) →₀ R) :
    eval R A x (CHKToricRow.weighted i w g) =
      δ (eval R A x g) + (w i : A) * eval R A x g := by
  classical
  rw [eval, CHKToricRow.weighted, Finsupp.linearCombination_onFinset]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [Derivation.map_smul, deriv_monomial δ x i hx]
  simp only [Algebra.smul_def, map_mul, map_add, map_intCast, Int.cast_add]
  ring

/-- The monomial shift in the geometric primitive gives precisely the stored weighted row. -/
theorem deriv_monomial_mul_eval (δ : Derivation R A A) (x : ι → Aˣ) (i : ι)
    (hx : ∀ j, δ (x j : A) = if j = i then (x j : A) else 0)
    (w : ι → ℤ) (g : (ι → ℤ) →₀ R) :
    δ (monomial A x w * eval R A x g) =
      monomial A x w * eval R A x (CHKToricRow.weighted i w g) := by
  rw [δ.leibniz, deriv_monomial δ x i hx, eval_weighted δ x i hx]
  simp only [smul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- A single signed monomial receives exactly its stored shifted exponent weight. -/
theorem weighted_single (i : ι) (w v : ι → ℤ) (c : R) :
    CHKToricRow.weighted i w (Finsupp.single v c) =
      Finsupp.single v (((v i + w i : ℤ) : R) * c) := by
  classical
  ext u
  by_cases huv : u = v
  · subst u
    simp [CHKToricRow.weighted]
  · simp [CHKToricRow.weighted, huv]

/-- The actual evaluation of the stored CHK numerator is its geometric logarithmic formula. -/
theorem eval_numerator (δ : ι → Derivation R A A) (x : ι → Aˣ)
    (hx : ∀ i j, δ i (x j : A) = if j = i then (x j : A) else 0)
    {s t : Finset (ι → ℤ)} (k : R) (w ν : ι → ℤ)
    (fits : ∀ v ∈ s, v + ν ∈ t)
    (A₀ : (t → R) →ₗ[R] (s → R)) (As : ι → (t → R) →ₗ[R] (s → R))
    (g : s → R) :
    eval R A x (numerator k w ν fits A₀ As g) =
      algebraMap R A k * eval R A x (laurent (component ν fits A₀ g)) +
        ∑ i, (δ i (eval R A x (laurent (component ν fits (As i) g))) +
          (w i : A) * eval R A x (laurent (component ν fits (As i) g))) := by
  rw [numerator, map_add, map_smul, map_sum, Algebra.smul_def]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact eval_weighted (δ i) x i (hx i) w _

end CHK
