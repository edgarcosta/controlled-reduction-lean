import PoleReduction.DifferentialForms.KoszulHomology
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Homogeneous Koszul primitives

Polynomial degrees are integers, so a negative degree denotes the zero part.
Projecting an arbitrary Koszul primitive gives one of the required coefficient
degree. This is the graded exactness used in homogeneous syzygy reduction.
-/

noncomputable section
open MvPolynomial

namespace Projective.Koszul

variable {R σ : Type*} [CommRing R]

theorem weight_one_int (m : σ →₀ ℕ) :
    Finsupp.weight (1 : σ → ℤ) m = (m.degree : ℤ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply]

theorem homogeneous_int_of_nat {f : MvPolynomial σ R} {d : ℕ}
    (h : f.IsHomogeneous d) : f.IsWeightedHomogeneous (1 : σ → ℤ) (d : ℤ) := by
  intro m hm
  rw [weight_one_int]
  have hdeg : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact h hm
  exact congrArg (Nat.cast : ℕ → ℤ) hdeg

/-- Taking a component commutes with multiplication by a homogeneous polynomial,
with the degree shifted by its homogeneous degree. -/
theorem weighted_component_mul {w : σ → ℤ} {d : ℤ} {f : MvPolynomial σ R}
    (hf : f.IsWeightedHomogeneous w d) (g : MvPolynomial σ R) (q : ℤ) :
    weightedHomogeneousComponent w (q + d) (f * g) =
      f * weightedHomogeneousComponent w q g := by
  classical
  ext m
  rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  by_cases hm : Finsupp.weight w m = q + d
  · rw [ite_eq_left hm]
    apply Finset.sum_congr rfl
    intro ab hab
    rw [coeff_weightedHomogeneousComponent]
    by_cases ha : f.coeff ab.1 = 0
    · simp [ha]
    · have had := hf ha
      have hab' := congrArg (Finsupp.weight w) (Finset.mem_antidiagonal.mp hab)
      rw [map_add] at hab'
      have hb : Finsupp.weight w ab.2 = q := by omega
      rw [ite_eq_left hb]
  · rw [ite_eq_right hm]
    symm
    apply Finset.sum_eq_zero
    intro ab hab
    rw [coeff_weightedHomogeneousComponent]
    by_cases ha : f.coeff ab.1 = 0
    · simp [ha]
    · have had := hf ha
      have hab' := congrArg (Finsupp.weight w) (Finset.mem_antidiagonal.mp hab)
      rw [map_add] at hab'
      have hb : Finsupp.weight w ab.2 ≠ q := by omega
      simp [hb]

abbrev polynomialModule (R σ : Type*) [CommRing R] : ModuleCat (MvPolynomial σ R) :=
  ModuleCat.of _ (MvPolynomial σ R)

/-- Project every coefficient to a specified integer polynomial degree. -/
def projectCoefficients : (n : ℕ) → ℤ →
    term (polynomialModule R σ) n → term (polynomialModule R σ) n
  | 0, q, z => weightedHomogeneousComponent (1 : σ → ℤ) q z
  | n + 1, q, z => (projectCoefficients n q z.1, projectCoefficients n q z.2)

/-- All coefficients have the same specified integer polynomial degree. -/
def coefficientsHomogeneous : (n : ℕ) → ℤ → term (polynomialModule R σ) n → Prop
  | 0, q, z => z.IsWeightedHomogeneous (1 : σ → ℤ) q
  | n + 1, q, z => coefficientsHomogeneous n q z.1 ∧ coefficientsHomogeneous n q z.2

@[simp]
theorem projectCoefficients_zero (n : ℕ) (q : ℤ) :
    projectCoefficients (R := R) (σ := σ) n q 0 = 0 := by
  induction n with
  | zero => exact map_zero _
  | succ n ih => exact Prod.ext ih ih

theorem projectCoefficients_add (n : ℕ) (q : ℤ)
    (z z' : term (polynomialModule R σ) n) :
    projectCoefficients n q (z + z') =
      projectCoefficients n q z + projectCoefficients n q z' := by
  induction n with
  | zero => exact map_add _ _ _
  | succ n ih => exact Prod.ext (ih z.1 z'.1) (ih z.2 z'.2)

theorem projectCoefficients_neg (n : ℕ) (q : ℤ) (z : term (polynomialModule R σ) n) :
    projectCoefficients n q (-z) = -projectCoefficients n q z := by
  induction n with
  | zero => exact map_neg _ _
  | succ n ih => exact Prod.ext (ih z.1) (ih z.2)

theorem projectCoefficients_smul (n : ℕ) (q d : ℤ) (f : MvPolynomial σ R)
    (hf : f.IsWeightedHomogeneous (1 : σ → ℤ) d)
    (z : term (polynomialModule R σ) n) :
    projectCoefficients n (q + d) (f • z) = f • projectCoefficients n q z := by
  induction n with
  | zero => exact weighted_component_mul hf z q
  | succ n ih => exact Prod.ext (ih z.1) (ih z.2)

theorem projectCoefficients_homogeneous (n : ℕ) (q : ℤ)
    (z : term (polynomialModule R σ) n) :
    coefficientsHomogeneous n q (projectCoefficients n q z) := by
  induction n with
  | zero => exact weightedHomogeneousComponent_isWeightedHomogeneous q z
  | succ n ih => exact ⟨ih z.1, ih z.2⟩

theorem projectCoefficients_eq_self (n : ℕ) (q : ℤ)
    (z : term (polynomialModule R σ) n) (hz : coefficientsHomogeneous n q z) :
    projectCoefficients n q z = z := by
  induction n with
  | zero => exact hz.weightedHomogeneousComponent_same
  | succ n ih => exact Prod.ext (ih z.1 hz.1) (ih z.2 hz.2)

theorem projectCoefficients_mem (n : ℕ) (q k : ℤ)
    (z : term (polynomialModule R σ) n) (hz : z ∈ degree (polynomialModule R σ) n k) :
    projectCoefficients n q z ∈ degree (polynomialModule R σ) n k := by
  induction n generalizing k with
  | zero =>
    by_cases hk : k = 0
    · subst k; exact Submodule.mem_top
    · have hz0 : z = 0 := by simpa [degree, hk] using hz
      rw [hz0, projectCoefficients_zero]
      exact Submodule.zero_mem _
  | succ n ih => exact ⟨ih k z.1 hz.1, ih (k - 1) z.2 hz.2⟩

/-- The Koszul differential increases coefficient degree by d. -/
theorem projectCoefficients_differential (xs : List (MvPolynomial σ R)) (d : ℤ)
    (hxs : ∀ f ∈ xs, f.IsWeightedHomogeneous (1 : σ → ℤ) d) (q : ℤ)
    (z : term (polynomialModule R σ) xs.length) :
    projectCoefficients xs.length (q + d) (differential (polynomialModule R σ) xs z) =
      differential (polynomialModule R σ) xs (projectCoefficients xs.length q z) := by
  induction xs with
  | nil => exact projectCoefficients_zero 0 (q + d)
  | cons f xs ih =>
    have hf := hxs f (by simp)
    have htail : ∀ g ∈ xs, g.IsWeightedHomogeneous (1 : σ → ℤ) d :=
      fun g hg => hxs g (by simp [hg])
    change (projectCoefficients xs.length (q + d)
      (differential (polynomialModule R σ) xs z.1 + f • z.2),
      projectCoefficients xs.length (q + d) (-differential (polynomialModule R σ) xs z.2)) =
      (differential (polynomialModule R σ) xs (projectCoefficients xs.length q z.1) +
        f • projectCoefficients xs.length q z.2,
        -differential (polynomialModule R σ) xs (projectCoefficients xs.length q z.2))
    rw [projectCoefficients_add, projectCoefficients_smul _ _ _ _ hf,
      projectCoefficients_neg, ih htail, ih htail]

theorem coefficientsHomogeneous_eq_zero_of_neg (n : ℕ) (q : ℤ) (hq : q < 0)
    (z : term (polynomialModule R σ) n) (hz : coefficientsHomogeneous n q z) : z = 0 := by
  induction n with
  | zero =>
    apply MvPolynomial.ext
    intro m
    change (z : MvPolynomial σ R).coeff m = 0
    by_contra hm
    have hcoeff : (z : MvPolynomial σ R).coeff m ≠ 0 := hm
    have hdeg := hz hcoeff
    rw [weight_one_int] at hdeg
    omega
  | succ n ih => exact Prod.ext (ih z.1 hz.1) (ih z.2 hz.2)

/-- Graded exactness: a homogeneous cycle has a primitive whose coefficient
degree is lower by the common degree of the Koszul generators. -/
theorem homogeneous_primitive_of_regular_in_ideal
    (xs us : List (MvPolynomial σ R))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ R) us)
    (hmem : ∀ u ∈ us, u ∈ Ideal.ofList xs)
    (d : ℤ) (hxs : ∀ f ∈ xs, f.IsWeightedHomogeneous (1 : σ → ℤ) d)
    (k q : ℤ) (hk : (xs.length : ℤ) - (us.length : ℤ) < k)
    (z : term (polynomialModule R σ) xs.length)
    (hz : z ∈ degree (polynomialModule R σ) xs.length k)
    (hhom : coefficientsHomogeneous xs.length q z)
    (hcycle : differential (polynomialModule R σ) xs z = 0) :
    ∃ y : term (polynomialModule R σ) xs.length,
      y ∈ degree (polynomialModule R σ) xs.length (k + 1) ∧
      coefficientsHomogeneous xs.length (q - d) y ∧
      differential (polynomialModule R σ) xs y = z := by
  obtain ⟨y, hy, hdy⟩ := exact_above_of_regular_in_ideal (polynomialModule R σ)
    xs us hreg hmem k hk z hz hcycle
  refine ⟨projectCoefficients xs.length (q - d) y,
    projectCoefficients_mem xs.length (q - d) (k + 1) y hy,
    projectCoefficients_homogeneous xs.length (q - d) y, ?_⟩
  rw [← projectCoefficients_differential xs d hxs, hdy, sub_add_cancel,
    projectCoefficients_eq_self xs.length q z hhom]

/-- Homogeneous exactness under the coordinate-power criterion. -/
theorem homogeneous_primitive_of_coordinate_powers {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) R)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d)
    (k q : ℤ) (hk : 0 < k)
    (z : term (polynomialModule R (Fin n)) (List.ofFn g).length)
    (hz : z ∈ degree (polynomialModule R (Fin n)) (List.ofFn g).length k)
    (hhom : coefficientsHomogeneous (List.ofFn g).length q z)
    (hcycle : differential (polynomialModule R (Fin n)) (List.ofFn g) z = 0) :
    ∃ y : term (polynomialModule R (Fin n)) (List.ofFn g).length,
      y ∈ degree (polynomialModule R (Fin n)) (List.ofFn g).length (k + 1) ∧
      coefficientsHomogeneous (List.ofFn g).length (q - (d : ℤ)) y ∧
      differential (polynomialModule R (Fin n)) (List.ofFn g) y = z := by
  classical
  choose e he using hpowers
  apply homogeneous_primitive_of_regular_in_ideal (List.ofFn g)
    ((List.finRange n).map fun i => X i ^ e i)
    (coordinate_powers_isWeaklyRegular _ (List.nodup_finRange n) e)
    ?_ (d : ℤ) ?_ k q (by simpa using hk) z hz hhom hcycle
  · rintro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    simpa only [ofList_ofFn_eq_span_range] using he i
  · rintro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact homogeneous_int_of_nat (hg i)

/-- A positive-degree cycle of coefficient degree below the generator degree
must vanish. This includes all negative coefficient degrees. -/
theorem homogeneous_cycle_eq_zero_below_generator_degree {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) R)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d)
    (k q : ℤ) (hk : 0 < k) (hq : q < d)
    (z : term (polynomialModule R (Fin n)) (List.ofFn g).length)
    (hz : z ∈ degree (polynomialModule R (Fin n)) (List.ofFn g).length k)
    (hhom : coefficientsHomogeneous (List.ofFn g).length q z)
    (hcycle : differential (polynomialModule R (Fin n)) (List.ofFn g) z = 0) : z = 0 := by
  obtain ⟨y, _, hy, hdy⟩ := homogeneous_primitive_of_coordinate_powers g hpowers d hg
    k q hk z hz hhom hcycle
  have hy0 := coefficientsHomogeneous_eq_zero_of_neg _ (q - (d : ℤ)) (by omega) y hy
  simpa only [hy0, map_zero] using hdy.symm

/-- Graded exactness for the partial derivatives of a homogeneous polynomial. -/
theorem homogeneous_jacobian_primitive {n D : ℕ} (f : MvPolynomial (Fin n) R)
    (hf : f.IsHomogeneous D)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j f))
    (k q : ℤ) (hk : 0 < k)
    (z : term (polynomialModule R (Fin n)) (List.ofFn fun j => pderiv j f).length)
    (hz : z ∈ degree (polynomialModule R (Fin n))
      (List.ofFn fun j => pderiv j f).length k)
    (hhom : coefficientsHomogeneous (List.ofFn fun j => pderiv j f).length q z)
    (hcycle : differential (polynomialModule R (Fin n)) (List.ofFn fun j => pderiv j f) z = 0) :
    ∃ y : term (polynomialModule R (Fin n)) (List.ofFn fun j => pderiv j f).length,
      y ∈ degree (polynomialModule R (Fin n)) (List.ofFn fun j => pderiv j f).length (k + 1) ∧
      coefficientsHomogeneous (List.ofFn fun j => pderiv j f).length
        (q - ((D - 1 : ℕ) : ℤ)) y ∧
      differential (polynomialModule R (Fin n)) (List.ofFn fun j => pderiv j f) y = z :=
  homogeneous_primitive_of_coordinate_powers (fun j => pderiv j f) hpowers
    (D - 1) (fun _ => hf.pderiv) k q hk z hz hhom hcycle

end Projective.Koszul
