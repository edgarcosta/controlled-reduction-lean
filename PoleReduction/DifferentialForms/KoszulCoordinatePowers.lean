import PoleReduction.DifferentialForms.Koszul
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Koszul exactness from coordinate powers

Powers of distinct variables form a weakly regular sequence over any commutative
coefficient ring. Consequently, a list of n polynomials in n variables whose
ideal contains a power of each variable has an exact Koszul complex in every
positive exterior degree. No regularity assumption on the polynomial list is
needed in the final theorem.
-/

noncomputable section
open MvPolynomial
open scoped Pointwise

namespace Projective.Koszul

variable {R σ : Type*} [CommRing R]

/-- Multiplication by an unused variable is injective modulo a monomial ideal. -/
theorem cancel_unused_variable_pow (s : Set (σ →₀ ℕ)) (i : σ)
    (h : ∀ g ∈ s, g i = 0) (N : ℕ) (f : MvPolynomial σ R)
    (hf : X i ^ N * f ∈ Ideal.span ((fun g => monomial g (1 : R)) '' s)) :
    f ∈ Ideal.span ((fun g => monomial g (1 : R)) '' s) := by
  classical
  apply mem_ideal_span_monomial_image.mpr
  intro m hm
  have hcoeff : m + Finsupp.single i N ∈ (X i ^ N * f).support := by
    rw [mem_support_iff, mul_comm, X_pow_eq_monomial, coeff_mul_monomial, mul_one]
    exact mem_support_iff.mp hm
  obtain ⟨g, hg, hgm⟩ := mem_ideal_span_monomial_image.mp hf _ hcoeff
  refine ⟨g, hg, fun j => ?_⟩
  by_cases e : i = j
  · subst j
    simp [h g hg]
  · simpa [Finsupp.single_apply, e, Ne.symm e] using hgm j

theorem cancel_variable_pow_mod_other_powers (s : Set σ) (i : σ) (hi : i ∉ s)
    (e : σ → ℕ) (N : ℕ) (f : MvPolynomial σ R)
    (hf : X i ^ N * f ∈ Ideal.span ((fun j => X j ^ e j) '' s)) :
    f ∈ Ideal.span ((fun j => X j ^ e j) '' s) := by
  classical
  have hI : Ideal.span ((fun j => X j ^ e j) '' s) =
      Ideal.span ((fun g => monomial g (1 : R)) ''
        ((fun j => Finsupp.single j (e j)) '' s)) := by
    simp only [Set.image_image, ← X_pow_eq_monomial]
  rw [hI] at hf ⊢
  apply cancel_unused_variable_pow _ i ?_ N f hf
  rintro _ ⟨j, hj, rfl⟩
  have hji : j ≠ i := by rintro rfl; exact hi hj
  simp [hji]

/-- Powers of distinct variables are weakly regular, including exponent zero. -/
theorem coordinate_powers_isWeaklyRegular (l : List σ) (hl : l.Nodup) (e : σ → ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ R)
      (l.map fun i => (X i ^ e i : MvPolynomial σ R)) := by
  classical
  refine ⟨fun k hk => ?_⟩
  have hk' : k < l.length := by simpa using hk
  have hnot : l[k] ∉ l.take k := by
    intro hmem
    obtain ⟨j, hj, hji⟩ := List.mem_take_iff_getElem.mp hmem
    have heq : j = k := hl.getElem_inj.mp hji
    omega
  have hI : Ideal.ofList ((l.map fun i => (X i ^ e i : MvPolynomial σ R)).take k) =
      Ideal.span ((fun i => X i ^ e i) '' {i | i ∈ l.take k}) := by
    rw [← List.map_take]
    apply congrArg Ideal.span
    ext f
    exact List.mem_map
  rw [hI, Ideal.smul_eq_mul, Ideal.mul_top]
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro f hf
  exact cancel_variable_pow_mod_other_powers _ l[k] hnot e (e l[k]) f
    (by simpa only [List.getElem_map, smul_eq_mul] using hf)

/-- The chain maps are exact if the ideal contains powers of as many distinct
coordinates as there are generators. -/
theorem complex_exact_positive_of_coordinate_powers
    (xs : List (MvPolynomial σ R)) (l : List σ) (hl : l.Nodup) (e : σ → ℕ)
    (hmem : ∀ i ∈ l, X i ^ e i ∈ Ideal.ofList xs) (hlen : l.length = xs.length)
    (k : ℤ) (hk : 0 < k) :
    Function.Exact (((complex (ModuleCat.of _ (MvPolynomial σ R)) xs).d (k + 1) k).hom)
      (((complex (ModuleCat.of _ (MvPolynomial σ R)) xs).d k (k - 1)).hom) := by
  apply complex_exact_above_of_regular_in_ideal _ xs (l.map fun i => X i ^ e i)
    (coordinate_powers_isWeaklyRegular l hl e)
  · rintro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact hmem i hi
  · simpa [hlen] using hk

theorem ofList_ofFn_eq_span_range {S : Type*} [CommRing S] {n : ℕ} (g : Fin n → S) :
    Ideal.ofList (List.ofFn g) = Ideal.span (Set.range g) := by
  apply congrArg Ideal.span
  ext a
  exact List.mem_ofFn

/-- A concrete positive-degree Koszul exactness theorem for n polynomials in n
variables. The exponents are existential and need not be uniform. -/
theorem complex_exact_positive_of_coordinate_powers_fin {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) R)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (k : ℤ) (hk : 0 < k) :
    Function.Exact
      (((complex (ModuleCat.of _ (MvPolynomial (Fin n) R)) (List.ofFn g)).d (k + 1) k).hom)
      (((complex (ModuleCat.of _ (MvPolynomial (Fin n) R)) (List.ofFn g)).d k (k - 1)).hom) := by
  classical
  choose e he using hpowers
  exact complex_exact_positive_of_coordinate_powers (List.ofFn g) (List.finRange n)
    (List.nodup_finRange n) e (fun i _ => by
      simpa only [ofList_ofFn_eq_span_range] using he i) (by simp) k hk

/-- Apply coordinate-power containment directly to the homogeneous Jacobian
generators. The geometric smoothness-to-containment theorem is a separate input. -/
theorem jacobian_complex_exact_positive_of_coordinate_powers {n : ℕ}
    (f : MvPolynomial (Fin n) R)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j f))
    (k : ℤ) (hk : 0 < k) :
    Function.Exact
      (((complex (ModuleCat.of _ (MvPolynomial (Fin n) R))
        (List.ofFn fun j => pderiv j f)).d (k + 1) k).hom)
      (((complex (ModuleCat.of _ (MvPolynomial (Fin n) R))
        (List.ofFn fun j => pderiv j f)).d k (k - 1)).hom) :=
  complex_exact_positive_of_coordinate_powers_fin (fun j => pderiv j f) hpowers k hk

end Projective.Koszul
