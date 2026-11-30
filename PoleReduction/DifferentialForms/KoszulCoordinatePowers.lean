import PoleReduction.DifferentialForms.Koszul
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Coordinate powers and positive Koszul exactness -/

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

theorem ofList_ofFn_eq_span_range {S : Type*} [CommRing S] {n : ℕ} (g : Fin n → S) :
    Ideal.ofList (List.ofFn g) = Ideal.span (Set.range g) := by
  apply congrArg Ideal.span
  ext a
  exact List.mem_ofFn

end Projective.Koszul
