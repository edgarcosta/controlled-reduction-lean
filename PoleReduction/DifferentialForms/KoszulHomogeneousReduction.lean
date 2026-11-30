import PoleReduction.DifferentialForms.KoszulHilbertFunction

/-! # Homogeneous coefficients for ideal membership -/

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace Projective.Koszul

/-- Membership in a homogeneously generated ideal admits homogeneous coefficients.
This statement works over any commutative coefficient ring. -/
theorem homogeneous_ideal_decomposition {R σ ι : Type*} [CommRing R] [Fintype ι]
    (g : ι → MvPolynomial σ R) (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d)
    (p : MvPolynomial σ R) (m : ℕ) (hp : p.IsHomogeneous m)
    (hmem : p ∈ Ideal.span (Set.range g)) :
    ∃ a : ι → MvPolynomial σ R,
      (∀ i, (a i).IsWeightedHomogeneous (1 : σ → ℤ) ((m : ℤ) - (d : ℤ))) ∧
      ∑ i, a i * g i = p := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ R)).mp hmem
  refine ⟨fun i => weightedHomogeneousComponent (1 : σ → ℤ) ((m : ℤ) - (d : ℤ)) (c i),
    fun i => weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  have hpW := homogeneous_int_of_nat hp
  calc
    (∑ i, weightedHomogeneousComponent (1 : σ → ℤ) ((m : ℤ) - (d : ℤ)) (c i) * g i) =
        weightedHomogeneousComponent (1 : σ → ℤ) (m : ℤ) (∑ i, c i • g i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have h := weighted_component_mul (homogeneous_int_of_nat (hg i)) (c i)
        ((m : ℤ) - (d : ℤ))
      simpa only [sub_add_cancel, smul_eq_mul, mul_comm] using h.symm
    _ = weightedHomogeneousComponent (1 : σ → ℤ) (m : ℤ) p := by rw [hc]
    _ = p := hpW.weightedHomogeneousComponent_same

end Projective.Koszul
