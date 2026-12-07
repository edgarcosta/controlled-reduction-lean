import PoleReduction.DifferentialForms.KoszulHilbertFunction

/-! # Homogeneous numerator decompositions above the Jacobian cutoff -/

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace Projective.Koszul

/-- Homogeneous generators of individual degrees admit homogeneous coefficients. -/
theorem homogeneous_ideal_decomposition_mixed {R σ ι : Type*} [CommRing R] [Fintype ι]
    (g : ι → MvPolynomial σ R) (d : ι → ℕ) (hg : ∀ i, (g i).IsHomogeneous (d i))
    (p : MvPolynomial σ R) (m : ℕ) (hp : p.IsHomogeneous m)
    (hmem : p ∈ Ideal.span (Set.range g)) :
    ∃ a : ι → MvPolynomial σ R,
      (∀ i, (a i).IsWeightedHomogeneous (1 : σ → ℤ) ((m : ℤ) - (d i : ℤ))) ∧
      ∑ i, a i * g i = p := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ R)).mp hmem
  refine ⟨fun i => weightedHomogeneousComponent (1 : σ → ℤ) ((m : ℤ) - (d i : ℤ)) (c i),
    fun i => weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  have hpW := homogeneous_int_of_nat hp
  calc
    (∑ i, weightedHomogeneousComponent (1 : σ → ℤ) ((m : ℤ) - (d i : ℤ)) (c i) * g i) =
        weightedHomogeneousComponent (1 : σ → ℤ) (m : ℤ) (∑ i, c i • g i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have h := weighted_component_mul (homogeneous_int_of_nat (hg i)) (c i)
        ((m : ℤ) - (d i : ℤ))
      simpa only [sub_add_cancel, smul_eq_mul, mul_comm] using h.symm
    _ = weightedHomogeneousComponent (1 : σ → ℤ) (m : ℤ) p := by rw [hc]
    _ = p := hpW.weightedHomogeneousComponent_same

/-- Membership in a homogeneously generated ideal admits homogeneous coefficients.
This statement works over any commutative coefficient ring. -/
theorem homogeneous_ideal_decomposition {R σ ι : Type*} [CommRing R] [Fintype ι]
    (g : ι → MvPolynomial σ R) (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d)
    (p : MvPolynomial σ R) (m : ℕ) (hp : p.IsHomogeneous m)
    (hmem : p ∈ Ideal.span (Set.range g)) :
    ∃ a : ι → MvPolynomial σ R,
      (∀ i, (a i).IsWeightedHomogeneous (1 : σ → ℤ) ((m : ℤ) - (d : ℤ))) ∧
      ∑ i, a i * g i = p :=
  homogeneous_ideal_decomposition_mixed g (fun _ => d) hg p m hp hmem

/-- Above the complete-intersection cutoff, every homogeneous numerator admits
a homogeneous decomposition by the generators. -/
theorem homogeneous_decomposition_above {K : Type*} [Field K] {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) K)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d)
    (p : MvPolynomial (Fin n) K) (m : ℕ) (hp : p.IsHomogeneous m)
    (hm : n * (d - 1) < m) :
    ∃ a : Fin n → MvPolynomial (Fin n) K,
      (∀ i, (a i).IsWeightedHomogeneous (1 : Fin n → ℤ) ((m : ℤ) - (d : ℤ))) ∧
      ∑ i, a i * g i = p :=
  homogeneous_ideal_decomposition g d hg p m hp
    (homogeneous_mem_ideal_above g hpowers d hg p m hp hm)

/-- A concrete homogeneous numerator decomposition in the Jacobian ideal. -/
theorem homogeneous_jacobian_decomposition_above {K : Type*} [Field K] {n D : ℕ}
    (f : MvPolynomial (Fin n) K) (hf : f.IsHomogeneous D)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j f))
    (p : MvPolynomial (Fin n) K) (m : ℕ) (hp : p.IsHomogeneous m)
    (hm : n * (D - 2) < m) :
    ∃ a : Fin n → MvPolynomial (Fin n) K,
      (∀ i, (a i).IsWeightedHomogeneous (1 : Fin n → ℤ) ((m : ℤ) - ((D - 1 : ℕ) : ℤ))) ∧
      ∑ i, a i * pderiv i f = p := by
  apply homogeneous_decomposition_above (fun j => pderiv j f) hpowers
    (D - 1) (fun _ => hf.pderiv) p m hp
  simpa only [Nat.sub_sub, Nat.reduceAdd] using hm

end Projective.Koszul
