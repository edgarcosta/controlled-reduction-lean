import PoleReduction.Projective.GeometricPoleNumeratorEquality
import PoleReduction.DifferentialForms.CoarseNumeratorClearing
import PoleReduction.Projective.ComplementNumeratorNaturality
import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Span.TensorProduct

/-! # The selected Witt span is a full lattice in actual generic-fiber cohomology

Finite coefficient denominators are cleared in the actual homogeneous numerator
space. Combined with global numerator exhaustion and the proved factorial
reduction, this makes the specified integral Griffiths span a finite free full
lattice. Independence of the specified generating family is a separate result.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Module AlgebraicGeometry
open scoped BigOperators TensorProduct

namespace Projective.DifferentialForms

open Hypersurface
universe u
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

section Denominators

variable (R F : Type u) [CommRing R] [IsDomain R] [Field F]
  [Algebra R F] [IsFractionRing R F] {σ : Type*}

/-- Finitely many field coefficients admit one nonzero integral denominator,
without changing the prescribed homogeneous degree. -/
theorem coefficientSpace_exists_integral_multiple (q : ℤ)
    (b : Koszul.coefficientSpace F σ q) :
    ∃ r : R, r ≠ 0 ∧ ∃ a : Koszul.coefficientSpace R σ q,
      MvPolynomial.map (algebraMap R F) a.val = algebraMap R F r • b.val := by
  classical
  obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun e : b.val.support => b.val.coeff e.val)
  choose c hc using hr
  let a : MvPolynomial σ R := ∑ e : b.val.support, monomial e.val (c e)
  have ha : a.IsWeightedHomogeneous (1 : σ → ℤ) q := by
    change a ∈ weightedHomogeneousSubmodule R (1 : σ → ℤ) q
    apply Submodule.sum_mem
    intro e _
    exact isWeightedHomogeneous_monomial _ _ _
      (b.property (MvPolynomial.mem_support_iff.mp e.property))
  refine ⟨r.val, mem_nonZeroDivisors_iff_ne_zero.mp r.property, ⟨a, ha⟩, ?_⟩
  change MvPolynomial.map (algebraMap R F) a = _
  calc
    _ = ∑ e : b.val.support, monomial e.val (algebraMap R F (c e)) := by
      simp only [a, map_sum, map_monomial]
    _ = ∑ e : b.val.support, algebraMap R F r.val • monomial e.val (b.val.coeff e.val) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [hc, smul_monomial, algebraMap_smul]
    _ = algebraMap R F r.val • b.val := by
      rw [← Finset.smul_sum]
      congr 1
      rw [Finset.univ_eq_attach]
      exact (Finset.sum_attach b.val.support
        (fun e => monomial e (b.val.coeff e))).trans
          (MvPolynomial.support_sum_monomial_coeff b.val)

/-- Integral homogeneous numerators span every fraction-field numerator space. -/
theorem complementNumeratorSpace_exists_integral_multiple {n d m : ℕ}
    (b : complementNumeratorSpace F n d m) :
    ∃ r : R, r ≠ 0 ∧ ∃ a : complementNumeratorSpace R n d m,
      complementNumeratorMap R F m a = algebraMap R F r • b := by
  obtain ⟨r, hr, a, ha⟩ := coefficientSpace_exists_integral_multiple R F _ b
  exact ⟨r, hr, a, Subtype.ext ha⟩

end Denominators

end Projective.DifferentialForms
