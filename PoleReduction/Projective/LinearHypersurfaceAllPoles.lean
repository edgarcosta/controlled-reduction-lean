import PoleReduction.Projective.GeometricPoleBounds
import PoleReduction.Projective.ComplementNumeratorNaturality
import PoleReduction.Projective.BinaryQuadraticAllPoles

/-! # All pole orders for every linear hypersurface

A homogeneous linear equation has a constant partial which remains nonzero
whenever the equation remains nonzero after coefficient extension. The
corresponding actual global Jacobian primitive lowers every pole. Over a
characteristic-zero field, induction makes every top numerator class zero.
The geometric comparison and numerator exhaustion therefore give vanishing
of all integral geometric images and of the entire global top cohomology.
No smoothness or residue-characteristic restriction is required.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 2048
open MvPolynomial
open scoped BigOperators

namespace Projective.DifferentialForms.LinearHypersurface

open Hypersurface
universe u
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

section Reduction

variable (R S : Type u) [CommRing R] [Field S] [Algebra R S] {n : ℕ}
variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous 1)

include hf in
/-- A nonzero linear equation has a constant partial which remains nonzero
in the receiving field. This is derived from the actual equation. -/
theorem exists_nonzero_constant_partial
    (hmap : map (algebraMap R S) f ≠ 0) :
    ∃ (i : Fin (n + 2)) (c : R), pderiv i f = C c ∧ algebraMap R S c ≠ 0 := by
  have hc (i : Fin (n + 2)) : pderiv i f = C ((pderiv i f).coeff 0) := by
    have h := hf.pderiv (i := i)
    change (pderiv i f).IsHomogeneous 0 at h
    rw [← totalDegree_zero_iff_isHomogeneous] at h
    exact totalDegree_eq_zero_iff_eq_C.mp h
  by_contra h
  push Not at h
  have hz (i : Fin (n + 2)) : map (algebraMap R S) (pderiv i f) = 0 := by
    rw [hc i, map_C, h i _ (hc i), map_zero]
  have he := congrArg (map (algebraMap R S)) hf.sum_X_mul_pderiv
  simp only [map_sum, map_mul, hz, mul_zero, Finset.sum_const_zero,
    one_smul] at he
  exact hmap he.symm

/-- A single nonzero component gives an integral homogeneous Jacobian vector. -/
def partialCoefficients (i : Fin (n + 2)) (b : Coordinates R (n + 1))
    (j : Fin (n + 2)) : Coordinates R (n + 1) := if j = i then b else 0

theorem partialCoefficients_homogeneous (i : Fin (n + 2)) (m : ℕ)
    (b : complementNumeratorSpace R n 1 (m + 1)) (j : Fin (n + 2)) :
    (partialCoefficients R i b.val j).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((m : ℤ) * 1 - (n + 1 : ℕ)) := by
  unfold partialCoefficients
  split_ifs
  · have hb : b.val.IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
        (((m + 1 : ℕ) : ℤ) * 1 - (n + 2 : ℕ)) := b.property
    convert hb using 1
    push_cast
    ring
  · exact (Koszul.coefficientSpace R (Fin (n + 2)) _).zero_mem

theorem partialCoefficients_equation (i : Fin (n + 2)) (c : R)
    (hc : pderiv i f = C c) (b : Coordinates R (n + 1)) :
    ∑ j, partialCoefficients R i b j * pderiv j f = c • b := by
  simp only [partialCoefficients, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hc]
  exact (mul_comm b (C c)).trans (smul_eq_C_mul b c).symm

variable [CharZero S]

/-- Every integral numerator class of a linear equation is zero in the
actual global characteristic-zero target. -/
theorem numeratorClass_eq_zero (hmap : map (algebraMap R S) f ≠ 0)
    (m : ℕ) (b : complementNumeratorSpace R n 1 m) :
    complementNumeratorClass R S f hf (Nat.zero_lt_one) m b = 0 := by
  obtain ⟨i, c, hc, hcn⟩ := exists_nonzero_constant_partial R S f hf hmap
  induction m with
  | zero =>
    rw [complementNumeratorSpace_eq_zero_of_neg R 0 (by simp; omega) b, map_zero]
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      rw [complementNumeratorSpace_eq_zero_of_neg R 1 (by simp; omega) b, map_zero]
    · let a := partialCoefficients R i b.val
      have ha := partialCoefficients_homogeneous R i m b
      have h := complementNumeratorClass_jacobian_reduction R S f hf (Nat.zero_lt_one)
        m (c • b) a ha (partialCoefficients_equation R f i c hc b.val)
      rw [ih, map_smul] at h
      rw [← Nat.cast_smul_eq_nsmul S, ← algebraMap_smul S c,
        smul_smul] at h
      exact (smul_eq_zero.mp h).resolve_left
        (mul_ne_zero (Nat.cast_ne_zero.mpr hm) hcn)

end Reduction

section Global

variable (K : Type u) [Field K] [CharZero K] {n : ℕ}
variable (f : Coordinates K (n + 1)) (hf : f.IsHomogeneous 1) (h0 : f ≠ 0)
include h0
attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 1200000 in
-- Identify the coefficient self-map in the dependent global homology target.
theorem globalNumeratorClass_eq_zero (m : ℕ) (b : complementNumeratorSpace K n 1 m) :
    complementGlobalTopClass K f hf (Nat.zero_lt_one)
      (complementGlobalNumeratorLinear K f hf (Nat.zero_lt_one) m b) = 0 := by
  have hmap : map (algebraMap K K) f ≠ 0 := by
    simpa only [Algebra.algebraMap_self, map_id] using h0
  have h := numeratorClass_eq_zero K K f hf hmap m b
  rw [complementNumeratorClass_eq_mapped_global] at h
  have hb : complementNumeratorMap K K m b = b :=
    Subtype.ext (MvPolynomial.map_id b.val)
  have ht (g : Coordinates K (n + 1)) (hg : g.IsHomogeneous 1)
      (he : g = map (algebraMap K K) f) :
      complementGlobalTopClass K g hg (Nat.zero_lt_one)
        (complementGlobalNumeratorLinear K g hg (Nat.zero_lt_one) m b) = 0 := by
    subst g
    simpa only [hb] using h
  exact ht f hf (by simp only [Algebra.algebraMap_self, map_id])

set_option maxHeartbeats 1200000 in
-- Numerator exhaustion identifies the entire actual global cohomology.
/-- Every actual global top cohomology class of a hyperplane complement is zero. -/
theorem globalCohomology_eq_zero
    (c : (complementGlobalDeRhamComplex K f hf (Nat.zero_lt_one)).homology (n + 1)) : c = 0 := by
  obtain ⟨m, b, hb⟩ := exists_complementGlobalNumerator_class K f hf h0 (Nat.zero_lt_one) c
  exact hb ▸ globalNumeratorClass_eq_zero K f hf h0 m b

end Global


end Projective.DifferentialForms.LinearHypersurface
