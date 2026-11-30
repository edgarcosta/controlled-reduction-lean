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
    have hb : b = 0 := complementNumeratorSpace_eq_zero_of_neg R 0 (by simp; omega) b
    rw [hb, map_zero]
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      have hb : b = 0 := complementNumeratorSpace_eq_zero_of_neg R 1 (by simp; omega) b
      rw [hb, map_zero]
    · let a := partialCoefficients R i b.val
      have ha := partialCoefficients_homogeneous R i m b
      have h := complementNumeratorClass_jacobian_reduction R S f hf (Nat.zero_lt_one)
        m (c • b) a ha (partialCoefficients_equation R f i c hc b.val)
      rw [ih, map_smul] at h
      rw [← Nat.cast_smul_eq_nsmul S, ← algebraMap_smul S c,
        smul_smul] at h
      exact (smul_eq_zero.mp h).resolve_left
        (mul_ne_zero (Nat.cast_ne_zero.mpr hm) hcn)

/-- Every integral numerator pole stage has zero image in field cohomology. -/
theorem poleSubmodule_eq_bot (hmap : map (algebraMap R S) f ≠ 0) (m : ℕ) :
    complementNumeratorPoleSubmodule R S f hf (Nat.zero_lt_one) m = ⊥ := by
  rw [complementNumeratorPoleSubmodule_eq_range]
  apply eq_bot_iff.mpr
  rintro z ⟨b, rfl⟩
  exact (Submodule.mem_bot _).mpr (numeratorClass_eq_zero R S f hf hmap m b)

variable [IsDomain R]

/-- Vanishing holds for the independently defined geometric pole filtration. -/
theorem geometricPoleSubmodule_eq_bot (hmap : map (algebraMap R S) f ≠ 0) (m : ℕ) :
    complementGeometricPoleSubmodule R f hf S (Nat.zero_lt_one) m = ⊥ := by
  have h0 : f ≠ 0 := fun h => hmap (by rw [h, map_zero])
  rw [complementGeometricPoleFiltration_eq_numerator R S f hf h0 (Nat.zero_lt_one)]
  exact poleSubmodule_eq_bot R S f hf hmap m

/-- The sharp all-pole inclusion holds with exponent zero for every linear equation. -/
theorem geometric_all_poles_zero_clears
    (hmap : map (algebraMap R S) f ≠ 0) (p m : ℕ) :
    Clears (complementGeometricPoleSubmodule R f hf S (Nat.zero_lt_one))
      (complementGeometricPoleSubmodule R f hf S (Nat.zero_lt_one) (n + 1)) p m 0 := by
  intro x hx
  rw [geometricPoleSubmodule_eq_bot R S f hf hmap m, Submodule.mem_bot] at hx
  rw [hx, smul_zero]
  exact Submodule.zero_mem _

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
  have hb : complementNumeratorMap K K m b = b := by
    apply Subtype.ext
    exact MvPolynomial.map_id b.val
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
  rw [← hb]
  exact globalNumeratorClass_eq_zero K f hf h0 m b

/-- The actual global homology module is the zero module. -/
theorem globalCohomology_subsingleton :
    Subsingleton ((complementGlobalDeRhamComplex K f hf (Nat.zero_lt_one)).homology (n + 1)) := by
  refine ⟨fun x y => ?_⟩
  rw [globalCohomology_eq_zero K f hf h0 x, globalCohomology_eq_zero K f hf h0 y]

theorem globalCohomology_finrank :
    Module.finrank K
      ((complementGlobalDeRhamComplex K f hf (Nat.zero_lt_one)).homology (n + 1)) = 0 := by
  let := globalCohomology_subsingleton K f hf h0
  exact Module.finrank_zero_of_subsingleton

end Global

section Witt

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
variable {n : ℕ}
local notation "W" => WittVector p k
local notation "F" => FractionRing W
variable (f : MvPolynomial (Fin (n + 2)) (WittVector p k))
  (hf : f.IsHomogeneous 1) (h0 : f ≠ 0)
include h0

/-- The selected Witt span is zero for every nonzero linear equation. -/
theorem witt_lattice_eq_bot :
    wittGriffithsNumeratorLattice (p := p) (k := k) F f hf (Nat.zero_lt_one) = ⊥ := by
  let : CharZero F := BinaryQuadratic.wittFraction_charZero (p := p) (k := k)
  have hmap : map (algebraMap W F) f ≠ 0 := by
    intro hz
    exact h0 ((MvPolynomial.map_injective (algebraMap W F) (IsFractionRing.injective W F))
      (hz.trans (map_zero _).symm))
  have h := wittGriffithsNumeratorSubmodule_le (p := p) (k := k) F f hf
    (Nat.zero_lt_one) (n + 1)
  rw [poleSubmodule_eq_bot W F f hf hmap (n + 1)] at h
  exact eq_bot_iff.mpr h

/-- The geometric sharp bound for degree one has least exponent zero at
every pole order and every prime, without a dimension restriction. -/
theorem witt_geometric_leastClearingExponent_eq_zero (m : ℕ) :
    ∃ h : ∃ t, Clears (complementGeometricPoleSubmodule W f hf F (Nat.zero_lt_one))
      (wittGriffithsNumeratorLattice (p := p) (k := k) F f hf (Nat.zero_lt_one)) p m t,
      leastClearingExponent (complementGeometricPoleSubmodule W f hf F (Nat.zero_lt_one))
        (wittGriffithsNumeratorLattice (p := p) (k := k) F f hf (Nat.zero_lt_one)) p m h = 0 := by
  let : CharZero F := BinaryQuadratic.wittFraction_charZero (p := p) (k := k)
  have hmap : map (algebraMap W F) f ≠ 0 := by
    intro hz
    exact h0 ((MvPolynomial.map_injective (algebraMap W F) (IsFractionRing.injective W F))
      (hz.trans (map_zero _).symm))
  have hz : Clears (complementGeometricPoleSubmodule W f hf F (Nat.zero_lt_one))
      (wittGriffithsNumeratorLattice (p := p) (k := k) F f hf (Nat.zero_lt_one)) p m 0 := by
    intro x hx
    rw [geometricPoleSubmodule_eq_bot W F f hf hmap m, Submodule.mem_bot] at hx
    rw [hx, smul_zero]
    exact Submodule.zero_mem _
  refine ⟨⟨0, hz⟩, ?_⟩
  exact Nat.eq_zero_of_le_zero ((leastClearingExponent_le_iff ⟨0, hz⟩).mpr hz)

end Witt

end Projective.DifferentialForms.LinearHypersurface
