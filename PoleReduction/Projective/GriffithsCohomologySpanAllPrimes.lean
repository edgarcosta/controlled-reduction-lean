import PoleReduction.Projective.GriffithsCohomologySpan
import PoleReduction.Projective.LinearHypersurfaceAllPoles

/-! # Griffiths spanning over the fraction field for every prime

The selected field span is closed under every positive pole reduction because
positive integers are invertible in the characteristic-zero fraction field.
Thus its low-pole generation needs no inequality between dimension and residue
characteristic. Coefficient denominator clearing and the proved factorial
reduction then give full spanning for degree at least two. Actual vanishing of
hyperplane-complement cohomology supplies degree one.

This proves field spanning only. It does not remove the large-prime condition
from integral low-pole generation or prove a sharp integral denominator bound.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial AlgebraicGeometry
open scoped BigOperators

namespace Projective.DifferentialForms

open Hypersurface Koszul
universe u
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
variable (F : Type u) [Field F] [CharZero F] [Algebra (WittVector p k) F] {n d : ℕ}
local notation "W" => WittVector p k
variable (f : MvPolynomial (Fin (n + 2)) (WittVector p k))
  (hf : f.IsHomogeneous d) (hd : 0 < d)

local instance fieldSpanMonomialIndexFintype (q : ℤ) :
    Fintype (wittJacobianMonomialIndex f q) := Fintype.ofFinite _

/-- One actual monomial/Jacobian decomposition gives a reduction inside any
field subspace containing the selected monomials and the preceding pole. -/
theorem complementNumeratorClass_mem_fieldSpan_of_monomial_and_lower
    (L : Submodule F ((complementGlobalDeRhamComplex F (map (algebraMap W F) f)
      (hf.map (algebraMap W F)) hd).homology (n + 1)))
    (j : ℕ)
    (hmonomial : ∀ v, wittGriffithsNumeratorClass F f hf hd (j + 1) v ∈ L)
    (hlower : ∀ b : complementNumeratorSpace W n d j,
      complementNumeratorClass W F f hf hd j b ∈ L)
    (b : complementNumeratorSpace W n d (j + 1)) :
    complementNumeratorClass W F f hf hd (j + 1) b ∈ L := by
  classical
  let q : ℤ := ((j + 1 : ℕ) : ℤ) * (d : ℤ) - (n + 2 : ℕ)
  obtain ⟨c, a, ha, hsum⟩ := exists_witt_monomialJacobian_decomposition f hf q b
  let r : complementNumeratorSpace W n d (j + 1) :=
    ∑ v, c v • wittJacobianMonomialLift f q v
  have hrval : r.val = ∑ v, c v • (wittJacobianMonomialLift f q v).val := by
    simp only [r, Submodule.coe_sum, Submodule.coe_smul]
  have hr : complementNumeratorClass W F f hf hd (j + 1) r ∈ L := by
    change complementNumeratorClass W F f hf hd (j + 1)
      (∑ v, c v • wittJacobianMonomialLift f q v) ∈ L
    rw [map_sum]
    apply L.sum_mem
    intro v _
    rw [map_smul]
    exact (L.restrictScalars W).smul_mem _ (hmonomial v)
  have hadegree : q - ((d - 1 : ℕ) : ℤ) =
      (j : ℤ) * (d : ℤ) - (n + 1 : ℕ) := by
    dsimp only [q]
    rw [Nat.cast_sub hd]
    push_cast
    ring
  have ha' : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((j : ℤ) * (d : ℤ) - (n + 1 : ℕ)) := by
    intro i
    simpa only [hadegree] using ha i
  have hsum' : ∑ i, a i * pderiv i f = (b - r).val := by
    change _ = b.val - r.val
    rw [hrval]
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hsum)
  have hrest : complementNumeratorClass W F f hf hd (j + 1) (b - r) ∈ L := by
    by_cases hj : j = 0
    · subst j
      have ha0 : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
          (-(n + 1 : ℕ)) := by
        simpa only [Nat.cast_zero, zero_mul, zero_sub] using ha'
      rw [complementNumeratorClass_jacobian_one_eq_zero W F f hf hd (b - r) a ha0 hsum']
      exact L.zero_mem
    · have hred := complementNumeratorClass_jacobian_reduction W F f hf hd j
        (b - r) a ha' hsum'
      have hmem : (j : F) • complementNumeratorClass W F f hf hd (j + 1) (b - r) ∈ L := by
        rw [Nat.cast_smul_eq_nsmul, hred]
        exact hlower _
      have h := L.smul_mem (j : F)⁻¹ hmem
      have hjF : (j : F) ≠ 0 := Nat.cast_ne_zero.mpr hj
      simpa only [smul_smul, inv_mul_cancel₀ hjF, one_smul] using h
  rw [map_sub] at hrest
  exact (L.sub_mem_iff_left hr).mp hrest

/-- Every integral numerator through a fixed pole order belongs to the selected
field span through that order. No bound involving the residue characteristic is needed. -/
theorem complementNumeratorClass_mem_span_wittGriffiths_of_le (r j : ℕ) (hjr : j ≤ r)
    (b : complementNumeratorSpace W n d j) :
    complementNumeratorClass W F f hf hd j b ∈
      Submodule.span F (Set.range (wittGriffithsNumeratorFamily F f hf hd r)) := by
  induction j with
  | zero =>
      have hb : b = 0 := complementNumeratorSpace_eq_zero_of_neg W 0 (by
        simp only [Nat.cast_zero, zero_mul, zero_sub]
        omega) b
      rw [hb, map_zero]
      exact Submodule.zero_mem _
  | succ j ih =>
      apply complementNumeratorClass_mem_fieldSpan_of_monomial_and_lower F f hf hd _ j
      · intro v
        exact Submodule.subset_span ⟨⟨⟨j + 1, Nat.lt_succ_of_le hjr⟩, v⟩, rfl⟩
      · intro c
        exact ih (Nat.le_of_succ_le hjr) c

/-- The entire integral numerator stage is contained in its selected field span. -/
theorem complementNumeratorPoleSubmodule_le_span_wittGriffiths (r : ℕ) :
    complementNumeratorPoleSubmodule W F f hf hd r ≤
      (Submodule.span F
        (Set.range (wittGriffithsNumeratorFamily F f hf hd r))).restrictScalars W := by
  apply iSup_le
  intro j
  apply iSup_le
  intro hj
  rintro x ⟨b, rfl⟩
  exact complementNumeratorClass_mem_span_wittGriffiths_of_le F f hf hd r j hj b

variable [IsFractionRing (WittVector p k) F] (h0 : f ≠ 0)
  [hSmooth : Smooth (divisorToBase (WittVector p k) (n + 1) f hf)] (hpd : ¬p ∣ d)
include h0 hSmooth hpd

/-- Full fraction-field spanning in degree at least two uses only coarse
factorial reduction, with no dimension bound on the residue prime. -/
theorem wittGriffithsNumeratorFamily_span_allPrimes_of_two_le (hd2 : 2 ≤ d) :
    Submodule.span F (Set.range (wittGriffithsNumeratorFamily F f hf hd (n + 1))) = ⊤ := by
  let H := (complementGlobalDeRhamComplex F (map (algebraMap W F) f)
    (hf.map (algebraMap W F)) hd).homology (n + 1)
  let T : Submodule F H :=
    Submodule.span F (Set.range (wittGriffithsNumeratorFamily F f hf hd (n + 1)))
  have hlow : complementNumeratorPoleSubmodule W F f hf hd (n + 1) ≤ T.restrictScalars W :=
    complementNumeratorPoleSubmodule_le_span_wittGriffiths F f hf hd (n + 1)
  apply top_unique
  intro x _
  obtain ⟨m, b, hb⟩ := exists_complementGlobalNumerator_class F
    (map (algebraMap W F) f) (hf.map (algebraMap W F))
    (wittEquation_map_ne_zero F f hf h0 hpd) hd x
  obtain ⟨r, hr, a, ha⟩ := complementNumeratorSpace_exists_integral_multiple W F b
  have he : complementNumeratorClass W F f hf hd m a = algebraMap W F r • x := by
    rw [complementNumeratorClass_eq_mapped_global, ha, map_smul, map_smul, hb]
  have hcut := complementNumeratorClass_factorial_mem F f hf hd h0 hpd hd2 m a
  have ht : ((m - 1).factorial : ℕ) • complementNumeratorClass W F f hf hd m a ∈ T := by
    simpa only [Submodule.restrictScalars_mem, Nat.cast_smul_eq_nsmul] using hlow hcut
  have ht' : ((m - 1).factorial : F) • (algebraMap W F r • x) ∈ T := by
    rw [Nat.cast_smul_eq_nsmul, ← he]
    exact ht
  rw [smul_smul] at ht'
  have hscalar : ((m - 1).factorial : F) * algebraMap W F r ≠ 0 := by
    apply mul_ne_zero
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    · simpa only [map_zero] using (IsFractionRing.injective W F).ne hr
  have h := T.smul_mem (((m - 1).factorial : F) * algebraMap W F r)⁻¹ ht'
  simpa only [smul_smul, inv_mul_cancel₀ hscalar, one_smul] using h

/-- The specified family spans actual generic-fiber top cohomology for every
positive degree prime to p, including hyperplanes, and every residue prime. -/
theorem wittGriffithsNumeratorFamily_span_allPrimes :
    Submodule.span F (Set.range (wittGriffithsNumeratorFamily F f hf hd (n + 1))) = ⊤ := by
  by_cases hd1 : d = 1
  · subst d
    apply top_unique
    intro x _
    have hz := LinearHypersurface.globalCohomology_eq_zero F (map (algebraMap W F) f)
      (hf.map (algebraMap W F)) (wittEquation_map_ne_zero F f hf h0 hpd) x
    rw [hz]
    exact Submodule.zero_mem _
  · exact wittGriffithsNumeratorFamily_span_allPrimes_of_two_le F f hf hd h0 hpd (by omega)

/-- The actual specified integral Griffiths span is a full lattice at every
residue prime and in every positive degree prime to p. -/
theorem wittGriffithsNumeratorLattice_span_allPrimes :
    Submodule.span F (wittGriffithsNumeratorLattice F f hf hd : Set
      ((complementGlobalDeRhamComplex F (map (algebraMap W F) f)
        (hf.map (algebraMap W F)) hd).homology (n + 1))) = ⊤ := by
  apply top_unique
  rw [← wittGriffithsNumeratorFamily_span_allPrimes F f hf hd h0 hpd]
  apply Submodule.span_mono
  rintro x ⟨i, rfl⟩
  exact wittGriffithsNumeratorClass_mem F f hf hd (Nat.le_of_lt_succ i.1.isLt) i.2

end Projective.DifferentialForms
