import PoleReduction.Projective.GriffithsFullLattice
import PoleReduction.Projective.GriffithsFilteredIndependence

/-! # Spanning actual generic-fiber cohomology by the selected Griffiths classes

Every actual global top class has a homogeneous numerator. One nonzero Witt
scalar clears its finite coefficient denominators. The proved factorial
reduction then puts a nonzero scalar multiple in the specified integral
Griffiths span. In the fraction field this proves full spanning.

The current integral cutoff theorem is used with projective dimension less
than the residue characteristic. No sharp all-pole denominator bound is used.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial AlgebraicGeometry

namespace Projective.DifferentialForms

open Hypersurface
universe u
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
variable (F : Type u) [Field F] [CharZero F] [Algebra (WittVector p k) F]
  [IsFractionRing (WittVector p k) F] {n d : ℕ}
local notation "W" => WittVector p k
variable (f : MvPolynomial (Fin (n + 2)) (WittVector p k))
  (hf : f.IsHomogeneous d) (hd : 0 < d) (h0 : f ≠ 0)
  [hSmooth : Smooth (divisorToBase (WittVector p k) (n + 1) f hf)]
  (hpd : ¬p ∣ d) (hd2 : 2 ≤ d) (hp : n + 1 < p)

include h0 hSmooth hpd hd2 hp

/-- The actual selected Griffiths family spans the entire generic-fiber top
de Rham cohomology in the large-prime range. -/
theorem wittGriffithsNumeratorFamily_span :
    Submodule.span F (Set.range (wittGriffithsNumeratorFamily F f hf hd (n + 1))) = ⊤ := by
  let H := (complementGlobalDeRhamComplex F (MvPolynomial.map (algebraMap W F) f)
    (hf.map (algebraMap W F)) hd).homology (n + 1)
  let T : Submodule F H :=
    Submodule.span F (Set.range (wittGriffithsNumeratorFamily F f hf hd (n + 1)))
  have hL : wittGriffithsNumeratorLattice F f hf hd ≤ T.restrictScalars W := by
    change wittGriffithsNumeratorSubmodule F f hf hd (n + 1) ≤ _
    rw [wittGriffithsNumeratorSubmodule_eq_span]
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨m, b, hb⟩ := exists_complementGlobalNumerator_class F
    (MvPolynomial.map (algebraMap W F) f) (hf.map (algebraMap W F))
    (wittEquation_map_ne_zero F f hf h0 hpd) hd x
  obtain ⟨r, hr, a, ha⟩ := complementNumeratorSpace_exists_integral_multiple W F b
  have he : complementNumeratorClass W F f hf hd m a = algebraMap W F r • x := by
    rw [complementNumeratorClass_eq_mapped_global, ha, map_smul, map_smul, hb]
  have hcut := complementNumeratorClass_factorial_mem F f hf hd h0 hpd hd2 m a
  have ht : ((m - 1).factorial : ℕ) • complementNumeratorClass W F f hf hd m a ∈ T := by
    simpa only [Submodule.restrictScalars_mem, Nat.cast_smul_eq_nsmul] using
      hL (complementNumerator_hA3 F f hf hd hp hcut)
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

/-- The specified integral span is a full lattice: its scalar span is the
whole actual top de Rham cohomology. -/
theorem wittGriffithsNumeratorLattice_span :
    Submodule.span F (wittGriffithsNumeratorLattice F f hf hd : Set
      ((complementGlobalDeRhamComplex F (MvPolynomial.map (algebraMap W F) f)
        (hf.map (algebraMap W F)) hd).homology (n + 1))) = ⊤ := by
  apply top_unique
  rw [← wittGriffithsNumeratorFamily_span F f hf hd h0 hpd hd2 hp]
  apply Submodule.span_mono
  rintro x ⟨i, rfl⟩
  exact wittGriffithsNumeratorClass_mem F f hf hd (Nat.le_of_lt_succ i.1.isLt) i.2

end Projective.DifferentialForms
