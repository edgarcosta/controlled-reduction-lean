import PoleReduction.DifferentialForms.ProjectiveJacobian
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Coordinate powers in the Jacobian ideal of a smooth fiber -/

noncomputable section
open MvPolynomial AlgebraicGeometry

namespace Projective.Hypersurface
universe u v w
variable (R : Type u) [CommRing R] (n : ℕ)

def jacobianIdeal (f : Coordinates R n) : Ideal (Coordinates R n) :=
  Ideal.span (Set.range (fun i => pderiv i f))

theorem jacobian_zeroLocus_of_smooth [IsDomain R] {d : ℕ}
    (f : Coordinates R n) (hf : f.IsHomogeneous d) (h0 : f ≠ 0)
    [Smooth (divisorToBase R n f hf)]
    {K : Type v} {L : Type w} [Field K] [Field L] [Algebra K L]
    (c : R →+* K) (hd : (d : L) ≠ 0)
    (x : Fin (n + 1) → L) (hx : x ∈ zeroLocus L (jacobianIdeal K n (MvPolynomial.map c f))) :
    x = 0 := by
  by_contra hx0
  obtain ⟨j, hj⟩ := no_common_projective_zero_of_partials R n f hf h0
    ((algebraMap K L).comp c) hd x hx0
  have hp := hx (pderiv j (MvPolynomial.map c f)) (Ideal.subset_span ⟨j, rfl⟩)
  apply hj
  simpa only [pderiv_map, aeval_def, coe_eval₂Hom, eval₂_map] using hp

theorem coordinate_powers_mem_jacobian_of_smooth [IsDomain R] {d : ℕ}
    (f : Coordinates R n) (hf : f.IsHomogeneous d) (h0 : f ≠ 0)
    [Smooth (divisorToBase R n f hf)]
    {K : Type v} {L : Type w} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    (c : R →+* K) (hd : (d : L) ≠ 0) (i : Fin (n + 1)) :
    ∃ N : ℕ, 0 < N ∧ (X i) ^ N ∈ jacobianIdeal K n (MvPolynomial.map c f) := by
  have hxi : X i ∈ (jacobianIdeal K n (MvPolynomial.map c f)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    simp [jacobian_zeroLocus_of_smooth R n f hf h0 c hd x hx]
  obtain ⟨N, hN⟩ := Ideal.mem_radical_iff.mp hxi
  refine ⟨N + 1, Nat.zero_lt_succ N, ?_⟩
  rw [pow_succ']
  exact Ideal.mul_mem_left _ _ hN

end Projective.Hypersurface
