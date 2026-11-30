import PoleReduction.DifferentialForms.ProjectiveJacobian
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# The Jacobian ideal on a field fiber

Geometric smoothness and an invertible degree imply that every coordinate has
a positive power in the Jacobian ideal over the original field, by the
Nullstellensatz over an algebraically closed extension. The quotient is finite
over that field. Regularity of the partials and the Hilbert series are separate
steps; neither follows here merely from the finite-dimensional conclusion.
-/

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

theorem finite_quotient_of_coordinate_powers (J : Ideal (Coordinates R n))
    (h : ∀ i : Fin (n + 1), ∃ N : ℕ, 0 < N ∧ (X i) ^ N ∈ J) :
    Module.Finite R (Coordinates R n ⧸ J) := by
  have hX (i : Fin (n + 1)) : IsIntegral R (Ideal.Quotient.mk J (X i)) := by
    obtain ⟨N, _, hN⟩ := h i
    refine ⟨Polynomial.X ^ N, Polynomial.monic_X.pow N, ?_⟩
    change Polynomial.aeval (Ideal.Quotient.mk J (X i)) (Polynomial.X ^ N) = 0
    simp only [map_pow, Polynomial.aeval_X]
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact hN
  have : Algebra.IsIntegral R (Coordinates R n ⧸ J) := by
    constructor
    intro x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction g using MvPolynomial.induction_on with
    | C a => exact isIntegral_algebraMap
    | add g h hg hh => simpa only [map_add] using hg.add hh
    | mul_X g i hg => simpa only [map_mul] using hg.mul (hX i)
  exact Algebra.IsIntegral.finite

theorem finite_jacobian_quotient_of_smooth [IsDomain R] {d : ℕ}
    (f : Coordinates R n) (hf : f.IsHomogeneous d) (h0 : f ≠ 0)
    [Smooth (divisorToBase R n f hf)]
    {K : Type v} {L : Type w} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    (c : R →+* K) (hd : (d : L) ≠ 0) :
    Module.Finite K (Coordinates K n ⧸ jacobianIdeal K n (MvPolynomial.map c f)) :=
  finite_quotient_of_coordinate_powers K n _
    (coordinate_powers_mem_jacobian_of_smooth R n f hf h0 c hd)

end Projective.Hypersurface
