import PoleReduction.Projective.JacobianSyzygyDivergence
import PoleReduction.DifferentialForms.ComplementNumeratorReduction

/-! # Lowering the actual global primitive of a homogeneous Jacobian syzygy

The algebraic skew-syzygy calculation is applied to the existing descended
global primitives. It preserves the actual global exterior derivative while
lowering the primitive's pole by one. Division is made explicit: the statement
over an integral base requires that the lower pole factor be a unit.

At pole one the resulting lower-degree coefficients vanish, so the derivative
of the original syzygy primitive is zero. These results do not assume a normal
form for arbitrary global lower forms.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open CategoryTheory KaehlerDifferential MvPolynomial
open scoped BigOperators

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Submodule.module

variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) (hd : 0 < d)
variable (hpowers : ∀ i, ∃ e : ℕ,
  X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j f))

include hf hd hpowers

/-- A homogeneous tangent coefficient vector has explicit divergence-free
coefficients at the next lower pole, with the exact divergence identity. -/
theorem complementSyzygy_lower_coefficients (k : ℕ)
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      (((k + 1 : ℕ) : ℤ) * (d : ℤ) - (n + 1 : ℕ)))
    (hcycle : ∑ i, a i * pderiv i f = 0) :
    ∃ c : Fin (n + 2) → Coordinates R (n + 1),
      (∀ i, (c i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
        ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ))) ∧
      (∑ i, c i * pderiv i f = numeratorDivergence R a) ∧
      numeratorDivergence R c = 0 := by
  have hdeg : (((k + 1 : ℕ) : ℤ) * (d : ℤ) - (n + 1 : ℕ)) -
      ((d - 1 : ℕ) : ℤ) - 1 = (k : ℤ) * (d : ℤ) - (n + 1 : ℕ) := by
    rw [Nat.cast_sub hd]
    push_cast
    ring
  simpa only [hdeg, numeratorDivergence] using
    Koszul.homogeneous_jacobian_syzygy_divergence f hf hpowers
    a ((((k + 1 : ℕ) : ℤ) * (d : ℤ)) - (n + 1 : ℕ)) ha hcycle

set_option maxHeartbeats 1600000 in
-- Elaboration crosses the actual global localization and descent maps.
/-- Once the highest-pole coefficient is a gradient syzygy, its actual global
primitive can be replaced by one pole lower with the same exterior derivative. -/
theorem complementGlobalJacobianPrimitive_lower_syzygy (k : ℕ)
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      (((k + 1 : ℕ) : ℤ) * (d : ℤ) - (n + 1 : ℕ)))
    (hcycle : ∑ i, a i * pderiv i f = 0)
    (u : R) (hu : u * (k : R) = 1) :
    ∃ (c : Fin (n + 2) → Coordinates R (n + 1))
      (hc : ∀ i, (c i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
        ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ))),
      (∑ i, c i * pderiv i f = numeratorDivergence R a) ∧
      numeratorDivergence R c = 0 ∧
      complementGlobalDerivative R f hf hd n
          (complementGlobalJacobianPrimitive R f hf hd (k + 1) a ha) =
        complementGlobalDerivative R f hf hd n
          ((-u) • complementGlobalJacobianPrimitive R f hf hd k c hc) := by
  obtain ⟨c, hc, he, hz⟩ := complementSyzygy_lower_coefficients R f hf hd hpowers k a ha hcycle
  have hhigh := complementGlobalJacobianPrimitive_derivative R f hf hd (k + 1) 0 a ha hcycle
  have hlow := complementGlobalJacobianPrimitive_derivative R f hf hd k
    (complementNumeratorDivergence R (k + 1) a ha) c hc he
  have hcdiv : complementNumeratorDivergence R k c hc = 0 := Subtype.ext hz
  refine ⟨c, hc, he, hz, ?_⟩
  rw [hhigh, map_zero, nsmul_zero, zero_sub, map_smul, hlow, hcdiv, map_zero,
    sub_zero, ← Nat.cast_smul_eq_nsmul R, smul_smul, neg_mul, hu, neg_one_smul]

set_option maxHeartbeats 1600000 in
-- Elaboration crosses the actual global localization and descent maps.
/-- At pole one the syzygy divergence vanishes by its negative-degree
coefficient certificate. The derivative is therefore actually zero globally. -/
theorem complementGlobalJacobianPrimitive_one_syzygy_derivative (a : Fin (n + 2) →
    Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((d : ℤ) - (n + 1 : ℕ)))
    (hcycle : ∑ i, a i * pderiv i f = 0) :
    complementGlobalDerivative R f hf hd n
        (complementGlobalJacobianPrimitive R f hf hd 1 a
          (by simpa only [Nat.cast_one, one_mul] using ha)) =
      0 := by
  have ha' : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      (((0 + 1 : ℕ) : ℤ) * (d : ℤ) - (n + 1 : ℕ)) := by
    simpa only [Nat.reduceAdd, Nat.cast_one, one_mul] using ha
  obtain ⟨c, hc, he, _⟩ := complementSyzygy_lower_coefficients R f hf hd hpowers 0 a ha' hcycle
  have hc0 (i : Fin (n + 2)) : c i = 0 :=
    Koszul.coefficientsHomogeneous_eq_zero_of_neg 0
      ((0 : ℤ) * (d : ℤ) - (n + 1 : ℕ)) (by omega)
      (c i) (hc i)
  have hdiv : numeratorDivergence R a = 0 := by
    rw [← he]
    simp only [hc0, zero_mul, Finset.sum_const_zero]
  have hdiv' : complementNumeratorDivergence R 1 a ha' = 0 := Subtype.ext hdiv
  rw [complementGlobalJacobianPrimitive_derivative R f hf hd 1 0 a ha' hcycle, hdiv']
  simp only [map_zero, nsmul_zero, sub_zero]

end Projective.DifferentialForms
