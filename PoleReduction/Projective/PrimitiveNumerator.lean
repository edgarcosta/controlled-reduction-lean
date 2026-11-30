import PoleReduction.Projective.PrimitiveDivisiblePoleLowering

/-! # The literal homogeneous numerator of a global primitive's derivative

The derivative of the existing descended primitive is represented at one
fixed pole by s*sum(a_i*f_i)-f*div(a). This makes comparison and cancellation
of primitive poles a statement about actual homogeneous polynomials.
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

/-- The actual gradient pairing of a homogeneous primitive coefficient vector. -/
def complementPrimitiveGradient (s : ℕ)
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((s : ℤ) * (d : ℤ) - (n + 1 : ℕ))) :
    complementNumeratorSpace R n d (s + 1) :=
  ⟨∑ i, a i * pderiv i f, by
    apply Submodule.sum_mem
    intro i _
    change (a i * pderiv i f).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) _
    have hi := (ha i).mul (Koszul.homogeneous_int_of_nat (hf.pderiv (i := i)))
    convert hi using 1
    rw [Nat.cast_sub hd]
    push_cast
    ring⟩

/-- The actual numerator of the derivative at pole s+1. -/
def complementPrimitiveNumerator (s : ℕ)
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((s : ℤ) * (d : ℤ) - (n + 1 : ℕ))) :
    complementNumeratorSpace R n d (s + 1) :=
  s • complementPrimitiveGradient R f hf hd s a ha -
    complementNumeratorRaise R f hf s (complementNumeratorDivergence R s a ha)

theorem complementPrimitiveNumerator_val (s : ℕ)
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((s : ℤ) * (d : ℤ) - (n + 1 : ℕ))) :
    (complementPrimitiveNumerator R f hf hd s a ha).val =
      s • (∑ i, a i * pderiv i f) - f * numeratorDivergence R a := rfl

set_option maxHeartbeats 1600000 in
-- Elaboration crosses the actual global localization and descent maps.
/-- The explicit polynomial is the numerator of the actual global derivative. -/
theorem complementGlobalJacobianPrimitive_derivative_numerator (s : ℕ)
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((s : ℤ) * (d : ℤ) - (n + 1 : ℕ))) :
    complementGlobalDerivative R f hf hd n (complementGlobalJacobianPrimitive R f hf hd s a ha) =
      complementGlobalNumeratorLinear R f hf hd (s + 1)
        (complementPrimitiveNumerator R f hf hd s a ha) := by
  rw [complementGlobalJacobianPrimitive_derivative R f hf hd s
    (complementPrimitiveGradient R f hf hd s a ha) a ha rfl]
  simp only [complementPrimitiveNumerator, map_sub, map_nsmul,
    complementGlobalNumeratorLinear_raise]

/-- Scalar multiplication preserves the prescribed homogeneous primitive degrees. -/
theorem primitiveCoefficients_smul_homogeneous (s : ℕ)
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((s : ℤ) * (d : ℤ) - (n + 1 : ℕ))) (r : R) (i : Fin (n + 2)) :
    (r • a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((s : ℤ) * (d : ℤ) - (n + 1 : ℕ)) :=
  (Koszul.coefficientSpace R (Fin (n + 2)) _).smul_mem r (ha i)

theorem complementPrimitiveNumerator_smul (s : ℕ)
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((s : ℤ) * (d : ℤ) - (n + 1 : ℕ))) (r : R) :
    complementPrimitiveNumerator R f hf hd s (fun i => r • a i)
        (primitiveCoefficients_smul_homogeneous R s a ha r) =
      r • complementPrimitiveNumerator R f hf hd s a ha := by
  apply Subtype.ext
  simp only [Submodule.coe_smul, complementPrimitiveNumerator_val,
    numeratorDivergence, smul_mul_assoc,
    Derivation.map_smul, ← Finset.smul_sum, smul_sub, mul_smul_comm]
  rw [smul_comm s r]

set_option maxHeartbeats 1600000 in
-- Elaboration crosses the actual global localization and descent maps.
/-- Scaling coefficient vectors scales the actual derivative, with no coefficient choices. -/
theorem complementGlobalJacobianPrimitive_derivative_smul (s : ℕ)
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((s : ℤ) * (d : ℤ) - (n + 1 : ℕ))) (r : R) :
    complementGlobalDerivative R f hf hd n
        (complementGlobalJacobianPrimitive R f hf hd s (fun i => r • a i)
          (primitiveCoefficients_smul_homogeneous R s a ha r)) =
      r • complementGlobalDerivative R f hf hd n
        (complementGlobalJacobianPrimitive R f hf hd s a ha) := by
  rw [complementGlobalJacobianPrimitive_derivative_numerator,
    complementGlobalJacobianPrimitive_derivative_numerator, complementPrimitiveNumerator_smul,
    map_smul]

end Projective.DifferentialForms
