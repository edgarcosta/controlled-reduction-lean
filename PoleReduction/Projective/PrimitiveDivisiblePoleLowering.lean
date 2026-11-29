import PoleReduction.Projective.PrimitiveSyzygyPoleLowering
import PoleReduction.Projective.PrimitiveEulerNormalization

/-! # Actual primitive pole lowering when the leading gradient pairing is divisible by f

Euler normalization removes the multiple of f. The resulting genuine syzygy
then has an actual global primitive one pole lower with the same derivative.
Only the displayed integer inverses are used; no primitive normal-form theorem
or cohomological independence is assumed.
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

set_option maxHeartbeats 1600000 in
-- Elaboration crosses the actual global localization and descent maps.
/-- Removing the Euler multiple preserves the actual global exterior derivative. -/
theorem complementGlobalJacobianPrimitive_normalize (s : ℕ)
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((s : ℤ) * (d : ℤ) - (n + 1 : ℕ)))
    (b : complementNumeratorSpace R n d s)
    (hab : ∑ i, a i * pderiv i f = f * b.val)
    (u : R) (hu : u * (d : R) = 1) :
    ∃ (h : Fin (n + 2) → Coordinates R (n + 1))
      (hh : ∀ i, (h i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
        ((s : ℤ) * (d : ℤ) - (n + 1 : ℕ))),
      (∑ i, h i * pderiv i f = 0) ∧
      complementGlobalDerivative R f hf hd n
          (complementGlobalJacobianPrimitive R f hf hd s a ha) =
        complementGlobalDerivative R f hf hd n
          (complementGlobalJacobianPrimitive R f hf hd s h hh) := by
  obtain ⟨h, hh, hcycle, hdiv⟩ := homogeneous_primitive_euler_normalization R f hf
    s a ha b.val b.property hab u hu
  have hdiv' : complementNumeratorDivergence R s h hh =
      complementNumeratorDivergence R s a ha - s • b := Subtype.ext hdiv
  have ha' := complementGlobalJacobianPrimitive_derivative R f hf hd s
    (complementNumeratorRaise R f hf s b) a ha hab
  have hh' := complementGlobalJacobianPrimitive_derivative R f hf hd s 0 h hh hcycle
  refine ⟨h, hh, hcycle, ?_⟩
  rw [ha', hh', map_zero, nsmul_zero, zero_sub,
    complementGlobalNumeratorLinear_raise, hdiv', map_sub, map_nsmul]
  abel

variable (hpowers : ∀ i, ∃ e : ℕ,
  X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j f))

include hpowers

set_option maxHeartbeats 1600000 in
-- Elaboration crosses the actual global localization and descent maps.
/-- One actual primitive pole is removed when its leading gradient pairing is
divisible by f and both required integers are units in the base. -/
theorem complementGlobalJacobianPrimitive_lower_divisible (k : ℕ)
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      (((k + 1 : ℕ) : ℤ) * (d : ℤ) - (n + 1 : ℕ)))
    (b : complementNumeratorSpace R n d (k + 1))
    (hab : ∑ i, a i * pderiv i f = f * b.val)
    (u v : R) (hu : u * (d : R) = 1) (hv : v * (k : R) = 1) :
    ∃ (c : Fin (n + 2) → Coordinates R (n + 1))
      (hc : ∀ i, (c i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
        ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ))),
      numeratorDivergence R c = 0 ∧
      complementGlobalDerivative R f hf hd n
          (complementGlobalJacobianPrimitive R f hf hd (k + 1) a ha) =
        complementGlobalDerivative R f hf hd n
          ((-v) • complementGlobalJacobianPrimitive R f hf hd k c hc) := by
  obtain ⟨h, hh, hcycle, he⟩ := complementGlobalJacobianPrimitive_normalize R f hf hd
    (k + 1) a ha b hab u hu
  obtain ⟨c, hc, _, hz, hlow⟩ := complementGlobalJacobianPrimitive_lower_syzygy R f hf hd
    hpowers k h hh hcycle v hv
  exact ⟨c, hc, hz, he.trans hlow⟩

set_option maxHeartbeats 1600000 in
-- Elaboration crosses the actual global localization and descent maps.
/-- At pole one, the same divisibility makes the actual global derivative zero. -/
theorem complementGlobalJacobianPrimitive_one_divisible_derivative
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((d : ℤ) - (n + 1 : ℕ)))
    (b : complementNumeratorSpace R n d 1)
    (hab : ∑ i, a i * pderiv i f = f * b.val)
    (u : R) (hu : u * (d : R) = 1) :
    complementGlobalDerivative R f hf hd n
        (complementGlobalJacobianPrimitive R f hf hd 1 a
          (by simpa only [Nat.cast_one, one_mul] using ha)) =
      0 := by
  obtain ⟨h, hh, hcycle, he⟩ := complementGlobalJacobianPrimitive_normalize R f hf hd
    1 a (by simpa only [Nat.cast_one, one_mul] using ha) b hab u hu
  exact he.trans (complementGlobalJacobianPrimitive_one_syzygy_derivative R f hf hd hpowers
    h (by simpa only [Nat.cast_one, one_mul] using hh) hcycle)

end Projective.DifferentialForms
