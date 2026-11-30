import PoleReduction.Projective.PrimitiveNumerator
import PoleReduction.Projective.ComplementNumeratorInjectivity

/-! # Exact numerators for explicitly represented global primitives

Over a characteristic-zero field, the numerator of a top form that is the
derivative of a homogeneous global Jacobian primitive belongs to the actual
Jacobian ideal, regardless of the original primitive's pole order. The proof
lowers that pole order using actual global differential identities.

The separate representation theorem for an arbitrary global lower form is not
assumed here. This endpoint applies to the explicit global primitives already
constructed in the project.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open CategoryTheory KaehlerDifferential MvPolynomial
open scoped BigOperators

namespace Projective.DifferentialForms

open Hypersurface
variable (K : Type*) [Field K] [CharZero K] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Submodule.module

variable (f : Coordinates K (n + 1)) (hf : f.IsHomogeneous d) (hd : 0 < d)

include hf hd in
/-- Euler's identity puts the equation itself in its actual Jacobian ideal. -/
theorem homogeneous_equation_mem_jacobian :
    f ∈ Ideal.span (Set.range fun i => pderiv i f) := by
  let J := Ideal.span (Set.range fun i => pderiv i f)
  have hj : ∑ i, X i * pderiv i f ∈ J := by
    apply Ideal.sum_mem
    intro i _
    exact Ideal.mul_mem_left J _ (Ideal.subset_span (Set.mem_range_self i))
  have hj' : (d : K) • f ∈ J := by
    simpa only [hf.sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul] using hj
  have hu := (J.restrictScalars K).smul_mem (d : K)⁻¹ hj'
  change (d : K)⁻¹ • ((d : K) • f) ∈ J at hu
  change f ∈ J
  simpa only [smul_smul,
    inv_mul_cancel₀ (show (d : K) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)),
    one_smul] using hu

/-- The literal numerator of every displayed primitive derivative is in the Jacobian ideal. -/
theorem complementPrimitiveNumerator_mem_jacobian (s : ℕ)
    (a : Fin (n + 2) → Coordinates K (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((s : ℤ) * (d : ℤ) - (n + 1 : ℕ))) :
    (complementPrimitiveNumerator K f hf hd s a ha).val ∈
      Ideal.span (Set.range fun i => pderiv i f) := by
  let J := Ideal.span (Set.range fun i => pderiv i f)
  rw [complementPrimitiveNumerator_val]
  apply J.sub_mem
  · apply J.nsmul_mem
    apply Ideal.sum_mem
    intro i _
    exact Ideal.mul_mem_left J _ (Ideal.subset_span (Set.mem_range_self i))
  · exact Ideal.mul_mem_right _ _ (homogeneous_equation_mem_jacobian K f hf hd)

variable (hf0 : f ≠ 0)
include hf0

set_option maxHeartbeats 2400000 in
-- Elaboration crosses the actual global localization and descent maps.
/-- A fixed-pole numerator whose actual form lies one stage lower is a multiple of f,
and hence belongs to the Jacobian ideal. -/
theorem complementNumerator_mem_jacobian_of_previous_stage (m : ℕ)
    (b : complementNumeratorSpace K n d (m + 1))
    (hb : complementGlobalNumeratorLinear K f hf hd (m + 1) b ∈
      complementGeometricPoleForms K f hf (n + 1) m) :
    b.val ∈ Ideal.span (Set.range fun i => pderiv i f) := by
  obtain ⟨c, hc⟩ := exists_complementGlobalNumerator_of_geometricPole K f hf hf0 hd m
    (complementGlobalNumeratorLinear K f hf hd (m + 1) b) hb
  have he : b = complementNumeratorRaise K f hf m c := by
    apply complementGlobalNumeratorLinear_injective K f hf hf0 hd (m + 1)
    rw [complementGlobalNumeratorLinear_raise, hc]
  rw [he]
  exact Ideal.mul_mem_right c.val _ (homogeneous_equation_mem_jacobian K f hf hd)

set_option maxHeartbeats 2400000 in
-- Elaboration crosses the actual global localization and descent maps.
/-- If the derivative has no pole of order s+1, the gradient pairing is divisible
by f with an actual homogeneous quotient. -/
theorem complementPrimitive_pairing_divisible_of_bound (s : ℕ) (hs : 0 < s)
    (a : Fin (n + 2) → Coordinates K (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((s : ℤ) * (d : ℤ) - (n + 1 : ℕ)))
    (hb : complementGlobalDerivative K f hf hd n
        (complementGlobalJacobianPrimitive K f hf hd s a ha) ∈
      complementGeometricPoleForms K f hf (n + 1) s) :
    ∃ b : complementNumeratorSpace K n d s, ∑ i, a i * pderiv i f = f * b.val := by
  obtain ⟨c, hc⟩ := exists_complementGlobalNumerator_of_geometricPole K f hf hf0 hd s
    (complementGlobalDerivative K f hf hd n
      (complementGlobalJacobianPrimitive K f hf hd s a ha)) hb
  have hnum : complementPrimitiveNumerator K f hf hd s a ha =
      complementNumeratorRaise K f hf s c := by
    apply complementGlobalNumeratorLinear_injective K f hf hf0 hd (s + 1)
    rw [← complementGlobalJacobianPrimitive_derivative_numerator,
      complementGlobalNumeratorLinear_raise, hc]
  have hval := congrArg Subtype.val hnum
  change s • (∑ i, a i * pderiv i f) - f * numeratorDivergence K a = f * c.val at hval
  have he : (s : K) • (∑ i, a i * pderiv i f) =
      f * (c.val + numeratorDivergence K a) := by
    rw [Nat.cast_smul_eq_nsmul]
    linear_combination hval
  refine ⟨(s : K)⁻¹ • (c + complementNumeratorDivergence K s a ha), ?_⟩
  change (∑ i, a i * pderiv i f) = f * ((s : K)⁻¹ • (c.val + numeratorDivergence K a))
  have h := congrArg (fun z => (s : K)⁻¹ • z) he
  simpa only [smul_smul,
    inv_mul_cancel₀ (show (s : K) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)),
    one_smul, ← mul_smul_comm] using h

variable (hpowers : ∀ i, ∃ e : ℕ,
  X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j f))
include hpowers

set_option maxHeartbeats 2400000 in
-- Elaboration crosses the actual global localization and descent maps.
/-- A numerator represented as the derivative of any displayed homogeneous global
primitive belongs to the Jacobian ideal. Its original primitive pole is unrestricted. -/
theorem numerator_mem_jacobian_of_explicit_global_primitive (m s : ℕ)
    (b : complementNumeratorSpace K n d m)
    (a : Fin (n + 2) → Coordinates K (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((s : ℤ) * (d : ℤ) - (n + 1 : ℕ)))
    (hexact : complementGlobalNumeratorLinear K f hf hd m b =
      complementGlobalDerivative K f hf hd n (complementGlobalJacobianPrimitive K f hf hd s a ha)) :
    b.val ∈ Ideal.span (Set.range fun i => pderiv i f) := by
  cases m with
  | zero =>
    have hb := complementNumeratorSpace_eq_zero_of_neg K 0 (n := n) (d := d) (by omega) b
    rw [hb]
    exact Ideal.zero_mem _
  | succ m =>
    induction s using Nat.strong_induction_on generalizing a with
    | h s ih =>
      by_cases hms : m + 1 ≤ s
      · have hs : 0 < s := by omega
        have hbound : complementGlobalDerivative K f hf hd n
            (complementGlobalJacobianPrimitive K f hf hd s a ha) ∈
            complementGeometricPoleForms K f hf (n + 1) s := by
          rw [← hexact]
          apply complementGeometricPoleForms_mono K f hf (n + 1) hms
          exact complementGlobalNumerator_range_le_geometricPoleForms K f hf hd (m + 1) ⟨b, rfl⟩
        obtain ⟨v, hv⟩ := complementPrimitive_pairing_divisible_of_bound
          K f hf hd hf0 s hs a ha hbound
        cases s with
        | zero => omega
        | succ k =>
          by_cases hk : k = 0
          · subst k
            have hz := complementGlobalJacobianPrimitive_one_divisible_derivative K f hf hd hpowers
              a (by simpa only [Nat.reduceAdd, Nat.cast_one, one_mul] using ha) v hv
              (d : K)⁻¹
              (inv_mul_cancel₀ (show (d : K) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)))
            have hb0 : b = 0 := by
              apply complementGlobalNumeratorLinear_injective K f hf hf0 hd (m + 1)
              rw [map_zero, hexact, hz]
            rw [hb0]
            exact Ideal.zero_mem _
          · obtain ⟨c, hc, _, he⟩ := complementGlobalJacobianPrimitive_lower_divisible
              K f hf hd hpowers
              k a ha v hv (d : K)⁻¹ (k : K)⁻¹
              (inv_mul_cancel₀ (show (d : K) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)))
              (inv_mul_cancel₀ (show (k : K) ≠ 0 from Nat.cast_ne_zero.mpr hk))
            apply ih k (by omega) (fun i => (-(k : K)⁻¹) • c i)
              (primitiveCoefficients_smul_homogeneous K k c hc (-(k : K)⁻¹))
            rw [complementGlobalJacobianPrimitive_derivative_smul, hexact, he, map_smul]
      · have hs : s ≤ m := by omega
        by_cases hsm : s = m
        · subst m
          have hb : b = complementPrimitiveNumerator K f hf hd s a ha := by
            apply complementGlobalNumeratorLinear_injective K f hf hf0 hd (s + 1)
            rw [hexact, complementGlobalJacobianPrimitive_derivative_numerator]
          rw [hb]
          exact complementPrimitiveNumerator_mem_jacobian K f hf hd s a ha
        · apply complementNumerator_mem_jacobian_of_previous_stage K f hf hd hf0 m b
          rw [hexact, complementGlobalJacobianPrimitive_derivative_numerator]
          apply complementGeometricPoleForms_mono K f hf (n + 1) (show s + 1 ≤ m by omega)
          exact complementGlobalNumerator_range_le_geometricPoleForms K f hf hd (s + 1)
            ⟨complementPrimitiveNumerator K f hf hd s a ha, rfl⟩

end Projective.DifferentialForms
