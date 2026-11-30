import PoleReduction.Projective.PrimitiveExactNumerator
import PoleReduction.Projective.GlobalPrimitiveRepresentation

/-! # The actual global exact kernel lies in the Jacobian ideal

Every actual global primitive has the homogeneous representation proved by the
cone construction. Combined with primitive pole lowering, this shows that the
kernel of the numerator map to actual global de Rham cohomology lies in the
actual Jacobian ideal. No presentation or exactness assumption is packaged as
auxiliary data.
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
  (hf0 : f ≠ 0)
  (hpowers : ∀ i, ∃ e : ℕ,
    X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j f))

include hf0 hpowers

set_option maxHeartbeats 1600000 in
-- Elaboration crosses the actual global localization and descent maps.
/-- Any actual exact global top form has numerator in the actual Jacobian ideal. -/
theorem numerator_mem_jacobian_of_global_exact (m : ℕ)
    (b : complementNumeratorSpace K n d m)
    (hexact : complementGlobalNumeratorLinear K f hf hd m b ∈
      LinearMap.range (complementGlobalDerivative K f hf hd n)) :
    b.val ∈ Ideal.span (Set.range fun i => pderiv i f) := by
  obtain ⟨w, hw⟩ := hexact
  obtain ⟨s, a, ha, he⟩ := exists_complementGlobalJacobianPrimitive K f hf hd
    (d : K)⁻¹
    (inv_mul_cancel₀ (show (d : K) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd))) w
  apply numerator_mem_jacobian_of_explicit_global_primitive K f hf hd hf0 hpowers m s b a ha
  rw [he]
  exact hw.symm

set_option maxHeartbeats 1600000 in
-- Elaboration crosses the actual global localization and descent maps.
/-- Vanishing in the homology of the actual global de Rham complex forces the
homogeneous numerator into the actual Jacobian ideal. -/
theorem numerator_mem_jacobian_of_globalClass_eq_zero (m : ℕ)
    (b : complementNumeratorSpace K n d m)
    (hzero : complementGlobalTopClass K f hf hd
      (complementGlobalNumeratorLinear K f hf hd m b) = 0) :
    b.val ∈ Ideal.span (Set.range fun i => pderiv i f) := by
  apply numerator_mem_jacobian_of_global_exact K f hf hd hf0 hpowers m b
  have he : complementGlobalTopClass K f hf hd
      (complementGlobalNumeratorLinear K f hf hd m b) =
      complementGlobalTopClass K f hf hd 0 := by
    simpa only [map_zero] using hzero
  simpa only [sub_zero] using
    (complementGlobalTopClass_eq_iff K f hf hd _ 0).mp he

set_option maxHeartbeats 1600000 in
-- Elaboration crosses the actual global localization and descent maps.
/-- Equal actual de Rham classes at one pole have equal Jacobian residue classes. -/
theorem numerator_sub_mem_jacobian_of_globalClass_eq (m : ℕ)
    (b c : complementNumeratorSpace K n d m)
    (heq : complementGlobalTopClass K f hf hd
        (complementGlobalNumeratorLinear K f hf hd m b) =
      complementGlobalTopClass K f hf hd
        (complementGlobalNumeratorLinear K f hf hd m c)) :
    b.val - c.val ∈ Ideal.span (Set.range fun i => pderiv i f) := by
  have hz : complementGlobalTopClass K f hf hd
      (complementGlobalNumeratorLinear K f hf hd m (b - c)) = 0 := by
    rw [map_sub, map_sub, heq, sub_self]
  exact numerator_mem_jacobian_of_globalClass_eq_zero K f hf hd hf0 hpowers m (b - c) hz

set_option maxHeartbeats 1600000 in
-- Elaboration crosses the actual global localization and descent maps.
/-- A top form cohomologous to a numerator at the preceding pole has zero
Jacobian residue at its original pole. -/
theorem numerator_mem_jacobian_of_globalClass_eq_previous_pole (m : ℕ)
    (b : complementNumeratorSpace K n d (m + 1))
    (c : complementNumeratorSpace K n d m)
    (heq : complementGlobalTopClass K f hf hd
        (complementGlobalNumeratorLinear K f hf hd (m + 1) b) =
      complementGlobalTopClass K f hf hd
        (complementGlobalNumeratorLinear K f hf hd m c)) :
    b.val ∈ Ideal.span (Set.range fun i => pderiv i f) := by
  have heq' : complementGlobalTopClass K f hf hd
        (complementGlobalNumeratorLinear K f hf hd (m + 1) b) =
      complementGlobalTopClass K f hf hd
        (complementGlobalNumeratorLinear K f hf hd (m + 1)
          (complementNumeratorRaise K f hf m c)) := by
    simpa only [complementGlobalNumeratorLinear_raise] using heq
  have he := numerator_sub_mem_jacobian_of_globalClass_eq K f hf hd hf0 hpowers
    (m + 1) b (complementNumeratorRaise K f hf m c) heq'
  change b.val - f * c.val ∈ Ideal.span (Set.range fun i => pderiv i f) at he
  have hfmem := Ideal.mul_mem_right c.val _ (homogeneous_equation_mem_jacobian K f hf hd)
  simpa only [sub_add_cancel] using (Ideal.add_mem _ he hfmem)

end Projective.DifferentialForms
