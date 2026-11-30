import PoleReduction.Projective.GriffithsFilteredIndependence
import PoleReduction.Projective.GlobalExactNumerator

/-! # Independence of the actual selected Griffiths classes

Smoothness of the Witt divisor and the prime-to-degree condition imply that
coordinate powers lie in the field Jacobian ideal. The actual global primitive
representation and pole lowering then control the global exact kernel. The
filtered argument proves independence of the selected monomial classes in
actual global de Rham cohomology, with no kernel hypothesis left over.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 2048
open MvPolynomial AlgebraicGeometry

namespace Projective.DifferentialForms

open Hypersurface
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
variable (K : Type u) [Field K] [CharZero K] [Algebra (WittVector p k) K] {n d : ℕ}
variable (f : MvPolynomial (Fin (n + 2)) (WittVector p k))
  (hf : f.IsHomogeneous d) (h0 : f ≠ 0)
  [hSmooth : Smooth (divisorToBase (WittVector p k) (n + 1) f hf)]
  (hpd : ¬p ∣ d) (hd : 0 < d)
include hf h0 hSmooth hpd

/-- The actual global numerator kernel is contained in the Jacobian ideal on
the characteristic-zero field fiber of a smooth prime-to-degree Witt divisor. -/
theorem witt_numerator_mem_jacobian_of_globalClass_eq_zero (m : ℕ)
    (b : complementNumeratorSpace K n d m)
    (hzero : complementGlobalTopClass K (map (algebraMap (WittVector p k) K) f)
      (hf.map (algebraMap (WittVector p k) K)) hd
      (complementGlobalNumeratorLinear K (map (algebraMap (WittVector p k) K) f)
        (hf.map (algebraMap (WittVector p k) K)) hd m b) = 0) :
    b.val ∈ Ideal.span (Set.range fun i => pderiv i
      (map (algebraMap (WittVector p k) K) f)) :=
  numerator_mem_jacobian_of_globalClass_eq_zero K _ _ hd
    (wittEquation_map_ne_zero K f hf h0 hpd)
    (wittJacobian_coordinate_powers_on_field K f hf h0 hpd) m b hzero

/-- The selected monomial classes are independent across every pole order in
actual global de Rham cohomology. -/
theorem wittGriffithsNumeratorClass_sigma_linearIndependent :
    LinearIndependent K (fun i : Σ m : ℕ,
      Koszul.wittJacobianMonomialIndex f ((m : ℤ) * d - (n + 2 : ℕ)) =>
        wittGriffithsNumeratorClass K f hf hd i.1 i.2) :=
  wittGriffithsNumeratorClass_sigma_linearIndependent_of_kernel_control K f hf h0 hpd hd
    (witt_numerator_mem_jacobian_of_globalClass_eq_zero K f hf h0 hpd hd)

/-- Every finite selected Griffiths family is independent in actual global
cohomology over the characteristic-zero receiving field. -/
theorem wittGriffithsNumeratorFamily_linearIndependent (r : ℕ) :
    LinearIndependent K (wittGriffithsNumeratorFamily K f hf hd r) :=
  wittGriffithsNumeratorFamily_linearIndependent_of_kernel_control K f hf h0 hpd hd
    (witt_numerator_mem_jacobian_of_globalClass_eq_zero K f hf h0 hpd hd) r

end Projective.DifferentialForms
