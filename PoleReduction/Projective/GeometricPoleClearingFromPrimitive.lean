import PoleReduction.Projective.ComplementGeometricPoleComparison
import PoleReduction.DifferentialForms.ConditionalLeastExponent

/-!
# Transport of an actual bounded representative equation to the geometric lattice

The two actual global forms and their generic global primitive determine
equality in the existing top de Rham cohomology. Taking the original
integral pole images gives the corresponding clearing inclusion.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true

namespace Projective.DifferentialForms

open Hypersurface
universe u
variable (R F : Type u) [CommRing R] [Field F] [Algebra R F] {n d : Nat}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance] complementCoefficientAlgebra complementCoefficientTower
  complementBaseChangeAlgebra complementBaseChangeTower
  baseChangeModuleCatModule baseChangeModuleCatTower
variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) (hd : 0 < d)

set_option maxHeartbeats 800000 in
-- Compare the original form and homology coefficient actions through the class map.
/-- An actual global generic primitive transports the integral form bound to
the independently defined geometric cohomological filtration. -/
theorem complementGeometricPoleSubmodule_clears_of_globalPrimitives (p m b e : Nat)
    (hrep : ∀ (omega : Forms R (ComplementRing R (n + 1) f) (n + 1)),
      omega ∈ complementGeometricPoleForms R f hf (n + 1) m →
      ∃ eta : Forms R (ComplementRing R (n + 1) f) (n + 1),
        eta ∈ complementGeometricPoleForms R f hf (n + 1) b ∧
        ∃ xi : Forms F
          (ComplementRing F (n + 1) (MvPolynomial.map (algebraMap R F) f)) n,
          (p : F) ^ e • complementBaseChangeForm R F f (n + 1) omega =
            complementBaseChangeForm R F f (n + 1) eta +
              complementGlobalDerivative F (MvPolynomial.map (algebraMap R F) f)
                (hf.map (algebraMap R F)) hd n xi) :
    Clears (complementGeometricPoleSubmodule R f hf F hd)
      (complementGeometricPoleSubmodule R f hf F hd b) p m e := by
  rintro _ ⟨_, ⟨omega, homega, rfl⟩, rfl⟩
  obtain ⟨eta, heta, xi, hxi⟩ := hrep omega homega
  refine ⟨complementGlobalTopClass R f hf hd eta, ⟨eta, heta, rfl⟩, ?_⟩
  rw [complementBaseChangeTopMap_class, complementBaseChangeTopMap_class]
  change complementGlobalTopClass F (MvPolynomial.map (algebraMap R F) f)
      (hf.map (algebraMap R F)) hd (complementBaseChangeForm R F f (n + 1) eta) =
    algebraMap R F ((p : R) ^ e) •
      complementGlobalTopClass F (MvPolynomial.map (algebraMap R F) f)
        (hf.map (algebraMap R F)) hd (complementBaseChangeForm R F f (n + 1) omega)
  have hclass : complementGlobalTopClass F (MvPolynomial.map (algebraMap R F) f)
      (hf.map (algebraMap R F)) hd
        ((p : F) ^ e • complementBaseChangeForm R F f (n + 1) omega) =
      complementGlobalTopClass F (MvPolynomial.map (algebraMap R F) f)
        (hf.map (algebraMap R F)) hd (complementBaseChangeForm R F f (n + 1) eta) := by
    apply (complementGlobalTopClass_eq_iff F (MvPolynomial.map (algebraMap R F) f)
      (hf.map (algebraMap R F)) hd _ _).mpr
    exact ⟨xi, (eq_sub_iff_add_eq).mpr ((add_comm _ _).trans hxi.symm)⟩
  have hsmul := (complementGlobalTopClass F (MvPolynomial.map (algebraMap R F) f)
    (hf.map (algebraMap R F)) hd).map_smul ((p : F) ^ e)
      (complementBaseChangeForm R F f (n + 1) omega)
  simpa only [map_pow, map_natCast] using hclass.symm.trans hsmul

end Projective.DifferentialForms
