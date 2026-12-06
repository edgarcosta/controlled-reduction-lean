import PoleReduction.DifferentialForms.SheafDeRham

/-! Exterior differentiation under coefficient extension retains the coefficient derivative. -/

noncomputable section
open Projective.DifferentialForms KaehlerDifferential
namespace Projective.GeometricCohomology

section Coefficient
variable (R S A B : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]
  [Algebra.IsPushout R S A B]

theorem relativeFormsBaseChange_differential (q : Nat) (b : B) (w : Forms R A q) :
    generalExteriorDerivative S B q
      (relativeFormsBaseChangeEquiv R S A B q (TensorProduct.tmul A b w)) =
    wedgeLeft S B q (D S B b)
      (relativeFormsBaseChangeEquiv R S A B q (TensorProduct.tmul A 1 w)) +
      SMul.smul b (relativeFormsBaseChangeEquiv R S A B (q+1)
        (TensorProduct.tmul A 1 (generalExteriorDerivative R A q w))) := by
  simp only [relativeFormsBaseChangeEquiv_tmul_eq, one_smul]
  rw [generalExteriorDerivative_smul, generalExteriorDerivative_baseChange]
  rfl

theorem relativeFormsBaseChange_differential_unit (q : Nat) (w : Forms R A q) :
    generalExteriorDerivative S B q
      (relativeFormsBaseChangeEquiv R S A B q (TensorProduct.tmul A 1 w)) =
    relativeFormsBaseChangeEquiv R S A B (q+1)
      (TensorProduct.tmul A 1 (generalExteriorDerivative R A q w)) := by
  simp only [relativeFormsBaseChangeEquiv_tmul_eq, one_smul]
  exact (generalExteriorDerivative_baseChange R A S B q w).symm

theorem relativeFormsBaseChange_differential_scalar (q : Nat) (s : S) (w : Forms R A q) :
    generalExteriorDerivative S B q
      (relativeFormsBaseChangeEquiv R S A B q
        (TensorProduct.tmul A (algebraMap S B s) w)) =
    SMul.smul (algebraMap S B s) (relativeFormsBaseChangeEquiv R S A B (q+1)
      (TensorProduct.tmul A 1 (generalExteriorDerivative R A q w))) := by
  simpa only [Derivation.map_algebraMap, map_zero, LinearMap.zero_apply, zero_add] using
    relativeFormsBaseChange_differential R S A B q (algebraMap S B s) w

end Coefficient
end Projective.GeometricCohomology
