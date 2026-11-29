import PoleReduction.Projective.FormsScalarExtension

/-! # Coefficient scalars under the actual relative form map -/

noncomputable section

namespace Projective.DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

variable (R S A B : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]

/-- Original coefficient scalars become their images in the new coefficient ring. -/
theorem relativeFormMap_coefficient_smul (q : Nat) (r : R) (w : Forms R A q) :
    relativeFormMap R S A B q (r • w) =
      algebraMap R S r • relativeFormMap R S A B q w := by
  change relativeFormMap R S A B q ((algebraMap R A r) • w) =
    (algebraMap S B (algebraMap R S r)) • relativeFormMap R S A B q w
  rw [relativeFormMap_smul, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

end Projective.DifferentialForms
