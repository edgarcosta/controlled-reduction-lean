import PoleReduction.Projective.DivisorScalarExtension
import PoleReduction.Projective.FormsScalarExtension

/-!
# Actual divisor restriction commutes with coefficient extension

The square uses the original quotient map on the integral divisor and the
literal quotient of the tensor ambient algebra on the generic fiber. It
identifies the residue numerators in mixed local reduction as extensions of
actual integral divisor forms.
-/

noncomputable section
set_option maxSynthPendingDepth 8

open scoped TensorProduct

namespace Projective.LocalParameterBaseChange

open DifferentialForms

attribute [local instance] Algebra.TensorProduct.rightAlgebra divisorAlgebra divisorScalarTower
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

universe u
variable (R S P : Type u) [CommRing R] [CommRing S] [CommRing P]
  [Algebra R S] [Algebra R P] (t : P)

local notation "PS" => S ⊗[R] P
local notation "B" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "BS" => PS ⧸ Ideal.span (Singleton.singleton (parameter R S P t))

/-- Restricting an extended ambient form to the actual generic divisor is
the extension of its restriction to the actual integral divisor. -/
theorem divisor_formMap_scalarExtension (q : ℕ) (w : Forms R P q) :
    formMap S PS BS q (relativeFormMap R S P PS q w) =
      relativeFormMap R S B BS q (formMap R P B q w) := by
  exact relativeFormMap_naturality R S P PS B BS
    (IsScalarTower.toAlgHom R P B) (IsScalarTower.toAlgHom S PS BS)
    (divisor_commutes R S P t) q w

/-- Each divisor residue numerator obtained from an integral regular ambient
form lies in the image of the actual integral divisor form module. -/
theorem divisor_formMap_mem_integral_image (q : ℕ) (w : Forms R P q) :
    ∃ b : Forms R B q,
      relativeFormMap R S B BS q b =
        formMap S PS BS q (relativeFormMap R S P PS q w) :=
  ⟨formMap R P B q w, (divisor_formMap_scalarExtension R S P t q w).symm⟩

end Projective.LocalParameterBaseChange
