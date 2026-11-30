import PoleReduction.Projective.IntrinsicResidueNaturality
import PoleReduction.Projective.UnitEquationChange

/-!
# Intrinsic residue under a unit change of equation

The equality of actual geometric logarithmic principal-part modules and
the equality of divisor ideals identify the two residue maps. The target
formal smoothness and parameter regularity are derived from the original
ones. The comparison retains actual divisor form pullback and uses no
agreement between independently selected normal coordinates.
-/

noncomputable section
set_option maxSynthPendingDepth 8

namespace Projective.IntrinsicResidueUnitChange

open DifferentialForms LogarithmicPrincipalParts IntrinsicLogarithmicResidue

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
attribute [local instance 2100] NormalJetExterior.formIntermediateTower
attribute [local instance] UnitEquationChange.unitMulIsLocalization

universe uR uP
variable (R : Type uR) (P : Type uP) [CommRing R] [CommRing P] [Algebra R P]
  (t : P) (u : Pˣ)

/-- The actual divisor ideals are equal after multiplying the equation by a unit. -/
theorem divisorIdeal_unit_mul : Ideal.span {((u : P) * t)} = Ideal.span {t} :=
  Ideal.span_singleton_mul_left_unit u.isUnit t

/-- The divisor algebra identification is the identity on every ambient residue class. -/
def divisorUnitEquiv : (P ⧸ Ideal.span {((u : P) * t)}) ≃ₐ[R] P ⧸ Ideal.span {t} :=
  Ideal.quotientEquivAlgOfEq R (divisorIdeal_unit_mul P t u)

variable (A : Type uP) [CommRing A] [Algebra R A] [Algebra P A]
  [IsScalarTower R P A] [IsLocalization.Away t A]

/-- Identify the same actual geometric logarithmic principal parts for the two equations. -/
def logarithmicUnitEquiv (q : ℕ) :
    logarithmicPrincipalParts R P A ((u : P) * t) (q + 1) ≃ₗ[P]
      logarithmicPrincipalParts R P A t (q + 1) :=
  LinearEquiv.ofEq _ _ (UnitEquationChange.logarithmicPrincipalParts_unit_mul R P A t u (q + 1))

@[simp]
theorem logarithmicUnitEquiv_coe (q : ℕ)
    (x : logarithmicPrincipalParts R P A ((u : P) * t) (q + 1)) :
    (logarithmicUnitEquiv R P t u A q x : LocalizedPrincipalParts R P A (q + 1)) = x :=
  LinearEquiv.coe_ofEq_apply
    (UnitEquationChange.logarithmicPrincipalParts_unit_mul R P A t u (q + 1)) x

end Projective.IntrinsicResidueUnitChange
