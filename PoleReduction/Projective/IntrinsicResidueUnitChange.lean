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

@[simp]
theorem divisorUnitEquiv_mk (p : P) :
    divisorUnitEquiv R P t u (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ p := rfl

/-- Formal smoothness of the divisor is retained under the actual quotient identification. -/
theorem unitMulFormallySmooth [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})] :
    Algebra.FormallySmooth R (P ⧸ Ideal.span {((u : P) * t)}) :=
  Algebra.FormallySmooth.of_equiv (divisorUnitEquiv R P t u).symm

/-- Multiplication by the unit multiple remains injective whenever the original parameter is. -/
theorem unitMul_injective (ht : Function.Injective (t * ·)) :
    Function.Injective (((u : P) * t) * ·) := by
  intro x y hxy
  apply ht
  apply u.isUnit.mul_right_inj.mp
  simpa only [mul_assoc] using hxy

/-- Actual form restriction is preserved by the actual divisor quotient identification. -/
theorem divisorUnitEquiv_formMap (q : ℕ) (w : Forms R P q) :
    formMapOfHom R (P ⧸ Ideal.span {((u : P) * t)}) (P ⧸ Ideal.span {t})
        (divisorUnitEquiv R P t u).toAlgHom q
        (formMap R P (P ⧸ Ideal.span {((u : P) * t)}) q w) =
      formMap R P (P ⧸ Ideal.span {t}) q w := by
  have h := LocalizedFormRestriction.formMapOfHom_regular
    R P (P ⧸ Ideal.span {((u : P) * t)}) P (P ⧸ Ideal.span {t})
    (AlgHom.id R P) (divisorUnitEquiv R P t u).toAlgHom (fun _ => rfl) q w
  simpa only [formMapOfHom_id_general, LinearMap.id_apply] using h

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

/-- The regular error in the unit-change formula vanishes in the actual quotient. -/
theorem logarithmicUnitEquiv_generator (q : ℕ) (w : Forms R P q) :
    logarithmicUnitEquiv R P t u A q (logarithmicGenerator R P A ((u : P) * t) q w) =
      logarithmicGenerator R P A t q w := by
  apply Subtype.ext
  rw [logarithmicUnitEquiv_coe, logarithmicGenerator_coe, logarithmicGenerator_coe]
  exact UnitEquationChange.logarithmicMap_unit_mul R P A t u q w

variable [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))
  (hinj : ∀ q, Function.Injective (formMapAlgebraLinear R P A q))

attribute [local instance] unitMulFormallySmooth

/-- Intrinsic residue is unchanged by a unit multiple, through the actual divisor map. -/
theorem residue_unit_mul (q : ℕ)
    (x : logarithmicPrincipalParts R P A ((u : P) * t) (q + 1)) :
    residue R P A t ht hinj q (logarithmicUnitEquiv R P t u A q x) =
      formMapOfHom R (P ⧸ Ideal.span {((u : P) * t)}) (P ⧸ Ideal.span {t})
        (divisorUnitEquiv R P t u).toAlgHom q
        (residue R P A ((u : P) * t) (unitMul_injective P t u ht) hinj q x) := by
  obtain ⟨w, rfl⟩ := logarithmicGenerator_surjective R P A ((u : P) * t) q x
  rw [logarithmicUnitEquiv_generator, residue_generator, residue_generator,
    divisorUnitEquiv_formMap]

end Projective.IntrinsicResidueUnitChange
