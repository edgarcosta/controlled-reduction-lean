import PoleReduction.DifferentialForms.LocalizedPrincipalParts
import PoleReduction.DifferentialForms.NilpotentModuleCompletion
import PoleReduction.DifferentialForms.FiniteAdicQuotients

/-! # Completion preserves bounded principal-part modules

Every principal part of pole at most `m` is killed by the `m`th power of the
local equation. Completion of this module is canonically the same module.
Finite quotients of the completed regular-form module also identify with the
actual principal parts. These are module-level statements; no identification
with ordinary Kaehler forms of a truncated ring, or construction of continuous
differential-coordinate decompositions, is asserted.
-/

noncomputable section

namespace Projective.DifferentialForms

universe u v
variable (R : Type u) (P A : Type v) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
variable (f : P) [IsLocalization.Away f A]
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

/-- A bounded principal-part module is killed by the corresponding equation power. -/
theorem polePrincipalParts_smul_eq_zero (q m : ℕ)
    (x : polePrincipalParts R P A f q m) : f ^ m • x = 0 := by
  apply Subtype.ext
  exact polePrincipalParts_annihilated R P A f q m x.val x.property

/-- Completion of the actual bounded principal-part module changes no elements. -/
def polePrincipalPartsCompletionEquiv (q m : ℕ) :
    polePrincipalParts R P A f q m ≃ₗ[P]
      AdicCompletion (Ideal.span {f}) (polePrincipalParts R P A f q m) :=
  principalNilpotentModuleCompletionEquiv P (polePrincipalParts R P A f q m) f m
    (polePrincipalParts_smul_eq_zero R P A f q m)

/-- The equivalence is the original canonical map to completion. -/
@[simp]
theorem polePrincipalPartsCompletionEquiv_apply (q m : ℕ)
    (x : polePrincipalParts R P A f q m) :
    polePrincipalPartsCompletionEquiv R P A f q m x =
      AdicCompletion.of (Ideal.span {f}) (polePrincipalParts R P A f q m) x := rfl

/-- Denominator multiples are exactly the corresponding ideal-power submodule. -/
theorem poleNumeratorMultiples_eq_idealPower (q m : ℕ) :
    poleNumeratorMultiples R P f q m =
      (Ideal.span {f}) ^ m • (⊤ : Submodule P (Forms R P q)) := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  ext w
  rw [Submodule.mem_smul_pointwise_iff_exists]
  change (∃ v : Forms R P q, f ^ m • v = w) ↔ _
  simp only [Submodule.mem_top, true_and]

/-- A finite quotient of the completed regular-form module. -/
abbrev CompletedPoleNumeratorJet (q m : ℕ) :=
  AdicCompletion (Ideal.span {f}) (Forms R P q) ⧸
    ((Ideal.span {f}) ^ m •
      (⊤ : Submodule P (AdicCompletion (Ideal.span {f}) (Forms R P q))))

/-- Completion does not change any finite regular-numerator jet. -/
def completedPoleNumeratorJetEquiv (q m : ℕ) :
    CompletedPoleNumeratorJet R P f q m ≃ₗ[P] PoleNumeratorJet R P f q m :=
  (adicCompletionQuotientEquiv P (Ideal.span {f}) (Forms R P q)
    (Submodule.fg_span_singleton f) m).trans
    (Submodule.quotEquivOfEq _ _ (poleNumeratorMultiples_eq_idealPower R P f q m).symm)

/-- Completed regular numerators modulo the displayed equation power give
exactly the actual bounded principal parts. -/
def completedPoleNumeratorJetEquivPrincipalParts (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A q)) :
    CompletedPoleNumeratorJet R P f q m ≃ₗ[P] polePrincipalParts R P A f q m :=
  (completedPoleNumeratorJetEquiv R P f q m).trans
    (poleNumeratorJetEquivPrincipalParts R P A f q m hinj)

/-- The completed comparison sends an original numerator to its original actual
principal part, so it gives a lifting theorem for completed finite principal parts. -/
@[simp]
theorem completedPoleNumeratorJetEquivPrincipalParts_mk_of (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A q)) (w : Forms R P q) :
    (completedPoleNumeratorJetEquivPrincipalParts R P A f q m hinj
      (((Ideal.span {f}) ^ m •
        (⊤ : Submodule P (AdicCompletion (Ideal.span {f}) (Forms R P q)))).mkQ
          (AdicCompletion.of (Ideal.span {f}) (Forms R P q) w)) :
        LocalizedPrincipalParts R P A q) = polePrincipalPartMap R P A f q m w := rfl

end Projective.DifferentialForms
