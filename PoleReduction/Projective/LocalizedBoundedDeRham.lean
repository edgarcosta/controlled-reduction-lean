import PoleReduction.DifferentialForms.LogarithmicLocalizedForms

/-!
# The actual de Rham differential preserves the degree pole bound

The degree-q bound is ordinary pole at most q. Logarithmic forms satisfy
this bound, including the regular function in degree zero. The proofs use
the original quotient rule and actual regular numerators.
-/

noncomputable section
set_option maxSynthPendingDepth 8

namespace Projective.DifferentialForms

open LogarithmicPrincipalParts LogarithmicLocalizedForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] numeratorCoefficientTower principalPartsIntermediateTower

universe u v
variable (R : Type u) (P A : Type v) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  (t : P) [IsLocalization.Away t A]

/-- An actual regular form satisfies every nonnegative ordinary pole bound. -/
theorem regularLocalizedForms_mem_localizedPoleForms (q m : Nat)
    (w : Forms R A q) (hw : w ∈ regularLocalizedForms R P A q) :
    w ∈ localizedPoleForms R P A t q m := by
  apply localizedPoleForms_mono R P A t q (Nat.zero_le m)
  obtain ⟨v, rfl⟩ := hw
  exact ⟨v, by simp [localizedPoleFormMap, formMapAlgebraLinear_apply]⟩

/-- Positive-degree logarithmic forms have ordinary pole at most one. -/
theorem logarithmicForms_mem_pole_one (q : Nat) (w : Forms R A (q + 1))
    (hw : w ∈ logarithmicForms R P A t (q + 1)) :
    w ∈ localizedPoleForms R P A t (q + 1) 1 := by
  obtain ⟨v, z, rfl⟩ := (mem_logarithmicForms_iff_regular_add R P A t q w).mp hw
  apply (localizedPoleForms R P A t (q + 1) 1).add_mem
  · exact regularLocalizedForms_mem_localizedPoleForms R P A t (q + 1) 1 _ ⟨v, rfl⟩
  · exact ⟨wedgeLeft R P q (KaehlerDifferential.D R P t) z, rfl⟩

/-- Logarithmic forms lie in the degree pole bound, including degree zero. -/
theorem logarithmicForms_mem_degreePole (q : Nat) (w : Forms R A q)
    (hw : w ∈ logarithmicForms R P A t q) :
    w ∈ localizedPoleForms R P A t q q := by
  cases q with
  | zero =>
      rw [logarithmicForms_zero] at hw
      exact regularLocalizedForms_mem_localizedPoleForms R P A t 0 0 w hw
  | succ q =>
      exact localizedPoleForms_mono R P A t (q + 1) (by omega)
        (logarithmicForms_mem_pole_one R P A t q w hw)

variable {sigma tau : Type*} [Finite sigma] [LinearOrder sigma]
  [Fintype tau] [LinearOrder tau]
  [Algebra (MvPolynomial sigma R) P] [IsScalarTower R (MvPolynomial sigma R) P]
  [Algebra (MvPolynomial tau R) A] [IsScalarTower R (MvPolynomial tau R) A]
  (f : MvPolynomial sigma R) [IsLocalization.Away f P]
  (g : MvPolynomial tau R) [IsLocalization.Away g A]

include f in
/-- The actual exterior derivative raises the ordinary pole bound by at most one. -/
theorem exteriorDerivative_mem_localizedPoleForms (q m : Nat) (w : Forms R A q)
    (hw : w ∈ localizedPoleForms R P A t q m) :
    exteriorDerivative R A g q w ∈ localizedPoleForms R P A t (q + 1) (m + 1) := by
  let : Fintype sigma := Fintype.ofFinite sigma
  obtain ⟨v, rfl⟩ := hw
  exact ⟨poleNumeratorDifferential R P f t q m v,
    (exteriorDerivative_localizedPoleFormMap R P A f g t q m v).symm⟩

end Projective.DifferentialForms
