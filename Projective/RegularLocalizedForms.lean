import PoleReduction.DifferentialForms.LocalizedPrincipalParts

/-!
# Injective regular-form restriction from a localized polynomial ambient ring

A regular parameter acts injectively in every exterior degree because the
actual cotangent module has its localized coordinate basis. This transfers
regularity of the equation to injectivity of restriction to its complement.
The coefficient ring need not be a domain.
-/

noncomputable section

namespace Projective.DifferentialForms

universe u v w
variable (R : Type u) (P A : Type v) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {σ : Type w} [LinearOrder σ]
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  (g : MvPolynomial σ R) [IsLocalization.Away g P]
  (t : P) [IsLocalization.Away t A]

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

include g in
/-- A regular parameter in a polynomial localization is regular on all actual exterior forms. -/
theorem localizedPresentation_parameter_regular (q : ℕ)
    (ht : Function.Injective (fun x : P => t * x)) :
    IsSMulRegular (Forms R P q) t := by
  let b := (localizedCoordinateBasis R P g).exteriorPower q
  intro w z hwz
  apply b.repr.injective
  apply Finsupp.ext
  intro j
  have h := congrArg (fun v => b.repr v j) hwz
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  exact ht h

include g in
/-- Restriction to the parameter complement is injective in every exterior degree. -/
theorem localizedPresentation_formMap_injective (q : ℕ)
    (ht : Function.Injective (fun x : P => t * x)) :
    Function.Injective (formMapAlgebraLinear R P A q) :=
  formMapAlgebraLinear_injective_of_regular R P A t q
    (localizedPresentation_parameter_regular R P g t q ht)

end Projective.DifferentialForms
