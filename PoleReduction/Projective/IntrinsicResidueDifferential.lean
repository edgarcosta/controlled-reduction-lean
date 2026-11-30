import PoleReduction.Projective.IntrinsicLogarithmicResidue
import PoleReduction.DifferentialForms.LogarithmicLocalizedForms
import PoleReduction.DifferentialForms.PrincipalPartPolarCalculus

/-!
# The normal-first sign for intrinsic logarithmic residue

The intrinsic residue on geometric logarithmic principal parts agrees with
the selected finite residue at every permitted pole bound. Its differential
therefore has the normal-first minus sign with respect to the actual divisor
de Rham differential. No new differential or residue model is introduced.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

namespace Projective.IntrinsicLogarithmicResidue

open DifferentialForms LogarithmicPrincipalParts

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower

universe uR uP
variable (R : Type uR) (P A : Type uP) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  (t : P) [IsLocalization.Away t A]
  [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))
  (hinj : ∀ q, Function.Injective (formMapAlgebraLinear R P A q))

/-- On an actual logarithmic principal part, every finite-stage residue is
the intrinsic residue, independently of the permitted pole bound. -/
theorem residue_eq_candidate (q m : ℕ)
    (x : polePrincipalParts R P A t (q + 1) (m + 1))
    (hx : (x : LocalizedPrincipalParts R P A (q + 1)) ∈
      logarithmicPrincipalParts R P A t (q + 1)) :
    residue R P A t ht hinj q ⟨x, hx⟩ =
      NormalPolarPrincipalPartCoordinates.residueCandidate
        R P t ht A q m (hinj (q + 1)) x := by
  obtain ⟨w, hw⟩ := hx
  have hstage : logarithmicStageMap R P A t q m w = x := Subtype.ext hw
  have hlog : (⟨x, ⟨w, hw⟩⟩ : logarithmicPrincipalParts R P A t (q + 1)) =
      logarithmicGenerator R P A t q w := Subtype.ext hw.symm
  rw [hlog, ← hstage, residue_generator,
    logarithmicStageMap_eq_residueSection R P A t ht hinj,
    PrincipalPartPolarCalculus.residue_residueSection,
    NormalJetDivisorEvaluation.coefficientAtDivisor_eq_formMap]

section Differential

variable {σ τ : Type*} [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ R) A] [IsScalarTower R (MvPolynomial τ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ R) [IsLocalization.Away g A]

/-- Intrinsic residue anticommutes with the actual exterior differential,
using the original divisor coefficient de Rham complex. -/
theorem residue_logarithmicDifferential (q : ℕ)
    (x : logarithmicPrincipalParts R P A t (q + 1)) :
    residue R P A t ht hinj (q + 1)
        (logarithmicDifferential R P A t f g (q + 1) x) =
      -CoefficientDeRham.differential R P f t ht q
        (residue R P A t ht hinj q x) := by
  let X := logarithmicToPoleOne R P A t q x
  let Y := boundedPrincipalPartDifferential R P A f g t (q + 1) 1 X
  have hY : (Y : LocalizedPrincipalParts R P A (q + 2)) ∈
      logarithmicPrincipalParts R P A t (q + 2) :=
    differential_mem_logarithmicPrincipalParts R P A t f g (q + 1) x x.property
  have hsame : (⟨Y, hY⟩ : logarithmicPrincipalParts R P A t (q + 2)) =
      logarithmicDifferential R P A t f g (q + 1) x := by
    apply Subtype.ext
    rfl
  rw [← hsame, residue_eq_candidate R P A t ht hinj (q + 1) 1 Y hY]
  exact PrincipalPartPolarCalculus.residue_boundedDifferential
    R P A f g t ht hinj q 0 X

/-- The same normal-first sign on actual logarithmic forms, before passing
to principal parts, with the actual localized exterior derivative. -/
theorem residue_exteriorDerivative (q : ℕ) (w : Forms R A (q + 1))
    (hw : w ∈ LogarithmicLocalizedForms.logarithmicForms R P A t (q + 1)) :
    residue R P A t ht hinj (q + 1)
        ⟨(regularLocalizedForms R P A (q + 2)).mkQ (exteriorDerivative R A g (q + 1) w),
          LogarithmicLocalizedForms.exteriorDerivative_mem_logarithmicForms
            R P A t f g (q + 1) w hw⟩ =
      -CoefficientDeRham.differential R P f t ht q
        (residue R P A t ht hinj q ⟨(regularLocalizedForms R P A (q + 1)).mkQ w, hw⟩) :=
  residue_logarithmicDifferential R P A t ht hinj f g q
    ⟨(regularLocalizedForms R P A (q + 1)).mkQ w, hw⟩

end Differential

end Projective.IntrinsicLogarithmicResidue
