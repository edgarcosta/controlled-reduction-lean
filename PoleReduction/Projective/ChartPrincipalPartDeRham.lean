import PoleReduction.Projective.ChartCoefficientDeRham
import PoleReduction.DifferentialForms.ComplementChartAlgebra
import PoleReduction.DifferentialForms.PrincipalPartDifferential
import PoleReduction.DifferentialForms.NormalPrincipalPartCoordinates

/-!
# Principal-part differentials on the original projective charts

The regular ring is the homogeneous chart, and the localized ring is its
complement chart. Ordered polynomial coordinates define the quotient
differential and its pole bound. A nonzero homogeneous equation over a
domain makes regular-form restriction injective and identifies numerator
jets with bounded principal parts.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- The actual chart algebras retain their original coefficient-module actions.
set_option maxRecDepth 2048

open AlgebraicGeometry CategoryTheory

namespace Projective.Hypersurface

open DifferentialForms

universe u
variable (R : Type u) [CommRing R] [IsDomain R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower deRhamChartCoefficientSMul
attribute [local instance] chartOrderedPolynomialAlgebra chartOrderedPolynomialTower
  chartOrderedPolynomialAwayOne

/-- The ordered polynomial presentation of the actual complement works in every dimension. -/
local instance chartComplementOrderedAway {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) :
    IsLocalization.Away
      (chartAlgEquivFin R n i (chartEquation R n f hf i))
      (ComplementChartRing R n f hf i) := by
  apply IsLocalization.of_ringEquiv_left (chartAlgEquivFin R n i).symm.toRingEquiv
    (M₁ := Submonoid.powers (chartEquation R n f hf i))
    (M₂ := Submonoid.powers (chartAlgEquivFin R n i (chartEquation R n f hf i)))
  · rw [Submonoid.map_powers]
    congr 1
    exact (chartAlgEquivFin R n i).symm_apply_apply _
  · intro a
    rfl

/-- Actual complement-chart forms modulo the image of original regular chart forms. -/
abbrev ChartPrincipalParts {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) (q : ℕ) :=
  LocalizedPrincipalParts R (ChartRing R n i) (ComplementChartRing R n f hf i) q

/-- An actual bounded pole stage in the original chart principal parts. -/
abbrev ChartPrincipalPartStage {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) (q m : ℕ) :=
  polePrincipalParts R (ChartRing R n i) (ComplementChartRing R n f hf i)
    (chartEquation R n f hf i) q m

/-- The actual quotient exterior differential on an original complement chart. -/
def chartPrincipalPartDifferential {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) (q : ℕ) :
    ChartPrincipalParts R n f hf i q →ₗ[R] ChartPrincipalParts R n f hf i (q + 1) :=
  principalPartDifferential R (ChartRing R n i) (ComplementChartRing R n f hf i)
    (1 : MvPolynomial (Fin n) R)
    (chartAlgEquivFin R n i (chartEquation R n f hf i)) q

/-- The actual bounded differential raises the original chart pole bound by one. -/
def chartBoundedPrincipalPartDifferential {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) (q m : ℕ) :
    ChartPrincipalPartStage R n f hf i q m →ₗ[R]
      ChartPrincipalPartStage R n f hf i (q + 1) (m + 1) :=
  boundedPrincipalPartDifferential R (ChartRing R n i) (ComplementChartRing R n f hf i)
    (1 : MvPolynomial (Fin n) R)
    (chartAlgEquivFin R n i (chartEquation R n f hf i)) (chartEquation R n f hf i) q m

/-- The regular-form image has the expected injective restriction in all exterior degrees. -/
theorem chartRegularFormMap_injective {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (i : Fin (n + 1)) (q : ℕ) :
    Function.Injective (formMapAlgebraLinear R (ChartRing R n i)
      (ComplementChartRing R n f hf i) q) := by
  let b := (localizedCoordinateBasis R (ChartRing R n i)
    (1 : MvPolynomial (Fin n) R)).exteriorPower q
  apply formMapAlgebraLinear_injective_of_regular R (ChartRing R n i)
    (ComplementChartRing R n f hf i) (chartEquation R n f hf i) q
  intro w z hwz
  apply b.repr.injective
  apply Finsupp.ext
  intro j
  have h := congrArg (fun v => b.repr v j) hwz
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  exact chartEquation_mul_injective R n f hf hf0 i h

/-- Actual numerator jets identify with bounded principal parts on the original chart. -/
def chartPoleNumeratorEquiv {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (i : Fin (n + 1)) (q m : ℕ) :
    PoleNumeratorJet R (ChartRing R n i) (chartEquation R n f hf i) q m ≃ₗ[ChartRing R n i]
      ChartPrincipalPartStage R n f hf i q m :=
  poleNumeratorJetEquivPrincipalParts R (ChartRing R n i)
    (ComplementChartRing R n f hf i) (chartEquation R n f hf i) q m
    (chartRegularFormMap_injective R n f hf hf0 i q)

end Projective.Hypersurface
