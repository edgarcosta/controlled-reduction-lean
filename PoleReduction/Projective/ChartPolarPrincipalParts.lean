import PoleReduction.Projective.ChartPrincipalPartDeRham
import PoleReduction.DifferentialForms.PrincipalPartPolarCalculus

/-!
# Finite polar calculus on the original projective charts

The finite polar coordinates and coefficient differential use the original
chart and divisor-chart rings. Actual smoothness supplies the formal
smoothness required by the normal coordinates, and the nonzero homogeneous
equation supplies every regularity and injectivity hypothesis. All pole
orders and degree-zero coordinates are included.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- Original chart form modules retain the selected coefficient actions.
set_option maxRecDepth 2048

open AlgebraicGeometry

namespace Projective.Hypersurface

open DifferentialForms

universe u
variable (R : Type u) [CommRing R] [IsDomain R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower deRhamChartCoefficientSMul
attribute [local instance] chartOrderedPolynomialAlgebra chartOrderedPolynomialTower
  chartOrderedPolynomialAwayOne chartComplementOrderedAway

variable {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)
  [Smooth (divisorToBase R n f hf)] (i : Fin (n + 1))

/-- The actual positive-degree principal parts in increasing finite polar weights. -/
def chartPolarPrincipalPartCoordinates (q m : ℕ) :
    ChartPrincipalPartStage R n f hf i (q + 1) m ≃ₗ[R]
      (Fin m → DivisorChartExterior R n f hf i (q + 1)) ×
        (Fin m → DivisorChartExterior R n f hf i q) := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalPolarPrincipalPartCoordinates.finitePrincipalPartCoordinates R (ChartRing R n i)
    (chartEquation R n f hf i) (chartEquation_mul_injective R n f hf hf0 i)
    (ComplementChartRing R n f hf i) q m (chartRegularFormMap_injective R n f hf hf0 i (q + 1))

/-- The actual degree-zero principal parts in increasing finite polar weights. -/
def chartZeroPolarPrincipalPartCoordinates (m : ℕ) :
    ChartPrincipalPartStage R n f hf i 0 m ≃ₗ[R]
      (Fin m → DivisorChartExterior R n f hf i 0) := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalPolarPrincipalPartCoordinates.finiteZeroPrincipalPartCoordinates R (ChartRing R n i)
    (chartEquation R n f hf i) (chartEquation_mul_injective R n f hf hf0 i)
    (ComplementChartRing R n f hf i) m (chartRegularFormMap_injective R n f hf hf0 i 0)

/-- The selected residue coefficient on actual finite chart principal parts. -/
def chartPrincipalPartResidue (q m : ℕ) :
    ChartPrincipalPartStage R n f hf i (q + 1) (m + 1) →ₗ[R]
      DivisorChartExterior R n f hf i q := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalPolarPrincipalPartCoordinates.residueCandidate R (ChartRing R n i)
    (chartEquation R n f hf i) (chartEquation_mul_injective R n f hf hf0 i)
    (ComplementChartRing R n f hf i) q m (chartRegularFormMap_injective R n f hf hf0 i (q + 1))

end Projective.Hypersurface
