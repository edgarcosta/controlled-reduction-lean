import PoleReduction.Projective.ChartCompletedNormalDeRham
import PoleReduction.Projective.CoefficientDeRham

/-!
# The coefficient de Rham complex on the actual divisor charts

The coefficient algebra is the original `DivisorChartRing`.  The polynomial
presentation of the ambient `ChartRing`, regularity of its actual equation,
and formal smoothness of the divisor chart are all supplied by the existing
geometry.  No degree, characteristic, or prime-to-degree condition is added.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- Retain the original chart coefficient actions through the normal-jet construction.
set_option maxRecDepth 2048

open AlgebraicGeometry CategoryTheory KaehlerDifferential

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] [IsDomain R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] DifferentialForms.formsScalarModule
  DifferentialForms.formsScalarTower DifferentialForms.formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
attribute [local instance 2100] deRhamChartCoefficientSMul
attribute [local instance] chartOrderedPolynomialAlgebra chartOrderedPolynomialTower
  chartOrderedPolynomialAwayOne

/-- Original relative exterior forms on the actual divisor chart. -/
abbrev DivisorChartExterior {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) (q : ℕ) :=
  DifferentialForms.Forms R (DivisorChartRing R n f hf i) q

/-- The actual coefficient exterior differential on each original divisor chart. -/
def chartCoefficientDifferential {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (q : ℕ) :
    DivisorChartExterior R n f hf i q →ₗ[R] DivisorChartExterior R n f hf i (q + 1) := by
  have := divisorChart_formallySmooth R n f hf i
  exact CoefficientDeRham.differential R (ChartRing R n i)
    (1 : MvPolynomial (Fin n) R) (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i) q

/-- The de Rham cochain complex of the actual divisor-chart coefficient algebra. -/
def chartCoefficientDeRhamComplex {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) : CochainComplex (ModuleCat R) ℕ := by
  have := divisorChart_formallySmooth R n f hf i
  exact CoefficientDeRham.complex R (ChartRing R n i)
    (1 : MvPolynomial (Fin n) R) (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i)

end Projective.Hypersurface
