import PoleReduction.Projective.ChartPolarPrincipalParts
import PoleReduction.DifferentialForms.GeometricLogarithmicReduction

/-!
# Geometric logarithmic reduction on the original projective charts

The logarithmic condition is membership in the image of actual regular
forms wedged with the original `dt/t`. The input need only have logarithmic
differential. The explicit correction has one lower ordinary pole bound.
All integer multipliers remain visible; exact reduction is asserted only
when the required positive weights are units.

Actual smoothness, a nonzero homogeneous equation, and a domain base supply
the local geometric hypotheses. No degree-invertibility restriction occurs.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- The chart and divisor-chart quotient modules retain the original scalar actions.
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
  chartOrderedPolynomialAwayOne chartComplementOrderedAway

/-- Actual logarithmic forms modulo regular forms on the original complement chart. -/
def chartLogarithmicPrincipalParts {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) (q : ℕ) :
    Submodule (ChartRing R n i) (ChartPrincipalParts R n f hf i q) :=
  LogarithmicPrincipalParts.logarithmicPrincipalParts R (ChartRing R n i)
    (ComplementChartRing R n f hf i) (chartEquation R n f hf i) q

/-- The independently defined geometric logarithmic image is an actual chart cochain complex. -/
def chartLogarithmicDeRhamComplex {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) : CochainComplex (ModuleCat R) ℕ :=
  LogarithmicPrincipalParts.logarithmicComplex R (ChartRing R n i)
    (ComplementChartRing R n f hf i) (chartEquation R n f hf i)
    (1 : MvPolynomial (Fin n) R)
    (chartAlgEquivFin R n i (chartEquation R n f hf i))

variable {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)
  [Smooth (divisorToBase R n f hf)] (i : Fin (n + 1))

/-- The finite integral polar correction on the original chart,
with explicit weight coefficients. -/
def chartPolePrimitive (q m : ℕ) (c : Fin (m + 1) → R) :
    ChartPrincipalPartStage R n f hf i (q + 1) (m + 1) →ₗ[R]
      ChartPrincipalPartStage R n f hf i q m := by
  have := divisorChart_formallySmooth R n f hf i
  exact GeometricLogarithmicReduction.primitive R (ChartRing R n i)
    (ComplementChartRing R n f hf i) (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i)
    (chartRegularFormMap_injective R n f hf hf0 i) q m c

/-- Actual chart reduction using the lower integer weights
and explicit top-tangent vanishing. -/
theorem chartScaledLogarithmicReduction_of_top (q m : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ j : Fin m, c j.castSucc * ((j.val + 1 : ℕ) : R) = C)
    (x : ChartPrincipalPartStage R n f hf i (q + 1) (m + 1))
    (hx : (chartBoundedPrincipalPartDifferential R n f hf i (q + 1) (m + 1) x :
      ChartPrincipalParts R n f hf i (q + 2)) ∈ chartLogarithmicPrincipalParts R n f hf i (q + 2))
    (htop : C • (chartPolarPrincipalPartCoordinates R n f hf hf0 i q (m + 1) x).1
      (Fin.last m) = 0) :
    (C • (x : ChartPrincipalParts R n f hf i (q + 1)) -
      (chartBoundedPrincipalPartDifferential R n f hf i q m
        (chartPolePrimitive R n f hf hf0 i q m c x) :
          ChartPrincipalParts R n f hf i (q + 1))) ∈
      chartLogarithmicPrincipalParts R n f hf i (q + 1) := by
  have := divisorChart_formallySmooth R n f hf i
  exact GeometricLogarithmicReduction.scaled_reduction_of_top R (ChartRing R n i)
    (ComplementChartRing R n f hf i) (1 : MvPolynomial (Fin n) R)
    (chartAlgEquivFin R n i (chartEquation R n f hf i)) (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i)
    (chartRegularFormMap_injective R n f hf hf0 i) q m C c hc x hx htop

/-- Clearing the positive weights gives geometric logarithmic reduction
at every actual chart pole. -/
theorem chartScaledLogarithmicReduction (q m : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ j : Fin (m + 1), c j * ((j.val + 1 : ℕ) : R) = C)
    (x : ChartPrincipalPartStage R n f hf i (q + 1) (m + 1))
    (hx : (chartBoundedPrincipalPartDifferential R n f hf i (q + 1) (m + 1) x :
      ChartPrincipalParts R n f hf i (q + 2)) ∈ chartLogarithmicPrincipalParts R n f hf i (q + 2)) :
    (C • (x : ChartPrincipalParts R n f hf i (q + 1)) -
      (chartBoundedPrincipalPartDifferential R n f hf i q m
        (chartPolePrimitive R n f hf hf0 i q m c x) :
          ChartPrincipalParts R n f hf i (q + 1))) ∈
      chartLogarithmicPrincipalParts R n f hf i (q + 1) := by
  have := divisorChart_formallySmooth R n f hf i
  exact GeometricLogarithmicReduction.scaled_reduction R (ChartRing R n i)
    (ComplementChartRing R n f hf i) (1 : MvPolynomial (Fin n) R)
    (chartAlgEquivFin R n i (chartEquation R n f hf i)) (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i)
    (chartRegularFormMap_injective R n f hf hf0 i) q m C c hc x hx

/-- Unit positive weights give an actual correction with one lower pole
and logarithmic remainder. -/
theorem chartUnitLogarithmicReduction (q m : ℕ) (u : Fin (m + 1) → Rˣ)
    (hu : ∀ j : Fin (m + 1), (u j : R) = ((j.val + 1 : ℕ) : R))
    (x : ChartPrincipalPartStage R n f hf i (q + 1) (m + 1))
    (hx : (chartBoundedPrincipalPartDifferential R n f hf i (q + 1) (m + 1) x :
      ChartPrincipalParts R n f hf i (q + 2)) ∈ chartLogarithmicPrincipalParts R n f hf i (q + 2)) :
    ((x : ChartPrincipalParts R n f hf i (q + 1)) -
      (chartBoundedPrincipalPartDifferential R n f hf i q m
        (chartPolePrimitive R n f hf hf0 i q m (fun j => ↑((u j)⁻¹)) x) :
          ChartPrincipalParts R n f hf i (q + 1))) ∈
      chartLogarithmicPrincipalParts R n f hf i (q + 1) := by
  have := divisorChart_formallySmooth R n f hf i
  exact GeometricLogarithmicReduction.unit_reduction R (ChartRing R n i)
    (ComplementChartRing R n f hf i) (1 : MvPolynomial (Fin n) R)
    (chartAlgEquivFin R n i (chartEquation R n f hf i)) (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i)
    (chartRegularFormMap_injective R n f hf hf0 i) q m u hu x hx

end Projective.Hypersurface
