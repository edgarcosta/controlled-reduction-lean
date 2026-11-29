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

/-- The chart coefficient differential has the standard weighted exact-wedge rule. -/
theorem chartCoefficientDifferential_weighted_exact_wedge {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (q : ℕ) (a : DivisorChartRing R n f hf i)
    (w : Fin q → DivisorChartRing R n f hf i) :
    chartCoefficientDifferential R n f hf hf0 i q
        (a • exteriorPower.ιMulti (DivisorChartRing R n f hf i) q
          (fun j => D R (DivisorChartRing R n f hf i) (w j))) =
      exteriorPower.ιMulti (DivisorChartRing R n f hf i) (q + 1)
        (Fin.cons (D R (DivisorChartRing R n f hf i) a)
          (fun j => D R (DivisorChartRing R n f hf i) (w j))) := by
  have := divisorChart_formallySmooth R n f hf i
  exact CoefficientDeRham.differential_weighted_exact_wedge R (ChartRing R n i)
    (1 : MvPolynomial (Fin n) R) (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i) q a w

/-- Uniqueness refers to actual chart coefficient forms and their `R`-linear maps. -/
theorem chartCoefficientDifferential_unique {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (q : ℕ)
    (g : DivisorChartExterior R n f hf i q →ₗ[R]
      DivisorChartExterior R n f hf i (q + 1))
    (hg : ∀ (a : DivisorChartRing R n f hf i) (w : Fin q → DivisorChartRing R n f hf i),
      g (a • exteriorPower.ιMulti (DivisorChartRing R n f hf i) q
          (fun j => D R (DivisorChartRing R n f hf i) (w j))) =
        exteriorPower.ιMulti (DivisorChartRing R n f hf i) (q + 1)
          (Fin.cons (D R (DivisorChartRing R n f hf i) a)
            (fun j => D R (DivisorChartRing R n f hf i) (w j)))) :
    g = chartCoefficientDifferential R n f hf hf0 i q := by
  have := divisorChart_formallySmooth R n f hf i
  exact CoefficientDeRham.differential_unique R (ChartRing R n i)
    (1 : MvPolynomial (Fin n) R) (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i) q g hg

/-- The actual divisor-chart coefficient differential squares to zero. -/
theorem chartCoefficientDifferential_sq {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (q : ℕ) (w : DivisorChartExterior R n f hf i q) :
    chartCoefficientDifferential R n f hf hf0 i (q + 1)
      (chartCoefficientDifferential R n f hf hf0 i q w) = 0 := by
  have := divisorChart_formallySmooth R n f hf i
  exact CoefficientDeRham.differential_sq R (ChartRing R n i)
    (1 : MvPolynomial (Fin n) R) (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i) q w

/-- In degree zero the differential is the universal derivation of the actual
divisor-chart coefficient algebra. -/
theorem chartCoefficientDifferential_zero {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (a : DivisorChartRing R n f hf i) :
    chartCoefficientDifferential R n f hf hf0 i 0
        ((exteriorPower.zeroEquiv (DivisorChartRing R n f hf i)
          (KaehlerDifferential R (DivisorChartRing R n f hf i))).symm a) =
      (exteriorPower.oneEquiv (DivisorChartRing R n f hf i)
        (KaehlerDifferential R (DivisorChartRing R n f hf i))).symm
          (D R (DivisorChartRing R n f hf i) a) := by
  have := divisorChart_formallySmooth R n f hf i
  exact CoefficientDeRham.differential_zero R (ChartRing R n i)
    (1 : MvPolynomial (Fin n) R) (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i) a

/-- The de Rham cochain complex of the actual divisor-chart coefficient algebra. -/
def chartCoefficientDeRhamComplex {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) : CochainComplex (ModuleCat R) ℕ := by
  have := divisorChart_formallySmooth R n f hf i
  exact CoefficientDeRham.complex R (ChartRing R n i)
    (1 : MvPolynomial (Fin n) R) (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i)

theorem chartCoefficientDeRhamComplex_d {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (q : ℕ) :
    (chartCoefficientDeRhamComplex R n f hf hf0 i).d q (q + 1) =
      ModuleCat.ofHom (chartCoefficientDifferential R n f hf hf0 i q) := by
  have := divisorChart_formallySmooth R n f hf i
  exact CoefficientDeRham.complex_d R (ChartRing R n i)
    (1 : MvPolynomial (Fin n) R) (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i) q

end Projective.Hypersurface
