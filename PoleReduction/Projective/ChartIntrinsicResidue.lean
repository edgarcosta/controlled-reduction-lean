import PoleReduction.Projective.IntrinsicResidueUnitChange
import PoleReduction.Projective.ChartLogarithmicReduction
import PoleReduction.Projective.OverlapPoleRestriction

/-!
# Intrinsic residue on the original projective charts and overlaps

For a nonzero homogeneous equation over a domain, smoothness of its
projective divisor supplies the residue equivalences on the original
charts and overlaps. Overlap restriction uses the common left equation;
unit change identifies the two logarithmic quotients.

No characteristic or degree-invertibility condition is imposed.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- Original homogeneous chart and overlap rings retain their coefficient-module actions.
set_option maxRecDepth 2048

open AlgebraicGeometry

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts IntrinsicLogarithmicResidue

universe u
variable (R : Type u) [CommRing R] [IsDomain R] (n : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower deRhamChartCoefficientSMul deRhamOverlapCoefficientSMul
attribute [local instance] complementOverlapLeftAlgHomParameterIsLocalization
  complementOverlapRightParameterIsLocalization complementOverlapRightAlgHomParameterIsLocalization
  UnitEquationChange.unitMulIsLocalization

variable {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d) (i j : Fin (n + 1))

local notation "Pi" => ChartRing R n i
local notation "Pj" => ChartRing R n j
local notation "Ai" => ComplementChartRing R n f hf i
local notation "Aj" => ComplementChartRing R n f hf j
local notation "O" => OverlapRing R n i j
local notation "C" => ComplementOverlapRing R n f hf i j
local notation "ti" => chartEquation R n f hf i
local notation "tj" => chartEquation R n f hf j
local notation "tL" => overlapEquation R n f hf i j
local notation "tR" => overlapRight R n i j tj
local notation "LP" => overlapLeftAlgHom R n i j
local notation "RP" => overlapRightAlgHom R n i j
local notation "L" => complementOverlapLeft R n f hf i j
local notation "M" => complementOverlapRight R n f hf i j

/-- The actual geometric logarithmic principal parts on the original overlap. -/
def overlapLogarithmicPrincipalParts (q : ℕ) : Submodule O (LocalizedPrincipalParts R O C q) :=
  logarithmicPrincipalParts R O C tL q

/-- The original left restriction on the actual geometric logarithmic quotient. -/
def overlapLogarithmicPrincipalPartsLeft (q : ℕ) :
    chartLogarithmicPrincipalParts R n f hf i (q + 1) →ₗ[R]
      overlapLogarithmicPrincipalParts R n f hf i j (q + 1) :=
  IntrinsicResidueNaturality.logarithmicRestriction R Pi Ai O C LP L
    (complementOverlapLeft_map R n f hf i j) ti q

/-- The actual left divisor-chart restriction to the original overlap divisor. -/
def overlapDivisorLeft : DivisorChartRing R n f hf i →ₐ[R] OverlapDivisorRing R n f hf i j :=
  IntrinsicResidueNaturality.divisorRestriction R Pi O LP ti

omit [IsDomain R] in
/-- The actual right logarithmic generator equals its left-equation generator in the quotient. -/
theorem overlapRight_logarithmicMap_eq_left (q : ℕ) (w : Forms R O q) :
    logarithmicMap R O C tR q w = logarithmicMap R O C tL q w := by
  simpa only [overlap_left_eq_unit_mul_right R n f hf i j] using
    (UnitEquationChange.logarithmicMap_unit_mul R O C tR
      (overlapEquationUnit R n d i j) q w).symm

omit [IsDomain R] in
/-- Both actual overlap equations give the same geometric logarithmic principal parts. -/
theorem overlapLogarithmicPrincipalParts_equations (q : ℕ) :
    logarithmicPrincipalParts R O C tL q = logarithmicPrincipalParts R O C tR q := by
  simpa only [overlap_left_eq_unit_mul_right R n f hf i j] using
    UnitEquationChange.logarithmicPrincipalParts_unit_mul R O C tR
      (overlapEquationUnit R n d i j) q

/-- The original right restriction lands in the same actual logarithmic quotient. -/
def overlapLogarithmicPrincipalPartsRight (q : ℕ) :
    chartLogarithmicPrincipalParts R n f hf j (q + 1) →ₗ[R]
      overlapLogarithmicPrincipalParts R n f hf i j (q + 1) :=
  ((Submodule.inclusion
    (overlapLogarithmicPrincipalParts_equations R n f hf i j (q + 1)).ge).restrictScalars R).comp
      (IntrinsicResidueNaturality.logarithmicRestriction R Pj Aj O C RP M
        (complementOverlapRight_map R n f hf i j) tj q)

omit [IsDomain R] in
/-- Right restriction retains the original regular numerator after the actual unit comparison. -/
theorem overlapLogarithmicPrincipalPartsRight_generator (q : ℕ) (w : Forms R Pj q) :
    overlapLogarithmicPrincipalPartsRight R n f hf i j q (logarithmicGenerator R Pj Aj tj q w) =
      logarithmicGenerator R O C tL q (formMapOfHom R Pj O RP q w) :=
  Subtype.ext ((IntrinsicResidueNaturality.principalPartRestriction_logarithmicMap
    R Pj Aj O C RP M (complementOverlapRight_map R n f hf i j) tj q w).trans
      (overlapRight_logarithmicMap_eq_left R n f hf i j q (formMapOfHom R Pj O RP q w)))

variable (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]

/-- Intrinsic residue on an original complement chart, valued in its actual divisor forms. -/
def chartIntrinsicResidue (q : ℕ) :
    chartLogarithmicPrincipalParts R n f hf i (q + 1) ≃ₗ[R]
      Forms R (DivisorChartRing R n f hf i) q := by
  have := divisorChart_formallySmooth R n f hf i
  exact residueEquiv R Pi Ai ti (chartEquation_mul_injective R n f hf hf0 i)
    (chartRegularFormMap_injective R n f hf hf0 i) q

/-- Intrinsic residue on the original overlap with its actual left divisor equation. -/
def overlapIntrinsicResidue (q : ℕ) :
    overlapLogarithmicPrincipalParts R n f hf i j (q + 1) ≃ₗ[R]
      Forms R (OverlapDivisorRing R n f hf i j) q := by
  have := overlapDivisor_formallySmooth R n f hf i j
  exact residueEquiv R O C tL (overlapEquation_mul_injective R n f hf hf0 i j)
    (overlapRegularFormMap_injective R n f hf hf0 i j) q

/-- The overlap residue retains the actual ambient-to-divisor form restriction. -/
theorem overlapIntrinsicResidue_generator (q : ℕ) (w : Forms R O q) :
    overlapIntrinsicResidue R n f hf i j hf0 q (logarithmicGenerator R O C tL q w) =
      formMap R O (OverlapDivisorRing R n f hf i j) q w := by
  have := overlapDivisor_formallySmooth R n f hf i j
  exact residueEquiv_generator R O C tL (overlapEquation_mul_injective R n f hf hf0 i j)
    (overlapRegularFormMap_injective R n f hf hf0 i j) q w

end Projective.Hypersurface
