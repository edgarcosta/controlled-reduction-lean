import PoleReduction.DifferentialForms.ChartCoordinates
import PoleReduction.Projective.ChartCompletedNormalExterior
import PoleReduction.DifferentialForms.CompletedNormalDeRham

/-!
# The actual chart completed de Rham complex in normal coordinates

The original projective chart is a polynomial algebra through its already
proved ordered-coordinate equivalence. This equips its original form modules
with the actual exterior differential before the divisor equation is inverted.
The compatible completed normal-coordinate maps give a cochain isomorphism.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- Original chart scalar towers and completed quotient maps require deeper normalization.
set_option maxRecDepth 2048

open AlgebraicGeometry CategoryTheory

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] [IsDomain R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] DifferentialForms.formsScalarModule
  DifferentialForms.formsScalarTower DifferentialForms.formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower

local instance (priority := 2100) deRhamChartCoefficientSMul (i : Fin (n + 1)) :
    SMul R (ChartRing R n i) := (chartAlgebra R n i).toSMul

/-- The existing ordered-coordinate equivalence gives the polynomial algebra
structure on the original homogeneous chart ring. -/
local instance chartOrderedPolynomialAlgebra (i : Fin (n + 1)) :
    Algebra (MvPolynomial (Fin n) R) (ChartRing R n i) :=
  (chartAlgEquivFin R n i).symm.toRingHom.toAlgebra

local instance chartOrderedPolynomialTower (i : Fin (n + 1)) :
    IsScalarTower R (MvPolynomial (Fin n) R) (ChartRing R n i) :=
  IsScalarTower.of_algHom (chartAlgEquivFin R n i).symm.toAlgHom

/-- Localization at one uses the actual chart coordinate equivalence; the
divisor equation is not inverted. -/
local instance chartOrderedPolynomialAwayOne (i : Fin (n + 1)) :
    IsLocalization.Away (1 : MvPolynomial (Fin n) R) (ChartRing R n i) :=
  IsLocalization.away_of_isUnit_of_bijective _ isUnit_one
    (chartAlgEquivFin R n i).symm.bijective

/-- The actual exterior differential on the completed original chart forms. -/
abbrev chartCompletedExteriorDerivative {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) (q : ℕ) :
    CompletedChartExterior R n f hf i q →ₗ[R]
      CompletedChartExterior R n f hf i (q + 1) :=
  DifferentialForms.completedExteriorDerivative R (ChartRing R n i)
    (1 : MvPolynomial (Fin n) R) (chartEquation R n f hf i) q

/-- The completed original de Rham cochain complex of an actual projective chart. -/
def chartCompletedDeRhamComplex {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) : CochainComplex (ModuleCat R) ℕ :=
  DifferentialForms.completedDeRhamComplex R (ChartRing R n i)
    (1 : MvPolynomial (Fin n) R) (chartEquation R n f hf i)

/-- The intrinsic normal differential with the actual divisor-chart coefficients. -/
def chartCompletedNormalDifferential {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (q : ℕ) :
    CompletedChartNormalExterior R n f hf i q →ₗ[R]
      CompletedChartNormalExterior R n f hf i (q + 1) := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJetDeRham.completedDifferential R (ChartRing R n i)
    (1 : MvPolynomial (Fin n) R) (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i) q

/-- The actual chart normal-coordinate completed cochain complex. -/
def chartCompletedNormalDeRhamComplex {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) : CochainComplex (ModuleCat R) ℕ := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJetDeRham.completedComplex R (ChartRing R n i)
    (1 : MvPolynomial (Fin n) R) (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i)

/-- The selected completed chart coordinates commute with the actual full
relative exterior differential. -/
theorem chartCompletedNormalExteriorEquiv_derivative {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (q : ℕ) (x : CompletedChartExterior R n f hf i q) :
    chartCompletedNormalDifferential R n f hf hf0 i q
        (chartCompletedNormalExteriorEquiv R n f hf hf0 i q x) =
      chartCompletedNormalExteriorEquiv R n f hf hf0 i (q + 1)
        (chartCompletedExteriorDerivative R n f hf i q x) := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJetDeRham.completedDifferential_coordinate R (ChartRing R n i)
    (1 : MvPolynomial (Fin n) R) (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i) q x

/-- The original chart completed complex is isomorphic to its actual normal
form complex, without a degree or characteristic restriction. -/
def chartCompletedNormalDeRhamIso {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) :
    chartCompletedDeRhamComplex R n f hf i ≅
      chartCompletedNormalDeRhamComplex R n f hf hf0 i := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJetDeRham.completedCoordinateIso R (ChartRing R n i)
    (1 : MvPolynomial (Fin n) R) (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i)

/-- The cochain comparison uses precisely the previously selected completed
chart exterior coordinates in each degree. -/
theorem chartCompletedNormalDeRhamIso_hom_f {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (q : ℕ) :
    (chartCompletedNormalDeRhamIso R n f hf hf0 i).hom.f q =
      ModuleCat.ofHom (chartCompletedNormalExteriorEquiv R n f hf hf0 i q).toLinearMap := by
  have := divisorChart_formallySmooth R n f hf i
  rfl

end Projective.Hypersurface
