import PoleReduction.DifferentialForms.LocalizedFormRestriction
import PoleReduction.Projective.UnitEquationChange
import PoleReduction.DifferentialForms.ComplementOverlapAlgebra
import PoleReduction.Projective.ChartPrincipalPartDeRham
import PoleReduction.Projective.OverlapLocalGeometry

/-!
# Actual fixed-pole and logarithmic restriction on the original overlaps

Both original complement-chart restrictions land in the pole and logarithmic
modules defined by the left ambient overlap equation. The right numerator
is multiplied by the explicit ambient transition unit to the same pole
power. This introduces no scalar denominator and does not increase the
ordinary divisor-pole bound. Arbitrary exterior forms are allowed.
-/

noncomputable section
set_option maxSynthPendingDepth 8

namespace Projective.LocalizedFormRestriction

open DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

universe uR uP

/-- A named equal unit equation changes only the integral numerator at the same pole. -/
theorem localizedPoleFormMap_to_unit_equation (R : Type uR) (P A : Type uP)
    [CommRing R] [CommRing P] [CommRing A] [Algebra R P] [Algebra R A]
    [Algebra P A] [IsScalarTower R P A]
    (t s : P) [IsLocalization.Away t A] [IsLocalization.Away s A]
    (u : Pˣ) (hs : s = (u : P) * t) (q m : ℕ) (w : Forms R P q) :
    localizedPoleFormMap R P A t q m w =
      localizedPoleFormMap R P A s q m (((u : P) ^ m) • w) := by
  subst s
  rw [UnitEquationChange.localizedPoleFormMap_unit_mul R P A t u q m,
    smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul]

end Projective.LocalizedFormRestriction

namespace Projective.Hypersurface

open DifferentialForms LocalizedFormRestriction LogarithmicLocalizedForms

universe u
variable (R : Type u) [CommRing R] (n : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] numeratorCoefficientTower principalPartsIntermediateTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower deRhamChartCoefficientSMul deRhamOverlapCoefficientSMul
attribute [local instance] UnitEquationChange.unitMulIsLocalization
attribute [local instance] chartOrderedPolynomialAlgebra chartOrderedPolynomialTower
  chartOrderedPolynomialAwayOne chartComplementOrderedAway

/-- The actual transition coordinate, with its original inverse on the right chart. -/
def overlapCoordinateUnit (i j : Fin (n + 1)) : (OverlapRing R n i j)ˣ where
  val := overlapLeft R n i j (chartCoordinate R n i j)
  inv := overlapRight R n i j (chartCoordinate R n j i)
  val_inv := overlap_coordinate_inverse R n i j
  inv_val := by
    rw [mul_comm]
    exact overlap_coordinate_inverse R n i j

@[simp]
theorem overlapCoordinateUnit_coe (i j : Fin (n + 1)) :
    (overlapCoordinateUnit R n i j : OverlapRing R n i j) =
      overlapLeft R n i j (chartCoordinate R n i j) := rfl

/-- The unit power appearing in the actual homogeneous equation transition. -/
def overlapEquationUnit (d : ℕ) (i j : Fin (n + 1)) : (OverlapRing R n i j)ˣ :=
  overlapCoordinateUnit R n i j ^ d

@[simp]
theorem overlapEquationUnit_coe (d : ℕ) (i j : Fin (n + 1)) :
    (overlapEquationUnit R n d i j : OverlapRing R n i j) =
      overlapLeft R n i j (chartCoordinate R n i j) ^ d := rfl

variable {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d) (i j : Fin (n + 1))

local notation "O" => OverlapRing R n i j
local notation "C" => ComplementOverlapRing R n f hf i j
local notation "Pi" => ChartRing R n i
local notation "Pj" => ChartRing R n j
local notation "Ai" => ComplementChartRing R n f hf i
local notation "Aj" => ComplementChartRing R n f hf j
local notation "ti" => chartEquation R n f hf i
local notation "tj" => chartEquation R n f hf j
local notation "tL" => overlapLeft R n i j ti
local notation "tR" => overlapRight R n i j tj
local notation "uij" => overlapEquationUnit R n d i j
local notation "LP" => overlapLeftAlgHom R n i j
local notation "RP" => overlapRightAlgHom R n i j
local notation "L" => complementOverlapLeft R n f hf i j
local notation "M" => complementOverlapRight R n f hf i j

/-- The original overlap equations differ by the explicitly retained ambient unit. -/
theorem overlap_left_eq_unit_mul_right : tL = (uij : O) * tR :=
  overlap_equation R n f hf i j

/-- The same complement overlap is also localized at the right restricted equation. -/
local instance complementOverlapRightParameterIsLocalization : IsLocalization.Away tR C := by
  let : IsLocalization.Away ((uij : O) * tR) C := by
    rw [← overlap_left_eq_unit_mul_right R n f hf i j]
    infer_instance
  exact UnitEquationChange.isLocalizationOfUnitMul O C tR uij

/-- The left localization instance in the explicit algebra-map notation. -/
local instance complementOverlapLeftAlgHomParameterIsLocalization :
    IsLocalization.Away (LP ti) C := by
  change IsLocalization.Away tL C
  infer_instance

/-- The right localization instance in the explicit algebra-map notation. -/
local instance complementOverlapRightAlgHomParameterIsLocalization :
    IsLocalization.Away (RP tj) C := by
  change IsLocalization.Away tR C
  infer_instance

/-- Both original overlap equations define the same module at each ordinary pole bound. -/
theorem complementOverlap_localizedPoleForms_equations (q m : ℕ) :
    localizedPoleForms R O C tL q m = localizedPoleForms R O C tR q m := by
  simpa only [overlap_left_eq_unit_mul_right R n f hf i j] using
    UnitEquationChange.localizedPoleForms_unit_mul R O C tR uij q m

/-- Both original equations define the same actual geometric logarithmic forms. -/
theorem complementOverlap_logarithmicForms_equations (q : ℕ) :
    logarithmicForms R O C tL q = logarithmicForms R O C tR q := by
  simpa only [overlap_left_eq_unit_mul_right R n f hf i j] using
    UnitEquationChange.logarithmicForms_unit_mul R O C tR uij q

/-- Left restriction keeps the actual numerator and the same ordinary pole denominator. -/
theorem complementOverlapLeft_localizedPoleFormMap (q m : ℕ) (w : Forms R Pi q) :
    formMapOfHom R Ai C L q (localizedPoleFormMap R Pi Ai ti q m w) =
      localizedPoleFormMap R O C tL q m (formMapOfHom R Pi O LP q w) :=
  LocalizedFormRestriction.formMapOfHom_localizedPoleFormMap R Pi Ai O C LP L
    (complementOverlapLeft_map R n f hf i j) ti q m w

/-- Right restriction first retains its own original restricted equation and numerator. -/
theorem complementOverlapRight_localizedPoleFormMap_ownEquation (q m : ℕ)
    (w : Forms R Pj q) :
    formMapOfHom R Aj C M q (localizedPoleFormMap R Pj Aj tj q m w) =
      localizedPoleFormMap R O C tR q m (formMapOfHom R Pj O RP q w) :=
  LocalizedFormRestriction.formMapOfHom_localizedPoleFormMap R Pj Aj O C RP M
    (complementOverlapRight_map R n f hf i j) tj q m w

/-- In the chosen left equation, right restriction changes only the integral unit numerator. -/
theorem complementOverlapRight_localizedPoleFormMap (q m : ℕ) (w : Forms R Pj q) :
    formMapOfHom R Aj C M q (localizedPoleFormMap R Pj Aj tj q m w) =
      localizedPoleFormMap R O C tL q m
        (((uij : O) ^ m) • formMapOfHom R Pj O RP q w) := by
  exact (complementOverlapRight_localizedPoleFormMap_ownEquation R n f hf i j q m w).trans
    (localizedPoleFormMap_to_unit_equation R O C tR tL uij
      (overlap_left_eq_unit_mul_right R n f hf i j) q m (formMapOfHom R Pj O RP q w))

/-- Arbitrary left integral forms retain their own pole bound on the original overlap. -/
theorem complementOverlapLeft_mem_localizedPoleForms (q m : ℕ) (w : Forms R Ai q)
    (hw : w ∈ localizedPoleForms R Pi Ai ti q m) :
    formMapOfHom R Ai C L q w ∈ localizedPoleForms R O C tL q m :=
  LocalizedFormRestriction.formMapOfHom_mem_localizedPoleForms R Pi Ai O C LP L
    (complementOverlapLeft_map R n f hf i j) ti q m w hw

/-- Arbitrary right integral forms retain the same bound in the chosen left overlap equation. -/
theorem complementOverlapRight_mem_localizedPoleForms (q m : ℕ) (w : Forms R Aj q)
    (hw : w ∈ localizedPoleForms R Pj Aj tj q m) :
    formMapOfHom R Aj C M q w ∈ localizedPoleForms R O C tL q m := by
  obtain ⟨v, rfl⟩ := hw
  exact ⟨((uij : O) ^ m) • formMapOfHom R Pj O RP q v,
    (complementOverlapRight_localizedPoleFormMap R n f hf i j q m v).symm⟩

/-- Left restriction preserves actual geometric logarithmic membership in every degree. -/
theorem complementOverlapLeft_mem_logarithmicForms (q : ℕ) (w : Forms R Ai q)
    (hw : w ∈ logarithmicForms R Pi Ai ti q) :
    formMapOfHom R Ai C L q w ∈ logarithmicForms R O C tL q :=
  LocalizedFormRestriction.formMapOfHom_mem_logarithmicForms R Pi Ai O C LP L
    (complementOverlapLeft_map R n f hf i j) ti q w hw

/-- Right logarithmic forms land in the same geometric logarithmic module as the left side. -/
theorem complementOverlapRight_mem_logarithmicForms (q : ℕ) (w : Forms R Aj q)
    (hw : w ∈ logarithmicForms R Pj Aj tj q) :
    formMapOfHom R Aj C M q w ∈ logarithmicForms R O C tL q := by
  apply (complementOverlap_logarithmicForms_equations R n f hf i j q).symm.le
  exact LocalizedFormRestriction.formMapOfHom_mem_logarithmicForms R Pj Aj O C RP M
    (complementOverlapRight_map R n f hf i j) tj q w hw

/-- The original left restriction on actual fixed-pole integral forms. -/
def complementOverlapPoleLeft (q m : ℕ) :
    localizedPoleForms R Pi Ai ti q m →ₗ[R] localizedPoleForms R O C tL q m :=
  LocalizedFormRestriction.poleRestriction R Pi Ai O C LP L
    (complementOverlapLeft_map R n f hf i j) ti q m

/-- The original right restriction on actual fixed-pole forms, with the chosen left equation. -/
def complementOverlapPoleRight (q m : ℕ) :
    localizedPoleForms R Pj Aj tj q m →ₗ[R] localizedPoleForms R O C tL q m where
  toFun w := ⟨formMapOfHom R Aj C M q w.1,
    complementOverlapRight_mem_localizedPoleForms R n f hf i j q m w.1 w.2⟩
  map_add' w z := Subtype.ext ((formMapOfHom R Aj C M q).map_add w z)
  map_smul' r w := Subtype.ext ((formMapOfHom R Aj C M q).map_smul r w)

@[simp]
theorem complementOverlapPoleLeft_coe (q m : ℕ) (w : localizedPoleForms R Pi Ai ti q m) :
    (complementOverlapPoleLeft R n f hf i j q m w : Forms R C q) =
      formMapOfHom R Ai C L q w.1 := rfl

@[simp]
theorem complementOverlapPoleRight_coe (q m : ℕ) (w : localizedPoleForms R Pj Aj tj q m) :
    (complementOverlapPoleRight R n f hf i j q m w : Forms R C q) =
      formMapOfHom R Aj C M q w.1 := rfl

/-- The original left restriction on actual geometric logarithmic forms. -/
def complementOverlapLogarithmicLeft (q : ℕ) :
    logarithmicForms R Pi Ai ti q →ₗ[R] logarithmicForms R O C tL q :=
  LocalizedFormRestriction.logarithmicRestriction R Pi Ai O C LP L
    (complementOverlapLeft_map R n f hf i j) ti q

/-- The original right restriction on the same actual geometric logarithmic module. -/
def complementOverlapLogarithmicRight (q : ℕ) :
    logarithmicForms R Pj Aj tj q →ₗ[R] logarithmicForms R O C tL q where
  toFun w := ⟨formMapOfHom R Aj C M q w.1,
    complementOverlapRight_mem_logarithmicForms R n f hf i j q w.1 w.2⟩
  map_add' w z := Subtype.ext ((formMapOfHom R Aj C M q).map_add w z)
  map_smul' r w := Subtype.ext ((formMapOfHom R Aj C M q).map_smul r w)

@[simp]
theorem complementOverlapLogarithmicLeft_coe (q : ℕ) (w : logarithmicForms R Pi Ai ti q) :
    (complementOverlapLogarithmicLeft R n f hf i j q w : Forms R C q) =
      formMapOfHom R Ai C L q w.1 := rfl

@[simp]
theorem complementOverlapLogarithmicRight_coe (q : ℕ) (w : logarithmicForms R Pj Aj tj q) :
    (complementOverlapLogarithmicRight R n f hf i j q w : Forms R C q) =
      formMapOfHom R Aj C M q w.1 := rfl

/-- Left restriction preserves the actual exterior derivative, in every form degree. -/
theorem complementOverlapLeft_exteriorDerivative (q : ℕ) (w : Forms R Ai q) :
    formMapOfHom R Ai C L (q + 1)
        (exteriorDerivative R Ai (chartAlgEquivFin R n i ti) q w) =
      exteriorDerivative R C (complementOverlapPolynomial R n f hf i j) q
        (formMapOfHom R Ai C L q w) :=
  formMapOfHom_exteriorDerivative R Ai C (chartAlgEquivFin R n i ti)
    (complementOverlapPolynomial R n f hf i j) L q w

/-- Right restriction uses the same actual overlap derivative as left restriction. -/
theorem complementOverlapRight_exteriorDerivative (q : ℕ) (w : Forms R Aj q) :
    formMapOfHom R Aj C M (q + 1)
        (exteriorDerivative R Aj (chartAlgEquivFin R n j tj) q w) =
      exteriorDerivative R C (complementOverlapPolynomial R n f hf i j) q
        (formMapOfHom R Aj C M q w) :=
  formMapOfHom_exteriorDerivative R Aj C (chartAlgEquivFin R n j tj)
    (complementOverlapPolynomial R n f hf i j) M q w

end Projective.Hypersurface
