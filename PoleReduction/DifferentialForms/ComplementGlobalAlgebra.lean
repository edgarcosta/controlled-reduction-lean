import PoleReduction.DifferentialForms.ComplementChartGeometry

/-! # The original charts as principal localizations of the global complement ring -/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The degree-zero homogeneous coordinate ring of the projective complement. -/
abbrev ComplementRing (f : Coordinates R n) := Away (grading R n) f

instance complementAlgebra (f : Coordinates R n) : Algebra R (ComplementRing R n f) :=
  ((fromZeroRingHom (grading R n) _).comp (constants R n)).toAlgebra

/-- The principal element whose open is the i-th chart inside the complement. -/
def complementChartElement {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) : ComplementRing R n f :=
  Away.isLocalizationElem hf (isHomogeneous_X R i)

/-- A homogeneous presentation of the intersection D_+(X_i) with D_+(f). -/
abbrev ComplementHomogeneousChart {d : ℕ} (f : Coordinates R n)
    (_hf : f.IsHomogeneous d) (i : Fin (n + 1)) :=
  Away (grading R n) (X i * f)

instance complementHomogeneousChartAlgebra {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) :
    Algebra (ChartRing R n i) (ComplementHomogeneousChart R n f hf i) :=
  (awayMap (grading R n) hf rfl).toAlgebra

instance complementHomogeneousChartTower {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) :
    @IsScalarTower R (ChartRing R n i) (ComplementHomogeneousChart R n f hf i)
      (chartAlgebra R n i).toSMul (complementHomogeneousChartAlgebra R n f hf i).toSMul
      (complementAlgebra R n (X i * f)).toSMul := by
  apply IsScalarTower.of_algebraMap_eq
  intro r
  exact (awayMap_fromZeroRingHom (grading R n) hf rfl (constants R n r)).symm

instance complementHomogeneousChart_isLocalization {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) :
    IsLocalization.Away (chartEquation R n f hf i) (ComplementHomogeneousChart R n f hf i) := by
  have h := Away.isLocalization_mul (𝒜 := grading R n) (isHomogeneous_X R i)
    hf rfl (by decide : (1 : ℕ) ≠ 0)
  simpa only [Away.isLocalizationElem, pow_one, chartEquation] using h

/-- The existing chart ring agrees with the homogeneous presentation, over R. -/
def complementChartHomogeneousEquiv {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) :
    ComplementChartRing R n f hf i ≃ₐ[R] ComplementHomogeneousChart R n f hf i :=
  (IsLocalization.algEquiv (Submonoid.powers (chartEquation R n f hf i))
    (ComplementChartRing R n f hf i) (ComplementHomogeneousChart R n f hf i)).restrictScalars R

@[simp]
theorem complementChartHomogeneousEquiv_map {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) (a : ChartRing R n i) :
    complementChartHomogeneousEquiv R n f hf i
        (algebraMap (ChartRing R n i) (ComplementChartRing R n f hf i) a) =
      awayMap (grading R n) hf rfl a :=
  (IsLocalization.algEquiv (Submonoid.powers (chartEquation R n f hf i))
    (ComplementChartRing R n f hf i) (ComplementHomogeneousChart R n f hf i)).commutes a

/-- Restriction from the global complement ring to the homogeneous chart presentation. -/
def complementToHomogeneousChart {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) :
    ComplementRing R n f →ₐ[R] ComplementHomogeneousChart R n f hf i where
  __ := awayMap (grading R n) (isHomogeneous_X R i) (mul_comm _ _)
  commutes' _ := awayMap_fromZeroRingHom _ _ _ _

/-- Restriction from the global complement ring to the original chart ring. -/
def complementRestriction {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) : ComplementRing R n f →ₐ[R] ComplementChartRing R n f hf i :=
  (complementChartHomogeneousEquiv R n f hf i).symm.toAlgHom.comp
    (complementToHomogeneousChart R n f hf i)

instance complementChartGlobalAlgebra {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) :
    Algebra (ComplementRing R n f) (ComplementChartRing R n f hf i) :=
  (complementRestriction R n f hf i).toAlgebra

instance complementChartGlobalTower {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) :
    @IsScalarTower R (ComplementRing R n f) (ComplementChartRing R n f hf i)
      (complementAlgebra R n f).toSMul (complementChartGlobalAlgebra R n f hf i).toSMul _ :=
  IsScalarTower.of_algebraMap_eq (fun r => ((complementRestriction R n f hf i).commutes r).symm)

/-- The original complement chart is the principal localization at X_i^d/f. -/
theorem complementChart_global_isLocalization {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (i : Fin (n + 1)) :
    IsLocalization.Away (complementChartElement R n f hf i)
      (ComplementChartRing R n f hf i) := by
  let := (complementToHomogeneousChart R n f hf i).toAlgebra
  have : IsLocalization.Away (complementChartElement R n f hf i)
      (ComplementHomogeneousChart R n f hf i) :=
    Away.isLocalization_mul hf (isHomogeneous_X R i) (mul_comm _ _) hd.ne'
  let e : ComplementHomogeneousChart R n f hf i ≃ₐ[ComplementRing R n f]
      ComplementChartRing R n f hf i :=
    { (complementChartHomogeneousEquiv R n f hf i).symm.toRingEquiv with
      commutes' := fun _ => rfl }
  exact IsLocalization.isLocalization_of_algEquiv
    (Submonoid.powers (complementChartElement R n f hf i)) e

end Projective.Hypersurface
