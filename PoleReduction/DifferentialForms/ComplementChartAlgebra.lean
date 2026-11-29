import PoleReduction.DifferentialForms.ChartCoordinates
import Mathlib.RingTheory.Localization.Basic

/-! # The original complement chart as a polynomial localization

The ring is the localization of the original homogeneous chart at its actual
chart equation. Its ordered polynomial algebra structure is explicit.
-/

noncomputable section
open MvPolynomial

namespace Projective.Hypersurface

variable (R : Type*) [CommRing R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The coordinate ring of the complement inside the original projective chart. -/
abbrev ComplementChartRing {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) := Localization.Away (chartEquation R n f hf i)

/-- Ordered polynomial coordinates on the original complement chart ring. -/
instance complementChartPolynomialAlgebra {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) :
    Algebra (MvPolynomial (Fin n) R) (ComplementChartRing R n f hf i) :=
  ((algebraMap (ChartRing R n i) (ComplementChartRing R n f hf i)).comp
    (chartAlgEquivFin R n i).symm.toRingHom).toAlgebra

instance complementChartPolynomialTower {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) :
    IsScalarTower R (MvPolynomial (Fin n) R) (ComplementChartRing R n f hf i) := by
  apply IsScalarTower.of_algebraMap_eq
  intro r
  change algebraMap R _ r = algebraMap (ChartRing R n i) _
    ((chartAlgEquivFin R n i).symm (algebraMap R _ r))
  rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]

@[simp]
theorem complementChart_map {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) (a : ChartRing R n i) :
    algebraMap (MvPolynomial (Fin n) R) (ComplementChartRing R n f hf i)
        (chartAlgEquivFin R n i a) =
      algebraMap (ChartRing R n i) (ComplementChartRing R n f hf i) a := by
  change algebraMap (ChartRing R n i) _ ((chartAlgEquivFin R n i).symm
    (chartAlgEquivFin R n i a)) = _
  rw [AlgEquiv.symm_apply_apply]

@[simp]
theorem complementChart_map_X {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) (j : Fin n) :
    algebraMap (MvPolynomial (Fin n) R) (ComplementChartRing R n f hf i) (X j) =
      algebraMap (ChartRing R n i) (ComplementChartRing R n f hf i)
        (chartCoordinate R n i (i.succAbove j)) := by
  change algebraMap (ChartRing R n i) _ ((chartAlgEquivFin R n i).symm (X j)) = _
  rw [chartAlgEquivFin_symm_X]

@[simp]
theorem complementChart_map_dehomogenize {d : ℕ} (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) (b : Coordinates R (n + 1)) :
    algebraMap (MvPolynomial (Fin (n + 1)) R) (ComplementChartRing R (n + 1) f hf i)
        (DifferentialForms.dehomogenize R i b) =
      algebraMap (ChartRing R (n + 1) i) (ComplementChartRing R (n + 1) f hf i)
        (chartSpecialization R (n + 1) i b) := by
  rw [← chartAlgEquivFin_specialization R n i b, complementChart_map]

/-- The localization at the original chart equation is the required polynomial localization. -/
instance complementChart_isLocalization {d : ℕ} (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    IsLocalization.Away (DifferentialForms.dehomogenize R i f)
      (ComplementChartRing R (n + 1) f hf i) := by
  apply IsLocalization.of_ringEquiv_left (chartAlgEquivFin R (n + 1) i).symm.toRingEquiv
    (M₁ := Submonoid.powers (chartEquation R (n + 1) f hf i))
    (M₂ := Submonoid.powers (DifferentialForms.dehomogenize R i f))
  · rw [Submonoid.map_powers]
    congr 1
    apply (chartAlgEquivFin R (n + 1) i).injective
    simp
  · intro a
    rfl

/-- The localization equivalence respects the coefficient algebra R. -/
def complementChartAlgEquiv {d : ℕ} (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    ComplementChartRing R (n + 1) f hf i ≃ₐ[R]
      Localization.Away (DifferentialForms.dehomogenize R i f) :=
  (IsLocalization.algEquiv (Submonoid.powers (DifferentialForms.dehomogenize R i f))
    (ComplementChartRing R (n + 1) f hf i)
    (Localization.Away (DifferentialForms.dehomogenize R i f))).restrictScalars R

@[simp]
theorem complementChartAlgEquiv_map {d : ℕ} (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) (a : ChartRing R (n + 1) i) :
    complementChartAlgEquiv R n f hf i
        (algebraMap (ChartRing R (n + 1) i) (ComplementChartRing R (n + 1) f hf i) a) =
      algebraMap (MvPolynomial (Fin (n + 1)) R)
        (Localization.Away (DifferentialForms.dehomogenize R i f))
        (chartAlgEquivFin R (n + 1) i a) := by
  rw [← complementChart_map R (n + 1) f hf i a]
  exact (IsLocalization.algEquiv
    (Submonoid.powers (DifferentialForms.dehomogenize R i f)) _ _).commutes _

/-- The inverse of the original chart equation agrees with the polynomial inverse. -/
theorem complementChart_invSelf {d : ℕ} (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
        (chartEquation R (n + 1) f hf i) =
      IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
        (DifferentialForms.dehomogenize R i f) := by
  let A := ComplementChartRing R (n + 1) f hf i
  let u := IsLocalization.Away.invSelf (S := A) (chartEquation R (n + 1) f hf i)
  let v := IsLocalization.Away.invSelf (S := A) (DifferentialForms.dehomogenize R i f)
  let x := algebraMap (MvPolynomial (Fin (n + 1)) R) A (DifferentialForms.dehomogenize R i f)
  have hx : x * v = 1 := IsLocalization.Away.mul_invSelf _
  have hu : u * x = 1 := by
    dsimp [x]
    rw [← chartAlgEquivFin_equation R n f hf i, complementChart_map, mul_comm]
    exact IsLocalization.Away.mul_invSelf _
  change u = v
  calc
    u = u * (x * v) := by rw [hx, mul_one]
    _ = (u * x) * v := by ring
    _ = v := by rw [hu, one_mul]

@[simp]
theorem complementChartAlgEquiv_invSelf {d : ℕ} (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    complementChartAlgEquiv R n f hf i
        (IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
          (chartEquation R (n + 1) f hf i)) =
      IsLocalization.Away.invSelf
        (S := Localization.Away (DifferentialForms.dehomogenize R i f))
        (DifferentialForms.dehomogenize R i f) := by
  rw [complementChart_invSelf]
  simp [complementChartAlgEquiv, IsLocalization.Away.invSelf]

end Projective.Hypersurface
