import PoleReduction.DifferentialForms.ComplementChartAlgebra
import PoleReduction.DifferentialForms.LocalizedDeRhamEquiv
import PoleReduction.DifferentialForms.DeRhamChartReduction

/-! # Top forms on the original projective complement charts -/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Homogeneous coordinates specialized to the original complement chart. -/
def complementChartSpecialization (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)
    (i : Fin (n + 2)) : Coordinates R (n + 1) →ₐ[R] ComplementChartRing R (n + 1) f hf i :=
  (IsScalarTower.toAlgHom R (ChartRing R (n + 1) i) _).comp
    (chartSpecialization R (n + 1) i)

@[simp]
theorem complementChartSpecialization_X (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i j : Fin (n + 2)) :
    complementChartSpecialization R f hf i (X j) =
      algebraMap (ChartRing R (n + 1) i) (ComplementChartRing R (n + 1) f hf i)
        (chartCoordinate R (n + 1) i j) := by
  simp [complementChartSpecialization, IsScalarTower.coe_toAlgHom']

@[simp]
theorem complementChartSpecialization_self (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    complementChartSpecialization R f hf i (X i) = 1 := by simp

/-- The ordered top form made from the original ratios X_j/X_i. -/
def complementChartVolume (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)
    (i : Fin (n + 2)) : Forms R (ComplementChartRing R (n + 1) f hf i) (n + 1) :=
  exteriorPower.ιMulti (ComplementChartRing R (n + 1) f hf i) (n + 1) (fun j =>
    D R _ (algebraMap (ChartRing R (n + 1) i) (ComplementChartRing R (n + 1) f hf i)
      (chartCoordinate R (n + 1) i (i.succAbove j))))

theorem complementChartVolume_eq_volumeForm (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    complementChartVolume R f hf i = volumeForm R (ComplementChartRing R (n + 1) f hf i) := by
  simp only [complementChartVolume, volumeForm, polynomialCoordinates, complementChart_map_X]

/-- A pole form written using the original chart equation and chart coordinates. -/
def complementChartPoleForm (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)
    (i : Fin (n + 2)) (b : Coordinates R (n + 1)) (k : ℕ) :
    Forms R (ComplementChartRing R (n + 1) f hf i) (n + 1) :=
  (complementChartSpecialization R f hf i b *
    IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
      (chartEquation R (n + 1) f hf i) ^ k) • complementChartVolume R f hf i

/-- Agreement with the pole forms used by the checked affine reduction theorem. -/
theorem complementChartPoleForm_eq (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) (b : Coordinates R (n + 1)) (k : ℕ) :
    complementChartPoleForm R f hf i b k =
      poleForm R (ComplementChartRing R (n + 1) f hf i)
        (IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
          (dehomogenize R i f)) (dehomogenize R i b) k := by
  simp only [complementChartPoleForm, poleForm, complementChart_invSelf,
    complementChartVolume_eq_volumeForm, complementChart_map_dehomogenize,
    complementChartSpecialization, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']

end Projective.DifferentialForms
