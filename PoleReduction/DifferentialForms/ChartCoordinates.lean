import PoleReduction.DifferentialForms.ChartAlgebra
import PoleReduction.DifferentialForms.DehomogenizedPoleReduction
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Ordered coordinates on the original projective charts

The original subtype-indexed slice and the continuation's ordered finite
coordinates are explicitly equivalent. The chart equation is preserved.
-/

noncomputable section
open MvPolynomial HomogeneousLocalization

namespace Projective.Hypersurface

variable (R : Type*) [CommRing R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Ordered renaming from the original slice to the continuation's coordinates. -/
def sliceAlgEquivFin (i : Fin (n + 1)) :
    SliceRing R n i ≃ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.renameEquiv R (finSuccAboveEquiv i).symm

@[simp]
theorem sliceAlgEquivFin_X (i : Fin (n + 1)) (j : Fin n) :
    sliceAlgEquivFin R n i (X (finSuccAboveEquiv i j)) = X j := by
  simp [sliceAlgEquivFin]

/-- The original homogeneous chart ring in ordered affine coordinates. -/
def chartAlgEquivFin (i : Fin (n + 1)) :
    ChartRing R n i ≃ₐ[R] MvPolynomial (Fin n) R :=
  (chartAlgEquivSlice R n i).trans (sliceAlgEquivFin R n i)

@[simp]
theorem chartAlgEquivFin_coordinate (i : Fin (n + 1)) (j : Fin n) :
    chartAlgEquivFin R n i (chartCoordinate R n i (i.succAbove j)) = X j := by
  change sliceAlgEquivFin R n i (dehomChart R n i
    (chartCoordinate R n i (i.succAbove j))) = _
  rw [chartCoordinate, dehomChart_mk R n i 1 _ (isHomogeneous_X R _)]
  change sliceAlgEquivFin R n i (dehomogenize R n i (X (finSuccAboveEquiv i j).val)) = _
  rw [dehomogenize_other, sliceAlgEquivFin_X]

/-- The original and continuation dehomogenizations agree under ordered renaming. -/
theorem sliceAlgEquivFin_dehomogenize (i : Fin (n + 2))
    (b : Coordinates R (n + 1)) :
    sliceAlgEquivFin R (n + 1) i (dehomogenize R (n + 1) i b) =
      DifferentialForms.dehomogenize R i b := by
  suffices h : (sliceAlgEquivFin R (n + 1) i).toRingHom.comp
      (dehomogenize R (n + 1) i) =
      (DifferentialForms.dehomogenize R i).toRingHom from congrArg (fun h => h b) h
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [dehomogenize, DifferentialForms.dehomogenize, sliceAlgEquivFin]
  · intro j
    refine Fin.succAboveCases i ?_ (fun l => ?_) j
    · simp [dehomogenize_self, DifferentialForms.dehomogenize_X_self]
    · change sliceAlgEquivFin R (n + 1) i
        (dehomogenize R (n + 1) i (X (finSuccAboveEquiv i l).val)) = _
      rw [dehomogenize_other, sliceAlgEquivFin_X]
      exact (DifferentialForms.dehomogenize_X_succAbove R i l).symm

@[simp]
theorem chartAlgEquivFin_equation {d : ℕ} (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    chartAlgEquivFin R (n + 1) i (chartEquation R (n + 1) f hf i) =
      DifferentialForms.dehomogenize R i f := by
  change sliceAlgEquivFin R (n + 1) i (dehomChart R (n + 1) i
    (chartEquation R (n + 1) f hf i)) = _
  rw [dehomChart_equation, sliceAlgEquivFin_dehomogenize]

@[simp]
theorem chartAlgEquivFin_symm_X (i : Fin (n + 1)) (j : Fin n) :
    (chartAlgEquivFin R n i).symm (X j) = chartCoordinate R n i (i.succAbove j) := by
  apply (chartAlgEquivFin R n i).injective
  simp

@[simp]
theorem chartCoordinate_self (i : Fin (n + 1)) : chartCoordinate R n i i = 1 := by
  apply (chartAlgEquivSlice R n i).injective
  change dehomChart R n i (chartCoordinate R n i i) = _
  rw [chartCoordinate, dehomChart_mk R n i 1 _ (isHomogeneous_X R i)]
  simp

/-- The homogeneous coordinates specialized to the actual degree-zero chart. -/
def chartSpecialization (i : Fin (n + 1)) : Coordinates R n →ₐ[R] ChartRing R n i :=
  aeval (chartCoordinate R n i)

@[simp]
theorem chartSpecialization_X (i j : Fin (n + 1)) :
    chartSpecialization R n i (X j) = chartCoordinate R n i j := by
  simp [chartSpecialization]

theorem chartAlgEquivFin_specialization (i : Fin (n + 2))
    (b : Coordinates R (n + 1)) :
    chartAlgEquivFin R (n + 1) i (chartSpecialization R (n + 1) i b) =
      DifferentialForms.dehomogenize R i b := by
  suffices h : (chartAlgEquivFin R (n + 1) i).toAlgHom.comp
      (chartSpecialization R (n + 1) i) = DifferentialForms.dehomogenize R i from
    congrArg (fun h => h b) h
  apply MvPolynomial.algHom_ext
  intro j
  refine Fin.succAboveCases i ?_ (fun l => ?_) j
  · simp [DifferentialForms.dehomogenize_X_self]
  · simp [DifferentialForms.dehomogenize_X_succAbove]

/-- On a homogeneous numerator the specialization is its actual chart fraction. -/
theorem chartSpecialization_homogeneous {d : ℕ} (b : Coordinates R (n + 1))
    (hb : b.IsHomogeneous d) (i : Fin (n + 2)) :
    chartSpecialization R (n + 1) i b = chartEquation R (n + 1) b hb i := by
  apply (chartAlgEquivFin R (n + 1) i).injective
  rw [chartAlgEquivFin_specialization, chartAlgEquivFin_equation]

end Projective.Hypersurface
