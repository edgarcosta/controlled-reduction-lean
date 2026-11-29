import PoleReduction.Projective.HomogeneousChartTransport
import PoleReduction.DifferentialForms.ComplementOverlapAlgebra

/-! # Actual projective chart and overlap maps to the homogeneous Laurent ring

The original degree-zero chart rings map to their literal Laurent coordinate
ratios. Both restrictions to an actual projective overlap agree with the same
Laurent evaluation. This prepares transport of actual geometric numerator
transitions without making an assumption about those transitions.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] {n : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The original chart, evaluated at its literal homogeneous Laurent ratios. -/
def projectiveChartToLaurent (i : Fin (n + 2)) :
    ChartRing R (n + 1) i →ₐ[R] CHK.LaurentRing (ι := Fin (n + 2)) R :=
  (Projective.chartPolynomialToLaurent R i).comp (chartAlgEquivFin R (n + 1) i).toAlgHom

@[simp]
theorem projectiveChartToLaurent_polynomial (i : Fin (n + 2))
    (b : MvPolynomial (Fin (n + 1)) R) :
    projectiveChartToLaurent R i ((chartAlgEquivFin R (n + 1) i).symm b) =
      Projective.chartPolynomialToLaurent R i b := by
  simp only [projectiveChartToLaurent, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.apply_symm_apply]

/-- Each original chart coordinate is the expected homogeneous Laurent ratio. -/
theorem projectiveChartToLaurent_coordinate (i l : Fin (n + 2)) :
    projectiveChartToLaurent R i (chartCoordinate R (n + 1) i l) =
      (CHK.latticeUnit R (Pi.single l 1 - Pi.single i 1) :
        CHK.LaurentRing (ι := Fin (n + 2)) R) := by
  refine Fin.succAboveCases i ?_ (fun a => ?_) l
  · rw [chartCoordinate_self, map_one, sub_self, CHK.latticeUnit_zero, Units.val_one]
  · simp only [projectiveChartToLaurent, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      chartAlgEquivFin_coordinate, Projective.chartPolynomialToLaurent, aeval_X]

@[simp]
theorem projectiveChartToLaurent_equation {d : ℕ} (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    projectiveChartToLaurent R i (chartEquation R (n + 1) f hf i) =
      Projective.chartPolynomialToLaurent R i (DifferentialForms.dehomogenize R i f) := by
  simp only [projectiveChartToLaurent, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    chartAlgEquivFin_equation]

/-- The Laurent evaluation extends over the actual overlap localization. -/
def projectiveOverlapToLaurent (i j : Fin (n + 2)) :
    OverlapRing R (n + 1) i j →ₐ[R] CHK.LaurentRing (ι := Fin (n + 2)) R :=
  IsLocalization.Away.liftAlgHom (chartCoordinate R (n + 1) i j)
    (f := projectiveChartToLaurent R i) (by
      rw [projectiveChartToLaurent_coordinate]
      exact (CHK.latticeUnit R _).isUnit)

@[simp]
theorem projectiveOverlapToLaurent_left (i j : Fin (n + 2))
    (b : ChartRing R (n + 1) i) :
    projectiveOverlapToLaurent R i j (overlapLeft R (n + 1) i j b) =
      projectiveChartToLaurent R i b := by
  change projectiveOverlapToLaurent R i j
    (algebraMap (ChartRing R (n + 1) i) (OverlapRing R (n + 1) i j) b) = _
  simp only [projectiveOverlapToLaurent, IsLocalization.Away.coe_liftAlgHom,
    IsLocalization.Away.lift_eq]
  rfl

/-- The right chart coordinates have the same Laurent evaluation after overlap restriction. -/
theorem projectiveOverlapToLaurent_right_coordinate (i j l : Fin (n + 2)) :
    projectiveOverlapToLaurent R i j
        (overlapRight R (n + 1) i j (chartCoordinate R (n + 1) j l)) =
      (CHK.latticeUnit R (Pi.single l 1 - Pi.single j 1) :
        CHK.LaurentRing (ι := Fin (n + 2)) R) := by
  have h := congrArg (projectiveOverlapToLaurent R i j)
    (overlap_coordinate R (n + 1) i j l)
  rw [map_mul, projectiveOverlapToLaurent_left, projectiveOverlapToLaurent_left,
    projectiveChartToLaurent_coordinate, projectiveChartToLaurent_coordinate] at h
  apply (CHK.latticeUnit R (Pi.single j 1 - Pi.single i 1)).isUnit.mul_left_cancel
  calc
    _ = (CHK.latticeUnit R (Pi.single l 1 - Pi.single i 1) :
        CHK.LaurentRing (ι := Fin (n + 2)) R) := h.symm
    _ = _ := by
      rw [← Units.val_mul, ← CHK.latticeUnit_add]
      congr 2
      abel

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Every right-chart function agrees under the same actual overlap evaluation. -/
theorem projectiveOverlapToLaurent_right (i j : Fin (n + 2))
    (b : ChartRing R (n + 1) j) :
    projectiveOverlapToLaurent R i j (overlapRight R (n + 1) i j b) =
      projectiveChartToLaurent R j b := by
  have h : ((projectiveOverlapToLaurent R i j).comp
      (overlapRightAlgHom R (n + 1) i j)).comp
        (chartAlgEquivFin R (n + 1) j).symm.toAlgHom =
      (projectiveChartToLaurent R j).comp (chartAlgEquivFin R (n + 1) j).symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, chartAlgEquivFin_symm_X]
    exact (projectiveOverlapToLaurent_right_coordinate R i j (j.succAbove a)).trans
      (projectiveChartToLaurent_coordinate R j (j.succAbove a)).symm
  have hb := AlgHom.congr_fun h (chartAlgEquivFin R (n + 1) j b)
  have hx (a : ChartRing R (n + 1) j) :
      overlapRightAlgHom R (n + 1) i j a = overlapRight R (n + 1) i j a := rfl
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply, hx] using hb

end Projective.Hypersurface
