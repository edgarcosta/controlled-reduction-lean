import PoleReduction.DifferentialForms.ChartAlgebra

/-!
# Compatibility of hypersurface equations on chart overlaps

In the homogeneous localization at X_i * X_j, the images of the two chart
equations differ by an explicit unit power. Their principal ideals therefore
agree. These are statements about the actual localization restriction maps.
-/

noncomputable section
open MvPolynomial HomogeneousLocalization

namespace Projective.Hypersurface
universe u
variable (R : Type u) [CommRing R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev OverlapRing (i j : Fin (n + 1)) :=
  Away (grading R n) (X i * X j : Coordinates R n)

def overlapLeft (i j : Fin (n + 1)) : ChartRing R n i →+* OverlapRing R n i j :=
  awayMap (grading R n) (isHomogeneous_X R j) rfl

def overlapRight (i j : Fin (n + 1)) : ChartRing R n j →+* OverlapRing R n i j :=
  awayMap (grading R n) (isHomogeneous_X R i) (mul_comm _ _)

set_option backward.isDefEq.respectTransparency false in
theorem overlap_coordinate_isUnit (i j : Fin (n + 1)) :
    IsUnit (overlapLeft R n i j (chartCoordinate R n i j)) := by
  let _ := (overlapLeft R n i j).toAlgebra
  change IsUnit (algebraMap (ChartRing R n i) (OverlapRing R n i j)
    (chartCoordinate R n i j))
  have := Away.isLocalization_mul (𝒜 := grading R n) (isHomogeneous_X R i)
    (isHomogeneous_X R j) rfl (by decide : (1 : ℕ) ≠ 0)
  simpa only [Away.isLocalizationElem, pow_one, chartCoordinate] using
    (IsLocalization.Away.algebraMap_isUnit
      (Away.isLocalizationElem (𝒜 := grading R n) (isHomogeneous_X R i)
        (isHomogeneous_X R j)) :
      IsUnit (algebraMap (ChartRing R n i) (OverlapRing R n i j) _))

set_option backward.isDefEq.respectTransparency false in
theorem overlap_equation {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i j : Fin (n + 1)) :
    overlapLeft R n i j (chartEquation R n f hf i) =
      overlapLeft R n i j (chartCoordinate R n i j) ^ d *
        overlapRight R n i j (chartEquation R n f hf j) := by
  apply HomogeneousLocalization.val_injective
  simp only [overlapLeft, overlapRight, chartEquation, chartCoordinate, awayMap_mk,
    val_mul, val_pow, Away.val_mk, Localization.mk_mul, Localization.mk_pow]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul,
    SubmonoidClass.coe_pow, mul_pow, pow_one]
  ring

theorem overlap_equation_ideals {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i j : Fin (n + 1)) :
    (Ideal.span {chartEquation R n f hf i}).map (overlapLeft R n i j) =
      (Ideal.span {chartEquation R n f hf j}).map (overlapRight R n i j) := by
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    overlap_equation R n f hf i j]
  exact Ideal.span_singleton_mul_left_unit ((overlap_coordinate_isUnit R n i j).pow d) _

end Projective.Hypersurface
