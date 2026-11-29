import PoleReduction.DifferentialForms.ComplementChartAlgebra
import PoleReduction.DifferentialForms.ChartOverlap

/-! # Restriction maps for the original complement chart overlaps

The common target is the actual homogeneous overlap ring, localized at the
image of the left chart equation. Both chart maps preserve the coefficient
algebra. No coordinate transition is assumed.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MvPolynomial HomogeneousLocalization

namespace Projective.Hypersurface

variable (R : Type*) [CommRing R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

instance overlapAlgebra (i j : Fin (n + 1)) : Algebra R (OverlapRing R n i j) :=
  ((fromZeroRingHom (grading R n) _).comp (constants R n)).toAlgebra

/-- Restriction from the left projective chart, with its coefficient algebra. -/
def overlapLeftAlgHom (i j : Fin (n + 1)) :
    ChartRing R n i →ₐ[R] OverlapRing R n i j where
  __ := overlapLeft R n i j
  commutes' _ := awayMap_fromZeroRingHom _ _ _ _

/-- Restriction from the right projective chart, with its coefficient algebra. -/
def overlapRightAlgHom (i j : Fin (n + 1)) :
    ChartRing R n j →ₐ[R] OverlapRing R n i j where
  __ := overlapRight R n i j
  commutes' _ := awayMap_fromZeroRingHom _ _ _ _

instance overlapLeftAlgebra (i j : Fin (n + 1)) :
    Algebra (ChartRing R n i) (OverlapRing R n i j) :=
  (overlapLeft R n i j).toAlgebra

instance overlapLeftTower (i j : Fin (n + 1)) :
    @IsScalarTower R (ChartRing R n i) (OverlapRing R n i j)
      (chartAlgebra R n i).toSMul (overlapLeftAlgebra R n i j).toSMul
      (overlapAlgebra R n i j).toSMul :=
  IsScalarTower.of_algebraMap_eq (fun r => ((overlapLeftAlgHom R n i j).commutes r).symm)

/-- The actual projective overlap is a localization at X_j/X_i. -/
instance overlapLeft_isLocalization (i j : Fin (n + 1)) :
    IsLocalization.Away (chartCoordinate R n i j) (OverlapRing R n i j) := by
  have h := Away.isLocalization_mul (𝒜 := grading R n) (isHomogeneous_X R i)
    (isHomogeneous_X R j) rfl (by decide : (1 : ℕ) ≠ 0)
  simpa only [Away.isLocalizationElem, pow_one, chartCoordinate] using h

/-- The coordinate transition is multiplication by X_j/X_i. -/
theorem overlap_coordinate (i j l : Fin (n + 1)) :
    overlapLeft R n i j (chartCoordinate R n i l) =
      overlapLeft R n i j (chartCoordinate R n i j) *
        overlapRight R n i j (chartCoordinate R n j l) := by
  apply HomogeneousLocalization.val_injective
  simp only [overlapLeft, overlapRight, chartCoordinate, awayMap_mk,
    val_mul, Away.val_mk, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, pow_one]
  ring

theorem overlap_coordinate_inverse (i j : Fin (n + 1)) :
    overlapLeft R n i j (chartCoordinate R n i j) *
      overlapRight R n i j (chartCoordinate R n j i) = 1 := by
  rw [← overlap_coordinate, chartCoordinate_self, map_one]

/-- The coordinate ring of the complement inside the original projective overlap. -/
abbrev ComplementOverlapRing {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i j : Fin (n + 1)) :=
  Localization.Away (overlapLeft R n i j (chartEquation R n f hf i))

/-- The left chart equation is inverted in the common overlap ring. -/
theorem complementOverlap_left_equation_isUnit {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i j : Fin (n + 1)) :
    IsUnit (algebraMap (OverlapRing R n i j) (ComplementOverlapRing R n f hf i j)
      (overlapLeft R n i j (chartEquation R n f hf i))) :=
  IsLocalization.Away.algebraMap_isUnit _

/-- The transition equation proves that the right equation is also inverted. -/
theorem complementOverlap_right_equation_isUnit {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i j : Fin (n + 1)) :
    IsUnit (algebraMap (OverlapRing R n i j) (ComplementOverlapRing R n f hf i j)
      (overlapRight R n i j (chartEquation R n f hf j))) := by
  have h := complementOverlap_left_equation_isUnit R n f hf i j
  simp only [overlap_equation, map_mul] at h
  exact (IsUnit.mul_iff.mp h).2

/-- Restriction from the original left complement chart. -/
def complementOverlapLeft {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i j : Fin (n + 1)) :
    ComplementChartRing R n f hf i →ₐ[R] ComplementOverlapRing R n f hf i j :=
  IsLocalization.Away.liftAlgHom (chartEquation R n f hf i)
    (f := (IsScalarTower.toAlgHom R (OverlapRing R n i j)
      (ComplementOverlapRing R n f hf i j)).comp (overlapLeftAlgHom R n i j))
    (complementOverlap_left_equation_isUnit R n f hf i j)

/-- Restriction from the original right complement chart. -/
def complementOverlapRight {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i j : Fin (n + 1)) :
    ComplementChartRing R n f hf j →ₐ[R] ComplementOverlapRing R n f hf i j :=
  IsLocalization.Away.liftAlgHom (chartEquation R n f hf j)
    (f := (IsScalarTower.toAlgHom R (OverlapRing R n i j)
      (ComplementOverlapRing R n f hf i j)).comp (overlapRightAlgHom R n i j))
    (complementOverlap_right_equation_isUnit R n f hf i j)

@[simp]
theorem complementOverlapLeft_map {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i j : Fin (n + 1)) (a : ChartRing R n i) :
    complementOverlapLeft R n f hf i j
        (algebraMap (ChartRing R n i) (ComplementChartRing R n f hf i) a) =
      algebraMap (OverlapRing R n i j) (ComplementOverlapRing R n f hf i j)
        (overlapLeft R n i j a) := by
  simp [complementOverlapLeft, IsLocalization.Away.liftAlgHom, overlapLeftAlgHom]

@[simp]
theorem complementOverlapRight_map {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i j : Fin (n + 1)) (a : ChartRing R n j) :
    complementOverlapRight R n f hf i j
        (algebraMap (ChartRing R n j) (ComplementChartRing R n f hf j) a) =
      algebraMap (OverlapRing R n i j) (ComplementOverlapRing R n f hf i j)
        (overlapRight R n i j a) := by
  simp [complementOverlapRight, IsLocalization.Away.liftAlgHom, overlapRightAlgHom]

/-- The overlap denominator in the ordered left chart coordinates. -/
def complementOverlapPolynomial {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i j : Fin (n + 1)) : MvPolynomial (Fin n) R :=
  chartAlgEquivFin R n i (chartCoordinate R n i j * chartEquation R n f hf i)

/-- The polynomial algebra on the common overlap uses the original left ratios. -/
instance complementOverlapPolynomialAlgebra {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i j : Fin (n + 1)) :
    Algebra (MvPolynomial (Fin n) R) (ComplementOverlapRing R n f hf i j) :=
  (((algebraMap (OverlapRing R n i j) (ComplementOverlapRing R n f hf i j)).comp
    (overlapLeft R n i j)).comp (chartAlgEquivFin R n i).symm.toRingHom).toAlgebra

instance complementOverlapPolynomialTower {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i j : Fin (n + 1)) :
    @IsScalarTower R (MvPolynomial (Fin n) R) (ComplementOverlapRing R n f hf i j)
      _ (complementOverlapPolynomialAlgebra R n f hf i j).toSMul _ := by
  apply IsScalarTower.of_algebraMap_eq
  intro r
  change algebraMap R _ r = algebraMap (OverlapRing R n i j) _
    (overlapLeft R n i j ((chartAlgEquivFin R n i).symm (algebraMap R _ r)))
  rw [AlgEquiv.commutes]
  change algebraMap R _ r = algebraMap (OverlapRing R n i j) _
    (overlapLeftAlgHom R n i j (algebraMap R _ r))
  rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

@[simp]
theorem complementOverlap_map {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i j : Fin (n + 1)) (a : ChartRing R n i) :
    algebraMap (MvPolynomial (Fin n) R) (ComplementOverlapRing R n f hf i j)
        (chartAlgEquivFin R n i a) =
      algebraMap (OverlapRing R n i j) (ComplementOverlapRing R n f hf i j)
        (overlapLeft R n i j a) := by
  change algebraMap (OverlapRing R n i j) _ (overlapLeft R n i j
    ((chartAlgEquivFin R n i).symm (chartAlgEquivFin R n i a))) = _
  rw [AlgEquiv.symm_apply_apply]

/-- The original double localization is a localization at one polynomial. -/
instance complementOverlap_isLocalization {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i j : Fin (n + 1)) :
    IsLocalization.Away (complementOverlapPolynomial R n f hf i j)
      (ComplementOverlapRing R n f hf i j) := by
  have : IsLocalization.Away
      (chartCoordinate R n i j * chartEquation R n f hf i)
      (ComplementOverlapRing R n f hf i j) :=
    IsLocalization.Away.mul' (OverlapRing R n i j) _ _ _
  apply IsLocalization.of_ringEquiv_left (chartAlgEquivFin R n i).symm.toRingEquiv
    (M₁ := Submonoid.powers (chartCoordinate R n i j * chartEquation R n f hf i))
    (M₂ := Submonoid.powers (complementOverlapPolynomial R n f hf i j))
  · rw [Submonoid.map_powers]
    simp [complementOverlapPolynomial]
  · intro a
    rfl

theorem complementOverlapPolynomial_eq {d : ℕ} (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i j : Fin (n + 2)) :
    complementOverlapPolynomial R (n + 1) f hf i j =
      DifferentialForms.dehomogenize R i (X j) * DifferentialForms.dehomogenize R i f := by
  rw [complementOverlapPolynomial, map_mul, chartAlgEquivFin_equation]
  congr 1
  rw [← chartAlgEquivFin_specialization]
  simp [chartSpecialization]

/-- The transition unit X_j/X_i in the common complement overlap. -/
def complementOverlapScale {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i j : Fin (n + 1)) : ComplementOverlapRing R n f hf i j :=
  algebraMap (OverlapRing R n i j) _ (overlapLeft R n i j (chartCoordinate R n i j))

theorem complementOverlapScale_isUnit {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i j : Fin (n + 1)) :
    IsUnit (complementOverlapScale R n f hf i j) :=
  (overlap_coordinate_isUnit R n i j).map (algebraMap (OverlapRing R n i j) _)

/-- The transition formula for the actual ratios after restricting the complement charts. -/
theorem complementOverlap_coordinate {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i j l : Fin (n + 1)) :
    complementOverlapLeft R n f hf i j
        (algebraMap (ChartRing R n i) _ (chartCoordinate R n i l)) =
      complementOverlapScale R n f hf i j *
        complementOverlapRight R n f hf i j
          (algebraMap (ChartRing R n j) _ (chartCoordinate R n j l)) := by
  rw [complementOverlapLeft_map, complementOverlapRight_map, overlap_coordinate, map_mul]
  rfl

/-- Homogeneous numerators have the stated transition weight on the actual overlap. -/
theorem complementOverlap_homogeneous {d m : ℕ} (f b : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hb : b.IsHomogeneous m) (i j : Fin (n + 2)) :
    complementOverlapLeft R (n + 1) f hf i j
        (algebraMap (ChartRing R (n + 1) i) _ (chartSpecialization R (n + 1) i b)) =
      complementOverlapScale R (n + 1) f hf i j ^ m *
        complementOverlapRight R (n + 1) f hf i j
          (algebraMap (ChartRing R (n + 1) j) _ (chartSpecialization R (n + 1) j b)) := by
  rw [complementOverlapLeft_map, complementOverlapRight_map,
    chartSpecialization_homogeneous R n b hb i, chartSpecialization_homogeneous R n b hb j]
  simp only [overlap_equation R (n + 1) b hb i j, map_mul, map_pow]
  rfl

/-- Inverses of the two chart equations have the opposite transition weight. -/
theorem complementOverlap_invSelf {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i j : Fin (n + 1)) :
    complementOverlapRight R n f hf i j
        (IsLocalization.Away.invSelf (S := ComplementChartRing R n f hf j)
          (chartEquation R n f hf j)) =
      complementOverlapScale R n f hf i j ^ d *
        complementOverlapLeft R n f hf i j
          (IsLocalization.Away.invSelf (S := ComplementChartRing R n f hf i)
            (chartEquation R n f hf i)) := by
  let L := complementOverlapLeft R n f hf i j
  let M := complementOverlapRight R n f hf i j
  let t := algebraMap (OverlapRing R n i j) (ComplementOverlapRing R n f hf i j)
  let u := IsLocalization.Away.invSelf (S := ComplementChartRing R n f hf i)
    (chartEquation R n f hf i)
  let v := IsLocalization.Away.invSelf (S := ComplementChartRing R n f hf j)
    (chartEquation R n f hf j)
  have hL : t (overlapLeft R n i j (chartEquation R n f hf i)) * L u = 1 := by
    rw [← complementOverlapLeft_map]
    change L _ * L _ = 1
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hM : t (overlapRight R n i j (chartEquation R n f hf j)) * M v = 1 := by
    rw [← complementOverlapRight_map]
    change M _ * M _ = 1
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  apply (complementOverlap_right_equation_isUnit R n f hf i j).mul_left_cancel
  change t (overlapRight R n i j (chartEquation R n f hf j)) * M v =
    t (overlapRight R n i j (chartEquation R n f hf j)) *
      (complementOverlapScale R n f hf i j ^ d * L u)
  rw [hM]
  have he := congrArg t (overlap_equation R n f hf i j)
  simp only [map_mul, map_pow] at he
  change t (overlapLeft R n i j (chartEquation R n f hf i)) =
    complementOverlapScale R n f hf i j ^ d *
      t (overlapRight R n i j (chartEquation R n f hf j)) at he
  calc
    1 = t (overlapLeft R n i j (chartEquation R n f hf i)) * L u := hL.symm
    _ = _ := by rw [he]; ring

end Projective.Hypersurface
