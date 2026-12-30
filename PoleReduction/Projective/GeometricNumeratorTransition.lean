import PoleReduction.Projective.GeometricPoleCoefficients

/-! # Polynomial numerator transitions forced by geometric pole bounds

Every compatible top form with the independent geometric pole bound has
ordinary polynomial numerators on all charts. These numerators satisfy the
twisted transition on the actual overlaps. Both existence and transition are
proved from actual differential forms, without presupposing a homogeneous
global numerator or injectivity on de Rham cohomology.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

open Hypersurface
universe u
variable (R : Type u) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

/-- A polynomial numerator divided by the actual original chart equation. -/
def chartPolynomialPoleCoefficient (i : Fin (n + 2)) (m : ℕ)
    (b : MvPolynomial (Fin (n + 1)) R) : ComplementChartRing R (n + 1) f hf i :=
  algebraMap (MvPolynomial (Fin (n + 1)) R) (ComplementChartRing R (n + 1) f hf i) b *
    IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
      (chartEquation R (n + 1) f hf i) ^ m

/-- Its actual ordered chart top form. -/
def chartPolynomialPoleForm (i : Fin (n + 2)) (m : ℕ)
    (b : MvPolynomial (Fin (n + 1)) R) :
    Forms R (ComplementChartRing R (n + 1) f hf i) (n + 1) :=
  chartPolynomialPoleCoefficient R f hf i m b • complementChartVolume R f hf i

set_option maxHeartbeats 1600000 in
-- Rewriting the orientation twice reduces the scalar action on the chart form.
/-- Every geometrically bounded chart form has an oriented polynomial numerator. -/
theorem exists_oriented_chartPolynomialPoleForm (i : Fin (n + 2)) (m : ℕ)
    (w : Forms R (ComplementChartRing R (n + 1) f hf i) (n + 1))
    (hw : w ∈ complementChartPoleForms R f hf i (n + 1) m) :
    ∃ b : MvPolynomial (Fin (n + 1)) R,
      w = (-1 : ℤ) ^ (i : ℕ) • chartPolynomialPoleForm R f hf i m b := by
  let z : ℤ := (-1) ^ (i : ℕ)
  have hz : z * z = 1 := by
    dsimp [z]
    rw [← mul_pow]
    simp
  have hwz : z • w ∈ complementChartPoleForms R f hf i (n + 1) m := by
    have h := (complementChartPoleForms R f hf i (n + 1) m).smul_mem (z : R) hw
    simpa only [Int.cast_smul_eq_zsmul] using h
  obtain ⟨b, hb⟩ := (mem_complementChartPoleForms_iff_polynomial R f hf i m (z • w)).mp hwz
  have hb' : chartPolynomialPoleForm R f hf i m b = z • w := by
    simpa only [chartPolynomialPoleForm, chartPolynomialPoleCoefficient,
      complementChart_invSelf] using hb
  refine ⟨b, ?_⟩
  change w = z • chartPolynomialPoleForm R f hf i m b
  rw [hb', smul_smul, hz, one_smul]

/-- A bounded compatible family admits simultaneous integral polynomial numerators. -/
theorem exists_compatible_chartPolynomialNumerators (m : ℕ)
    (w : complementCompatibleForms R f hf (n + 1))
    (hw : w ∈ complementCompatibleGeometricPoleForms R f hf (n + 1) m) :
    ∃ b : Fin (n + 2) → MvPolynomial (Fin (n + 1)) R,
      ∀ i, w.val i = (-1 : ℤ) ^ (i : ℕ) • chartPolynomialPoleForm R f hf i m (b i) := by
  classical
  choose b hb using fun i => exists_oriented_chartPolynomialPoleForm R f hf i m (w.val i) (hw i)
  exact ⟨b, hb⟩

/-- Actual form compatibility forces the regular numerator transition of degree m*d-(n+2). -/
theorem compatible_chartPolynomialNumerators_transition (m : ℕ)
    (w : complementCompatibleForms R f hf (n + 1))
    (b : Fin (n + 2) → MvPolynomial (Fin (n + 1)) R)
    (hb : ∀ i, w.val i = (-1 : ℤ) ^ (i : ℕ) • chartPolynomialPoleForm R f hf i m (b i))
    (i j : Fin (n + 2)) :
    complementOverlapLeft R (n + 1) f hf i j
        (algebraMap (MvPolynomial (Fin (n + 1)) R)
          (ComplementChartRing R (n + 1) f hf i) (b i)) *
        complementOverlapScale R (n + 1) f hf i j ^ (n + 2) =
      complementOverlapRight R (n + 1) f hf i j
        (algebraMap (MvPolynomial (Fin (n + 1)) R)
          (ComplementChartRing R (n + 1) f hf j) (b j)) *
        complementOverlapScale R (n + 1) f hf i j ^ (m * d) := by
  let L := complementOverlapLeft R (n + 1) f hf i j
  let M := complementOverlapRight R (n + 1) f hf i j
  let s := complementOverlapScale R (n + 1) f hf i j
  let v := IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
    (chartEquation R (n + 1) f hf i)
  let u := IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf j)
    (chartEquation R (n + 1) f hf j)
  let bi := L (algebraMap (MvPolynomial (Fin (n + 1)) R)
    (ComplementChartRing R (n + 1) f hf i) (b i))
  let bj := M (algebraMap (MvPolynomial (Fin (n + 1)) R)
    (ComplementChartRing R (n + 1) f hf j) (b j))
  have hc := complementCompatibleVolumeCoefficients_transition R f hf w
    (fun l => chartPolynomialPoleCoefficient R f hf l m (b l)) hb i j
  have hc' : (bi * (L v) ^ m) * s ^ (n + 2) = bj * (M u) ^ m := by
    simpa only [chartPolynomialPoleCoefficient, map_mul, map_pow] using hc
  have hv : M u = s ^ d * L v := complementOverlap_invSelf R (n + 1) f hf i j
  have hu : IsUnit (L v) := by
    apply IsUnit.of_mul_eq_one_right
      (L (algebraMap (ChartRing R (n + 1) i) (ComplementChartRing R (n + 1) f hf i)
        (chartEquation R (n + 1) f hf i)))
    change L _ * L v = 1
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  apply (hu.pow m).mul_right_cancel
  change (bi * s ^ (n + 2)) * (L v) ^ m = (bj * s ^ (m * d)) * (L v) ^ m
  calc
    _ = (bi * (L v) ^ m) * s ^ (n + 2) := by ring
    _ = bj * (M u) ^ m := hc'
    _ = _ := by rw [hv, mul_pow, ← pow_mul, Nat.mul_comm d m]; ring

set_option maxHeartbeats 1600000 in
-- Obtaining the polynomial family elaborates its compatibility on overlaps.
/-- A geometric bounded family gives polynomial numerators with the proved actual overlap law. -/
theorem exists_chartPolynomialNumerators_with_transition (m : ℕ)
    (w : complementCompatibleForms R f hf (n + 1))
    (hw : w ∈ complementCompatibleGeometricPoleForms R f hf (n + 1) m) :
    ∃ b : Fin (n + 2) → MvPolynomial (Fin (n + 1)) R,
      (∀ i, w.val i = (-1 : ℤ) ^ (i : ℕ) • chartPolynomialPoleForm R f hf i m (b i)) ∧
      ∀ i j,
        complementOverlapLeft R (n + 1) f hf i j
            (algebraMap (MvPolynomial (Fin (n + 1)) R)
              (ComplementChartRing R (n + 1) f hf i) (b i)) *
            complementOverlapScale R (n + 1) f hf i j ^ (n + 2) =
          complementOverlapRight R (n + 1) f hf i j
            (algebraMap (MvPolynomial (Fin (n + 1)) R)
              (ComplementChartRing R (n + 1) f hf j) (b j)) *
            complementOverlapScale R (n + 1) f hf i j ^ (m * d) := by
  obtain ⟨b, hb⟩ := exists_compatible_chartPolynomialNumerators R f hf m w hw
  exact ⟨b, hb, compatible_chartPolynomialNumerators_transition R f hf m w b hb⟩

end Projective.DifferentialForms
