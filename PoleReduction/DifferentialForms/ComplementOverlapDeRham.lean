import PoleReduction.DifferentialForms.ComplementOverlapAlgebra
import PoleReduction.DifferentialForms.ComplementChartDeRham
import PoleReduction.DifferentialForms.EulerFormTransition

/-! # De Rham restrictions and rational forms on original chart overlaps

Both restriction maps are maps of actual cochain complexes. The oriented pole
forms agree as forms on the common overlap when their total weight is zero.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The de Rham complex on the original complement overlap ring. -/
abbrev complementOverlapDeRhamComplex (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i j : Fin (n + 2)) : CochainComplex (ModuleCat R) ℕ :=
  localizedDeRhamComplex R (ComplementOverlapRing R (n + 1) f hf i j)
    (complementOverlapPolynomial R (n + 1) f hf i j)

/-- Restriction from the left chart is a cochain map, in every degree. -/
def complementOverlapDeRhamLeft (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i j : Fin (n + 2)) :
    complementChartDeRhamComplex R f hf i ⟶ complementOverlapDeRhamComplex R f hf i j :=
  localizedDeRhamMapOfHom R (ComplementChartRing R (n + 1) f hf i)
    (ComplementOverlapRing R (n + 1) f hf i j)
    (dehomogenize R i f) (complementOverlapPolynomial R (n + 1) f hf i j)
    (complementOverlapLeft R (n + 1) f hf i j)

/-- Restriction from the right chart uses the same target differential. -/
def complementOverlapDeRhamRight (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i j : Fin (n + 2)) :
    complementChartDeRhamComplex R f hf j ⟶ complementOverlapDeRhamComplex R f hf i j :=
  localizedDeRhamMapOfHom R (ComplementChartRing R (n + 1) f hf j)
    (ComplementOverlapRing R (n + 1) f hf i j)
    (dehomogenize R j f) (complementOverlapPolynomial R (n + 1) f hf i j)
    (complementOverlapRight R (n + 1) f hf i j)

/-- The Euler expression in the original ratios is the oriented affine volume. -/
theorem complementChart_coordinateEulerForm (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    coordinateEulerForm R (ComplementChartRing R (n + 1) f hf i)
        (fun l => complementChartSpecialization R f hf i (X l)) =
      (-1 : ℤ) ^ (i : ℕ) • complementChartVolume R f hf i := by
  rw [coordinateEulerForm_of_eq_one R _ _ i (complementChartSpecialization_self R f hf i)]
  simp only [Fin.removeNth, complementChartSpecialization_X, complementChartVolume]

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 800000 in
-- The two original homogeneous localizations add several scalar towers.
/-- The oriented top-volume transition, including its full Jacobian weight. -/
theorem complementOverlap_volume (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i j : Fin (n + 2)) :
    formMapOfHom R (ComplementChartRing R (n + 1) f hf i)
        (ComplementOverlapRing R (n + 1) f hf i j)
        (complementOverlapLeft R (n + 1) f hf i j) (n + 1)
        ((-1 : ℤ) ^ (i : ℕ) • complementChartVolume R f hf i) =
      complementOverlapScale R (n + 1) f hf i j ^ (n + 2) •
        formMapOfHom R (ComplementChartRing R (n + 1) f hf j)
          (ComplementOverlapRing R (n + 1) f hf i j)
          (complementOverlapRight R (n + 1) f hf i j) (n + 1)
          ((-1 : ℤ) ^ (j : ℕ) • complementChartVolume R f hf j) := by
  let O := ComplementOverlapRing R (n + 1) f hf i j
  let A := ComplementChartRing R (n + 1) f hf i
  let B := ComplementChartRing R (n + 1) f hf j
  let L := complementOverlapLeft R (n + 1) f hf i j
  let M := complementOverlapRight R (n + 1) f hf i j
  let ti := fun l => complementChartSpecialization R f hf i (X l)
  let tj := fun l => complementChartSpecialization R f hf j (X l)
  let s := complementOverlapScale R (n + 1) f hf i j
  have hL := formMapOfHom_coordinateEulerForm R A L ti
  have hM := formMapOfHom_coordinateEulerForm R B M tj
  have hi := congrArg (formMapOfHom R A O L (n + 1))
    (complementChart_coordinateEulerForm R f hf i)
  have hj := congrArg (formMapOfHom R B O M (n + 1))
    (complementChart_coordinateEulerForm R f hf j)
  have ht : (fun l => complementOverlapLeft R (n + 1) f hf i j
      (complementChartSpecialization R f hf i (X l))) =
      (fun l => complementOverlapScale R (n + 1) f hf i j *
        complementOverlapRight R (n + 1) f hf i j
          (complementChartSpecialization R f hf j (X l))) := by
    funext l
    simp only [complementChartSpecialization_X]
    exact complementOverlap_coordinate R (n + 1) f hf i j l
  calc
    _ = coordinateEulerForm R O (fun l => L (ti l)) := hi.symm.trans hL
    _ = coordinateEulerForm R O (fun l => s * M (tj l)) := congrArg (coordinateEulerForm R O) ht
    _ = s ^ (n + 2) • coordinateEulerForm R O (fun l => M (tj l)) :=
      coordinateEulerForm_scale R O _ j (by simp [tj, M]) s
    _ = _ := congrArg (fun α => s ^ (n + 2) • α) (hM.symm.trans hj)

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1600000 in
-- This compares forms over three original double-localized chart rings.
/-- Homogeneous rational top forms agree on the overlap with their projective orientations. -/
theorem complementOverlap_poleForm {m : ℕ} (f b : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hb : b.IsHomogeneous m)
    (i j : Fin (n + 2)) (k : ℕ) (hm : m + (n + 2) = k * d) :
    formMapOfHom R (ComplementChartRing R (n + 1) f hf i)
        (ComplementOverlapRing R (n + 1) f hf i j)
        (complementOverlapLeft R (n + 1) f hf i j) (n + 1)
        ((-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i b k) =
      formMapOfHom R (ComplementChartRing R (n + 1) f hf j)
        (ComplementOverlapRing R (n + 1) f hf i j)
        (complementOverlapRight R (n + 1) f hf i j) (n + 1)
        ((-1 : ℤ) ^ (j : ℕ) • complementChartPoleForm R f hf j b k) := by
  let L := complementOverlapLeft R (n + 1) f hf i j
  let M := complementOverlapRight R (n + 1) f hf i j
  let s := complementOverlapScale R (n + 1) f hf i j
  let u := IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
    (chartEquation R (n + 1) f hf i)
  let v := IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf j)
    (chartEquation R (n + 1) f hf j)
  have hb' : L (complementChartSpecialization R f hf i b) =
      s ^ m * M (complementChartSpecialization R f hf j b) :=
    complementOverlap_homogeneous R n f b hf hb i j
  have hv : M v = s ^ d * L u := complementOverlap_invSelf R (n + 1) f hf i j
  have hc : (L (complementChartSpecialization R f hf i b) * (L u) ^ k) * s ^ (n + 2) =
      M (complementChartSpecialization R f hf j b) * (M v) ^ k := by
    rw [hb', hv, mul_pow, ← pow_mul]
    calc
      _ = M (complementChartSpecialization R f hf j b) * (L u) ^ k *
          (s ^ m * s ^ (n + 2)) := by ring
      _ = _ := by rw [← pow_add, hm, Nat.mul_comm k d]; ring
  exact formMapOfHom_signed_smul_eq R (ComplementChartRing R (n + 1) f hf i) L M
    (complementChartSpecialization R f hf i b * u ^ k)
    (complementChartSpecialization R f hf j b * v ^ k) (s ^ (n + 2))
    ((-1 : ℤ) ^ (i : ℕ)) ((-1 : ℤ) ^ (j : ℕ))
    (complementChartVolume R f hf i) (complementChartVolume R f hf j)
    (complementOverlap_volume R f hf i j) (by simpa only [map_mul, map_pow] using hc)

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 800000 in
-- Integer degrees include zero numerators in negative homogeneous pieces.
/-- Pole-form compatibility also handles integer numerator degrees without truncation. -/
theorem complementOverlap_poleForm_int {m : ℤ} (f b : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hb : b.IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) m)
    (i j : Fin (n + 2)) (k : ℕ) (hm : m + (n + 2 : ℕ) = (k : ℤ) * (d : ℤ)) :
    formMapOfHom R (ComplementChartRing R (n + 1) f hf i)
        (ComplementOverlapRing R (n + 1) f hf i j)
        (complementOverlapLeft R (n + 1) f hf i j) (n + 1)
        ((-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i b k) =
      formMapOfHom R (ComplementChartRing R (n + 1) f hf j)
        (ComplementOverlapRing R (n + 1) f hf i j)
        (complementOverlapRight R (n + 1) f hf i j) (n + 1)
        ((-1 : ℤ) ^ (j : ℕ) • complementChartPoleForm R f hf j b k) := by
  by_cases hm0 : 0 ≤ m
  · have hm' : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
    have hb' : b.IsHomogeneous m.toNat :=
      Koszul.homogeneous_nat_of_int (by simpa only [hm'] using hb)
    have he : m.toNat + (n + 2) = k * d := by
      have h : (m.toNat : ℤ) + (n + 2 : ℕ) = (k : ℤ) * (d : ℤ) := by rwa [hm']
      exact_mod_cast h
    exact complementOverlap_poleForm R f b hf hb' i j k he
  · have hb0 : b = 0 := by
      ext a
      change b.coeff a = 0
      by_contra h
      have he := hb h
      rw [Koszul.weight_one_int] at he
      omega
    simp only [hb0, complementChartPoleForm, map_zero, zero_mul, zero_smul, smul_zero]

end Projective.DifferentialForms
