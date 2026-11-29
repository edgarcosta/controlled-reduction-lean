import PoleReduction.DifferentialForms.ComplementOverlapDeRham
import PoleReduction.DifferentialForms.EulerReductionPrimitive

/-! # Explicit reduction primitives on the original complement charts

One displayed cone primitive is pulled back to each original chart. The
derivative is proved as an equality of forms, with the projective orientation.
Compatibility of the primitive itself on overlaps is proved in `ComplementPrimitiveOverlap`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

theorem complementChartSpecialization_f_isUnit (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    IsUnit (complementChartSpecialization R f hf i f) := by
  simp only [complementChartSpecialization, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
    chartSpecialization_homogeneous R n f hf i]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- The normalized section of the affine cone over the original projective chart. -/
def complementChartConeMap (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)
    (i : Fin (n + 2)) :
    Localization.Away f →ₐ[R] ComplementChartRing R (n + 1) f hf i :=
  IsLocalization.Away.liftAlgHom f (complementChartSpecialization_f_isUnit R f hf i)

@[simp]
theorem complementChartConeMap_map (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)
    (i : Fin (n + 2)) (b : Coordinates R (n + 1)) :
    complementChartConeMap R f hf i (algebraMap (Coordinates R (n + 1)) (Localization.Away f) b) =
      complementChartSpecialization R f hf i b := by
  simp [complementChartConeMap, IsLocalization.Away.liftAlgHom]

@[simp]
theorem complementChartConeMap_invSelf (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)
    (i : Fin (n + 2)) :
    complementChartConeMap R f hf i (IsLocalization.Away.invSelf (S := Localization.Away f) f) =
      IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
        (chartEquation R (n + 1) f hf i) := by
  let h := complementChartConeMap R f hf i
  let u := IsLocalization.Away.invSelf (S := Localization.Away f) f
  let v := IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
    (chartEquation R (n + 1) f hf i)
  have hu : h u * complementChartSpecialization R f hf i f = 1 := by
    rw [← complementChartConeMap_map R f hf i f]
    change h u * h _ = 1
    rw [← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have hv : complementChartSpecialization R f hf i f * v = 1 := by
    simp only [complementChartSpecialization, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
      chartSpecialization_homogeneous R n f hf i]
    exact IsLocalization.Away.mul_invSelf _
  change h u = v
  calc
    h u = h u * (complementChartSpecialization R f hf i f * v) := by rw [hv, mul_one]
    _ = (h u * complementChartSpecialization R f hf i f) * v := (mul_assoc _ _ _).symm
    _ = v := by rw [hu, one_mul]

set_option backward.isDefEq.respectTransparency true in
/-- The cone pole form restricts to the oriented original chart pole form. -/
theorem complementChartConeMap_poleForm (f b : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) (k : ℕ) :
    formMapOfHom R (Localization.Away f) (ComplementChartRing R (n + 1) f hf i)
        (complementChartConeMap R f hf i) (n + 1)
        (eulerPoleForm R (Localization.Away f)
          (IsLocalization.Away.invSelf (S := Localization.Away f) f) b k) =
      (-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i b k := by
  have hvol : eulerVolumeForm R (Localization.Away f) (n := n) =
      coordinateEulerForm R (Localization.Away f)
        (polynomialCoordinates R (Localization.Away f) (n := n + 1)) := rfl
  simp only [eulerPoleForm, formMapOfHom_smul, map_mul, map_pow,
    complementChartConeMap_map, complementChartConeMap_invSelf, hvol,
    formMapOfHom_coordinateEulerForm, polynomialCoordinates]
  simp only [complementChart_coordinateEulerForm]
  exact (smul_comm _ _ _).symm

/-- The chart primitive is a displayed formula in its actual homogeneous ratios. -/
def complementChartReductionPrimitive (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)
    (i : Fin (n + 2)) (a : Fin (n + 2) → Coordinates R (n + 1)) (k : ℕ) :
    Forms R (ComplementChartRing R (n + 1) f hf i) n :=
  eulerReductionPrimitive R (ComplementChartRing R (n + 1) f hf i)
    (fun l => complementChartSpecialization R f hf i (X l))
    (fun l => complementChartSpecialization R f hf i (a l))
    (IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
      (chartEquation R (n + 1) f hf i)) k

/-- The displayed chart primitive is precisely the pullback of the displayed cone primitive. -/
theorem complementChartConeMap_primitive (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)
    (i : Fin (n + 2)) (a : Fin (n + 2) → Coordinates R (n + 1)) (k : ℕ) :
    formMapOfHom R (Localization.Away f) (ComplementChartRing R (n + 1) f hf i)
        (complementChartConeMap R f hf i) n
        (eulerReductionPrimitive R (Localization.Away f)
          (polynomialCoordinates R (Localization.Away f))
          (fun l => algebraMap (Coordinates R (n + 1)) (Localization.Away f) (a l))
          (IsLocalization.Away.invSelf (S := Localization.Away f) f) k) =
      complementChartReductionPrimitive R f hf i a k := by
  simp only [formMapOfHom_eulerReductionPrimitive, polynomialCoordinates,
    complementChartConeMap_map, complementChartConeMap_invSelf, complementChartReductionPrimitive]

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 800000 in
-- Naturality compares the cone and the original homogeneous chart localization.
/-- The explicit chart primitive differentiates to the oriented reduction difference. -/
theorem complementChartReductionPrimitive_derivative
    (f b : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (hsum : ∑ l, a l * pderiv l f = b) (k : ℕ)
    (ha : ∀ l, (a l).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ))) (i : Fin (n + 2)) :
    exteriorDerivative R (ComplementChartRing R (n + 1) f hf i) (dehomogenize R i f) n
        (complementChartReductionPrimitive R f hf i a k) =
      k • ((-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i b (k + 1)) -
        (-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i (numeratorDivergence R a) k := by
  have h := congrArg
    (formMapOfHom R (Localization.Away f) (ComplementChartRing R (n + 1) f hf i)
      (complementChartConeMap R f hf i) (n + 1))
    (eulerReductionPrimitive_derivative R (Localization.Away f) f b d hf a hsum k ha)
  rw [formMapOfHom_exteriorDerivative R (Localization.Away f)
      (ComplementChartRing R (n + 1) f hf i) f (dehomogenize R i f),
    complementChartConeMap_primitive] at h
  simpa only [map_sub, map_nsmul, complementChartConeMap_poleForm] using h

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 800000 in
-- This specializes the same cone primitive, using the single integral splitting.
/-- A fixed integral splitting yields explicit primitives on every original projective chart. -/
theorem complementChart_splitting_primitive_derivative {m : ℕ}
    (f : Coordinates R (n + 1)) (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun l => pderiv l f) (d - 1) (fun _ => hf.pderiv) m)
    (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ))
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d) (i : Fin (n + 2)) :
    exteriorDerivative R (ComplementChartRing R (n + 1) f hf i) (dehomogenize R i f) n
        (complementChartReductionPrimitive R f hf i (fun l => s.coefficient l b) k) =
      k • ((-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i b.val (k + 1)) -
        (-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i (s.reductionOperator b) k := by
  have h := congrArg
    (formMapOfHom R (Localization.Away f) (ComplementChartRing R (n + 1) f hf i)
      (complementChartConeMap R f hf i) (n + 1))
    (euler_splitting_primitive_derivative R (Localization.Away f) f hd hf s b k hm)
  rw [formMapOfHom_exteriorDerivative R (Localization.Away f)
      (ComplementChartRing R (n + 1) f hf i) f (dehomogenize R i f),
    complementChartConeMap_primitive] at h
  simpa only [map_sub, map_nsmul, complementChartConeMap_poleForm] using h

end Projective.DifferentialForms
