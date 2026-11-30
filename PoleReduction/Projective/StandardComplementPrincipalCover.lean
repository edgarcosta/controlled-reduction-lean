import PoleReduction.Projective.StandardIntersectionComplementLocalization

/-!
# The global principal-cover elements on actual standard intersections

The original global element `x_j^d/f` restricts to the indicated coordinate
power divided by the chosen local equation. This identity relates the
coordinate-localization denominators to the global principal affine cover.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

open MvPolynomial HomogeneousLocalization
open scoped BigOperators

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- The original global chart element has its literal coordinate-over-equation value. -/
theorem complementRestriction_chartElement_mul_equation (i j : Fin (n + 1)) :
    complementRestriction R n f hf i (complementChartElement R n f hf j) *
        algebraMap (ChartRing R n i) (ComplementChartRing R n f hf i)
          (chartEquation R n f hf i) =
      algebraMap (ChartRing R n i) (ComplementChartRing R n f hf i)
        (chartCoordinate R n i j) ^ d := by
  apply (complementChartHomogeneousEquiv R n f hf i).injective
  rw [map_mul, map_pow, complementChartHomogeneousEquiv_map,
    complementChartHomogeneousEquiv_map]
  simp only [complementRestriction, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.apply_symm_apply]
  change complementToHomogeneousChart R n f hf i (complementChartElement R n f hf j) *
      awayMap (grading R n) hf rfl (chartEquation R n f hf i) = _
  apply HomogeneousLocalization.val_injective
  simp only [complementToHomogeneousChart, complementChartElement, Away.isLocalizationElem,
    chartEquation, chartCoordinate, AlgHom.coe_mk, awayMap_mk, Away.val_mk, val_mul,
    val_pow, pow_one, Localization.mk_mul, Localization.mk_pow]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow,
    mul_pow]
  ring

/-- The same identity holds on every original nonempty standard intersection. -/
theorem complementGlobalToStandardIntersection_chartElement_mul_equation
    (I : StandardIntersectionIndex n) (j : Fin (n + 1)) :
    complementGlobalToStandardIntersection R n f hf I (complementChartElement R n f hf j) *
        algebraMap (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I)
            (standardIntersectionEquation R n f hf I) =
      algebraMap (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I)
          (intersectionRatio R n I.val I.anchor I.anchor_mem j) ^ d := by
  have h := congrArg
    (complementChartToStandardIntersection R n f hf I I.anchor I.anchor_mem)
    (complementRestriction_chartElement_mul_equation R n f hf I.anchor j)
  simpa only [map_mul, map_pow, complementChartToStandardIntersection_map,
    complementGlobalToStandardIntersection, AlgHom.comp_apply,
    standardIntersectionEquation, intersectionRatio] using h

/-- On adding one chart, the homogeneous localization denominator differs
from its coordinate power by an already invertible anchor product. -/
theorem standardIntersectionRestrictionDenominator_insert_mul
    (I : StandardIntersectionIndex n) (j : Fin (n + 1)) (hj : j ∉ I.val) :
    standardIntersectionRestrictionDenominator R n I
        ⟨insert j I.val, Finset.insert_nonempty j I.val⟩ *
        algebraMap (ChartRing R n I.anchor) (StandardIntersectionRing R n I.val)
          (intersectionChartDenominator R n I.val I.anchor) =
      intersectionRatio R n I.val I.anchor I.anchor_mem j ^ I.val.card := by
  have hdiff : insert j I.val \ I.val = {j} := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hc : (I.val.erase I.anchor).card + 1 = I.val.card := by
    rw [Finset.card_erase_of_mem I.anchor_mem]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr I.property)
  have hu : standardIntersectionRestrictionDenominator R n I
      ⟨insert j I.val, Finset.insert_nonempty j I.val⟩ =
      Away.isLocalizationElem (intersectionMonomial_homogeneous R n I.val)
        (isHomogeneous_X R j) := by
    simp only [standardIntersectionRestrictionDenominator, hdiff,
      intersectionMonomial, Finset.prod_singleton, Finset.card_singleton]
  change standardIntersectionRestrictionDenominator R n I
      ⟨insert j I.val, Finset.insert_nonempty j I.val⟩ *
      chartToStandardIntersection R n I.val I.anchor I.anchor_mem
        (intersectionChartDenominator R n I.val I.anchor) = _
  rw [hu]
  rw [intersectionChartDenominator_eq]
  apply HomogeneousLocalization.val_injective
  simp only [Away.isLocalizationElem, intersectionRatio, chartCoordinate,
    chartToStandardIntersection, AlgHom.coe_mk, awayMap_mk, Away.val_mk,
    val_mul, val_pow, pow_one, Localization.mk_mul, Localization.mk_pow]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow,
    mul_pow]
  rw [intersectionMonomial_erase R n I.val I.anchor I.anchor_mem]
  simp only [← hc, mul_pow, pow_succ]
  ring

/-- A power of the original global chart element clears the actual
denominator introduced by adding that chart. -/
theorem standardComplementRestrictionDenominator_dvd_chartElement_power
    (hd : 0 < d) (I : StandardIntersectionIndex n) (j : Fin (n + 1)) (hj : j ∉ I.val) :
    algebraMap (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I)
          (standardIntersectionRestrictionDenominator R n I
            ⟨insert j I.val, Finset.insert_nonempty j I.val⟩) ∣
      complementGlobalToStandardIntersection R n f hf I
        (complementChartElement R n f hf j) ^ I.val.card := by
  let P := StandardIntersectionRing R n I.val
  let A := StandardComplementIntersectionRing R n f hf I
  let u := algebraMap P A (standardIntersectionRestrictionDenominator R n I
    ⟨insert j I.val, Finset.insert_nonempty j I.val⟩)
  let c := algebraMap P A (intersectionRatio R n I.val I.anchor I.anchor_mem j)
  let t := algebraMap P A (standardIntersectionEquation R n f hf I)
  let s := complementGlobalToStandardIntersection R n f hf I
    (complementChartElement R n f hf j)
  have hdiv : u ∣ c ^ I.val.card := by
    refine ⟨algebraMap P A (algebraMap (ChartRing R n I.anchor) P
      (intersectionChartDenominator R n I.val I.anchor)), ?_⟩
    have h := congrArg (algebraMap P A)
      (standardIntersectionRestrictionDenominator_insert_mul R n I j hj)
    simpa only [map_mul, map_pow] using h.symm
  have hst : s * t = c ^ d :=
    complementGlobalToStandardIntersection_chartElement_mul_equation R n f hf I j
  have hpow : (s * t) ^ I.val.card = (c ^ I.val.card) ^ d := by
    rw [hst, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hdiv' : u ∣ s ^ I.val.card * t ^ I.val.card := by
    rw [← mul_pow, hpow]
    exact dvd_pow hdiv hd.ne'
  obtain ⟨z, hz⟩ := hdiv'
  have ht : IsUnit (t ^ I.val.card) :=
    (IsLocalization.Away.algebraMap_isUnit
      (S := A) (standardIntersectionEquation R n f hf I)).pow I.val.card
  let v : Aˣ := ht.unit
  have hv : (v : A) = t ^ I.val.card := ht.unit_spec
  have hv0 : (v : A) * (v⁻¹ : Aˣ) = 1 := v.val_inv
  refine ⟨z * (v⁻¹ : Aˣ), ?_⟩
  change s ^ I.val.card = u * (z * (v⁻¹ : Aˣ))
  calc
    s ^ I.val.card = (s ^ I.val.card * t ^ I.val.card) * (v⁻¹ : Aˣ) := by
      rw [← hv, mul_assoc, hv0, mul_one]
    _ = (u * z) * (v⁻¹ : Aˣ) := by rw [hz]
    _ = u * (z * (v⁻¹ : Aˣ)) := mul_assoc _ _ _

end Projective.Hypersurface
