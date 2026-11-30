import PoleReduction.Projective.StandardIntersectionLaurentCoordinates
import PoleReduction.Projective.ExteriorCoefficientAnchor
import PoleReduction.Projective.StandardLaurentFormWeights

/-!
# Coordinate exterior bases with any chosen chart anchor

A standard intersection can be presented using every chart it contains.
The actual differential basis in that presentation uses the literal ratios
to the selected chart, permitting comparisons which remove another chart
without changing the anchor.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open MvPolynomial KaehlerDifferential

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

/-- The actual differential basis using any chart present in the intersection. -/
def standardIntersectionAnchorBasis (I : StandardIntersectionIndex n)
    (i : Fin (n + 1)) (hi : i ∈ I.val) :
    Module.Basis (Fin n) (StandardIntersectionRing R n I.val)
      (KaehlerDifferential R (StandardIntersectionRing R n I.val)) := by
  letI : Algebra (ChartRing R n i) (StandardIntersectionRing R n I.val) :=
    (chartToStandardIntersection R n I.val i hi).toAlgebra
  letI := standardIntersection_isLocalization R n I.val i hi
  letI instPoly : Algebra (MvPolynomial (Fin n) R) (StandardIntersectionRing R n I.val) :=
    ((chartToStandardIntersection R n I.val i hi).comp
      (chartAlgEquivFin R n i).symm.toAlgHom).toAlgebra
  letI : @IsScalarTower R (MvPolynomial (Fin n) R) (StandardIntersectionRing R n I.val)
      _ instPoly.toSMul _ :=
    IsScalarTower.of_algHom ((chartToStandardIntersection R n I.val i hi).comp
      (chartAlgEquivFin R n i).symm.toAlgHom)
  let p := chartAlgEquivFin R n i (intersectionChartDenominator R n I.val i)
  letI : IsLocalization.Away p (StandardIntersectionRing R n I.val) := by
    apply IsLocalization.of_ringEquiv_left (chartAlgEquivFin R n i).symm.toRingEquiv
      (M₁ := Submonoid.powers (intersectionChartDenominator R n I.val i))
      (M₂ := Submonoid.powers p)
    · rw [Submonoid.map_powers]
      exact congrArg Submonoid.powers ((chartAlgEquivFin R n i).symm_apply_apply _)
    · intro a
      rfl
  exact localizedCoordinateBasis R (StandardIntersectionRing R n I.val) p

/-- These basis one-forms are derivatives of the original chart ratios. -/
theorem standardIntersectionAnchorBasis_apply (I : StandardIntersectionIndex n)
    (i : Fin (n + 1)) (hi : i ∈ I.val) (j : Fin n) :
    standardIntersectionAnchorBasis R n I i hi j =
      D R (StandardIntersectionRing R n I.val)
        (intersectionRatio R n I.val i hi (i.succAbove j)) := by
  unfold standardIntersectionAnchorBasis
  rw [localizedCoordinateBasis_apply]
  congr 1
  change chartToStandardIntersection R n I.val i hi
    ((chartAlgEquivFin R n i).symm (X j)) = _
  rw [chartAlgEquivFin_symm_X]
  rfl

/-- Ordered wedge indices avoid the selected homogeneous anchor. -/
def anchorExteriorIndex (q : Nat) (i : Fin (n + 1))
    (s : Set.powersetCard (Fin n) q) : Set.powersetCard (Fin (n + 1)) q :=
  Set.powersetCard.ofFinEmbEquiv
    ((Set.powersetCard.ofFinEmbEquiv.symm s).trans (Fin.succAboveOrderEmb i))

@[simp]
theorem anchorExteriorIndex_enum (q : Nat) (i : Fin (n + 1))
    (s : Set.powersetCard (Fin n) q) (k : Fin q) :
    Set.powersetCard.ofFinEmbEquiv.symm (anchorExteriorIndex n q i s) k =
      i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm s k) := by
  simp [anchorExteriorIndex]

/-- The embedded exterior index never contains the omitted anchor. -/
theorem anchor_notMem_exteriorIndex (q : Nat) (i : Fin (n + 1))
    (s : Set.powersetCard (Fin n) q) : i ∉ (anchorExteriorIndex n q i s).val := by
  intro hi
  have hm : i ∈ Set.range (Set.powersetCard.ofFinEmbEquiv.symm (anchorExteriorIndex n q i s)) :=
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem _ i).mpr hi
  obtain ⟨k, hk⟩ := hm
  rw [anchorExteriorIndex_enum] at hk
  exact Fin.succAbove_ne i _ hk

/-- Distinct coordinate exterior indices remain distinct after omitting the anchor. -/
theorem anchorExteriorIndex_injective (q : Nat) (i : Fin (n + 1)) :
    Function.Injective (anchorExteriorIndex n q i) := by
  intro s t hst
  apply Set.powersetCard.ofFinEmbEquiv.symm.injective
  apply DFunLike.ext
  intro k
  apply (Fin.succAboveOrderEmb i).injective
  have h := congrArg (fun a : Set.powersetCard (Fin (n + 1)) q =>
    Set.powersetCard.ofFinEmbEquiv.symm a k) hst
  simpa only [anchorExteriorIndex_enum, Fin.succAboveOrderEmb_apply] using h


/-- The literal product of coordinate ratios carried by one chart exterior basis vector. -/
def anchorExteriorRatio (q : Nat) (i : Fin (n + 1))
    (s : Set.powersetCard (Fin n) q) : CHK.LaurentRing (ι := Fin (n + 1)) R :=
  ∏ k : Fin q,
    (CHK.laurentCoordinateUnit R (i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm s k)) :
      CHK.LaurentRing (ι := Fin (n + 1)) R) *
      (↑(CHK.laurentCoordinateUnit R i)⁻¹ : CHK.LaurentRing (ι := Fin (n + 1)) R)

/-- The ratio factor of each actual exterior basis vector is a Laurent unit. -/
theorem anchorExteriorRatio_isUnit (q : Nat) (i : Fin (n + 1))
    (s : Set.powersetCard (Fin n) q) : IsUnit (anchorExteriorRatio R n q i s) := by
  rw [anchorExteriorRatio, IsUnit.prod_iff]
  intro k _
  exact (CHK.laurentCoordinateUnit R _).isUnit.mul ((CHK.laurentCoordinateUnit R i)⁻¹).isUnit

/-- A coordinate wedge pulls back to its ratio times a logarithmic difference wedge. -/
theorem standardIntersectionAnchorExterior_toLaurent
    (I : StandardIntersectionIndex n) (i : Fin (n + 1)) (hi : i ∈ I.val)
    (q : Nat) (s : Set.powersetCard (Fin n) q) :
    standardIntersectionFormToLaurent R n I q
        ((standardIntersectionAnchorBasis R n I i hi).exteriorPower q s) =
      anchorExteriorRatio R n q i s • exteriorPower.ιMulti
        (CHK.LaurentRing (ι := Fin (n + 1)) R) q (fun k =>
          standardLaurentLogarithmicBasis R n
            (i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm s k)) -
          standardLaurentLogarithmicBasis R n i) := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  have hb : (fun k : Fin q => standardIntersectionAnchorBasis R n I i hi
      (Set.powersetCard.ofFinEmbEquiv.symm s k)) =
      fun k => D R (StandardIntersectionRing R n I.val)
        (intersectionRatio R n I.val i hi
          (i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm s k))) := by
    funext k
    exact standardIntersectionAnchorBasis_apply R n I i hi _
  simp only [Function.comp_def]
  rw [hb, standardIntersectionFormToLaurent, formMapOfHom_exact_wedge]
  simp_rw [standardIntersectionToLaurent_ratio, standardLaurent_derivative_ratio]
  exact AlternatingMap.map_smul_univ _ _ _

/-- Off-anchor coefficients of logarithmic differences are the original exterior coordinates. -/
theorem standardLaurentDifferenceExteriorCoefficient (q : Nat) (i : Fin (n + 1))
    (s t : Set.powersetCard (Fin n) q) :
    (standardLaurentExteriorBasis R n q).repr
      (exteriorPower.ιMulti (CHK.LaurentRing (ι := Fin (n + 1)) R) q (fun k =>
        standardLaurentLogarithmicBasis R n
          (i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm t k)) -
        standardLaurentLogarithmicBasis R n i)) (anchorExteriorIndex n q i s) =
      if s = t then 1 else 0 := by
  classical
  have hs := exteriorCoefficient_sub_anchor
    (CHK.LaurentRing (ι := Fin (n + 1)) R)
    (KaehlerDifferential R (CHK.LaurentRing (ι := Fin (n + 1)) R))
    (standardLaurentLogarithmicBasis R n) q i (anchorExteriorIndex n q i s)
    (anchor_notMem_exteriorIndex n q i s)
    (fun k => standardLaurentLogarithmicBasis R n
      (i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm t k))) (fun _ => 1)
  simp only [one_smul] at hs
  change (standardLaurentExteriorBasis R n q).repr _ _ = _ at hs
  rw [hs]
  have he : exteriorPower.ιMulti (CHK.LaurentRing (ι := Fin (n + 1)) R) q
      (fun k => standardLaurentLogarithmicBasis R n
        (i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm t k))) =
      (standardLaurentExteriorBasis R n q) (anchorExteriorIndex n q i t) := by
    rw [standardLaurentExteriorBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    simp only [anchorExteriorIndex_enum, Function.comp_def]
  rw [he]
  change (standardLaurentExteriorBasis R n q).repr
    (standardLaurentExteriorBasis R n q (anchorExteriorIndex n q i t))
    (anchorExteriorIndex n q i s) = _
  rw [Module.Basis.repr_self]
  simp only [Finsupp.single_apply, (anchorExteriorIndex_injective n q i).eq_iff, eq_comm]

/-- Off-anchor coefficients of a chart basis wedge select its original coordinate index. -/
theorem standardIntersectionAnchorExterior_laurentCoefficient
    (I : StandardIntersectionIndex n) (i : Fin (n + 1)) (hi : i ∈ I.val)
    (q : Nat) (s t : Set.powersetCard (Fin n) q) :
    (standardLaurentExteriorBasis R n q).repr
        (standardIntersectionFormToLaurent R n I q
          ((standardIntersectionAnchorBasis R n I i hi).exteriorPower q t))
        (anchorExteriorIndex n q i s) =
      if s = t then anchorExteriorRatio R n q i s else 0 := by
  classical
  rw [standardIntersectionAnchorExterior_toLaurent, map_smul, Finsupp.smul_apply,
    standardLaurentDifferenceExteriorCoefficient]
  change anchorExteriorRatio R n q i t * (if s = t then 1 else 0) = _
  split_ifs with h
  · subst t
    exact mul_one _
  · exact mul_zero _

set_option maxHeartbeats 400000 in
-- Compare the two actual exterior bases and their coefficient scalar actions.
/-- Actual chart coefficients are recovered from the off-anchor Laurent coefficients. -/
theorem standardIntersectionAnchor_laurentCoefficient
    (I : StandardIntersectionIndex n) (i : Fin (n + 1)) (hi : i ∈ I.val)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q)
    (s : Set.powersetCard (Fin n) q) :
    (standardLaurentExteriorBasis R n q).repr
        (standardIntersectionFormToLaurent R n I q w) (anchorExteriorIndex n q i s) =
      standardIntersectionToLaurent R n I.val
        (((standardIntersectionAnchorBasis R n I i hi).exteriorPower q).repr w s) *
          anchorExteriorRatio R n q i s := by
  classical
  let b := (standardIntersectionAnchorBasis R n I i hi).exteriorPower q
  conv_lhs => rw [← b.sum_repr w]
  have hsmul (c : StandardIntersectionRing R n I.val)
      (v : Forms R (StandardIntersectionRing R n I.val) q) :
      standardIntersectionFormToLaurent R n I q (c • v) =
        standardIntersectionToLaurent R n I.val c •
          standardIntersectionFormToLaurent R n I q v :=
    formMapOfHom_smul R _ _ (standardIntersectionToLaurent R n I.val) q c v
  simp only [map_sum, hsmul, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  change (∑ t, standardIntersectionToLaurent R n I.val (b.repr w t) *
    (standardLaurentExteriorBasis R n q).repr
      (standardIntersectionFormToLaurent R n I q (b t)) (anchorExteriorIndex n q i s)) = _
  simp only [b, standardIntersectionAnchorExterior_laurentCoefficient, mul_ite, mul_zero]
  simp


/-- The exact character weight of the ratio attached to one exterior basis vector. -/
def anchorExteriorWeight (q : Nat) (i : Fin (n + 1))
    (s : Set.powersetCard (Fin n) q) : Fin (n + 1) → Int :=
  ∑ k : Fin q, (Pi.single (i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm s k)) 1 -
    Pi.single i 1)

/-- Each basis ratio is its literal Laurent character, with no scalar denominators. -/
theorem anchorExteriorRatio_eq_single (q : Nat) (i : Fin (n + 1))
    (s : Set.powersetCard (Fin n) q) :
    anchorExteriorRatio R n q i s = AddMonoidAlgebra.single (anchorExteriorWeight n q i s) 1 := by
  have h := congrArg (fun u : (CHK.LaurentRing (ι := Fin (n + 1)) R)ˣ =>
    (u : CHK.LaurentRing (ι := Fin (n + 1)) R))
    (CHK.latticeUnit_sum R Finset.univ (fun k : Fin q =>
      Pi.single (i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm s k)) 1 - Pi.single i 1))
  simpa only [anchorExteriorRatio, anchorExteriorWeight, Units.coe_prod,
    CHK.laurentCoordinateUnit, CHK.latticeUnit, Units.val_mk, Units.inv_mk,
    AddMonoidAlgebra.single_mul_single, one_mul, sub_eq_add_neg] using h.symm

/-- An exterior basis wedge uses each non-anchor coordinate at most once. -/
theorem anchorExteriorWeight_le_one (q : Nat) (i : Fin (n + 1))
    (s : Set.powersetCard (Fin n) q) (j : Fin (n + 1)) (hji : j ≠ i) :
    anchorExteriorWeight n q i s j ≤ 1 := by
  classical
  let u : Fin q → Fin (n + 1) := fun k =>
    i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm s k)
  have hu : Function.Injective u :=
    (Fin.succAboveOrderEmb i).injective.comp (Set.powersetCard.ofFinEmbEquiv.symm s).injective
  change (∑ k : Fin q, ((Pi.single (u k) (1 : Int) : Fin (n + 1) → Int) -
    (Pi.single i 1 : Fin (n + 1) → Int))) j ≤ 1
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.single_apply, ite_eq_right hji, sub_zero]
  by_cases hj : ∃ k, u k = j
  · obtain ⟨k, rfl⟩ := hj
    simp [hu.eq_iff]
  · have hne (k : Fin q) : j ≠ u k := fun he => hj ⟨k, he.symm⟩
    simp [hne]

end Projective.Hypersurface
