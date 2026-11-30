import PoleReduction.Projective.StandardIntersectionTwistedLaurentForms
import PoleReduction.Projective.StandardIntersectionFormProjection
import PoleReduction.Projective.StandardIntersectionPositiveWeightExtension

/-!
# Actual extension and weight projection for twisted intersection forms

The O(t) numerator is the original regular differential form. Reanchoring
uses an actual coordinate unit on the intersection. In a coordinate
other than the anchor, a positive logarithmic exponent still permits
removing that inverted chart, preserving the twisted integral module.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

local notation "L" => CHK.LaurentRing (ι := Fin (n + 1)) R

/-- Every actual twisted Laurent weight has a source in the same twisted integral module. -/
theorem standardIntersectionTwistedFormToLaurent_weightProjection_mem_range
    (t q : Nat) (I : StandardIntersectionIndex n) (alpha : Fin (n + 1) → Int)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    standardLaurentFormWeightProjection R n q alpha
        (standardIntersectionTwistedFormToLaurent R n t q I w) ∈
      LinearMap.range (standardIntersectionTwistedFormToLaurent R n t q I) := by
  obtain ⟨v, hv⟩ := standardIntersectionFormToLaurent_weightProjection_mem_range R n I q
    (alpha - Pi.single I.anchor (t : Int)) w
  refine ⟨v, ?_⟩
  simp only [standardIntersectionTwistedFormToLaurent_apply,
    laurentCoordinateUnit_pow_character, standardLaurentFormWeightProjection_character_smul, hv]

/-- Any chart already in the intersection may be used for the actual homogeneous twist. -/
theorem standardIntersectionTwistedFormToLaurent_reanchor
    (t q : Nat) (I : StandardIntersectionIndex n) (i : Fin (n + 1)) (hi : i ∈ I.val)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    standardIntersectionTwistedFormToLaurent R n t q I w =
      (CHK.laurentCoordinateUnit R i : L) ^ t •
        standardIntersectionFormToLaurent R n I q
          ((standardIntersectionCoordinateUnit R n I i I.anchor hi I.anchor_mem :
            StandardIntersectionRing R n I.val) ^ t • w) := by
  have hu : standardIntersectionToLaurent R n I.val
      (standardIntersectionCoordinateUnit R n I i I.anchor hi I.anchor_mem :
        StandardIntersectionRing R n I.val) =
      (CHK.laurentCoordinateUnit R I.anchor : L) *
        (↑(CHK.laurentCoordinateUnit R i)⁻¹ : L) :=
    standardIntersectionToLaurent_ratio R n I.val i hi I.anchor
  have hm : (CHK.laurentCoordinateUnit R i : L) ^ t *
      ((CHK.laurentCoordinateUnit R I.anchor : L) *
        (↑(CHK.laurentCoordinateUnit R i)⁻¹ : L)) ^ t =
      (CHK.laurentCoordinateUnit R I.anchor : L) ^ t := by
    rw [← mul_pow, mul_left_comm, Units.mul_inv, mul_one]
  rw [show standardIntersectionFormToLaurent R n I q
      ((standardIntersectionCoordinateUnit R n I i I.anchor hi I.anchor_mem :
        StandardIntersectionRing R n I.val) ^ t • w) =
      standardIntersectionToLaurent R n I.val
        ((standardIntersectionCoordinateUnit R n I i I.anchor hi I.anchor_mem :
          StandardIntersectionRing R n I.val) ^ t) •
        standardIntersectionFormToLaurent R n I q w from
      formMapOfHom_smul R _ _ (standardIntersectionToLaurent R n I.val) q _ _,
    map_pow, hu, smul_smul, hm]
  rfl

set_option maxHeartbeats 400000 in
-- Use a common anchor so removing another coordinate does not alter its exponent.
/-- Positive logarithmic coefficients extend through removal of a chart in actual O(t) forms. -/
theorem standardIntersectionTwistedFormToLaurent_extend_across_coordinate
    (t q : Nat) (I : StandardIntersectionIndex n) (j : Fin (n + 1)) (hj : j ∉ I.val)
    (w : Forms R (StandardIntersectionRing R n (adjoinStandardChart n I j).val) q)
    (hpos : ∀ (s : Set.powersetCard (Fin (n + 1)) q) (alpha : Fin (n + 1) → Int),
      ((standardLaurentExteriorBasis R n q).repr
        (standardIntersectionTwistedFormToLaurent R n t q (adjoinStandardChart n I j) w)
          s).coeff alpha ≠ 0 → 1 ≤ alpha j) :
    standardIntersectionTwistedFormToLaurent R n t q (adjoinStandardChart n I j) w ∈
      LinearMap.range (standardIntersectionTwistedFormToLaurent R n t q I) := by
  classical
  let J := adjoinStandardChart n I j
  let i := I.anchor
  have hi : i ∈ I.val := I.anchor_mem
  have hiJ : i ∈ J.val := Finset.mem_insert_of_mem hi
  have hji : j ≠ i := fun he => hj (he.symm ▸ hi)
  let w' : Forms R (StandardIntersectionRing R n J.val) q :=
    (standardIntersectionCoordinateUnit R n J i J.anchor hiJ J.anchor_mem :
      StandardIntersectionRing R n J.val) ^ t • w
  have he : standardIntersectionTwistedFormToLaurent R n t q J w =
      (CHK.laurentCoordinateUnit R i : L) ^ t •
        standardIntersectionFormToLaurent R n J q w' :=
    standardIntersectionTwistedFormToLaurent_reanchor R n t q J i hiJ w
  have hp (s : Set.powersetCard (Fin (n + 1)) q) (alpha : Fin (n + 1) → Int)
      (ha : ((standardLaurentExteriorBasis R n q).repr
        (standardIntersectionFormToLaurent R n J q w') s).coeff alpha ≠ 0) :
      1 ≤ alpha j := by
    have ha' : ((standardLaurentExteriorBasis R n q).repr
        (standardIntersectionTwistedFormToLaurent R n t q J w) s).coeff
          (Pi.single i (t : Int) + alpha) ≠ 0 := by
      rw [he, laurentCoordinateUnit_pow_character, map_smul, Finsupp.smul_apply]
      simpa only [smul_eq_mul, AddMonoidAlgebra.coeff_single_mul_apply,
        neg_add_cancel_left, one_mul] using ha
    have hb := hpos s (Pi.single i (t : Int) + alpha) ha'
    simpa [Pi.single_apply, hji] using hb
  obtain ⟨v, hv⟩ :=
    standardIntersectionFormToLaurent_extend_across_coordinate R n I j hj q w' hp
  refine ⟨v, ?_⟩
  rw [he, standardIntersectionTwistedFormToLaurent_apply, hv]

/-- A selected positive coordinate gives an actual extension for each projected twisted weight. -/
theorem standardIntersectionTwistedFormToLaurent_projected_extend
    (t q : Nat) (I : StandardIntersectionIndex n) (j : Fin (n + 1)) (hj : j ∉ I.val)
    (alpha : Fin (n + 1) → Int) (ha : 0 < alpha j)
    (w : Forms R (StandardIntersectionRing R n (adjoinStandardChart n I j).val) q) :
    standardLaurentFormWeightProjection R n q alpha
      (standardIntersectionTwistedFormToLaurent R n t q (adjoinStandardChart n I j) w) ∈
        LinearMap.range (standardIntersectionTwistedFormToLaurent R n t q I) := by
  obtain ⟨v, hv⟩ := standardIntersectionTwistedFormToLaurent_weightProjection_mem_range R n t q
    (adjoinStandardChart n I j) alpha w
  rw [← hv]
  apply standardIntersectionTwistedFormToLaurent_extend_across_coordinate R n t q I j hj v
  intro s beta hb
  rw [hv] at hb
  have hba := standardLaurentFormWeightProjection_coeff_ne_zero R n q alpha beta _ s hb
  subst beta
  omega

end Projective.Hypersurface
