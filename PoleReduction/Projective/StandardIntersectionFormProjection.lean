import PoleReduction.Projective.StandardIntersectionAnchorBasis
import PoleReduction.Projective.StandardLaurentProjectionScalar
import PoleReduction.Projective.ExteriorAnchorIntegralCoefficients

/-!
# Weight projections preserve actual intersection differential forms

Recovering each ordinary chart-basis coefficient reduces projection to
literal coefficient extraction in the actual intersection ring. The
remaining exterior vectors have integral constant coefficients. This
constructs actual source forms for every projected Laurent image.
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

set_option maxHeartbeats 400000 in
-- Reconstruct the actual source form from finitely many extracted chart coefficients.
/-- Each literal Laurent weight projection comes from an actual form on the same intersection. -/
theorem standardIntersectionFormToLaurent_weightProjection_mem_range
    (I : StandardIntersectionIndex n) (q : Nat) (alpha : Fin (n + 1) → Int)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    standardLaurentFormWeightProjection R n q alpha
        (standardIntersectionFormToLaurent R n I q w) ∈
      LinearMap.range (standardIntersectionFormToLaurent R n I q) := by
  classical
  let i := I.anchor
  have hi : i ∈ I.val := I.anchor_mem
  let b := (standardIntersectionAnchorBasis R n I i hi).exteriorPower q
  have hc' (s : Set.powersetCard (Fin n) q) :
      standardLaurentWeightProjection R n (alpha - anchorExteriorWeight n q i s)
        (standardIntersectionToLaurent R n I.val (b.repr w s)) ∈
          Set.range (standardIntersectionToLaurent R n I.val) :=
    standardLaurentWeightProjection_mem_intersection R n I.val
      (alpha - anchorExteriorWeight n q i s) _ ⟨b.repr w s, rfl⟩
  choose c hc using hc'
  have hsmul (r : StandardIntersectionRing R n I.val)
      (v : Forms R (StandardIntersectionRing R n I.val) q) :
      standardIntersectionFormToLaurent R n I q (r • v) =
        standardIntersectionToLaurent R n I.val r •
          standardIntersectionFormToLaurent R n I q v :=
    formMapOfHom_smul R _ _ (standardIntersectionToLaurent R n I.val) q r v
  have hgen (s : Set.powersetCard (Fin n) q) :
      standardIntersectionFormToLaurent R n I q (c s • b s) =
        standardLaurentFormWeightProjection R n q alpha
          (standardIntersectionFormToLaurent R n I q (b.repr w s • b s)) := by
    let v := exteriorPower.ιMulti (CHK.LaurentRing (ι := Fin (n + 1)) R) q (fun k =>
      standardLaurentLogarithmicBasis R n
        (i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm s k)) -
      standardLaurentLogarithmicBasis R n i)
    have hv (t : Set.powersetCard (Fin (n + 1)) q) : ∃ r : R,
        (standardLaurentExteriorBasis R n q).repr v t =
          algebraMap R (CHK.LaurentRing (ι := Fin (n + 1)) R) r :=
      exteriorCoefficient_sub_anchor_integral R _ _ (standardLaurentLogarithmicBasis R n)
        q i (fun k => i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm s k)) t
    have hb : standardIntersectionFormToLaurent R n I q (b s) =
        anchorExteriorRatio R n q i s • v :=
      standardIntersectionAnchorExterior_toLaurent R n I i hi q s
    rw [hsmul, hsmul, hb, smul_smul, smul_smul,
      standardLaurentFormWeightProjection_smul_constant R n q alpha _ v hv,
      anchorExteriorRatio_eq_single, standardLaurentWeightProjection_mul_character, hc s]
  refine ⟨∑ s, c s • b s, ?_⟩
  conv_rhs => rw [← b.sum_repr w]
  simp only [map_sum, hgen]

end Projective.Hypersurface
