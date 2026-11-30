import PoleReduction.Projective.StandardIntersectionAnchorBasis

/-!
# Removing an inverted chart at a positive differential weight

The actual logarithmic exterior coefficients use any coordinate at most
once. If their exponents in the removed chart are positive, recovering an
ordinary chart-coordinate coefficient loses at most that one factor. The
remaining coefficient is regular on the smaller actual intersection.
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

/-- The actual nonempty intersection with one more standard chart inverted. -/
abbrev adjoinStandardChart (I : StandardIntersectionIndex n) (j : Fin (n + 1)) :
    StandardIntersectionIndex n := ⟨Insert.insert j I.val, Finset.insert_nonempty _ _⟩

set_option maxHeartbeats 1600000 in
-- Recover all actual coordinate coefficients and reconstruct their exterior basis expansion.
/-- Positive logarithmic coefficient exponents permit removal of that inverted chart. -/
theorem standardIntersectionFormToLaurent_extend_across_coordinate
    (I : StandardIntersectionIndex n) (j : Fin (n + 1)) (hj : j ∉ I.val)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n (adjoinStandardChart n I j).val) q)
    (hpos : ∀ (s : Set.powersetCard (Fin (n + 1)) q) (alpha : Fin (n + 1) → Int),
      ((standardLaurentExteriorBasis R n q).repr
        (standardIntersectionFormToLaurent R n (adjoinStandardChart n I j) q w) s).coeff alpha ≠ 0 →
        1 ≤ alpha j) :
    standardIntersectionFormToLaurent R n (adjoinStandardChart n I j) q w ∈
      LinearMap.range (standardIntersectionFormToLaurent R n I q) := by
  classical
  let J := adjoinStandardChart n I j
  let i := I.anchor
  have hi : i ∈ I.val := I.anchor_mem
  have hiJ : i ∈ J.val := Finset.mem_insert_of_mem hi
  have hji : j ≠ i := fun he => hj (he.symm ▸ hi)
  let bI := (standardIntersectionAnchorBasis R n I i hi).exteriorPower q
  let bJ := (standardIntersectionAnchorBasis R n J i hiJ).exteriorPower q
  have hcoeff (s : Set.powersetCard (Fin n) q) :
      standardIntersectionToLaurent R n J.val (bJ.repr w s) ∈
        Set.range (standardIntersectionToLaurent R n I.val) := by
    apply (mem_range_standardIntersectionToLaurent_iff R n I.val _).mpr
    refine ⟨standardIntersectionToLaurent_homogeneous R n J.val _, ?_⟩
    intro alpha halpha k hk
    by_cases hkj : k = j
    · subst k
      have hp : ((standardLaurentExteriorBasis R n q).repr
          (standardIntersectionFormToLaurent R n J q w) (anchorExteriorIndex n q i s)).coeff
            (alpha + anchorExteriorWeight n q i s) ≠ 0 := by
        rw [standardIntersectionAnchor_laurentCoefficient R n J i hiJ,
          anchorExteriorRatio_eq_single, AddMonoidAlgebra.coeff_mul_single_apply]
        simpa using halpha
      have hbound := hpos (anchorExteriorIndex n q i s)
        (alpha + anchorExteriorWeight n q i s) hp
      have hc := anchorExteriorWeight_le_one n q i s j hji
      change 1 ≤ alpha j + anchorExteriorWeight n q i s j at hbound
      omega
    · apply standardIntersectionToLaurent_regular R n J.val (bJ.repr w s) alpha halpha k
      intro hmem
      rcases Finset.mem_insert.mp hmem with hmem | hmem
      · exact hkj hmem
      · exact hk hmem
  choose c hc using hcoeff
  refine ⟨∑ s, c s • bI s, ?_⟩
  have hb (s : Set.powersetCard (Fin n) q) :
      standardIntersectionFormToLaurent R n I q (bI s) =
        standardIntersectionFormToLaurent R n J q (bJ s) := by
    rw [standardIntersectionAnchorExterior_toLaurent,
      standardIntersectionAnchorExterior_toLaurent]
  calc
    standardIntersectionFormToLaurent R n I q (∑ s, c s • bI s) =
        ∑ s, standardIntersectionToLaurent R n I.val (c s) •
          standardIntersectionFormToLaurent R n I q (bI s) := by
      simp only [standardIntersectionFormToLaurent, map_sum, formMapOfHom_smul]
    _ = ∑ s, standardIntersectionToLaurent R n J.val (bJ.repr w s) •
          standardIntersectionFormToLaurent R n J q (bJ s) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hc s, hb s]
    _ = standardIntersectionFormToLaurent R n J q w := by
      conv_rhs => rw [← bJ.sum_repr w]
      simp only [standardIntersectionFormToLaurent, map_sum, formMapOfHom_smul]

end Projective.Hypersurface
