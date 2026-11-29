import PoleReduction.Projective.TwistedStandardCechExactness
import PoleReduction.Projective.StandardLaurentZeroWeightForms

/-!
# Actual ambient form projections and exact nonzero Cech weights

The literal Laurent projections lift uniquely to the original intersection
forms and commute with restriction. Every nonzero homogeneous weight of
ambient forms has a positive coordinate, so its actual integral Cech row
admits signed insertion. No ambient cohomology comparison is assumed.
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

local notation "L" => CHK.LaurentRing (ι := Fin (n + 2)) R

/-- Literal Laurent projection as an actual integral intersection-form endomorphism. -/
def standardIntersectionFormWeightProjection
    (I : StandardIntersectionIndex (n + 1)) (q : Nat) (alpha : Fin (n + 2) → Int) :
    Forms R (StandardIntersectionRing R (n + 1) I.val) q →ₗ[R]
      Forms R (StandardIntersectionRing R (n + 1) I.val) q :=
  (LinearEquiv.ofInjective (standardIntersectionFormToLaurent R (n + 1) I q)
    (standardIntersectionFormToLaurent_injective R n I q)).symm.toLinearMap.comp
      (((standardLaurentFormWeightProjection R (n + 1) q alpha).comp
        (standardIntersectionFormToLaurent R (n + 1) I q)).codRestrict
          (LinearMap.range (standardIntersectionFormToLaurent R (n + 1) I q))
          (standardIntersectionFormToLaurent_weightProjection_mem_range R (n + 1) I q alpha))

/-- The lifted actual projection has the prescribed original Laurent image. -/
theorem standardIntersectionFormWeightProjection_toLaurent
    (I : StandardIntersectionIndex (n + 1)) (q : Nat) (alpha : Fin (n + 2) → Int)
    (w : Forms R (StandardIntersectionRing R (n + 1) I.val) q) :
    standardIntersectionFormToLaurent R (n + 1) I q
        (standardIntersectionFormWeightProjection R n I q alpha w) =
      standardLaurentFormWeightProjection R (n + 1) q alpha
        (standardIntersectionFormToLaurent R (n + 1) I q w) := by
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective (standardIntersectionFormToLaurent R (n + 1) I q)
      (standardIntersectionFormToLaurent_injective R n I q)).apply_symm_apply
        ⟨_, standardIntersectionFormToLaurent_weightProjection_mem_range R (n + 1) I q alpha w⟩)

/-- Actual intersection weight projection commutes with the original restriction maps. -/
theorem standardIntersectionFormWeightProjection_restriction
    {I J : StandardIntersectionIndex (n + 1)} (hIJ : I.val ⊆ J.val)
    (q : Nat) (alpha : Fin (n + 2) → Int)
    (w : Forms R (StandardIntersectionRing R (n + 1) I.val) q) :
    standardIntersectionFormWeightProjection R n J q alpha
        (ambientStandardCechRestriction R (n + 1) q hIJ w) =
      ambientStandardCechRestriction R (n + 1) q hIJ
        (standardIntersectionFormWeightProjection R n I q alpha w) := by
  apply standardIntersectionFormToLaurent_injective R n J q
  simp only [standardIntersectionFormWeightProjection_toLaurent,
    ambientStandardCechRestriction, standardIntersectionFormToLaurent_restriction]

/-- Nonzero total homogeneous degree is absent in every actual ambient intersection form. -/
theorem standardIntersectionFormWeightProjection_eq_zero
    (I : StandardIntersectionIndex (n + 1)) (q : Nat) (alpha : Fin (n + 2) → Int)
    (ha : ∑ j, alpha j ≠ 0) (w : Forms R (StandardIntersectionRing R (n + 1) I.val) q) :
    standardIntersectionFormWeightProjection R n I q alpha w = 0 := by
  apply standardIntersectionFormToLaurent_injective R n I q
  rw [standardIntersectionFormWeightProjection_toLaurent, map_zero]
  apply (standardLaurentExteriorBasis R (n + 1) q).repr.injective
  apply Finsupp.ext
  intro s
  rw [standardLaurentFormWeightProjection_repr, standardLaurentWeightProjection_apply]
  have hz : ((standardLaurentExteriorBasis R (n + 1) q).repr
      (standardIntersectionFormToLaurent R (n + 1) I q w) s).coeff alpha = 0 := by
    by_contra hz
    exact ha (standardIntersectionFormToLaurent_homogeneous R (n + 1) I q w s alpha hz)
  rw [hz, AddMonoidAlgebra.single_zero, map_zero, Finsupp.zero_apply]

/-- Every finite containing support reconstructs the original integral intersection form. -/
theorem standardIntersectionFormWeightProjection_sum
    (I : StandardIntersectionIndex (n + 1)) (q : Nat)
    (w : Forms R (StandardIntersectionRing R (n + 1) I.val) q)
    (S : Finset (Fin (n + 2) → Int))
    (hS : standardLaurentFormWeightSupport R (n + 1) q
      (standardIntersectionFormToLaurent R (n + 1) I q w) ⊆ S) :
    ∑ alpha ∈ S, standardIntersectionFormWeightProjection R n I q alpha w = w := by
  apply standardIntersectionFormToLaurent_injective R n I q
  simp only [map_sum, standardIntersectionFormWeightProjection_toLaurent]
  exact standardLaurentFormWeightProjection_sum R (n + 1) q _ S hS

/-- Project every actual ambient Cech component to one specified Laurent weight. -/
def ambientStandardCechFormWeightProjection (a q : Nat) (alpha : Fin (n + 2) → Int) :
    AmbientStandardCechForms R (n + 1) a q →ₗ[R] AmbientStandardCechForms R (n + 1) a q :=
  FiniteOrderedCech.map R
    (fun I => Forms R (StandardIntersectionRing R (n + 1) I.val) q)
    (fun I => Forms R (StandardIntersectionRing R (n + 1) I.val) q)
    (fun I => standardIntersectionFormWeightProjection R n I q alpha) a

@[simp]
theorem ambientStandardCechFormWeightProjection_apply (a q : Nat)
    (alpha : Fin (n + 2) → Int) (x : AmbientStandardCechForms R (n + 1) a q)
    (I : StandardCechIndex (n + 1) a) :
    ambientStandardCechFormWeightProjection R n a q alpha x I =
      standardIntersectionFormWeightProjection R n I.val q alpha (x I) := rfl

/-- Projection commutes with actual alternating restriction, preserving all Cech signs. -/
theorem ambientStandardCechFormWeightProjection_delta (a q : Nat)
    (alpha : Fin (n + 2) → Int) (x : AmbientStandardCechForms R (n + 1) a q) :
    ambientStandardCechDelta R (n + 1) a q
        (ambientStandardCechFormWeightProjection R n a q alpha x) =
      ambientStandardCechFormWeightProjection R n (a + 1) q alpha
        (ambientStandardCechDelta R (n + 1) a q x) := by
  exact LinearMap.congr_fun (FiniteOrderedCech.delta_map R
    (fun I => Forms R (StandardIntersectionRing R (n + 1) I.val) q)
    (fun hIJ => ambientStandardCechRestriction R (n + 1) q hIJ)
    (fun I => Forms R (StandardIntersectionRing R (n + 1) I.val) q)
    (fun hIJ => ambientStandardCechRestriction R (n + 1) q hIJ)
    (fun I => standardIntersectionFormWeightProjection R n I q alpha)
    (fun hIJ w => (standardIntersectionFormWeightProjection_restriction R n hIJ q alpha w).symm)
    a) x

/-- Every nonzero exponent vector of total degree zero has a positive coordinate. -/
theorem nonzero_standardFormWeight_exists_pos (alpha : Fin (n + 2) → Int)
    (ha : alpha ≠ 0) (hs : ∑ j, alpha j = 0) : ∃ j, 0 < alpha j := by
  by_contra hn
  push Not at hn
  have he := (Finset.sum_eq_zero_iff_of_nonpos (fun j (_ : j ∈ Finset.univ) => hn j)).mp hs
  apply ha
  funext j
  exact he j (Finset.mem_univ j)

set_option maxHeartbeats 500000 in
-- Lift the literal insertion primitive on the common Laurent form module.
/-- Each nonzero actual Laurent weight of an ambient positive Cech cocycle is integrally exact. -/
theorem ambientStandardCechNonzeroWeight_exact (a q : Nat) (alpha : Fin (n + 2) → Int)
    (ha : alpha ≠ 0) (x : AmbientStandardCechForms R (n + 1) (a + 1) q)
    (hx : ambientStandardCechDelta R (n + 1) (a + 1) q x = 0) :
    ∃ y : AmbientStandardCechForms R (n + 1) a q,
      ambientStandardCechDelta R (n + 1) a q y =
        ambientStandardCechFormWeightProjection R n (a + 1) q alpha x := by
  classical
  by_cases hs : ∑ j, alpha j = 0
  · obtain ⟨j, hj⟩ := nonzero_standardFormWeight_exists_pos n alpha ha hs
    apply FiniteOrderedCech.exists_primitive_of_insert_extendable R (Forms R L q)
      (fun I => Forms R (StandardIntersectionRing R (n + 1) I.val) q)
      (fun hIJ => ambientStandardCechRestriction R (n + 1) q hIJ)
      (fun I => standardIntersectionFormToLaurent R (n + 1) I q)
      (fun hIJ w => standardIntersectionFormToLaurent_restriction R (n + 1) hIJ q w)
      (fun I => standardIntersectionFormToLaurent_injective R n I q) j a
      (ambientStandardCechFormWeightProjection R n (a + 1) q alpha x)
    · change ambientStandardCechDelta R (n + 1) (a + 1) q
        (ambientStandardCechFormWeightProjection R n (a + 1) q alpha x) = 0
      rw [ambientStandardCechFormWeightProjection_delta, hx, map_zero]
    · intro I hjI
      apply standardIntersectionFormToLaurent_extend_across_coordinate R (n + 1) I.val j hjI q
      intro s beta hb
      change ((standardLaurentExteriorBasis R (n + 1) q).repr
        (standardIntersectionFormToLaurent R (n + 1) (I.insert j hjI).val q
          (standardIntersectionFormWeightProjection R n (I.insert j hjI).val q alpha
            (x (I.insert j hjI)))) s).coeff beta ≠ 0 at hb
      rw [standardIntersectionFormWeightProjection_toLaurent] at hb
      have hba := standardLaurentFormWeightProjection_coeff_ne_zero R (n + 1) q alpha beta _ s hb
      subst beta
      omega
  · refine ⟨0, ?_⟩
    rw [map_zero]
    funext I
    exact (standardIntersectionFormWeightProjection_eq_zero R n I.val q alpha hs (x I)).symm

/-- The actual common finite support across one ambient Cech degree. -/
def ambientStandardCechFormWeightSupport (a q : Nat)
    (x : AmbientStandardCechForms R (n + 1) a q) : Finset (Fin (n + 2) → Int) :=
  Finset.univ.biUnion (fun I : StandardCechIndex (n + 1) a =>
    standardLaurentFormWeightSupport R (n + 1) q
      (standardIntersectionFormToLaurent R (n + 1) I.val q (x I)))

/-- A common finite weight sum reconstructs the original integral ambient cochain. -/
theorem ambientStandardCechFormWeightProjection_sum (a q : Nat)
    (x : AmbientStandardCechForms R (n + 1) a q) (S : Finset (Fin (n + 2) → Int))
    (hS : ambientStandardCechFormWeightSupport R n a q x ⊆ S) :
    ∑ alpha ∈ S, ambientStandardCechFormWeightProjection R n a q alpha x = x := by
  classical
  funext I
  change (∑ alpha ∈ S, fun J : StandardCechIndex (n + 1) a =>
    standardIntersectionFormWeightProjection R n J.val q alpha (x J)) I = x I
  simp only [Finset.sum_apply]
  apply standardIntersectionFormWeightProjection_sum
  exact (Finset.subset_biUnion_of_mem
    (fun J : StandardCechIndex (n + 1) a => standardLaurentFormWeightSupport R (n + 1) q
      (standardIntersectionFormToLaurent R (n + 1) J.val q (x J)))
    (Finset.mem_univ I)).trans hS

/-- Every actual ambient Cech cocycle is cohomologous integrally to its zero-weight part. -/
theorem ambientStandardCechCocycle_sub_zeroWeight_exact (a q : Nat)
    (x : AmbientStandardCechForms R (n + 1) (a + 1) q)
    (hx : ambientStandardCechDelta R (n + 1) (a + 1) q x = 0) :
    ∃ y : AmbientStandardCechForms R (n + 1) a q,
      ambientStandardCechDelta R (n + 1) a q y =
        x - ambientStandardCechFormWeightProjection R n (a + 1) q 0 x := by
  classical
  have hprim (alpha : Fin (n + 2) → Int) : ∃ y : AmbientStandardCechForms R (n + 1) a q,
      alpha ≠ 0 → ambientStandardCechDelta R (n + 1) a q y =
        ambientStandardCechFormWeightProjection R n (a + 1) q alpha x := by
    by_cases ha : alpha = 0
    · exact ⟨0, fun h => (h ha).elim⟩
    · obtain ⟨y, hy⟩ := ambientStandardCechNonzeroWeight_exact R n a q alpha ha x hx
      exact ⟨y, fun _ => hy⟩
  choose y hy using hprim
  let S := Insert.insert 0 (ambientStandardCechFormWeightSupport R n (a + 1) q x)
  refine ⟨∑ alpha ∈ S.erase 0, y alpha, ?_⟩
  rw [map_sum]
  trans ∑ alpha ∈ S.erase 0, ambientStandardCechFormWeightProjection R n (a + 1) q alpha x
  · apply Finset.sum_congr rfl
    intro alpha halpha
    exact hy alpha (Finset.mem_erase.mp halpha).1
  · apply (eq_sub_iff_add_eq).mpr
    rw [Finset.sum_erase_add S
      (fun alpha => ambientStandardCechFormWeightProjection R n (a + 1) q alpha x)
      (show 0 ∈ S from Finset.mem_insert_self _ _)]
    exact ambientStandardCechFormWeightProjection_sum R n (a + 1) q x S
      (Finset.subset_insert _ _)

end Projective.Hypersurface
