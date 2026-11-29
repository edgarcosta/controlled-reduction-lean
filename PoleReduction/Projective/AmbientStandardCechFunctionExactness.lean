import PoleReduction.Projective.StandardIntersectionFunctionWeights

/-!
# Integral Cech acyclicity of actual ambient functions

An actual intersection function is a finite sum of homogeneous Laurent
weights of total degree zero. For each weight one coordinate has
nonnegative exponent, and signed insertion in that chart gives an actual
integral primitive. The finite sum of these primitives proves positive
Cech exactness over every commutative coefficient ring.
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
  standardAnchorChartCoefficientSMul principalPartBaseChangeCoefficientTower

local notation "L" => CHK.LaurentRing (ι := Fin (n + 1)) R

/-- Take one literal Laurent weight in every actual ambient function component. -/
def ambientStandardCechFunctionWeightProjection (a : Nat) (alpha : Fin (n + 1) → Int) :
    AmbientStandardCechForms R n a 0 →ₗ[R] AmbientStandardCechForms R n a 0 :=
  FiniteOrderedCech.map R
    (fun I => Forms R (StandardIntersectionRing R n I.val) 0)
    (fun I => Forms R (StandardIntersectionRing R n I.val) 0)
    (fun I => standardIntersectionZeroFormWeightProjection R n I alpha) a

@[simp]
theorem ambientStandardCechFunctionWeightProjection_apply
    (a : Nat) (alpha : Fin (n + 1) → Int) (x : AmbientStandardCechForms R n a 0)
    (I : StandardCechIndex n a) :
    ambientStandardCechFunctionWeightProjection R n a alpha x I =
      standardIntersectionZeroFormWeightProjection R n I.val alpha (x I) := rfl

/-- The finite weight projections preserve actual Cech cocycles. -/
theorem ambientStandardCechFunctionWeightProjection_delta
    (a : Nat) (alpha : Fin (n + 1) → Int) (x : AmbientStandardCechForms R n a 0) :
    ambientStandardCechDelta R n a 0
        (ambientStandardCechFunctionWeightProjection R n a alpha x) =
      ambientStandardCechFunctionWeightProjection R n (a + 1) alpha
        (ambientStandardCechDelta R n a 0 x) := by
  exact LinearMap.congr_fun (FiniteOrderedCech.delta_map R
    (fun I => Forms R (StandardIntersectionRing R n I.val) 0)
    (fun hIJ => ambientStandardCechRestriction R n 0 hIJ)
    (fun I => Forms R (StandardIntersectionRing R n I.val) 0)
    (fun hIJ => ambientStandardCechRestriction R n 0 hIJ)
    (fun I => standardIntersectionZeroFormWeightProjection R n I alpha)
    (fun hIJ w =>
      (standardIntersectionZeroFormWeightProjection_restriction R n hIJ alpha w).symm) a) x

/-- The common support is finite because the actual projective chart family is finite. -/
def ambientStandardCechFunctionWeightSupport (a : Nat) (x : AmbientStandardCechForms R n a 0) :
    Finset (Fin (n + 1) → Int) :=
  Finset.univ.biUnion (fun I : StandardCechIndex n a =>
    (standardIntersectionZeroFormToLaurent R n I.val (x I)).coeff.support)

/-- Finite reconstruction holds in the original integral Cech module. -/
theorem ambientStandardCechFunctionWeightProjection_sum
    (a : Nat) (x : AmbientStandardCechForms R n a 0) :
    ∑ alpha ∈ ambientStandardCechFunctionWeightSupport R n a x,
      ambientStandardCechFunctionWeightProjection R n a alpha x = x := by
  classical
  funext I
  change (∑ alpha ∈ ambientStandardCechFunctionWeightSupport R n a x,
    fun J : StandardCechIndex n a =>
      standardIntersectionZeroFormWeightProjection R n J.val alpha (x J)) I = x I
  simp only [Finset.sum_apply]
  apply standardIntersectionZeroFormWeightProjection_sum
  exact Finset.subset_biUnion_of_mem
    (fun J : StandardCechIndex n a =>
      (standardIntersectionZeroFormToLaurent R n J.val (x J)).coeff.support)
    (Finset.mem_univ I)

/-- Every total-degree-zero exponent vector has a chart across which its function extends. -/
theorem standardFunctionWeight_exists_nonnegative (alpha : Fin (n + 1) → Int)
    (ha : ∑ j, alpha j = 0) : ∃ j, 0 ≤ alpha j := by
  by_contra h
  push Not at h
  have hs : ∑ j, alpha j < 0 :=
    Finset.sum_neg (fun j _ => h j) Finset.univ_nonempty
  omega

/-- One actual Laurent weight of a positive Cech cocycle has an actual integral primitive. -/
theorem ambientStandardCechFunctionWeight_exact
    (a : Nat) (alpha : Fin (n + 1) → Int) (x : AmbientStandardCechForms R n (a + 1) 0)
    (hx : ambientStandardCechDelta R n (a + 1) 0 x = 0) :
    ∃ y : AmbientStandardCechForms R n a 0,
      ambientStandardCechDelta R n a 0 y =
        ambientStandardCechFunctionWeightProjection R n (a + 1) alpha x := by
  classical
  by_cases ha : ∑ j, alpha j = 0
  · obtain ⟨j, hj⟩ := standardFunctionWeight_exists_nonnegative n alpha ha
    apply FiniteOrderedCech.exists_primitive_of_insert_extendable R L
      (fun I => Forms R (StandardIntersectionRing R n I.val) 0)
      (fun hIJ => ambientStandardCechRestriction R n 0 hIJ)
      (standardIntersectionZeroFormToLaurent R n)
      (fun hIJ w => standardIntersectionZeroFormToLaurent_restriction R n hIJ w)
      (standardIntersectionZeroFormToLaurent_injective R n) j a
      (ambientStandardCechFunctionWeightProjection R n (a + 1) alpha x)
    · change ambientStandardCechDelta R n (a + 1) 0
        (ambientStandardCechFunctionWeightProjection R n (a + 1) alpha x) = 0
      rw [ambientStandardCechFunctionWeightProjection_delta, hx, map_zero]
    · intro I hjI
      rw [ambientStandardCechFunctionWeightProjection_apply,
        standardIntersectionZeroFormWeightProjection_toLaurent]
      apply (mem_range_standardIntersectionZeroFormToLaurent_iff R n I.val _).mpr
      have h := (mem_range_standardIntersectionZeroFormToLaurent_iff R n
        (I.insert j hjI).val _).mp ⟨x (I.insert j hjI), rfl⟩
      exact ⟨standardLaurentWeightProjection_homogeneous R n alpha _ h.1,
        standardLaurentWeightProjection_regular_erase R n I.val.val j alpha hj _ h.2⟩
  · refine ⟨0, ?_⟩
    rw [map_zero]
    funext I
    exact (standardIntersectionZeroFormWeightProjection_eq_zero R n I.val alpha ha (x I)).symm

/-- Positive Cech rows of actual regular projective functions are integrally exact. -/
theorem ambientStandardCechFunctions_exact (a : Nat)
    (x : AmbientStandardCechForms R n (a + 1) 0)
    (hx : ambientStandardCechDelta R n (a + 1) 0 x = 0) :
    ∃ y : AmbientStandardCechForms R n a 0, ambientStandardCechDelta R n a 0 y = x := by
  classical
  choose y hy using fun alpha => ambientStandardCechFunctionWeight_exact R n a alpha x hx
  refine ⟨∑ alpha ∈ ambientStandardCechFunctionWeightSupport R n (a + 1) x, y alpha, ?_⟩
  rw [map_sum]
  simp_rw [hy]
  exact ambientStandardCechFunctionWeightProjection_sum R n (a + 1) x

end Projective.Hypersurface
