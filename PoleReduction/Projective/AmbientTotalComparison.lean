import PoleReduction.Projective.CechDiagonalHomology
import PoleReduction.Projective.AmbientStandardCechTotalWeightReduction
import PoleReduction.Projective.AmbientStandardCechZeroWeightTotal

/-! # Comparing ambient total cohomology
Weight-zero inclusion compares the product of row complexes with the actual total complex.
The exterior derivative vanishes on this product, and its complement has exact total cycles.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.Hypersurface.AmbientCechTotal

open AmbientCechHodge
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

def diagonalMiddleInclusion (a q : Nat) : (horizontalDiagonalShortComplex R n a q).X₂ →ₗ[R]
    AmbientStandardCechTotalForms R (n + 1) a q :=
  match q with
  | 0 => (horizontalToAmbientComplex R n 0).f a |>.hom
  | q + 1 =>
    ((horizontalToAmbientComplex R n (q + 1)).f a).hom.prodMap (diagonalMiddleInclusion (a + 1) q)

def totalDiagonalProjection (a q : Nat) : AmbientStandardCechTotalForms R (n + 1) a q →ₗ[R]
    (horizontalDiagonalShortComplex R n a q).X₂ :=
  match q with
  | 0 => ambientZeroWeightProjection R n a 0
  | q + 1 => (ambientZeroWeightProjection R n a (q + 1)).prodMap (totalDiagonalProjection (a + 1) q)

theorem diagonalMiddleInclusion_projection (a q : Nat) (x : AmbientStandardCechTotalForms R
    (n + 1) a q) :
    diagonalMiddleInclusion R n a q (totalDiagonalProjection R n a q x) =
      ambientStandardCechTotalZeroProjection R n a q x := by
  induction q generalizing a with
  | zero => exact ambientInclusion_projection R n a 0 x
  | succ q ih => exact Prod.ext (ambientInclusion_projection R n a (q + 1) x.1) (ih (a + 1) x.2)

theorem totalDiagonalProjection_inclusion (a q : Nat) (x :
    (horizontalDiagonalShortComplex R n a q).X₂) :
    totalDiagonalProjection R n a q (diagonalMiddleInclusion R n a q x) = x := by
  induction q generalizing a with
  | zero => exact ambientProjection_inclusion R n a 0 x
  | succ q ih => exact Prod.ext (ambientProjection_inclusion R n a (q + 1) x.1) (ih (a + 1) x.2)

theorem diagonalMiddleInclusion_injective (a q : Nat) :
    Function.Injective (diagonalMiddleInclusion R n a q) :=
  Function.LeftInverse.injective (totalDiagonalProjection_inclusion R n a q)

theorem diagonalMiddleInclusion_weight (a q : Nat) (x :
    (horizontalDiagonalShortComplex R n a q).X₂) :
    AmbientStandardCechTotalWeightZero R n a q (diagonalMiddleInclusion R n a q x) := by
  have h := ambientStandardCechTotalZeroProjection_mem R n a q (diagonalMiddleInclusion R n a q x)
  rw [← diagonalMiddleInclusion_projection, totalDiagonalProjection_inclusion] at h
  exact h

def diagonalNextInclusion (a q : Nat) : (horizontalDiagonalShortComplex R n a q).X₃ →ₗ[R]
    AmbientStandardCechTotalForms R (n + 1) (a + 1) q :=
  match q with
  | 0 => ((horizontalToAmbientComplex R n 0).f (a + 1)).hom
  | q + 1 =>
    ((horizontalToAmbientComplex R n (q + 1)).f (a + 1)).hom.prodMap
      (diagonalNextInclusion (a + 1) q)

theorem diagonalNextInclusion_injective (a q : Nat) :
    Function.Injective (diagonalNextInclusion R n a q) := by
  induction q generalizing a with
  | zero => exact Function.LeftInverse.injective (ambientProjection_inclusion R n (a + 1) 0)
  | succ q ih =>
      intro x y h
      exact Prod.ext
        ((Function.LeftInverse.injective (ambientProjection_inclusion R n (a + 1) (q + 1)))
          (congrArg Prod.fst h)) (ih (a + 1) (congrArg Prod.snd h))

theorem diagonalNextInclusion_g (a q : Nat) (x : (horizontalDiagonalShortComplex R n a q).X₂) :
    diagonalNextInclusion R n a q ((horizontalDiagonalShortComplex R n a q).g x) =
      ambientStandardCechTotalHorizontalDelta R n a q (diagonalMiddleInclusion R n a q x) := by
  induction q generalizing a with
  | zero =>
      have h := (horizontalToAmbientComplex R n 0).comm a (a + 1)
      rw [ambientStandardCechComplex_d] at h
      exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h) x).symm
  | succ q ih =>
      apply Prod.ext
      · have h := (horizontalToAmbientComplex R n (q + 1)).comm a (a + 1)
        rw [ambientStandardCechComplex_d] at h
        exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h) x.1).symm
      · exact ih (a + 1) x.2

def diagonalPreviousInclusion (a q : Nat) : (horizontalDiagonalShortComplex R n (a + 1) q).X₁ →ₗ[R]
    AmbientStandardCechTotalForms R (n + 1) a q :=
  match q with
  | 0 => ((horizontalToAmbientComplex R n 0).f a).hom
  | q + 1 =>
    ((horizontalToAmbientComplex R n (q + 1)).f a).hom.prodMap (diagonalPreviousInclusion (a + 1) q)

def totalPreviousDiagonalProjection (a q : Nat) : AmbientStandardCechTotalForms R (n + 1) a q →ₗ[R]
    (horizontalDiagonalShortComplex R n (a + 1) q).X₁ :=
  match q with
  | 0 => ambientZeroWeightProjection R n a 0
  | q + 1 =>
    (ambientZeroWeightProjection R n a (q + 1)).prodMap (totalPreviousDiagonalProjection (a + 1) q)

theorem diagonalPreviousInclusion_projection (a q : Nat)
    (x : AmbientStandardCechTotalForms R (n + 1) a q) :
    diagonalPreviousInclusion R n a q (totalPreviousDiagonalProjection R n a q x) =
      ambientStandardCechTotalZeroProjection R n a q x := by
  induction q generalizing a with
  | zero => exact ambientInclusion_projection R n a 0 x
  | succ q ih => exact Prod.ext (ambientInclusion_projection R n a (q + 1) x.1) (ih (a + 1) x.2)

theorem diagonalPreviousInclusion_weight (a q : Nat) (x :
    (horizontalDiagonalShortComplex R n (a + 1) q).X₁) :
    AmbientStandardCechTotalWeightZero R n a q (diagonalPreviousInclusion R n a q x) := by
  induction q generalizing a with
  | zero => exact diagonalMiddleInclusion_weight R n a 0 x
  | succ q ih =>
    exact ⟨(fun I => ((zeroWeightHorizontalEquiv R n (q + 1) I.val).symm (x.1 I)).property),
      ih (a + 1) x.2⟩

theorem diagonalMiddleInclusion_f (a q : Nat) (x : (horizontalDiagonalShortComplex R n
    (a + 1) q).X₁) :
    diagonalMiddleInclusion R n (a + 1) q ((horizontalDiagonalShortComplex R n (a + 1) q).f x) =
      ambientStandardCechTotalHorizontalDelta R n a q (diagonalPreviousInclusion R n a q x) := by
  induction q generalizing a with
  | zero =>
      have h := (horizontalToAmbientComplex R n 0).comm a (a + 1)
      rw [ambientStandardCechComplex_d] at h
      exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h) x).symm
  | succ q ih =>
      apply Prod.ext
      · have h := (horizontalToAmbientComplex R n (q + 1)).comm a (a + 1)
        rw [ambientStandardCechComplex_d] at h
        exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h) x.1).symm
      · exact ih (a + 1) x.2

def totalRow (r : Nat) : ShortComplex (ModuleCat.{u} R) :=
  (ambientStandardCechTotalComplex R (n + 1) 0).sc' (r - 1) r (r + 1)

def totalComparisonLeft (r : Nat) :
    (horizontalDiagonalShortComplex R n 0 r).X₁ →ₗ[R] (totalRow R n r).X₁ :=
  match r with
  | 0 => 0
  | q + 1 => (diagonalPreviousInclusion R n 0 q).comp (LinearMap.snd R _ _)

def totalComparisonRight (r : Nat) :
    (horizontalDiagonalShortComplex R n 0 r).X₃ →ₗ[R] (totalRow R n r).X₃ :=
  (0 : (horizontalDiagonalShortComplex R n 0 r).X₃ →ₗ[R]
    AmbientStandardCechForms R (n + 1) 0 (r + 1)).prod
    (diagonalNextInclusion R n 0 r)

theorem totalComparisonRight_injective (r : Nat) :
    Function.Injective (totalComparisonRight R n r) := by
  intro x y h
  exact diagonalNextInclusion_injective R n 0 r (congrArg Prod.snd h)

theorem totalComparisonLeft_comm (r : Nat) (x : (horizontalDiagonalShortComplex R n 0 r).X₁) :
    (totalRow R n r).f (totalComparisonLeft R n r x) =
      diagonalMiddleInclusion R n 0 r ((horizontalDiagonalShortComplex R n 0 r).f x) := by
  cases r with
  | zero =>
      change (ambientStandardCechTotalComplex R (n + 1) 0).d 0 0 0 =
        (horizontalToAmbientComplex R n 0).f 0 ((horizontalZeroWeightComplex R (n + 1) 0).d 0 0 x)
      rw [map_zero, (horizontalZeroWeightComplex R (n + 1) 0).shape 0 0 (by simp)]
      exact (map_zero _).symm
  | succ q =>
      change (ambientStandardCechTotalComplex R (n + 1) 0).d q (q + 1)
          (diagonalPreviousInclusion R n 0 q x.2) =
        ((horizontalToAmbientComplex R n (q + 1)).f 0 ((horizontalZeroWeightComplex R (n + 1)
          (q + 1)).d 0 0 x.1),
          diagonalMiddleInclusion R n 1 q ((horizontalDiagonalShortComplex R n 1 q).f x.2))
      rw [ambientStandardCechTotalComplex_d]
      change ambientStandardCechTotalDifferential R (n + 1) 0 q
          (diagonalPreviousInclusion R n 0 q x.2) = _
      rw [ambientStandardCechTotalDifferential_of_weight_zero R n 0 q _
        (diagonalPreviousInclusion_weight R n 0 q x.2),
          (horizontalZeroWeightComplex R (n + 1) (q + 1)).shape 0 0 (by simp),
        diagonalMiddleInclusion_f]
      exact Prod.ext (map_zero _).symm rfl

theorem totalComparisonRight_comm (r : Nat) (x : (horizontalDiagonalShortComplex R n 0 r).X₂) :
    (totalRow R n r).g (diagonalMiddleInclusion R n 0 r x) =
      totalComparisonRight R n r ((horizontalDiagonalShortComplex R n 0 r).g x) := by
  change (ambientStandardCechTotalComplex R (n + 1) 0).d r (r + 1)
    (diagonalMiddleInclusion R n 0 r x) = _
  rw [ambientStandardCechTotalComplex_d]
  change ambientStandardCechTotalDifferential R (n + 1) 0 r (diagonalMiddleInclusion R n 0 r x) = _
  rw [ambientStandardCechTotalDifferential_of_weight_zero R n 0 r _
    (diagonalMiddleInclusion_weight R n 0 r x)]
  exact Prod.ext rfl (diagonalNextInclusion_g R n 0 r x).symm

def diagonalTotalComparison (r : Nat) :
    horizontalDiagonalShortComplex R n 0 r ⟶ totalRow R n r where
  τ₁ := ModuleCat.ofHom (totalComparisonLeft R n r)
  τ₂ := ModuleCat.ofHom (diagonalMiddleInclusion R n 0 r)
  τ₃ := ModuleCat.ofHom (totalComparisonRight R n r)
  comm₁₂ := ModuleCat.hom_ext (LinearMap.ext (totalComparisonLeft_comm R n r))
  comm₂₃ := ModuleCat.hom_ext (LinearMap.ext (totalComparisonRight_comm R n r))

set_option backward.isDefEq.respectTransparency false in
-- The total-complex comparison must unfold the induced diagonal maps.
theorem totalDiagonalProjection_closed (r : Nat) (z : (totalRow R n r).X₂)
    (hz : (totalRow R n r).g z = 0) :
    (horizontalDiagonalShortComplex R n 0 r).g (totalDiagonalProjection R n 0 r z) = 0 := by
  apply totalComparisonRight_injective R n r
  rw [map_zero, ← totalComparisonRight_comm, diagonalMiddleInclusion_projection]
  change (ambientStandardCechTotalComplex R (n + 1) 0).d r (r + 1) _ = 0
  rw [ambientStandardCechTotalComplex_d]
  change ambientStandardCechTotalDifferential R (n + 1) 0 r
    (ambientStandardCechTotalZeroProjection R n 0 r z) = 0
  rw [← ambientStandardCechTotalZeroProjection_differential]
  change (ambientStandardCechTotalComplex R (n + 1) 0).d r (r + 1) z = 0 at hz
  rw [ambientStandardCechTotalComplex_d] at hz
  rw [show ambientStandardCechTotalDifferential R (n + 1) 0 r z = 0 from hz, map_zero]

set_option backward.isDefEq.respectTransparency false in
-- The total-complex comparison must unfold the induced diagonal maps.
def totalHomologyEquiv (r : Nat) :
    (horizontalDiagonalShortComplex R n 0 r).homology ≃ₗ[R]
      (ambientStandardCechTotalComplex R (n + 1) 0).homology r := by
  refine (shortComplexHomologyEquiv_of_cycle_representatives
    (diagonalTotalComparison R n r) ?_ ?_).trans
    ((ambientStandardCechTotalComplex R (n + 1) 0).homologyIsoSc'
      (r - 1) r (r + 1) (by cases r <;> simp) (by simp)).toLinearEquiv.symm
  · intro x _hx hy
    obtain ⟨y, hy⟩ := hy
    change (totalRow R n r).f y = diagonalMiddleInclusion R n 0 r x at hy
    cases r with
    | zero =>
        have hx0 : x = 0 := by
          apply diagonalMiddleInclusion_injective R n 0 0
          rw [map_zero, ← hy]
          exact congrArg (fun f => f y)
            ((ambientStandardCechTotalComplex R (n + 1) 0).shape 0 0 (by simp))
        exact ⟨0, by rw [map_zero, hx0]⟩
    | succ q =>
        refine ⟨(0, totalPreviousDiagonalProjection R n 0 q y), ?_⟩
        apply diagonalMiddleInclusion_injective R n 0 (q + 1)
        rw [← totalComparisonLeft_comm]
        change (ambientStandardCechTotalComplex R (n + 1) 0).d q (q + 1)
          (diagonalPreviousInclusion R n 0 q (totalPreviousDiagonalProjection R n 0 q y)) = _
        rw [diagonalPreviousInclusion_projection, ambientStandardCechTotalComplex_d]
        change ambientStandardCechTotalDifferential R (n + 1) 0 q
          (ambientStandardCechTotalZeroProjection R n 0 q y) = _
        rw [← ambientStandardCechTotalZeroProjection_differential]
        change (ambientStandardCechTotalComplex R (n + 1) 0).d q (q + 1) y = _ at hy
        rw [ambientStandardCechTotalComplex_d] at hy
        change ambientStandardCechTotalDifferential R (n + 1) 0 q y = _ at hy
        rw [hy, ← diagonalMiddleInclusion_projection, totalDiagonalProjection_inclusion]
  · intro z hz
    change AmbientStandardCechTotalForms R (n + 1) 0 r at z
    refine ⟨totalDiagonalProjection R n 0 r z, totalDiagonalProjection_closed R n r z hz, ?_⟩
    change diagonalMiddleInclusion R n 0 r (totalDiagonalProjection R n 0 r z) - z ∈
      LinearMap.range (totalRow R n r).f.hom
    rw [diagonalMiddleInclusion_projection]
    cases r with
    | zero =>
        have hd : ambientStandardCechDelta R (n + 1) 0 0 z = 0 := by
          change (ambientStandardCechTotalComplex R (n + 1) 0).d 0 1 z = 0 at hz
          rw [ambientStandardCechTotalComplex_d] at hz
          exact congrArg Prod.snd hz
        refine ⟨0, ?_⟩
        rw [map_zero]
        exact (sub_eq_zero.mpr (ambientStandardCechZeroCocycle_eq_zeroWeight R n 0 z hd).symm).symm
    | succ q =>
        change (ambientStandardCechTotalComplex R (n + 1) 0).d (q + 1) (q + 2) z = 0 at hz
        rw [ambientStandardCechTotalComplex_d] at hz
        obtain ⟨y, hy⟩ := ambientStandardCechTotal_sub_zeroWeight_exact R n q z hz
        refine ⟨-y, ?_⟩
        change (ambientStandardCechTotalComplex R (n + 1) 0).d q (q + 1) (-y) = _
        rw [ambientStandardCechTotalComplex_d, map_neg]
        change -(ambientStandardCechTotalDifferential R (n + 1) 0 q y) = _
        rw [hy, neg_sub]

end Projective.Hypersurface.AmbientCechTotal
