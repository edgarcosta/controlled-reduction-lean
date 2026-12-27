import PoleReduction.Projective.AmbientStandardCechHodgeRows
import PoleReduction.Projective.CechHomologyComparison

/-!
For positive projective dimension, Laurent projection identifies ambient row cohomology
with its horizontal part of weight zero over every commutative ring.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators
open CategoryTheory CategoryTheory.Limits
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.Hypersurface.AmbientCechHodge

universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

def zeroWeightToHorizontalMap (q : Nat) (I : StandardIntersectionIndex (n + 1)) :
    standardIntersectionFormWeight R (n + 1) I q 0 →ₗ[R] horizontalZeroWeightForms R (n + 1) q I :=
  ((standardIntersectionFormToLaurent R (n + 1) I q).comp
    (standardIntersectionFormWeight R (n + 1) I q 0).subtype).codRestrict _
      (fun w => standardIntersectionFormWeight_zero_image R (n + 1) I q w.property)

def zeroWeightHorizontalEquiv (q : Nat) (I : StandardIntersectionIndex (n + 1)) :
    standardIntersectionFormWeight R (n + 1) I q 0 ≃ₗ[R] horizontalZeroWeightForms R (n + 1) q I :=
  LinearEquiv.ofBijective (zeroWeightToHorizontalMap R n q I) (by
    constructor
    · intro x y h
      exact Subtype.ext (standardIntersectionFormToLaurent_injective R n I q
        (congrArg Subtype.val h))
    · intro x
      let w := standardIntersectionZeroWeightPreimage R (n + 1) I q x.val
      have hw : standardIntersectionFormToLaurent R (n + 1) I q w = x.val :=
        standardIntersectionZeroWeightPreimage_toLaurent R (n + 1) I q x.val x.property
      refine ⟨⟨w, ?_⟩, Subtype.ext hw⟩
      change standardIntersectionFormToLaurent R (n + 1) I q w ∈
        standardLaurentFormWeight R (n + 1) q 0
      rw [hw]
      exact standardLaurentZeroHorizontalForms_weight R (n + 1) I.val q x.property)

def horizontalFormLift (q : Nat) (I : StandardIntersectionIndex (n + 1)) :
    horizontalZeroWeightForms R (n + 1) q I →ₗ[R]
      Forms R (StandardIntersectionRing R (n + 1) I.val) q :=
  (standardIntersectionFormWeight R (n + 1) I q 0).subtype.comp
    (zeroWeightHorizontalEquiv R n q I).symm.toLinearMap

theorem horizontalFormLift_toLaurent (q : Nat) (I : StandardIntersectionIndex (n + 1))
    (x : horizontalZeroWeightForms R (n + 1) q I) :
    standardIntersectionFormToLaurent R (n + 1) I q (horizontalFormLift R n q I x) = x.val :=
  congrArg Subtype.val ((zeroWeightHorizontalEquiv R n q I).apply_symm_apply x)

set_option maxHeartbeats 800000 in
-- Comparing scalar actions on the intersection form maps exceeds the default elaboration budget.
theorem horizontalFormLift_restriction (q : Nat) {I J : StandardIntersectionIndex (n + 1)}
    (h : I.val ⊆ J.val) (x : horizontalZeroWeightForms R (n + 1) q I) :
    ambientStandardCechRestriction R (n + 1) q h (horizontalFormLift R n q I x) =
      horizontalFormLift R n q J
        (Submodule.inclusion (horizontalZeroWeightForms_mono R (n + 1) q h) x) := by
  apply standardIntersectionFormToLaurent_injective R n J q
  rw [ambientStandardCechRestriction, standardIntersectionFormToLaurent_restriction,
    horizontalFormLift_toLaurent, horizontalFormLift_toLaurent]
  rfl

def horizontalToAmbientComplex (q : Nat) :
    horizontalZeroWeightComplex R (n + 1) q ⟶ ambientStandardCechComplex R (n + 1) q :=
  CochainComplex.ofHom (fun a => ModuleCat.ofHom
    (FiniteOrderedCech.map R _ _ (horizontalFormLift R n q) a)) (fun a => by
      rw [submoduleCechComplex_d, ambientStandardCechComplex_d]
      apply ModuleCat.hom_ext
      exact FiniteOrderedCech.delta_map R _
        (fun h => Submodule.inclusion (horizontalZeroWeightForms_mono R (n + 1) q h)) _
        (fun h => ambientStandardCechRestriction R (n + 1) q h)
        (horizontalFormLift R n q) (horizontalFormLift_restriction R n q) a)

def ambientZeroWeightLocalProjection (q : Nat) (I : StandardIntersectionIndex (n + 1)) :
    Forms R (StandardIntersectionRing R (n + 1) I.val) q →ₗ[R]
      horizontalZeroWeightForms R (n + 1) q I :=
  ((standardIntersectionFormToLaurent R (n + 1) I q).comp
    (standardIntersectionFormWeightProjection R n I q 0)).codRestrict _
      (fun x => standardIntersectionFormWeight_zero_image R (n + 1) I q (by
        change standardIntersectionFormToLaurent R (n + 1) I q
          (standardIntersectionFormWeightProjection R n I q 0 x) ∈
            standardLaurentFormWeight R (n + 1) q 0
        rw [standardIntersectionFormWeightProjection_toLaurent]
        exact ⟨_, rfl⟩))

def ambientZeroWeightProjection (a q : Nat) : AmbientStandardCechForms R (n + 1) a q →ₗ[R]
    submoduleCechRow R (n + 1) (horizontalZeroWeightForms R (n + 1) q) a :=
  FiniteOrderedCech.map R _ _ (ambientZeroWeightLocalProjection R n q) a

theorem ambientZeroWeightProjection_delta (a q : Nat) (x : AmbientStandardCechForms R (n + 1) a q) :
    submoduleCechDelta R (n + 1) (horizontalZeroWeightForms R (n + 1) q)
      (horizontalZeroWeightForms_mono R (n + 1) q) a
        (ambientZeroWeightProjection R n a q x) =
      ambientZeroWeightProjection R n (a + 1) q (ambientStandardCechDelta R (n + 1) a q x) := by
  apply LinearMap.congr_fun (FiniteOrderedCech.delta_map R _
    (fun h => ambientStandardCechRestriction R (n + 1) q h) _
    (fun h => Submodule.inclusion (horizontalZeroWeightForms_mono R (n + 1) q h))
    (ambientZeroWeightLocalProjection R n q) _ a) x
  intro I J h w
  apply Subtype.ext
  change standardIntersectionFormToLaurent R (n + 1) I q
      (standardIntersectionFormWeightProjection R n I q 0 w) =
    standardIntersectionFormToLaurent R (n + 1) J q
      (standardIntersectionFormWeightProjection R n J q 0
        (ambientStandardCechRestriction R (n + 1) q h w))
  rw [standardIntersectionFormWeightProjection_restriction,
    ambientStandardCechRestriction, standardIntersectionFormToLaurent_restriction]

theorem ambientInclusion_projection (a q : Nat) (x : AmbientStandardCechForms R (n + 1) a q) :
    (horizontalToAmbientComplex R n q).f a (ambientZeroWeightProjection R n a q x) =
      ambientStandardCechFormWeightProjection R n a q 0 x := by
  funext I
  apply standardIntersectionFormToLaurent_injective R n I.val q
  exact horizontalFormLift_toLaurent R n q I.val (ambientZeroWeightProjection R n a q x I)

theorem ambientProjection_inclusion (a q : Nat) (x : submoduleCechRow R
    (n + 1) (horizontalZeroWeightForms R (n + 1) q) a) :
    ambientZeroWeightProjection R n a q ((horizontalToAmbientComplex R n q).f a x) = x := by
  funext I
  apply Subtype.ext
  change standardIntersectionFormToLaurent R (n + 1) I.val q
    (standardIntersectionFormWeightProjection R n I.val q 0 (horizontalFormLift R n q I.val
      (x I))) = _
  rw [standardIntersectionFormWeightProjection_toLaurent, horizontalFormLift_toLaurent]
  apply (standardLaurentExteriorBasis R (n + 1) q).repr.injective
  apply Finsupp.ext
  intro s
  rw [standardLaurentFormWeightProjection_repr, standardLaurentWeightProjection_apply]
  exact (standardLaurentFormWeight_zero_coefficient R (n + 1) q
    (standardLaurentZeroHorizontalForms_weight R (n + 1) I.val.val q (x I).property) s).symm

set_option maxHeartbeats 800000 in
-- Transport through categorical homology exceeds the default elaboration budget.
set_option backward.isDefEq.respectTransparency false in
-- The homology comparison rewrites must unfold the induced Cech maps.
def horizontalAmbientHomologyEquiv (a q : Nat) :
    (horizontalZeroWeightComplex R (n + 1) q).homology a ≃ₗ[R]
      (ambientStandardCechComplex R (n + 1) q).homology a := by
  let C := horizontalZeroWeightComplex R (n + 1) q
  let D := ambientStandardCechComplex R (n + 1) q
  let f := (HomologicalComplex.shortComplexFunctor' (ModuleCat R) (ComplexShape.up Nat)
    (a - 1) a (a + 1)).map (horizontalToAmbientComplex R n q)
  refine (C.homologyIsoSc' (a - 1) a (a + 1) (by cases a <;> simp) (by simp)).toLinearEquiv.trans
    ((shortComplexHomologyEquiv_of_cycle_representatives f ?_ ?_).trans
      (D.homologyIsoSc' (a - 1) a (a + 1) (by cases a <;> simp) (by simp)).toLinearEquiv.symm)
  · intro x hx hy
    change submoduleCechRow R (n + 1) (horizontalZeroWeightForms R (n + 1) q) a at x
    change (horizontalToAmbientComplex R n q).f a x ∈ LinearMap.range (D.d (a - 1) a).hom at hy
    obtain ⟨y, hy⟩ := hy
    cases a with
    | zero =>
        change D.d 0 0 y = (horizontalToAmbientComplex R n q).f 0 x at hy
        rw [D.shape 0 0 (by simp)] at hy
        change 0 = (horizontalToAmbientComplex R n q).f 0 x at hy
        have hx0 : x = 0 := by
          rw [← ambientProjection_inclusion R n 0 q x, ← hy, map_zero]
        exact ⟨0, by rw [map_zero, hx0]⟩
    | succ a =>
        change D.d a (a + 1) y = (horizontalToAmbientComplex R n q).f (a + 1) x at hy
        rw [ambientStandardCechComplex_d] at hy
        refine ⟨ambientZeroWeightProjection R n a q y, ?_⟩
        change C.d a (a + 1) (ambientZeroWeightProjection R n a q y) = x
        rw [submoduleCechComplex_d]
        change submoduleCechDelta R (n + 1) (horizontalZeroWeightForms R (n + 1) q)
          (horizontalZeroWeightForms_mono R (n + 1) q) a
          (ambientZeroWeightProjection R n a q y) = x
        rw [ambientZeroWeightProjection_delta]
        change ambientStandardCechDelta R (n + 1) a q y = _ at hy
        rw [hy, ambientProjection_inclusion]
  · intro y hy
    change AmbientStandardCechForms R (n + 1) a q at y
    change ∃ x : submoduleCechRow R (n + 1) (horizontalZeroWeightForms R (n + 1) q) a,
      C.d a (a + 1) x = 0 ∧
        (show AmbientStandardCechForms R (n + 1) a q from
          (horizontalToAmbientComplex R n q).f a x) - y ∈
          LinearMap.range (D.d (a - 1) a).hom
    change D.d a (a + 1) y = 0 at hy
    rw [ambientStandardCechComplex_d] at hy
    change ambientStandardCechDelta R (n + 1) a q y = 0 at hy
    refine ⟨ambientZeroWeightProjection R n a q y, ?_, ?_⟩
    · rw [submoduleCechComplex_d]
      exact (ambientZeroWeightProjection_delta R n a q y).trans (by rw [hy, map_zero])
    · cases a with
      | zero =>
          refine ⟨0, ?_⟩
          change D.d 0 0 0 = (show AmbientStandardCechForms R (n + 1) 0 q from
            (horizontalToAmbientComplex R n q).f 0 (ambientZeroWeightProjection R n 0 q y)) - y
          rw [map_zero, ambientInclusion_projection,
            ← ambientStandardCechZeroCocycle_eq_zeroWeight R n q y hy,
            sub_self]
      | succ a =>
          obtain ⟨z, hz⟩ := ambientStandardCechCocycle_sub_zeroWeight_exact R n a q y hy
          refine ⟨-z, ?_⟩
          change D.d a (a + 1) (-z) =
            (show AmbientStandardCechForms R (n + 1) (a + 1) q from
              (horizontalToAmbientComplex R n q).f (a + 1) (ambientZeroWeightProjection R n
                (a + 1) q y)) - y
          rw [ambientStandardCechComplex_d, map_neg, ambientInclusion_projection]
          change -(ambientStandardCechDelta R (n + 1) a q z) = _
          rw [hz, neg_sub]

end Projective.Hypersurface.AmbientCechHodge
