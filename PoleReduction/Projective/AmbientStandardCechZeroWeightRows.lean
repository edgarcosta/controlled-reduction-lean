import PoleReduction.Projective.StandardLaurentZeroCechSaturation
import PoleReduction.Projective.AmbientStandardCechNonzeroWeights
import PoleReduction.Projective.StandardIntersectionFormDegreeVanishing

/-!
# Saturated actual ambient zero-weight rows

The faithful Laurent comparison identifies the original ambient zero-weight
cochains with the proved supported Euler kernels. Scalar saturation therefore
returns a primitive on the original intersection rings. No vanishing or
cohomology comparison appears as a hypothesis.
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

/-- Pull actual ambient cochains into their common homogeneous Laurent coefficient module. -/
def ambientStandardCechToLaurent (a q : Nat) :
    AmbientStandardCechForms R (n + 1) a q →ₗ[R]
      StandardLaurentCommonCechForms R (n + 1) a q :=
  FiniteOrderedCech.map R _ _ (fun I => standardIntersectionFormToLaurent R (n + 1) I q) a

/-- The common Laurent comparison is faithful on every actual ambient cochain. -/
theorem ambientStandardCechToLaurent_injective (a q : Nat) :
    Function.Injective (ambientStandardCechToLaurent R n a q) := by
  intro x y hxy
  exact funext fun I => standardIntersectionFormToLaurent_injective R n I.val q (congrFun hxy I)

/-- The actual alternating restriction has its literal common Laurent alternating sum. -/
theorem ambientStandardCechToLaurent_delta (a q : Nat)
    (x : AmbientStandardCechForms R (n + 1) a q) :
    FiniteOrderedCech.commonDelta R (Forms R L q) a (ambientStandardCechToLaurent R n a q x) =
      ambientStandardCechToLaurent R n (a + 1) q (ambientStandardCechDelta R (n + 1) a q x) := by
  exact LinearMap.congr_fun (FiniteOrderedCech.delta_map R _
    (fun hIJ => ambientStandardCechRestriction R (n + 1) q hIJ)
    (fun _ => Forms R L q) (fun _ => LinearMap.id)
    (fun I => standardIntersectionFormToLaurent R (n + 1) I q)
    (fun hIJ w => (standardIntersectionFormToLaurent_restriction R (n + 1) hIJ q w).symm) a) x

/-- Zero projection has actual zero-weight values on all original intersections. -/
theorem ambientStandardCechFormWeightProjection_mem_zero (a q : Nat)
    (x : AmbientStandardCechForms R (n + 1) a q) (I : StandardCechIndex (n + 1) a) :
    ambientStandardCechFormWeightProjection R n a q 0 x I ∈
      standardIntersectionFormWeight R (n + 1) I.val q 0 := by
  change standardIntersectionFormToLaurent R (n + 1) I.val q
    (standardIntersectionFormWeightProjection R n I.val q 0 (x I)) ∈
      standardLaurentFormWeight R (n + 1) q 0
  rw [standardIntersectionFormWeightProjection_toLaurent]
  exact ⟨standardIntersectionFormToLaurent R (n + 1) I.val q (x I), rfl⟩

/-- Every actual zero-weight cochain has zero exterior derivative integrally. -/
theorem ambientStandardCechZeroWeight_derivative (a q : Nat)
    (x : AmbientStandardCechForms R (n + 1) a q)
    (hx : ∀ I, x I ∈ standardIntersectionFormWeight R (n + 1) I.val q 0) :
    ambientStandardCechExteriorDerivative R (n + 1) a q x = 0 := by
  exact funext fun I => standardIntersectionFormWeight_zero_closed R n I.val q (hx I)

/-- The actual alternating restriction preserves zero Laurent weight. -/
theorem ambientStandardCechZeroWeight_delta (a q : Nat)
    (x : AmbientStandardCechForms R (n + 1) a q)
    (hx : ∀ I, x I ∈ standardIntersectionFormWeight R (n + 1) I.val q 0)
    (I : StandardCechIndex (n + 1) (a + 1)) :
    ambientStandardCechDelta R (n + 1) a q x I ∈
      standardIntersectionFormWeight R (n + 1) I.val q 0 := by
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  exact standardIntersectionFormWeight_restriction R (n + 1) (I.face_subset j) q 0 (hx (I.face j))

/-- The zero cochain has the actual zero-weight property. -/
theorem ambientStandardCechZeroWeight_zero (a q : Nat) (I : StandardCechIndex (n + 1) a) :
    (0 : AmbientStandardCechForms R (n + 1) a q) I ∈
      standardIntersectionFormWeight R (n + 1) I.val q 0 := Submodule.zero_mem _

/-- The literal ambient forms vanish above the projective dimension, on all intersections. -/
theorem ambientStandardCechForms_eq_zero_of_formDegree_lt (a q : Nat) (hq : n + 1 < q)
    (x : AmbientStandardCechForms R (n + 1) a q) : x = 0 := by
  exact funext fun I => standardIntersectionForm_eq_zero_of_dim_lt R (n + 1) I.val q hq (x I)

/-- The actual zero-weight ambient rows have no nonzero compatible positive-degree family. -/
theorem ambientStandardCechZeroWeight_zero_closed_eq_zero (q : Nat) (hq : 1 ≤ q)
    (x : AmbientStandardCechForms R (n + 1) 0 q)
    (hm : ∀ I, x I ∈ standardIntersectionFormWeight R (n + 1) I.val q 0)
    (hx : ambientStandardCechDelta R (n + 1) 0 q x = 0) : x = 0 := by
  by_cases hqn : q ≤ n + 1
  · apply ambientStandardCechToLaurent_injective R n 0 q
    rw [map_zero]
    apply standardLaurentSupportedCommon_zero_closed_eq_zero R (n + 1) q hq hqn
    · intro I
      exact ⟨hm I, standardIntersectionFormWeight_zero_supported R (n + 1) I.val q (hm I)⟩
    · rw [ambientStandardCechToLaurent_delta, hx, map_zero]
  · exact ambientStandardCechForms_eq_zero_of_formDegree_lt R n 0 q (by omega) x

section Domain
variable [IsDomain R]

/-- Nonzero base scalars act faithfully on the original ambient zero-weight cochains. -/
theorem ambientStandardCechZeroWeight_smul_eq_zero (a q : Nat) (c : R) (hc : c ≠ 0)
    (x : AmbientStandardCechForms R (n + 1) a q)
    (hm : ∀ I, x I ∈ standardIntersectionFormWeight R (n + 1) I.val q 0)
    (hx : c • x = 0) : x = 0 := by
  apply ambientStandardCechToLaurent_injective R n a q
  rw [map_zero]
  have hL := congrArg (ambientStandardCechToLaurent R n a q) hx
  rw [map_smul, map_zero] at hL
  exact funext fun I => standardLaurentFormWeight_zero_smul_eq_zero R (n + 1) q c hc
    (standardIntersectionFormToLaurent R (n + 1) I.val q (x I)) (hm I) (congrFun hL I)

/-- Scalar saturation on the original ambient zero-weight rows, in every form degree. -/
theorem ambientStandardCechZeroWeight_delta_saturated
    (q a : Nat) (x : AmbientStandardCechForms R (n + 1) (a + 1) q)
    (hm : ∀ I, x I ∈ standardIntersectionFormWeight R (n + 1) I.val q 0)
    (hx : ambientStandardCechDelta R (n + 1) (a + 1) q x = 0)
    (c : R) (hc : c ≠ 0) (y : AmbientStandardCechForms R (n + 1) a q)
    (hy : ∀ I, y I ∈ standardIntersectionFormWeight R (n + 1) I.val q 0)
    (hxy : ambientStandardCechDelta R (n + 1) a q y = c • x) :
    ∃ z : AmbientStandardCechForms R (n + 1) a q,
      (∀ I, z I ∈ standardIntersectionFormWeight R (n + 1) I.val q 0) ∧
        ambientStandardCechDelta R (n + 1) a q z = x := by
  classical
  by_cases hqn : q ≤ n + 1
  · have hxL : FiniteOrderedCech.commonDelta R (Forms R L q) (a + 1)
        (ambientStandardCechToLaurent R n (a + 1) q x) = 0 := by
      rw [ambientStandardCechToLaurent_delta, hx, map_zero]
    have hyL : FiniteOrderedCech.commonDelta R (Forms R L q) a
        (ambientStandardCechToLaurent R n a q y) =
        c • ambientStandardCechToLaurent R n (a + 1) q x := by
      rw [ambientStandardCechToLaurent_delta, hxy, map_smul]
    obtain ⟨v, hv, hvx⟩ := standardLaurentZeroHorizontalCommon_delta_saturated R (n + 1) q hqn a
      (ambientStandardCechToLaurent R n (a + 1) q x)
      (fun I => standardIntersectionFormWeight_zero_image R (n + 1) I.val q (hm I)) hxL c hc
      (ambientStandardCechToLaurent R n a q y)
      (fun I => standardIntersectionFormWeight_zero_image R (n + 1) I.val q (hy I)) hyL
    let z : AmbientStandardCechForms R (n + 1) a q :=
      fun I => standardIntersectionZeroWeightPreimage R (n + 1) I.val q (v I)
    have hzL : ambientStandardCechToLaurent R n a q z = v := by
      funext I
      exact standardIntersectionZeroWeightPreimage_toLaurent R (n + 1) I.val q (v I) (hv I)
    refine ⟨z, ?_, ?_⟩
    · intro I
      change standardIntersectionFormToLaurent R (n + 1) I.val q (z I) ∈
        standardLaurentFormWeight R (n + 1) q 0
      rw [show standardIntersectionFormToLaurent R (n + 1) I.val q (z I) = v I from congrFun hzL I]
      exact standardLaurentZeroHorizontalForms_weight R (n + 1) I.val.val q (hv I)
    · apply ambientStandardCechToLaurent_injective R n (a + 1) q
      rw [← ambientStandardCechToLaurent_delta, hzL, hvx]
  · refine ⟨0, ambientStandardCechZeroWeight_zero R n a q, ?_⟩
    rw [map_zero, ambientStandardCechForms_eq_zero_of_formDegree_lt R n (a + 1) q (by omega) x]

end Domain
end Projective.Hypersurface
