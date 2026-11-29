import PoleReduction.Projective.StandardIntersectionTwistedWeightExtension
import PoleReduction.Projective.FiniteOrderedCechWeightContraction

/-!
# Integral Cech exactness of actual positively twisted projective forms

Each actual twisted form is a finite sum of Laurent logarithmic weights
of total degree t. For t > 0, every weight has a positive coordinate.
The previously proved actual extension across that coordinate permits
signed chart insertion. Finite reconstruction gives an integral primitive
for every positive Cech-degree cocycle of Omega^q(t).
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

/-- Alternating actual O(t)-numerator restriction on regular intersection forms. -/
def twistedStandardCechDelta (t a q : Nat) :
    AmbientStandardCechForms R n a q →ₗ[R] AmbientStandardCechForms R n (a + 1) q :=
  FiniteOrderedCech.delta R
    (fun I => Forms R (StandardIntersectionRing R n I.val) q)
    (fun hIJ => standardIntersectionTwistedFormRestriction R n t q hIJ) a

/-- The zero twist has the original actual ambient restriction maps. -/
theorem standardIntersectionTwistedFormRestriction_zero (q : Nat)
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) :
    standardIntersectionTwistedFormRestriction R n 0 q hIJ =
      ambientStandardCechRestriction R n q hIJ := by
  apply LinearMap.ext
  intro w
  simp [standardIntersectionTwistedFormRestriction]

/-- The zero-twist alternating differential is the actual ambient differential. -/
theorem twistedStandardCechDelta_zero (a q : Nat) :
    twistedStandardCechDelta R n 0 a q = ambientStandardCechDelta R n a q := by
  unfold twistedStandardCechDelta
  simp only [standardIntersectionTwistedFormRestriction_zero]
  rfl

/-- The original numerator transitions compose on every positive-dimensional projective space. -/
theorem standardIntersectionTwistedFormRestriction_comp (t q : Nat)
    {I J K : StandardIntersectionIndex (n + 1)}
    (hIJ : I.val ⊆ J.val) (hJK : J.val ⊆ K.val) :
    (standardIntersectionTwistedFormRestriction R (n + 1) t q hJK).comp
      (standardIntersectionTwistedFormRestriction R (n + 1) t q hIJ) =
        standardIntersectionTwistedFormRestriction R (n + 1) t q (hIJ.trans hJK) := by
  apply LinearMap.ext
  intro w
  apply standardIntersectionTwistedFormToLaurent_injective R n t q K
  simp only [LinearMap.comp_apply, standardIntersectionTwistedFormToLaurent_restriction]

/-- Alternating restriction squares to zero for the actual twisted numerator modules. -/
theorem twistedStandardCechDelta_sq (t a q : Nat)
    (x : AmbientStandardCechForms R (n + 1) a q) :
    twistedStandardCechDelta R (n + 1) t (a + 1) q
      (twistedStandardCechDelta R (n + 1) t a q x) = 0 := by
  have h := LinearMap.congr_fun (FiniteOrderedCech.delta_comp R
    (fun I => Forms R (StandardIntersectionRing R (n + 1) I.val) q)
    (fun hIJ => standardIntersectionTwistedFormRestriction R (n + 1) t q hIJ)
    (fun hIJ hJK => standardIntersectionTwistedFormRestriction_comp R n t q hIJ hJK) a) x
  exact h

/-- The union of actual component supports is finite. -/
def twistedStandardCechWeightSupport (t a q : Nat)
    (x : AmbientStandardCechForms R n a q) : Finset (Fin (n + 1) → Int) :=
  Finset.univ.biUnion (fun I : StandardCechIndex n a =>
    standardLaurentFormWeightSupport R n q
      (standardIntersectionTwistedFormToLaurent R n t q I.val (x I)))

/-- Every actual retained positive-degree weight has a chart that can be removed. -/
theorem twistedStandardCechWeightSupport_exists_pos (t a q : Nat) (ht : 0 < t)
    (x : AmbientStandardCechForms R n a q)
    (alpha : Fin (n + 1) → Int) (ha : alpha ∈ twistedStandardCechWeightSupport R n t a q x) :
    ∃ j, 0 < alpha j := by
  classical
  obtain ⟨I, _, hI⟩ := Finset.mem_biUnion.mp ha
  exact standardLaurentFormWeightSupport_exists_pos R n q (t : Int) (by omega)
    (standardIntersectionTwistedFormToLaurent R n t q I.val (x I))
    (standardIntersectionTwistedFormToLaurent_homogeneous R n t q I.val (x I)) alpha hI

set_option maxHeartbeats 800000 in
-- Assemble the finite family of actual projected insertion primitives.
/-- Positive Cech cocycles of the actual integral sheaf Omega^q(t) are exact for t > 0. -/
theorem twistedStandardCech_positive_exact (t a q : Nat) (ht : 0 < t)
    (x : AmbientStandardCechForms R (n + 1) (a + 1) q)
    (hx : twistedStandardCechDelta R (n + 1) t (a + 1) q x = 0) :
    ∃ y : AmbientStandardCechForms R (n + 1) a q,
      twistedStandardCechDelta R (n + 1) t a q y = x := by
  classical
  let S := twistedStandardCechWeightSupport R (n + 1) t (a + 1) q x
  have hpos (alpha : S) : ∃ j, 0 < alpha.val j :=
    twistedStandardCechWeightSupport_exists_pos R (n + 1) t (a + 1) q ht x alpha.val
      alpha.property
  choose j hj using hpos
  apply FiniteOrderedCech.exists_primitive_of_finite_projected_extensions R
    (Forms R (CHK.LaurentRing (ι := Fin (n + 2)) R) q)
    (fun I => Forms R (StandardIntersectionRing R (n + 1) I.val) q)
    (fun hIJ => standardIntersectionTwistedFormRestriction R (n + 1) t q hIJ)
    (standardIntersectionTwistedFormToLaurent R (n + 1) t q)
    (fun hIJ w => standardIntersectionTwistedFormToLaurent_restriction R (n + 1) t q hIJ w)
    (standardIntersectionTwistedFormToLaurent_injective R n t q) S
    (fun alpha => standardLaurentFormWeightProjection R (n + 1) q alpha.val) j a x hx
  · intro alpha I
    exact standardIntersectionTwistedFormToLaurent_weightProjection_mem_range R (n + 1)
      t q I.val alpha.val (x I)
  · intro alpha I hjI
    exact standardIntersectionTwistedFormToLaurent_projected_extend R (n + 1) t q
      I.val (j alpha) hjI alpha.val (hj alpha) (x (I.insert (j alpha) hjI))
  · intro I
    have hS : standardLaurentFormWeightSupport R (n + 1) q
        (standardIntersectionTwistedFormToLaurent R (n + 1) t q I.val (x I)) ⊆ S :=
      Finset.subset_biUnion_of_mem
        (fun J : StandardCechIndex (n + 1) (a + 1) =>
          standardLaurentFormWeightSupport R (n + 1) q
            (standardIntersectionTwistedFormToLaurent R (n + 1) t q J.val (x J)))
        (Finset.mem_univ I)
    rw [Finset.univ_eq_attach]
    exact (Finset.sum_attach S (fun alpha =>
      standardLaurentFormWeightProjection R (n + 1) q alpha
        (standardIntersectionTwistedFormToLaurent R (n + 1) t q I.val (x I)))).trans
      (standardLaurentFormWeightProjection_sum R (n + 1) q
        (standardIntersectionTwistedFormToLaurent R (n + 1) t q I.val (x I)) S hS)

end Projective.Hypersurface
