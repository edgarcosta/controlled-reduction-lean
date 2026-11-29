import PoleReduction.Projective.AmbientStandardCechNonzeroWeights
import PoleReduction.Projective.StandardIntersectionLaurentSupport
import PoleReduction.Projective.FiniteOrderedCechZeroCompatibility

/-!
# Ambient zero-Cech cocycles have only weight zero

Compatibility identifies all actual local images in the common Laurent
form module. A nonzero homogeneous weight of total degree zero has a
negative coordinate. A different singleton chart forces that exponent to
be nonnegative, so the weight vanishes. This proves the degree-zero end
needed when eliminating all nonzero weights from the ambient total complex.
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

/-- Every actual logarithmic coefficient is regular outside the inverted coordinates. -/
theorem standardIntersectionFormToLaurent_logarithmic_weight_nonneg
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q)
    (s : Set.powersetCard (Fin (n + 1)) q) (alpha : Fin (n + 1) → Int)
    (ha : ((standardLaurentExteriorBasis R n q).repr
      (standardIntersectionFormToLaurent R n I q w) s).coeff alpha ≠ 0)
    (j : Fin (n + 1)) (hj : j ∉ I.val) : 0 ≤ alpha j := by
  classical
  rw [standardLaurentExteriorBasis_coefficient, standardLaurentExteriorCoordinateProduct] at ha
  let t : Fin (n + 1) → Int :=
    ∑ k : Fin q, Pi.single (Set.powersetCard.ofFinEmbEquiv.symm s k) 1
  have hh : (((localizedCoordinateBasis R (CHK.LaurentRing (ι := Fin (n + 1)) R)
      (intersectionMonomial R n Finset.univ)).exteriorPower q).repr
        (standardIntersectionFormToLaurent R n I q w) s).coeff (-t + alpha) ≠ 0 := by
    simpa only [AddMonoidAlgebra.coeff_single_mul_apply, one_mul] using ha
  have hp := standardIntersectionFormToLaurent_coordinate_regular R n I q w s
    (-t + alpha) hh j hj
  have ht : 0 ≤ t j := by
    dsimp only [t]
    rw [Finset.sum_apply]
    apply Finset.sum_nonneg
    intro k _
    simp only [Pi.single_apply]
    split_ifs <;> omega
  simp only [Pi.add_apply, Pi.neg_apply] at hp
  omega

/-- A negative coordinate outside the intersection kills the actual projected form. -/
theorem standardIntersectionFormWeightProjection_eq_zero_of_negative
    (I : StandardIntersectionIndex (n + 1)) (q : Nat) (alpha : Fin (n + 2) → Int)
    (j : Fin (n + 2)) (hj : j ∉ I.val) (ha : alpha j < 0)
    (w : Forms R (StandardIntersectionRing R (n + 1) I.val) q) :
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
    have hp := standardIntersectionFormToLaurent_logarithmic_weight_nonneg R (n + 1)
      I q w s alpha hz j hj
    omega
  rw [hz, AddMonoidAlgebra.single_zero, map_zero, Finsupp.zero_apply]

/-- A nonzero homogeneous degree-zero exponent has a negative coordinate. -/
theorem nonzero_standardFormWeight_exists_neg (alpha : Fin (n + 2) → Int)
    (ha : alpha ≠ 0) (hs : ∑ j, alpha j = 0) : ∃ j, alpha j < 0 := by
  by_contra hn
  push Not at hn
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) => hn j)).mp hs
  apply ha
  funext j
  exact he j (Finset.mem_univ j)

/-- All actual local images of an ambient zero-Cech cocycle agree. -/
theorem ambientStandardCechZeroCocycle_laurent_eq (q : Nat)
    (x : AmbientStandardCechForms R (n + 1) 0 q)
    (hx : ambientStandardCechDelta R (n + 1) 0 q x = 0)
    (I J : StandardCechIndex (n + 1) 0) :
    standardIntersectionFormToLaurent R (n + 1) I.val q (x I) =
      standardIntersectionFormToLaurent R (n + 1) J.val q (x J) :=
  FiniteOrderedCech.embedded_zero_cocycle_values_eq R
    (Forms R (CHK.LaurentRing (ι := Fin (n + 2)) R) q)
    (fun I => Forms R (StandardIntersectionRing R (n + 1) I.val) q)
    (fun hIJ => ambientStandardCechRestriction R (n + 1) q hIJ)
    (fun I => standardIntersectionFormToLaurent R (n + 1) I q)
    (fun hIJ w => standardIntersectionFormToLaurent_restriction R (n + 1) hIJ q w) x hx I J

/-- Nonzero weights vanish in every compatible actual ambient chart family. -/
theorem ambientStandardCechZeroCocycle_nonzeroWeight_eq_zero (q : Nat)
    (alpha : Fin (n + 2) → Int) (ha : alpha ≠ 0)
    (x : AmbientStandardCechForms R (n + 1) 0 q)
    (hx : ambientStandardCechDelta R (n + 1) 0 q x = 0) :
    ambientStandardCechFormWeightProjection R n 0 q alpha x = 0 := by
  classical
  by_cases hs : ∑ j, alpha j = 0
  · obtain ⟨j, hj⟩ := nonzero_standardFormWeight_exists_neg n alpha ha hs
    obtain ⟨i, hij⟩ := exists_ne j
    let K := FiniteOrderedCech.Index.singleton i
    have hz : ambientStandardCechFormWeightProjection R n 0 q alpha x K = 0 := by
      exact standardIntersectionFormWeightProjection_eq_zero_of_negative R n K.val q alpha j
        (by simpa [K, FiniteOrderedCech.Index.singleton] using hij.symm) hj (x K)
    have hclosed : ambientStandardCechDelta R (n + 1) 0 q
        (ambientStandardCechFormWeightProjection R n 0 q alpha x) = 0 := by
      rw [ambientStandardCechFormWeightProjection_delta, hx, map_zero]
    funext I
    apply standardIntersectionFormToLaurent_injective R n I.val q
    change standardIntersectionFormToLaurent R (n + 1) I.val q
      (ambientStandardCechFormWeightProjection R n 0 q alpha x I) =
        standardIntersectionFormToLaurent R (n + 1) I.val q 0
    rw [map_zero, ambientStandardCechZeroCocycle_laurent_eq R n q _ hclosed I K, hz, map_zero]
  · funext I
    exact standardIntersectionFormWeightProjection_eq_zero R n I.val q alpha hs (x I)

/-- An actual ambient degree-zero Cech cocycle equals its integral weight-zero projection. -/
theorem ambientStandardCechZeroCocycle_eq_zeroWeight (q : Nat)
    (x : AmbientStandardCechForms R (n + 1) 0 q)
    (hx : ambientStandardCechDelta R (n + 1) 0 q x = 0) :
    x = ambientStandardCechFormWeightProjection R n 0 q 0 x := by
  classical
  let S := Insert.insert 0 (ambientStandardCechFormWeightSupport R n 0 q x)
  calc
    x = ∑ alpha ∈ S, ambientStandardCechFormWeightProjection R n 0 q alpha x :=
      (ambientStandardCechFormWeightProjection_sum R n 0 q x S (Finset.subset_insert _ _)).symm
    _ = ambientStandardCechFormWeightProjection R n 0 q 0 x := by
      apply Finset.sum_eq_single 0
      · intro alpha _ ha
        exact ambientStandardCechZeroCocycle_nonzeroWeight_eq_zero R n q alpha ha x hx
      · intro h
        exact (h (Finset.mem_insert_self _ _)).elim

/-- The kernel of actual zero-weight projection is integrally exact in positive Cech degree. -/
theorem ambientStandardCechZeroWeightKernel_exact (a q : Nat)
    (x : AmbientStandardCechForms R (n + 1) (a + 1) q)
    (hx : ambientStandardCechDelta R (n + 1) (a + 1) q x = 0)
    (hzero : ambientStandardCechFormWeightProjection R n (a + 1) q 0 x = 0) :
    ∃ y : AmbientStandardCechForms R (n + 1) a q,
      ambientStandardCechDelta R (n + 1) a q y = x := by
  obtain ⟨y, hy⟩ := ambientStandardCechCocycle_sub_zeroWeight_exact R n a q x hx
  exact ⟨y, by simpa only [hzero, sub_zero] using hy⟩

end Projective.Hypersurface
