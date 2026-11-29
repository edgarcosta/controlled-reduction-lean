import PoleReduction.Projective.StandardLaurentDifferentialCoordinates
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Literal coefficient weights of differential forms on the homogeneous torus

Weight projection takes one coefficient of each actual logarithmic-basis
exterior coefficient. Finite reconstruction is an equality of the original
Kaehler exterior forms. No comparison with a chart or a Cech row is assumed.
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
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

/-- Extract one actual Laurent coefficient and retain its displayed character. -/
def standardLaurentWeightProjection (alpha : Fin (n + 1) → Int) :
    CHK.LaurentRing (ι := Fin (n + 1)) R →ₗ[R] CHK.LaurentRing (ι := Fin (n + 1)) R :=
  (AddMonoidAlgebra.lsingle (R := R) alpha).comp
    ((Finsupp.lapply alpha).comp (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap)

@[simp]
theorem standardLaurentWeightProjection_apply (alpha : Fin (n + 1) → Int)
    (h : CHK.LaurentRing (ι := Fin (n + 1)) R) :
    standardLaurentWeightProjection R n alpha h =
      AddMonoidAlgebra.single alpha (h.coeff alpha) := rfl

/-- A finite containing set of retained coefficients reconstructs the actual function. -/
theorem standardLaurentWeightProjection_sum (s : Finset (Fin (n + 1) → Int))
    (h : CHK.LaurentRing (ι := Fin (n + 1)) R) (hs : h.coeff.support ⊆ s) :
    ∑ alpha ∈ s, standardLaurentWeightProjection R n alpha h = h := by
  classical
  simp only [standardLaurentWeightProjection_apply]
  have he : (∑ alpha ∈ h.coeff.support, AddMonoidAlgebra.single alpha (h.coeff alpha)) =
      ∑ alpha ∈ s, AddMonoidAlgebra.single alpha (h.coeff alpha) := by
    apply Finset.sum_subset hs
    intro alpha _ hnot
    rw [Finsupp.notMem_support_iff.mp hnot]
    exact AddMonoidAlgebra.single_zero _
  exact he.symm.trans h.sum_coeff_single

set_option maxHeartbeats 1600000 in
-- Resolve the coefficient actions on the actual Laurent exterior module.
/-- The literal logarithmic exterior basis on the actual Laurent form module. -/
def standardLaurentExteriorBasis (q : Nat) :
    Module.Basis (Set.powersetCard (Fin (n + 1)) q)
      (CHK.LaurentRing (ι := Fin (n + 1)) R)
      (Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q) :=
  (standardLaurentLogarithmicBasis R n).exteriorPower q

set_option maxHeartbeats 1600000 in
-- Restrict the exterior coordinate equivalence through its two scalar actions.
/-- Project each exterior coefficient to the same displayed Laurent weight. -/
def standardLaurentFormWeightProjection (q : Nat) (alpha : Fin (n + 1) → Int) :
    Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q →ₗ[R]
      Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q :=
  ((standardLaurentExteriorBasis R n q).repr.symm.toLinearMap.restrictScalars R).comp
    ((Finsupp.mapRange.linearMap (standardLaurentWeightProjection R n alpha)).comp
      ((standardLaurentExteriorBasis R n q).repr.toLinearMap.restrictScalars R))

/-- Projection is exactly coefficient extraction in the actual logarithmic exterior basis. -/
theorem standardLaurentFormWeightProjection_repr (q : Nat) (alpha : Fin (n + 1) → Int)
    (w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q)
    (s : Set.powersetCard (Fin (n + 1)) q) :
    (standardLaurentExteriorBasis R n q).repr
        (standardLaurentFormWeightProjection R n q alpha w) s =
      standardLaurentWeightProjection R n alpha
        ((standardLaurentExteriorBasis R n q).repr w s) := by
  simp [standardLaurentFormWeightProjection, Finsupp.mapRange.linearMap]

/-- All nonzero coefficient weights of an actual form form one finite set. -/
def standardLaurentFormWeightSupport (q : Nat)
    (w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q) :
    Finset (Fin (n + 1) → Int) :=
  Finset.univ.biUnion (fun s : Set.powersetCard (Fin (n + 1)) q =>
    ((standardLaurentExteriorBasis R n q).repr w s).coeff.support)

/-- Every actual coefficient support is contained in the form's common finite weight support. -/
theorem standardLaurentFormCoefficient_support_le (q : Nat)
    (w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q)
    (s : Set.powersetCard (Fin (n + 1)) q) :
    ((standardLaurentExteriorBasis R n q).repr w s).coeff.support ⊆
      standardLaurentFormWeightSupport R n q w := by
  classical
  exact Finset.subset_biUnion_of_mem (fun t : Set.powersetCard (Fin (n + 1)) q =>
    ((standardLaurentExteriorBasis R n q).repr w t).coeff.support) (Finset.mem_univ s)

/-- A finite weight sum reconstructs the actual exterior form, integrally. -/
theorem standardLaurentFormWeightProjection_sum (q : Nat)
    (w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q)
    (s : Finset (Fin (n + 1) → Int))
    (hs : standardLaurentFormWeightSupport R n q w ⊆ s) :
    ∑ alpha ∈ s, standardLaurentFormWeightProjection R n q alpha w = w := by
  apply (standardLaurentExteriorBasis R n q).repr.injective
  apply Finsupp.ext
  intro t
  simp only [map_sum, Finsupp.finsetSum_apply, standardLaurentFormWeightProjection_repr]
  exact standardLaurentWeightProjection_sum R n s _
    ((standardLaurentFormCoefficient_support_le R n q w t).trans hs)

/-- Literal monomial weights form a split submodule of the actual Laurent differential forms. -/
def standardLaurentFormWeight (q : Nat) (alpha : Fin (n + 1) → Int) :
    Submodule R (Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q) :=
  LinearMap.range (standardLaurentFormWeightProjection R n q alpha)

/-- Homogeneity means all logarithmic exterior coefficients have the prescribed total degree. -/
def StandardLaurentFormHomogeneous (q : Nat) (t : Int)
    (w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q) : Prop :=
  ∀ s : Set.powersetCard (Fin (n + 1)) q,
    LaurentHomogeneous R ((standardLaurentExteriorBasis R n q).repr w s) t

/-- Every retained weight of a homogeneous actual form has its prescribed total degree. -/
theorem standardLaurentFormWeightSupport_sum (q : Nat) (t : Int)
    (w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q)
    (hw : StandardLaurentFormHomogeneous R n q t w)
    (alpha : Fin (n + 1) → Int) (ha : alpha ∈ standardLaurentFormWeightSupport R n q w) :
    ∑ i, alpha i = t := by
  classical
  obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp ha
  exact hw s alpha (Finsupp.mem_support_iff.mp hs)

/-- A positive homogeneous degree supplies a positive coordinate on every actual retained weight. -/
theorem standardLaurentFormWeightSupport_exists_pos (q : Nat) (t : Int) (ht : 0 < t)
    (w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q)
    (hw : StandardLaurentFormHomogeneous R n q t w)
    (alpha : Fin (n + 1) → Int) (ha : alpha ∈ standardLaurentFormWeightSupport R n q w) :
    ∃ j, 0 < alpha j := by
  by_contra h
  push Not at h
  have hs : ∑ j, alpha j ≤ 0 := Finset.sum_nonpos (fun j _ => h j)
  rw [standardLaurentFormWeightSupport_sum R n q t w hw alpha ha] at hs
  omega

end Projective.Hypersurface
