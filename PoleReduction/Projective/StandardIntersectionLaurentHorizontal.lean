import PoleReduction.Projective.StandardIntersectionLaurentHomogeneity
import PoleReduction.Projective.UnitLogarithmicForms

/-!
# Actual projective forms are horizontal on the common Laurent torus

The Euler functional takes each logarithmic coordinate to one. It kills
actual degree-zero intersection functions and therefore annihilates every
positive-degree intersection form under contraction.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open MvPolynomial KaehlerDifferential HomogeneousLocalization

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

/-- The actual Euler functional sends each logarithmic coordinate differential to one. -/
theorem standardLaurentEulerFunctional_logarithmic (i : Fin (n + 1)) :
    eulerFunctional R (CHK.LaurentRing (ι := Fin (n + 1)) R)
        (intersectionMonomial R n Finset.univ) (standardLaurentLogarithmicBasis R n i) = 1 := by
  rw [standardLaurentLogarithmicBasis_apply, map_smul]
  have hc : (CHK.laurentCoordinateUnit R i : CHK.LaurentRing (ι := Fin (n + 1)) R) =
      polynomialCoordinates R (CHK.LaurentRing (ι := Fin (n + 1)) R) i :=
    (CHK.polynomialToLaurent_X R i).symm
  rw [hc, eulerFunctional_D_coordinate, ← hc]
  exact Units.inv_mul _

/-- In the actual logarithmic basis the Euler functional is the sum of coefficients. -/
theorem standardLaurentEulerFunctional_eq_sum
    (v : KaehlerDifferential R (CHK.LaurentRing (ι := Fin (n + 1)) R)) :
    eulerFunctional R (CHK.LaurentRing (ι := Fin (n + 1)) R)
        (intersectionMonomial R n Finset.univ) v =
      ∑ i, (standardLaurentLogarithmicBasis R n).repr v i := by
  conv_lhs => rw [← (standardLaurentLogarithmicBasis R n).sum_repr v]
  simp only [map_sum, map_smul, standardLaurentEulerFunctional_logarithmic,
    smul_eq_mul, mul_one]

/-- Euler differentiation kills every original intersection function in Laurent coordinates. -/
theorem standardLaurentEulerFunctional_D_intersection (I : Finset (Fin (n + 1)))
    (x : StandardIntersectionRing R n I) :
    eulerFunctional R (CHK.LaurentRing (ι := Fin (n + 1)) R)
        (intersectionMonomial R n Finset.univ)
        (D R (CHK.LaurentRing (ι := Fin (n + 1)) R)
          (standardIntersectionToLaurent R n I x)) = 0 := by
  obtain ⟨m, b, hb, rfl⟩ := Away.mk_surjective (grading R n)
    (intersectionMonomial_homogeneous R n I) x
  rw [standardIntersectionToLaurent_mk]
  have hs : (↑(intersectionLaurentUnit R n I)⁻¹ : CHK.LaurentRing (ι := Fin (n + 1)) R) *
      algebraMap (Coordinates R n) (CHK.LaurentRing (ι := Fin (n + 1)) R)
        (intersectionMonomial R n I) = 1 := by
    change _ * CHK.polynomialToLaurent R (intersectionMonomial R n I) = 1
    rw [polynomialToLaurent_intersectionMonomial]
    exact Units.inv_mul _
  have hh := euler_D_pole R (CHK.LaurentRing (ι := Fin (n + 1)) R)
    (eulerFunctional R _ (intersectionMonomial R n Finset.univ))
    (eulerFunctional_D_coordinate R _ (intersectionMonomial R n Finset.univ))
    (intersectionMonomial R n I) b (I.card : Int) ((m * I.card : Nat) : Int)
    (Koszul.homogeneous_int_of_nat (intersectionMonomial_homogeneous R n I))
    (Koszul.homogeneous_int_of_nat (show b.IsHomogeneous (m * I.card) by simpa using hb))
    (↑(intersectionLaurentUnit R n I)⁻¹) hs m
  change eulerFunctional R (CHK.LaurentRing (ι := Fin (n + 1)) R)
    (intersectionMonomial R n Finset.univ)
    (D R _ (CHK.polynomialToLaurent R b * (↑(intersectionLaurentUnit R n I)⁻¹ :
      CHK.LaurentRing (ι := Fin (n + 1)) R) ^ m)) =
    (((m * I.card : Nat) : Int) - (m : Int) * (I.card : Int) : Int) * _ at hh
  simpa only [Nat.cast_mul, sub_self, Int.cast_zero, zero_mul] using hh

/-- The actual pullback of every positive-degree intersection form is Euler-horizontal. -/
theorem standardIntersectionFormToLaurent_horizontal
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) (q + 1)) :
    contraction R (CHK.LaurentRing (ι := Fin (n + 1)) R)
        (eulerFunctional R _ (intersectionMonomial R n Finset.univ)) q
        (standardIntersectionFormToLaurent R n I (q + 1) w) = 0 := by
  have hw : w ∈ Submodule.span (StandardIntersectionRing R n I.val)
      (Set.range (fun t : Fin (q + 1) → StandardIntersectionRing R n I.val =>
        exteriorPower.ιMulti (StandardIntersectionRing R n I.val) (q + 1)
          (fun i => D R (StandardIntersectionRing R n I.val) (t i)))) := by
    rw [span_exactWedges R (StandardIntersectionRing R n I.val)]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨t, rfl⟩ := hw
      simp only [standardIntersectionFormToLaurent, formMapOfHom_exact_wedge,
        contraction_ιMulti, standardLaurentEulerFunctional_D_intersection,
        zero_smul, smul_zero, Finset.sum_const_zero]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy, add_zero]
  | smul a x _ hx =>
      change contraction R _ _ q
        (formMapOfHom R _ _ (standardIntersectionToLaurent R n I.val) (q + 1) (a • x)) = 0
      rw [formMapOfHom_smul, map_smul]
      change _ • (contraction R _ _ q (standardIntersectionFormToLaurent R n I (q + 1) x)) = 0
      rw [hx, smul_zero]

end Projective.Hypersurface
