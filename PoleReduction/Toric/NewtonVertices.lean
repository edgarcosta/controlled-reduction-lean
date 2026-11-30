import PoleReduction.Toric.SmoothFanExistence
import Mathlib.Analysis.Convex.Extreme

/-!
The minimizer on a smooth maximal cone is a vertex of the real Newton polytope.
Ray minima force any segment through it to have equal endpoints, since the rays
form a lattice basis.
-/

noncomputable section
open scoped BigOperators

namespace Projective.ToricChart.SmoothFan

open Projective.Toric

universe u

variable {R I : Type u} [CommRing R] [Fintype I]
  {f : AddMonoidAlgebra R (I -> Int)} (F : SmoothFan f)

theorem vertex_mem_extremePoints (c : F.Cone) :
    Membership.mem ((newtonPolytope f).extremePoints Real) (exponentPoint (F.vertex c)) := by
  classical
  have hmin (x : I -> Real) (hx : Membership.mem (newtonPolytope f) x) (i : I) :
      0 <= dotProduct (x - exponentPoint (F.vertex c)) (exponentPoint (F.basis c i)) := by
    simpa using FanConstruction.newton_minimum_on_real_cone R I f F c
      (Pi.single i 1) (by intro j; simp [Pi.single_apply]; split <;> norm_num) x hx
  refine And.intro (subset_convexHull Real _ (Set.mem_image_of_mem _ (F.vertex_mem c))) ?_
  intro x hx y hy hseg
  cases hseg
  rename_i a hseg
  cases hseg
  rename_i b hseg
  have ha := hseg.1
  have hb := hseg.2.1
  have hab := hseg.2.2.1
  have heq := hseg.2.2.2
  have hzero (i : I) :
      dotProduct (x - exponentPoint (F.vertex c)) (exponentPoint (F.basis c i)) = 0 := by
    have hx' := hmin x hx i
    have hy' := hmin y hy i
    have heq' := congrArg (fun z => dotProduct z (exponentPoint (F.basis c i))) heq
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at heq'
    simp only [sub_dotProduct] at hx' hy'
    rw [sub_dotProduct]
    have hscale := congrArg
      (fun t : Real => t * dotProduct (exponentPoint (F.vertex c))
        (exponentPoint (F.basis c i))) hab
    have hle : a * (dotProduct x (exponentPoint (F.basis c i)) -
        dotProduct (exponentPoint (F.vertex c)) (exponentPoint (F.basis c i))) <= 0 := by
      nlinarith [mul_nonneg hb.le hy']
    exact le_antisymm (le_of_not_gt (fun hpos => (not_lt_of_ge hle) (mul_pos ha hpos))) hx'
  apply sub_eq_zero.mp
  ext j
  have hrepr :
      (Finset.univ.sum (fun i =>
        HSMul.hSMul ((F.basis c).repr (Pi.single j 1) i : Real)
          (exponentPoint (F.basis c i)))) = Pi.single j 1 := by
    have h := (F.basis c).sum_repr (Pi.single j 1)
    ext k
    have hk := congrFun h k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simpa [exponentPoint, Pi.single_apply] using congrArg (fun z : Int => (z : Real)) hk
  have hpair : dotProduct (x - exponentPoint (F.vertex c)) (Pi.single j 1) = 0 := by
    rw [<- hrepr, dotProduct_sum]
    simp only [dotProduct_smul, hzero, smul_zero, Finset.sum_const_zero]
  simpa using hpair

end Projective.ToricChart.SmoothFan
