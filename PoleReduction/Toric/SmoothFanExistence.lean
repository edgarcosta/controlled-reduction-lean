import PoleReduction.Toric.FanConstruction.SignRefinement

/-!
Every nonzero Laurent polynomial admits a smooth complete fan with a support
point minimizing each cone. Sign refinement supplies these points, and their
ray inequalities extend to the real Newton polytope by convexity.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u

namespace Projective.ToricChart.FanConstruction

theorem smoothFan_exists (R I : Type u) [CommRing R] [Fintype I]
    [DecidableEq I] :
  forall f : AddMonoidAlgebra R (Lattice I), Not (f = 0) -> Nonempty (SmoothFan f) := by
  classical
  intro f hf
  have hS : f.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hf (AddMonoidAlgebra.coeff_eq_zero.mp h))
  obtain hF := orthants_exist I
  cases hF
  rename_i F
  obtain hG := finite_sign_refinement I F (Differences f.coeff.support)
  cases hG
  rename_i G hG
  have hmin (c : G.cones) := common_minimizer I f.coeff.support hS c.val (hG.2 c.val c.property)
  choose v hv hle using hmin
  refine Nonempty.intro {
    Cone := G.cones
    basis := fun c => c.val
    vertex := v
    vertex_mem := hv
    vertex_le := hle
    inter := ?_
    complete := ?_
  }
  next =>
    intro c c' w hw hw'
    exact G.inter c.val c.property c'.val c'.property w hw hw'
  next =>
    intro w
    obtain hb := G.complete w
    cases hb
    rename_i b hb
    exact Exists.intro (Subtype.mk b hb.1) hb.2

theorem smoothFan_fullDimensional (R I : Type u) [CommRing R] [Fintype I]
    [DecidableEq I] :
  forall f : AddMonoidAlgebra R (Lattice I),
    affineSpan Real (Projective.Toric.newtonPolytope f) =
      (Top.top : AffineSubspace Real (I -> Real)) ->
    Nonempty (SmoothFan f) := by
  intro f hdim
  have hpoly := AffineSubspace.nonempty_of_affineSpan_eq_top Real (I -> Real) (I -> Real) hdim
  have hs := convexHull_nonempty_iff.mp hpoly
  obtain hu := Set.Nonempty.of_image hs
  apply smoothFan_exists R I f
  intro hf
  subst f
  simp at hu

theorem newton_minimum_on_real_cone (R I : Type u) [CommRing R] [Fintype I]
    [DecidableEq I] :
  forall (f : AddMonoidAlgebra R (Lattice I)) (F : SmoothFan f) (c : F.Cone)
    (t : I -> Real), (forall i, 0 <= t i) ->
    forall x, Membership.mem (Projective.Toric.newtonPolytope f) x ->
      0 <= dotProduct (x - Projective.Toric.exponentPoint (F.vertex c))
        (Finset.univ.sum (fun i =>
          HSMul.hSMul (t i) (Projective.Toric.exponentPoint (F.basis c i)))) := by
  intro f F c t ht x hx
  let w := Finset.univ.sum (fun i =>
    HSMul.hSMul (t i) (Projective.Toric.exponentPoint (F.basis c i)))
  have hray (v : Lattice I) (hv : Membership.mem f.coeff.support v) (i : I) :
      0 <= dotProduct
        (Projective.Toric.exponentPoint v - Projective.Toric.exponentPoint (F.vertex c))
        (Projective.Toric.exponentPoint (F.basis c i)) := by
    have h := Int.cast_nonneg (R := Real) (F.vertex_le c v hv i)
    simpa [dotProduct, Projective.Toric.exponentPoint, Int.cast_sum,
      Int.cast_mul, Int.cast_sub] using h
  have hsupport (v : Lattice I) (hv : Membership.mem f.coeff.support v) :
      dotProduct (Projective.Toric.exponentPoint (F.vertex c)) w <=
        dotProduct (Projective.Toric.exponentPoint v) w := by
    apply sub_nonneg.mp
    rw [<- sub_dotProduct]
    dsimp only [w]
    rw [dotProduct_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (ht i) (hray v hv i)
  have hlinear : IsLinearMap Real (fun y : I -> Real => dotProduct y w) := {
    map_add := fun y z => add_dotProduct y z w
    map_smul := fun a y => smul_dotProduct a y w
  }
  have hconv := convex_halfSpace_ge hlinear
    (dotProduct (Projective.Toric.exponentPoint (F.vertex c)) w)
  have hmin : dotProduct (Projective.Toric.exponentPoint (F.vertex c)) w <=
      dotProduct x w := by
    apply convexHull_min ?_ hconv hx
    intro y hy
    cases hy
    rename_i v hv
    rw [<- hv.2]
    exact hsupport v hv.1
  change 0 <= dotProduct (x - Projective.Toric.exponentPoint (F.vertex c)) w
  rw [sub_dotProduct]
  exact sub_nonneg.mpr hmin

end Projective.ToricChart.FanConstruction
