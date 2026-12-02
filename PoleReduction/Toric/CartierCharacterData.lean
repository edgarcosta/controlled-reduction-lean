import PoleReduction.Toric.ToricChartGluing

/-! Character cocycles on triple overlaps and support minimizers on common rays. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> Int)} (F : SmoothFan f)

theorem equationCharacter_cocycle {A : Type} [CommRing A]
    (c d e : F.Cone) (x : s -> A)
    (hx : forall i, Not (Membership.mem (F.commonRays c d) i) \/
      Not (Membership.mem (F.commonRays c e) i) -> IsUnit (x i)) :
    F.equationCharacter c d x * F.equationCharacter d e (F.transitionPoint c d x) =
      F.equationCharacter c e x := by
  classical
  have hunit : forall i j, (F.transitionExponent c d i j < 0 \/
      dotProduct (F.vertex d - F.vertex e) (F.basis d j) < 0 /\
        Not (F.transitionExponent c d i j = 0)) -> IsUnit (x i) := by
    intro i j hij
    by_cases hid : Membership.mem (F.commonRays c d) i
    case neg => exact hx i (Or.inl hid)
    by_cases hie : Membership.mem (F.commonRays c e) i
    case neg => exact hx i (Or.inr hie)
    cases F.mem_commonRays.mp hid with
    | intro k hk =>
      cases F.mem_commonRays.mp hie with
      | intro l hl =>
        rw [F.transitionExponent_common c d i k hk j] at hij
        have hzero := F.dotProduct_vertex_sub_common d e k l (hl.trans hk.symm)
        by_cases hj : j = k
        case pos =>
          subst j
          simp [hzero] at hij
        case neg => simp [hj] at hij
  have hmatrix : (fun i => Finset.univ.sum (fun j => F.transitionExponent c d i j *
      dotProduct (F.vertex d - F.vertex e) (F.basis d j))) =
      fun i => dotProduct (F.vertex d - F.vertex e) (F.basis c i) := by
    funext i
    conv_rhs => rw [<- (F.basis d).sum_repr (F.basis c i)]
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, transitionExponent]
  have hadd : forall i,
      (dotProduct (F.vertex c - F.vertex d) (F.basis c i) < 0 \/
        dotProduct (F.vertex d - F.vertex e) (F.basis c i) < 0) -> IsUnit (x i) := by
    intro i hi
    by_cases hid : Membership.mem (F.commonRays c d) i
    case neg => exact hx i (Or.inl hid)
    by_cases hie : Membership.mem (F.commonRays c e) i
    case neg => exact hx i (Or.inr hie)
    cases F.mem_commonRays.mp hid with
    | intro j hj =>
      cases F.mem_commonRays.mp hie with
      | intro k hk =>
        have hd := F.dotProduct_vertex_sub_common c d i j hj
        have he := F.dotProduct_vertex_sub_common c e i k hk
        simp only [sub_dotProduct] at hi hd he
        omega
  unfold equationCharacter transitionPoint
  rw [laurentMonomial_comp x (F.transitionExponent c d) _ hunit, hmatrix,
    <- laurentMonomial_add x _ _ hadd]
  congr 1
  funext i
  simp only [Pi.add_apply, sub_dotProduct]
  omega

structure CartierSupportData (Q : Finset (s -> Int)) where
  q : F.Cone -> s -> Int
  q_mem : forall c, Membership.mem Q (q c)
  q_le : forall c u, Membership.mem Q u -> forall i,
    0 <= dotProduct (u - q c) (F.basis c i)

theorem support_common_ray {Q : Finset (s -> Int)} (a : CartierSupportData F Q)
    (c d : F.Cone) (i : s) (hi : Membership.mem (F.commonRays c d) i) :
    dotProduct (a.q d - a.q c) (F.basis c i) = 0 := by
  cases F.mem_commonRays.mp hi with
  | intro j hj =>
    have hc := a.q_le c (a.q d) (a.q_mem d) i
    have hd := a.q_le d (a.q c) (a.q_mem c) j
    rw [hj] at hd
    simp only [sub_dotProduct] at hc hd
    simp only [sub_dotProduct]
    omega

end Projective.ToricChart.SmoothFan
