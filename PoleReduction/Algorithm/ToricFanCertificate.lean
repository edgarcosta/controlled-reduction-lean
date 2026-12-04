import PoleReduction.Algorithm.ToricFanCheck
import Mathlib.Data.Fintype.Lattice

/-!
# Integer certificates for fan validity

Nonnegative linear combinations certify cone implications. Convex combinations
of fan vertices certify completeness: a vertex minimizing a linear form among
these vertices also minimizes it on the support. Positive scales clear all
rational denominators, so the checker uses integer arithmetic throughout.
-/

namespace Projective.VerifiedAlgorithm

open Projective.ToricChart
open scoped BigOperators

variable {C : CoefficientInput} (I : ToricInput C) (D : ToricFanData I.N)

/-- Finite integer witnesses for dual coordinates and cone implications. -/
structure ToricFanCertificate where
  dual : Fin D.cones -> Matrix (Fin I.N) (Fin I.N) Int
  normalScale : Fin D.cones -> Fin I.N -> Nat
  normalCoeff : Fin D.cones -> Fin I.N -> I.equation.coeff.support -> Nat
  coverScale : I.equation.coeff.support -> Nat
  coverCoeff : I.equation.coeff.support -> Fin D.cones -> Nat
  interScale : Fin D.cones -> Fin D.cones -> Fin I.N -> Nat
  interLeft : Fin D.cones -> Fin D.cones -> Fin I.N -> Fin I.N -> Nat
  interRight : Fin D.cones -> Fin D.cones -> Fin I.N -> Fin I.N -> Nat

variable (E : ToricFanCertificate I D)

/-- Check dual coordinates, normal cones, convex coverage, and intersections. -/
def toricFanCertificateCheck : Bool :=
  decide (0 < D.cones ∧
    (forall c, E.dual c * D.rays c = 1) ∧
    (forall c i, 0 < E.normalScale c i ∧ forall k,
      (E.normalScale c i : Int) * E.dual c i k =
        ∑ v : I.equation.coeff.support,
          (E.normalCoeff c i v : Int) * (v.val k - D.vertex c k)) ∧
    (forall v : I.equation.coeff.support, 0 < E.coverScale v ∧
      (∑ c, (E.coverCoeff v c : Int)) = E.coverScale v ∧ forall k,
        (E.coverScale v : Int) * v.val k =
          ∑ c, (E.coverCoeff v c : Int) * D.vertex c k) ∧
    (forall c c' i,
      (forall j, (fun k => D.rays c k i) ≠ (fun k => D.rays c' k j)) ->
      0 < E.interScale c c' i ∧ forall k,
        -(E.interScale c c' i : Int) * E.dual c i k =
          (∑ j, (E.interLeft c c' i j : Int) * E.dual c j k) +
          ∑ j, (E.interRight c c' i j : Int) * E.dual c' j k))

private theorem dual_pairing (h : toricFanCheck I D = true)
    (he : toricFanCertificateCheck I D E = true) (c : Fin D.cones)
    (w : Fin I.N -> Int) (i : Fin I.N) :
    dotProduct (E.dual c i) w = (D.basis I h c).repr w i := by
  have hd := (of_decide_eq_true he).2.1 c
  have hr (j : Fin I.N) : dotProduct (E.dual c i) (D.basis I h c j) =
      if i = j then 1 else 0 := by
    have hij := congrArg (fun m : Matrix (Fin I.N) (Fin I.N) Int => m i j) hd
    simpa only [Matrix.mul_apply, Matrix.one_apply, dotProduct,
      ToricFanData.basis_apply] using hij
  conv_lhs => rw [← (D.basis I h c).sum_repr w]
  simp only [dotProduct_sum, dotProduct_smul, hr, smul_eq_mul]
  simp

private theorem pairing_combination {α : Type} [Fintype α]
    (a : α -> Nat) (v : α -> Fin I.N -> Int) (w : Fin I.N -> Int) :
    dotProduct (fun k => ∑ j, (a j : Int) * v j k) w =
      ∑ j, (a j : Int) * dotProduct (v j) w := by
  rw [show (fun k => ∑ j, (a j : Int) * v j k) = ∑ j, (a j : Int) • v j by
    ext k; simp]
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]

theorem toricFanCertificateCheck_normal_cones (h : toricFanCheck I D = true)
    (he : toricFanCertificateCheck I D E = true) (c : Fin D.cones)
    (w : Fin I.N -> Int) :
    (forall i, 0 <= (D.basis I h c).repr w i) ↔
      forall v, v ∈ I.equation.coeff.support -> 0 <= dotProduct (v - D.vertex c) w := by
  constructor
  · intro hw v hv
    conv_rhs => rw [← (D.basis I h c).sum_repr w]
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (hw i) (toricFanCheck_vertex_le I D h c v hv i)
  · intro hw i
    obtain ⟨hs, hi⟩ := (of_decide_eq_true he).2.2.1 c i
    have hid := congrArg (fun v : Fin I.N -> Int => dotProduct v w) (funext hi)
    change dotProduct ((E.normalScale c i : Int) • E.dual c i) w = _ at hid
    rw [smul_dotProduct, smul_eq_mul, dual_pairing I D E h he,
      pairing_combination] at hid
    change (E.normalScale c i : Int) * (D.basis I h c).repr w i =
      ∑ v : I.equation.coeff.support,
        (E.normalCoeff c i v : Int) * dotProduct (v.val - D.vertex c) w at hid
    have hn : 0 <= ∑ v : I.equation.coeff.support,
        (E.normalCoeff c i v : Int) * dotProduct (v.val - D.vertex c) w :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Int.natCast_nonneg _) (hw v v.property)
    have hp : (0 : Int) < E.normalScale c i := Int.natCast_pos.mpr hs
    rw [← hid] at hn
    exact nonneg_of_mul_nonneg_right hn hp

theorem toricFanCertificateCheck_complete (h : toricFanCheck I D = true)
    (he : toricFanCertificateCheck I D E = true) (w : Fin I.N -> Int) :
    exists c, forall i, 0 <= (D.basis I h c).repr w i := by
  have hc : 0 < D.cones := (of_decide_eq_true he).1
  have : Nonempty (Fin D.cones) := ⟨⟨0, hc⟩⟩
  obtain ⟨c, hc⟩ := Finite.exists_min (fun c => dotProduct (D.vertex c) w)
  refine ⟨c, (toricFanCertificateCheck_normal_cones I D E h he c w).mpr ?_⟩
  intro v hv
  let s : I.equation.coeff.support := ⟨v, hv⟩
  obtain ⟨hs, hsum, hi⟩ := (of_decide_eq_true he).2.2.2.1 s
  have hid := congrArg (fun v : Fin I.N -> Int => dotProduct v w) (funext hi)
  change dotProduct ((E.coverScale s : Int) • v) w = _ at hid
  rw [smul_dotProduct, smul_eq_mul, pairing_combination] at hid
  have hn : 0 <= ∑ j, (E.coverCoeff s j : Int) *
      (dotProduct (D.vertex j) w - dotProduct (D.vertex c) w) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr (hc j))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, ← hid] at hn
  have hp : (0 : Int) < E.coverScale s := Int.natCast_pos.mpr hs
  have hd : dotProduct (v - D.vertex c) w =
      dotProduct v w - dotProduct (D.vertex c) w := sub_dotProduct _ _ _
  rw [hd]
  nlinarith

theorem toricFanCertificateCheck_inter (h : toricFanCheck I D = true)
    (he : toricFanCertificateCheck I D E = true) (c c' : Fin D.cones)
    (w : Fin I.N -> Int) (hw : forall i, 0 <= (D.basis I h c).repr w i)
    (hw' : forall i, 0 <= (D.basis I h c').repr w i) (i : Fin I.N)
    (hi : D.basis I h c i ∉ Set.range (D.basis I h c')) :
    (D.basis I h c).repr w i = 0 := by
  have hmissing : forall j, (fun k => D.rays c k i) ≠ (fun k => D.rays c' k j) := by
    intro j hj
    apply hi
    refine ⟨j, ?_⟩
    ext k
    simpa only [ToricFanData.basis_apply] using (congrFun hj k).symm
  obtain ⟨hs, hid⟩ := (of_decide_eq_true he).2.2.2.2 c c' i hmissing
  have hd := congrArg (fun v : Fin I.N -> Int => dotProduct v w) (funext hid)
  change dotProduct (-(E.interScale c c' i : Int) • E.dual c i) w =
    dotProduct ((fun k => ∑ j, (E.interLeft c c' i j : Int) * E.dual c j k) +
      (fun k => ∑ j, (E.interRight c c' i j : Int) * E.dual c' j k)) w at hd
  simp only [smul_dotProduct, smul_eq_mul, add_dotProduct] at hd
  rw [pairing_combination I (E.interLeft c c' i) (E.dual c) w,
    pairing_combination I (E.interRight c c' i) (E.dual c') w] at hd
  simp only [dual_pairing I D E h he] at hd
  have hl : 0 <= ∑ j, (E.interLeft c c' i j : Int) * (D.basis I h c).repr w j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Int.natCast_nonneg _) (hw j)
  have hr : 0 <= ∑ j, (E.interRight c c' i j : Int) * (D.basis I h c').repr w j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Int.natCast_nonneg _) (hw' j)
  have hp : (0 : Int) < E.interScale c c' i := Int.natCast_pos.mpr hs
  have hn := hw i
  nlinarith

theorem toricFanCertificateCheck_sound (h : toricFanCheck I D = true)
    (he : toricFanCertificateCheck I D E = true) : ToricFanValidity I D h where
  inter := toricFanCertificateCheck_inter I D E h he
  complete := toricFanCertificateCheck_complete I D E h he
  normal_cones := toricFanCertificateCheck_normal_cones I D E h he

end Projective.VerifiedAlgorithm
