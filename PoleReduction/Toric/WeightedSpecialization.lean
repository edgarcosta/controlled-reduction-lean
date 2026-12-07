import PoleReduction.Toric.ToricChartPolynomial
import Mathlib.Tactic.Linarith

/-! # Reduction of a weighted finite sum

After dividing by a lower bound on the weights, reduction keeps the terms
at that bound. The calculation needs an injective map to a field and a
residue map that kills the uniformizer.
-/

namespace Projective.ToricChart

universe u

/-- Reduction keeps the terms at a lower bound on the integer weights.
The bound may be negative. -/
theorem reduction_of_weighted_sum_eq_zero
    {A L E J : Type*} [CommRing A] [Field L] [CommRing E]
    (toL : RingHom A L) (htoL : Function.Injective toL) (red : RingHom A E)
    (pi : A) (hpi : Not (toL pi = 0)) (hpired : red pi = 0)
    (s : Finset J) (b : J -> A) (w : J -> Int) (h : Int)
    (hw : forall j, Membership.mem s j -> h <= w j)
    (hz : s.sum (fun j => toL (b j) * (toL pi) ^ (w j)) = 0) :
    (s.filter (fun j => w j = h)).sum (fun j => red (b j)) = 0 := by
  classical
  have hnormalize : s.sum (fun j => toL (b j * pi ^ (w j - h).toNat)) = 0 := by
    calc
      _ = s.sum (fun j => toL (b j) * (toL pi) ^ (w j)) * (toL pi) ^ (-h) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        rw [map_mul, map_pow, <- zpow_natCast,
          Int.toNat_of_nonneg (sub_nonneg.mpr (hw j hj)), mul_assoc,
          <- zpow_add' (Or.inl hpi)]
        rfl
      _ = 0 := by rw [hz, zero_mul]
  have hintegral : s.sum (fun j => b j * pi ^ (w j - h).toNat) = 0 := by
    apply htoL
    simpa only [map_sum, map_zero] using hnormalize
  have hreduce := congrArg red hintegral
  rw [map_sum, map_zero] at hreduce
  rw [Finset.sum_filter]
  convert hreduce using 1
  apply Finset.sum_congr rfl
  intro j hj
  by_cases heq : w j = h
  next => simp [heq]
  next =>
    have hbound := hw j hj
    have hpos : Not ((w j - h).toNat = 0) := by omega
    simp [heq, map_mul, map_pow, hpired, zero_pow hpos]

open Classical in
/-- Minimizing a second integer weight within a face gives another face.
A sufficiently large multiple of the first weight exposes it. -/
theorem exists_faceSupport_refinement {R S : Type u} [CommRing R] [Fintype S]
    (f : AddMonoidAlgebra R (S -> Int)) (w v : S -> Int) :
    exists u : S -> Int, faceSupport f u =
      (faceSupport f w).filter
        (fun m => forall n, Membership.mem (faceSupport f w) n ->
          dotProduct m v <= dotProduct n v) := by
  classical
  let B : Int := f.coeff.support.sum (fun m => |dotProduct m v|)
  have hB : 0 <= B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbound (m : S -> Int) (hm : Membership.mem f.coeff.support m) :
      -B <= dotProduct m v /\ dotProduct m v <= B := by
    exact abs_le.mp (Finset.single_le_sum (fun n _ => abs_nonneg (dotProduct n v)) hm)
  let c : Int := 2 * B + 1
  let u := HSMul.hSMul c w + v
  have hweight (m : S -> Int) : dotProduct m u = c * dotProduct m w + dotProduct m v := by
    simp only [u, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hstrict (m : S -> Int) (hm : Membership.mem f.coeff.support m)
      (n : S -> Int) (hn : Membership.mem f.coeff.support n)
      (hlt : dotProduct m w < dotProduct n w) : dotProduct m u < dotProduct n u := by
    have hmB := hbound m hm
    have hnB := hbound n hn
    have hgap : 0 <= dotProduct n w - dotProduct m w - 1 := by omega
    have hmul := mul_nonneg (show 0 <= c by dsimp [c]; omega) hgap
    rw [hweight, hweight]
    dsimp [c] at *
    nlinarith
  refine Exists.intro u ?_
  ext m
  simp only [faceSupport, Finset.mem_filter]
  constructor
  next =>
    intro hminface
    have hm := hminface.1
    have hmin := hminface.2
    have hfirst : forall n, Membership.mem f.coeff.support n ->
        dotProduct m w <= dotProduct n w := by
      intro n hn
      by_contra hle
      exact (not_lt_of_ge (hmin n hn)) (hstrict n hn m hm (lt_of_not_ge hle))
    refine And.intro (And.intro hm hfirst) ?_
    intro n hnface
    have hn := hnface.1
    have hnmin := hnface.2
    have heq := le_antisymm (hfirst n hn) (hnmin m hm)
    have hle := hmin n hn
    rw [hweight, hweight, heq] at hle
    omega
  next =>
    intro hminface
    have hm := hminface.1.1
    have hfirst := hminface.1.2
    have hsecond := hminface.2
    refine And.intro hm ?_
    intro n hn
    by_cases heq : dotProduct m w = dotProduct n w
    next =>
      have hnmin : forall k, Membership.mem f.coeff.support k ->
          dotProduct n w <= dotProduct k w := by
        intro k hk
        rw [<- heq]
        exact hfirst k hk
      have hle := hsecond n (And.intro hn hnmin)
      rw [hweight, hweight, heq]
      omega
    next => exact (hstrict m hm n hn (lt_of_le_of_ne (hfirst n hn) heq)).le

private theorem monomial_rescale {A L S : Type*} [CommRing A] [Field L] [Fintype S]
    (toL : RingHom A L) (pi : A) (hpi : Not (toL pi = 0))
    (z : S -> Units L) (u : S -> Units A) (v : S -> Int)
    (hz : forall i, (z i : L) = toL (u i) * (toL pi) ^ (v i)) (m : S -> Int) :
    CHK.monomial L z m = toL (CHK.monomial A u m) * (toL pi) ^ (dotProduct m v) := by
  classical
  let pu : Units L := Units.mk0 (toL pi) hpi
  have hunit (i : S) : z i = Units.map toL.toMonoidHom (u i) * pu ^ (v i) := by
    apply Units.ext
    simpa [pu] using hz i
  have hpower (s : Finset S) : s.prod (fun i => pu ^ (v i * m i)) =
      pu ^ (s.sum (fun i => v i * m i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]
  have hmon : CHK.monomialUnit L z m =
      Units.map toL.toMonoidHom (CHK.monomialUnit A u m) * pu ^ (dotProduct m v) := by
    simp only [CHK.monomialUnit, hunit, mul_zpow, Finset.prod_mul_distrib,
      map_prod, map_zpow, dotProduct, <- zpow_mul, hpower]
    simp only [mul_comm]
  have hh := congrArg Units.val hmon
  simpa [CHK.monomial, pu] using hh

/-- Rescale a zero Laurent sum and reduce the terms of least weight. -/
theorem reduction_of_laurent_sum_eq_zero
    {A L E S : Type*} [CommRing A] [Field L] [CommRing E] [Fintype S]
    (toL : RingHom A L) (htoL : Function.Injective toL) (red : RingHom A E)
    (pi : A) (hpi : Not (toL pi = 0)) (hpired : red pi = 0)
    (z : S -> Units L) (u : S -> Units A) (v : S -> Int)
    (hcoord : forall i, (z i : L) = toL (u i) * (toL pi) ^ (v i))
    (s : Finset (S -> Int)) (b : (S -> Int) -> A) (h : Int)
    (hw : forall m, Membership.mem s m -> h <= dotProduct m v)
    (hz : s.sum (fun m => toL (b m) * CHK.monomial L z m) = 0) :
    (s.filter (fun m => dotProduct m v = h)).sum (fun m =>
      red (b m) * CHK.monomial E (fun i => Units.map red.toMonoidHom (u i)) m) = 0 := by
  classical
  have hscaled : s.sum (fun m =>
      toL (b m * CHK.monomial A u m) * (toL pi) ^ (dotProduct m v)) = 0 := by
    calc
      _ = s.sum (fun m => toL (b m) * CHK.monomial L z m) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [map_mul, monomial_rescale toL pi hpi z u v hcoord]
        exact mul_assoc _ _ _
      _ = 0 := hz
  have hreduce := reduction_of_weighted_sum_eq_zero toL htoL red pi hpi hpired s
    (fun m => b m * CHK.monomial A u m) (fun m => dotProduct m v) h hw hscaled
  simpa only [map_mul, CHK.map_monomial] using hreduce

end Projective.ToricChart
