import PoleReduction.DifferentialForms.KoszulHilbertSeries
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Dimensions in a residue class

Bounded exponent sums have uniform residues: the last N coordinates determine the first
coordinate modulo d. Summing the existing Hilbert polynomial over one residue class then
gives the total dimension of the corresponding homogeneous quotient pieces.
-/

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace Projective.Koszul

/-- Every residue occurs equally often among bounded exponent vectors. -/
theorem bounded_exponents_residue_card (d N r : ℕ) (hd : 0 < d) (hr : r < d) :
    Fintype.card {a : Fin (N + 1) → Fin d // (∑ i, (a i).val) % d = r} = d ^ N := by
  classical
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let tail : {a : Fin (N + 1) → Fin d // (∑ i, (a i).val) % d = r} →
      (Fin N → Fin d) := fun a i => a.1 i.succ
  have hinj : Function.Injective tail := by
    intro a b hab
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => congrFun hab j) i
    apply Fin.ext
    have hs : (((∑ i, (a.1 i).val) : ℕ) : ZMod d) =
        (((∑ i, (b.1 i).val) : ℕ) : ZMod d) := by
      apply ZMod.val_injective d
      simpa only [ZMod.val_natCast] using a.2.trans b.2.symm
    have ht : (∑ j : Fin N, (a.1 j.succ).val) =
        ∑ j : Fin N, (b.1 j.succ).val := by
      apply Finset.sum_congr rfl
      intro j hj
      exact congrArg Fin.val (congrFun hab j)
    simp only [Fin.sum_univ_succ, Nat.cast_add] at hs
    rw [ht] at hs
    have hhead := congrArg ZMod.val (add_right_cancel hs)
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (a.1 0).isLt,
      Nat.mod_eq_of_lt (b.1 0).isLt] using hhead
  have hsurj : Function.Surjective tail := by
    intro b
    let s : ℕ := ∑ i : Fin N, (b i).val
    let z : ZMod d := (r : ZMod d) - (s : ZMod d)
    let a : Fin (N + 1) → Fin d := Fin.cons ⟨z.val, ZMod.val_lt z⟩ b
    have ha : (∑ i, (a i).val) % d = r := by
      have hz : ((z.val + s : ℕ) : ZMod d) = (r : ZMod d) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
        exact sub_add_cancel _ _
      have hv := congrArg ZMod.val hz
      simpa only [a, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Fin.val_mk, ZMod.val_natCast, Nat.mod_eq_of_lt hr, s] using hv
    exact ⟨⟨a, ha⟩, by funext i; rfl⟩
  calc
    Fintype.card {a : Fin (N + 1) → Fin d // (∑ i, (a i).val) % d = r} =
        Fintype.card (Fin N → Fin d) :=
      Fintype.card_congr (Equiv.ofBijective tail ⟨hinj, hsurj⟩)
    _ = d ^ N := by simp

private theorem sum_stride_X_pow_coeff (d N r q : ℕ)
    (hd : 0 < d) (hr : r < d) (hq : q < d * (N + 1)) :
    (∑ l ∈ Finset.range (N + 1),
      ((Polynomial.X : Polynomial ℤ) ^ q).coeff (d * l + r)) =
      if q % d = r then 1 else 0 := by
  classical
  simp only [Polynomial.coeff_X_pow]
  by_cases hqr : q % d = r
  · rw [ite_eq_left hqr]
    have hdiv : q / d < N + 1 :=
      (Nat.div_lt_iff_lt_mul hd).2 (by simpa only [Nat.mul_comm] using hq)
    have hdecomp : d * (q / d) + r = q := by
      simpa only [hqr] using Nat.div_add_mod q d
    rw [Finset.sum_eq_single (q / d)]
    · simp [hdecomp]
    · intro l _ hne
      have hne' : d * l + r ≠ q := by
        intro heq
        apply hne
        exact Nat.mul_left_cancel hd (Nat.add_right_cancel (heq.trans hdecomp.symm))
      simp only [hne', ite_false]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hdiv)).elim
  · rw [ite_eq_right hqr]
    apply Finset.sum_eq_zero
    intro l _
    have hne : d * l + r ≠ q := by
      intro heq
      apply hqr
      rw [← heq]
      simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
    simp only [hne, ite_false]

/-- The stride sum of the existing Hilbert polynomial gives the reduction dimension. -/
theorem sum_stride_hilbertPolynomial_coeff (d N r : ℕ) (hd : 0 < d) (hr : r < d) :
    ∑ l ∈ Finset.range (N + 1), (hilbertPolynomial (N + 1) d).coeff (d * l + r) =
      ((d ^ N : ℕ) : ℤ) := by
  classical
  have hbound (a : Fin (N + 1) → Fin d) :
      (∑ i, (a i).val) < d * (N + 1) := by
    calc
      (∑ i, (a i).val) < ∑ _i : Fin (N + 1), d :=
        Finset.sum_lt_sum (fun i _ => Nat.le_of_lt (a i).isLt)
          ⟨0, Finset.mem_univ _, (a 0).isLt⟩
      _ = d * (N + 1) := by simp [Nat.mul_comm]
  calc
    _ = ∑ a : Fin (N + 1) → Fin d,
        ∑ l ∈ Finset.range (N + 1),
          ((Polynomial.X : Polynomial ℤ) ^ (∑ i, (a i).val)).coeff (d * l + r) := by
      rw [hilbertPolynomial_eq_sum]
      simp_rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_comm]
    _ = ∑ a : Fin (N + 1) → Fin d,
        if (∑ i, (a i).val) % d = r then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      exact sum_stride_X_pow_coeff d N r (∑ i, (a i).val) hd hr (hbound a)
    _ = (Fintype.card
        {a : Fin (N + 1) → Fin d // (∑ i, (a i).val) % d = r} : ℤ) := by
      simp only [Finset.sum_boole, Fintype.card_subtype]
    _ = ((d ^ N : ℕ) : ℤ) := by
      rw [bounded_exponents_residue_card d N r hd hr]

variable {K : Type*} [Field K] {N d : ℕ}

/-- The actual homogeneous quotient pieces in one residue class have total dimension d^N. -/
theorem sum_stride_hilbertFunction
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (hg : ∀ i, (g i).IsHomogeneous d) (hd : 0 < d) (r : ℕ) (hr : r < d) :
    ∑ l ∈ Finset.range (N + 1),
      hilbertFunction (Ideal.span (Set.range g)) ((d * l + r : ℕ) : ℤ) = d ^ N := by
  have hsum := sum_stride_hilbertPolynomial_coeff d N r hd hr
  simp_rw [← hilbertFunction_eq_coeff_hilbertPolynomial g hpowers d hg] at hsum
  exact_mod_cast hsum

/-- The finite family of quotient pieces has the dimension used by Proposition 1.18. -/
theorem finrank_stride_quotientPieces
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (hg : ∀ i, (g i).IsHomogeneous d) (hd : 0 < d) (r : ℕ) (hr : r < d) :
    Module.finrank K ((l : Fin (N + 1)) →
      quotientPiece (Ideal.span (Set.range g)) ((d * l.val + r : ℕ) : ℤ)) = d ^ N := by
  rw [Module.finrank_pi_fintype]
  simpa only [Finset.sum_range, hilbertFunction] using
    sum_stride_hilbertFunction g hpowers hg hd r hr

/-- The shifted top quotient piece vanishes in the range of Remark 1.20. -/
theorem shifted_top_quotientPiece_subsingleton
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (hg : ∀ i, (g i).IsHomogeneous d) (hd : 0 < d) (r : ℕ) (hr : r < d)
    (hshift : d < r + (N + 1)) :
    Subsingleton (quotientPiece (Ideal.span (Set.range g)) ((d * N + r : ℕ) : ℤ)) := by
  apply (Module.finrank_zero_iff (R := K)).mp
  change hilbertFunction (Ideal.span (Set.range g)) ((d * N + r : ℕ) : ℤ) = 0
  apply hilbertFunction_eq_zero_above g hpowers d hg
  have hpred : d - 1 + 1 = d := by omega
  have hidentity : (N + 1) * (d - 1) + (N + 1) = d * N + d := by
    calc
      (N + 1) * (d - 1) + (N + 1) = (N + 1) * (d - 1 + 1) := by ring
      _ = (N + 1) * d := by rw [hpred]
      _ = d * N + d := by ring
  have hdegree : (N + 1) * (d - 1) < d * N + r := by omega
  exact_mod_cast hdegree

end Projective.Koszul
