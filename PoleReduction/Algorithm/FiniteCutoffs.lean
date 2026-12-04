import PoleReduction.Algorithm.AllCoefficientBudget
import PoleReduction.Algorithm.VerifiedProjectiveColumns

/-!
# Bounded cutoffs and the common working precision

For prime `p > N`, the endpoint `p^R` satisfies the tail bound.
Searching in order gives the first positive cutoff, and monotonicity controls
every omitted term. The existing working precision is the maximum of the
integer factorial expressions, with no clipped subtraction.
-/

namespace Projective.VerifiedAlgorithm

open FrobeniusColumn

/-- Search `1, ..., p^R` in order; zero records failure outside the proved range. -/
def columnCutoff (p N R m : Nat) : Nat :=
  ((List.range' 1 (p ^ R)).find?
    (fun k => decide (R ≤ frobeniusGap p N (m + k)))).getD 0

theorem columnCutoff_search {p N R : Nat} (hp : p.Prime) (hNp : N < p) (m : Nat) :
    (List.range' 1 (p ^ R)).find? (fun k => decide (R ≤ frobeniusGap p N (m + k))) =
      some (columnCutoff p N R m) := by
  have hlast : R ≤ frobeniusGap p N (m + p ^ R) :=
    frobeniusGap_ge_of_pow_le hp hNp (Nat.le_add_left _ _)
  cases h : (List.range' 1 (p ^ R)).find?
      (fun k => decide (R ≤ frobeniusGap p N (m + k))) with
  | none =>
    have hh := List.find?_eq_none.mp h (p ^ R)
      (by simp only [List.mem_range'_1]; have := pow_pos hp.pos R; omega)
    simp [hlast] at hh
  | some k => simp [columnCutoff, h]

/-- The bounded search succeeds, and every omitted term meets the same precision. -/
theorem columnCutoff_spec {p N R : Nat} (hp : p.Prime) (hNp : N < p) (m : Nat) :
    1 ≤ columnCutoff p N R m ∧ columnCutoff p N R m ≤ p ^ R ∧
      ∀ i, columnCutoff p N R m ≤ i → R ≤ frobeniusGap p N (m + i) := by
  have hs := columnCutoff_search (R := R) hp hNp m
  have hm := List.mem_of_find?_eq_some hs
  have hv : R ≤ frobeniusGap p N (m + columnCutoff p N R m) := by
    simpa using List.find?_some hs
  simp only [List.mem_range'_1] at hm
  refine ⟨hm.1, by omega, fun i hi => ?_⟩
  exact hv.trans (frobeniusGap_monotone hp hNp (Nat.add_le_add_left hi m))

theorem columnCutoff_minimal {p N R m k : Nat} (hp : p.Prime) (hNp : N < p)
    (hk : 1 ≤ k) (hlt : k < columnCutoff p N R m) :
    frobeniusGap p N (m + k) < R := by
  obtain ⟨_, j, hj, heq, hbefore⟩ :=
    List.find?_eq_some_iff_getElem.mp (columnCutoff_search (R := R) hp hNp m)
  simp only [List.length_range', List.getElem_range', Nat.one_mul] at hj heq hbefore
  have h := hbefore (k - 1) (by omega : k - 1 < j)
  have he : 1 + (k - 1) = k := by omega
  simpa [he] using h

theorem columnCutoff_tail {p N R m : Nat} (hp : p.Prime) (hNp : N < p)
    (hm : 1 ≤ m) :
    ∀ i, columnCutoff p N R m ≤ i →
      R ≤ m - 1 + i - poleExponent p N (p * (m + i)) :=
  frobenius_precision_tail hp hNp hm
    ((columnCutoff_spec hp hNp m).2.2 _ le_rfl)

/-- The common working modulus uses source parameter `n = N - 1`. -/
def workingBudget (p N R : Nat) : Nat :=
  workingPrecision p (N - 1) (fun _ => R) (columnCutoff p N R)

/-- This is the stated maximum over positive pole orders, interpreted in the integers. -/
theorem workingBudget_eq_max {p N R : Nat} (hp : p.Prime) (hNp : N < p)
    (hN : 1 ≤ N) :
    (workingBudget p N R : Int) =
      (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN)
        (fun m => (R : Int) +
          (padicValNat p (p * (m + columnCutoff p N R m - 1) - 1).factorial : Int) - m + 1) := by
  have hdim : N - 1 + 1 = N := by omega
  have hne := Finset.nonempty_Icc.mpr hN
  unfold workingBudget workingPrecision
  rw [hdim, ← Finset.sup'_eq_sup hne]
  rw [Finset.apply_sup'_eq_sup'_comp hne (fun a : Nat => (a : Int))
    (fun a b => Nat.cast_max a b)]
  apply Finset.sup'_congr hne rfl
  intro m hm
  simpa only [Function.comp_apply, Nat.add_comm (columnCutoff p N R _) _] using
    workingPrecision_summand_cast (r := R) hp (Finset.mem_Icc.mp hm).1
      (columnCutoff_spec (R := R) hp hNp m).1

/-- The factorial valuation pays for normalization, and the maximum covers each column. -/
theorem workingBudget_valid {p N R : Nat} (hp : p.Prime) (hNp : N < p)
    (hN : 1 ≤ N) (m : Nat) (hm : 1 ≤ m) (hmN : m ≤ N) :
    let cutoff := columnCutoff p N R m
    let s := m + cutoff - 1
    let A := (p * s - 1).factorial
    let v := padicValNat p A
    let M := workingBudget p N R
    1 ≤ cutoff ∧ cutoff ≤ p ^ R ∧ m ≤ s ∧
      (∀ i, cutoff ≤ i → R ≤ frobeniusGap p N (m + i)) ∧
      m - 1 ≤ v ∧
      ((R + v + 1 - m : Nat) : Int) = (R : Int) + v - m + 1 ∧
      R + v + 1 - m ≤ M ∧ R + (v + 1 - m) ≤ M ∧
      v + 1 - m ≤ M ∧ R ≤ M - (v + 1 - m) ∧
      N - m + R ≤ M + (N - 1) := by
  dsimp only
  obtain ⟨hc, hbound, htail⟩ := columnCutoff_spec (R := R) hp hNp m
  have hw := le_workingPrecision (p := p) (n := N - 1) (fun _ => R) (columnCutoff p N R)
    hm (by omega : m ≤ N - 1 + 1)
  have hcast := workingPrecision_summand_cast (r := R) hp hm hc
  have hv := workingPrecision_summand_cast (r := 0) hp hm hc
  simp only [Nat.add_comm (columnCutoff p N R _) _] at hw hcast hv
  change R + padicValNat p (p * (m + columnCutoff p N R m - 1) - 1).factorial + 1 - m ≤
    workingBudget p N R at hw
  refine ⟨hc, hbound, by omega, htail, ?_⟩
  omega

theorem workingBudget_pos {p N R : Nat} (hp : p.Prime) (hNp : N < p)
    (hN : 1 ≤ N) (hR : 1 ≤ R) : 1 ≤ workingBudget p N R := by
  have h := workingBudget_valid (R := R) hp hNp hN 1 le_rfl hN
  dsimp only at h
  omega

/-- The constructed cutoffs form a budget accepted by `projectiveColumns`. -/
def columnBudget (C : CoefficientInput.{0}) (N R : Nat) (hNp : N < C.p) :
    ProjectiveColumnBudget C N where
  relative := fun _ => R
  cutoff := columnCutoff C.p N R
  cutoff_pos := fun m _ _ => (columnCutoff_spec C.prime.out hNp m).1
  gap := fun m _ _ => (columnCutoff_spec C.prime.out hNp m).2.2 _ le_rfl

/-- Relative precision one gives a positive working modulus even when the basis is empty. -/
noncomputable def computedColumnBudget (C : CoefficientInput.{0}) (I : ProjectiveColumnInput C) :
    ProjectiveColumnBudget C I.N :=
  columnBudget C I.N
    (max 1 (computedAllCoefficientBudget C (d := I.d)
      (projectiveScheduleEquation C I.toProjectiveInput)))
    (lt_of_le_of_lt (le_max_right 2 I.N) I.characteristic_gt)

theorem computedColumnBudget_relative_le (C : CoefficientInput.{0}) (I : ProjectiveColumnInput C)
    (m : Nat) :
    computedAllCoefficientBudget C (d := I.d) (projectiveScheduleEquation C I.toProjectiveInput) ≤
      (computedColumnBudget C I).relative m :=
  le_max_right _ _

theorem computedColumnBudget_relative_of_pos (C : CoefficientInput.{0})
    (I : ProjectiveColumnInput C) (hpos : 0 < Fintype.card (ProjectiveColumnIndex C I)) :
    (computedColumnBudget C I).relative = fun _ =>
      computedAllCoefficientBudget C (d := I.d)
        (projectiveScheduleEquation C I.toProjectiveInput) := by
  have hR : 1 ≤ computedAllCoefficientBudget C (d := I.d)
      (projectiveScheduleEquation C I.toProjectiveInput) := by
    unfold computedAllCoefficientBudget allCoefficientBudget
    apply (coefficientPrecision_valid C.prime.out.two_le).1.trans
    apply coefficientPrecision_le_uniform
    exact Finset.mem_Icc.mpr ⟨le_rfl, hpos⟩
  change (fun _ => max 1 _) = _
  rw [max_eq_right hR]

theorem computedColumnBudget_pos (C : CoefficientInput.{0}) (I : ProjectiveColumnInput C) :
    1 ≤ workingPrecision C.p (I.N - 1) (computedColumnBudget C I).relative
      (computedColumnBudget C I).cutoff :=
  workingBudget_pos C.prime.out
    (lt_of_le_of_lt (le_max_right 2 I.N) I.characteristic_gt) I.dimension_pos (le_max_left _ _)

theorem computedColumnBudget_rank_zero (C : CoefficientInput.{0}) (I : ProjectiveColumnInput C)
    (hzero : Fintype.card (ProjectiveColumnIndex C I) = 0) :
    (computedColumnBudget C I).relative = fun _ => 1 := by
  have he : computedAllCoefficientBudget C (d := I.d)
      (projectiveScheduleEquation C I.toProjectiveInput) = 0 := by
    unfold computedAllCoefficientBudget
    change allCoefficientBudget _ (Fintype.card (ProjectiveColumnIndex C I)) _ _ = 0
    rw [hzero, allCoefficientBudget_rank_zero]
  simp only [computedColumnBudget, he, max_eq_left (by omega : 0 ≤ 1), columnBudget]

/-- The computed matrix on an empty cohomology basis has reciprocal determinant one. -/
theorem projectiveColumns_rank_zero (C : CoefficientInput.{0}) (I : ProjectiveColumnInput C)
    (hzero : Fintype.card (ProjectiveColumnIndex C I) = 0) :
    ∀ result, projectiveColumns C I (computedColumnBudget C I) = some result →
      result.charpolyRev = 1 := by
  let : IsEmpty (ProjectiveColumnIndex C I) := Fintype.card_eq_zero_iff.mp hzero
  intro result _
  simp [Matrix.charpolyRev]

end Projective.VerifiedAlgorithm
