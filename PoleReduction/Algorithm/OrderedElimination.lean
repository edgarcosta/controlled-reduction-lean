import PoleReduction.Algorithm.FiniteCoefficientOperations
import Mathlib.LinearAlgebra.Matrix.Echelon.Pivot
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Ordered elimination and unit minors

Columns are processed in order. Each pivot is the first unused row with a
nonzero entry. Row operations retain the original row labels, so the unused
coordinate columns give a complement to the selected input columns.
-/

namespace Projective.VerifiedAlgorithm

open Matrix

section Elimination

variable {K : Type*} [Field K] [DecidableEq K] {m n : Nat}

/-- The accumulated row transformation and the pivot column of each used row. -/
structure EliminationData (K : Type*) (m n : Nat) where
  transform : Matrix (Fin m) (Fin m) K
  pivot : Fin m → Option (Fin n)

/-- Search rows in their original order, excluding rows used by earlier pivots. -/
def firstPivot (X : Matrix (Fin m) (Fin n) K) (p : Fin m → Option (Fin n))
    (c : Fin n) : Option (Fin m) :=
  (List.finRange m).find? (fun i => decide (p i = none ∧ X i c ≠ 0))

theorem firstPivot_spec {X : Matrix (Fin m) (Fin n) K}
    {p : Fin m → Option (Fin n)} {c : Fin n} {r : Fin m}
    (h : firstPivot X p c = some r) :
    p r = none ∧ X r c ≠ 0 ∧ ∀ i < r, p i = none → X i c = 0 := by
  have hr : p r = none ∧ X r c ≠ 0 := by
    simpa [firstPivot] using List.find?_some h
  refine ⟨hr.1, hr.2, ?_⟩
  intro i hi hpi
  have hh := List.find?_eq_some_iff_getElem.mp h
  obtain ⟨_, j, hj, heq, hbefore⟩ := hh
  simp only [List.length_finRange, List.getElem_finRange] at hj heq hbefore
  have hij : i.val < j := by simpa only [← heq, Fin.lt_def, Fin.val_cast] using hi
  have := hbefore i.val hij
  simpa [hpi] using this

theorem firstPivot_none {X : Matrix (Fin m) (Fin n) K}
    {p : Fin m → Option (Fin n)} {c : Fin n} (h : firstPivot X p c = none)
    (i : Fin m) (hi : p i = none) : X i c = 0 := by
  have := List.find?_eq_none.mp h i (by simp)
  simpa [hi] using this

/-- Normalize the pivot row and clear its column in every other row. -/
noncomputable def pivotOperation (X : Matrix (Fin m) (Fin n) K) (r : Fin m)
    (c : Fin n) : Matrix (Fin m) (Fin m) K :=
  fun i j => if i = r then (X r c)⁻¹ * (1 : Matrix (Fin m) (Fin m) K) r j
    else (1 : Matrix (Fin m) (Fin m) K) i j -
      (X i c * (X r c)⁻¹) * (1 : Matrix (Fin m) (Fin m) K) r j

omit [DecidableEq K] in
theorem pivotOperation_mul (X : Matrix (Fin m) (Fin n) K) (r : Fin m) (c : Fin n)
    {q : Nat} (Y : Matrix (Fin m) (Fin q) K) (i : Fin m) (j : Fin q) :
    (pivotOperation X r c * Y) i j =
      if i = r then (X r c)⁻¹ * Y r j
      else Y i j - (X i c * (X r c)⁻¹) * Y r j := by
  classical
  by_cases h : i = r
  · subst i
    simp [Matrix.mul_apply, pivotOperation, Matrix.one_apply, mul_ite]
  · simp [Matrix.mul_apply, pivotOperation, h, Matrix.one_apply, mul_ite,
      sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq K] in
theorem pivotOperation_column (X : Matrix (Fin m) (Fin n) K) (r : Fin m)
    (c : Fin n) (h : X r c ≠ 0) (i : Fin m) :
    (pivotOperation X r c * X) i c = (1 : Matrix (Fin m) (Fin m) K) i r := by
  rw [pivotOperation_mul]
  by_cases hi : i = r
  · subst i
    simp [h]
  · simp [hi, h]

/-- A single column step; a column without an available pivot is skipped. -/
noncomputable def eliminationStep (M : Matrix (Fin m) (Fin n) K)
    (s : EliminationData K m n) (c : Fin n) : EliminationData K m n :=
  match firstPivot (s.transform * M) s.pivot c with
  | none => s
  | some r => ⟨pivotOperation (s.transform * M) r c * s.transform,
      Function.update s.pivot r (some c)⟩

/-- Process the first `t` columns, with no steps beyond the matrix width. -/
noncomputable def eliminationPrefix (M : Matrix (Fin m) (Fin n) K) :
    Nat → EliminationData K m n
  | 0 => ⟨1, fun _ => none⟩
  | t + 1 => if h : t < n then eliminationStep M (eliminationPrefix M t) ⟨t, h⟩
      else eliminationPrefix M t

/-- Invariants for the processed columns and the original coordinate complement. -/
structure EliminationInvariant (M : Matrix (Fin m) (Fin n) K) (t : Nat)
    (s : EliminationData K m n) : Prop where
  pivot_lt : ∀ i c, s.pivot i = some c → c.val < t
  pivot_column : ∀ i c, s.pivot i = some c → ∀ j,
    (s.transform * M) j c = (1 : Matrix (Fin m) (Fin m) K) j i
  unused_column : ∀ i, s.pivot i = none → ∀ j,
    s.transform j i = (1 : Matrix (Fin m) (Fin m) K) j i
  processed : ∀ i, s.pivot i = none → ∀ c : Fin n, c.val < t →
    (s.transform * M) i c = 0

theorem eliminationPrefix_invariant (M : Matrix (Fin m) (Fin n) K) (t : Nat) :
    EliminationInvariant M t (eliminationPrefix M t) := by
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [eliminationPrefix]
    · simp [eliminationPrefix]
    · simp [eliminationPrefix]
    · simp [eliminationPrefix]
  | succ t ih =>
    by_cases ht : t < n
    · simp only [eliminationPrefix, dite_eq_left ht]
      generalize hs : eliminationPrefix M t = s at *
      let c : Fin n := ⟨t, ht⟩
      change EliminationInvariant M (t + 1) (eliminationStep M s c)
      cases hp : firstPivot (s.transform * M) s.pivot c with
      | none =>
        simp only [eliminationStep, hp]
        refine ⟨fun i d hd => Nat.lt_succ_of_lt (ih.pivot_lt i d hd),
          ih.pivot_column, ih.unused_column, ?_⟩
        intro i hi d hd
        by_cases hdt : d.val < t
        · exact ih.processed i hi d hdt
        · have hdc : d = c := Fin.ext (by change d.val = t; omega)
          subst d
          exact firstPivot_none hp i hi
      | some r =>
        have hr := firstPivot_spec hp
        simp only [eliminationStep, hp]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i d hd
          change Function.update s.pivot r (some c) i = some d at hd
          by_cases hir : i = r
          · subst i
            simp only [Function.update_self, Option.some.injEq] at hd
            subst d
            exact Nat.lt_succ_self t
          · rw [Function.update_of_ne hir] at hd
            exact Nat.lt_succ_of_lt (ih.pivot_lt i d hd)
        · intro i d hd j
          change Function.update s.pivot r (some c) i = some d at hd
          change ((pivotOperation (s.transform * M) r c * s.transform) * M) j d = _
          rw [Matrix.mul_assoc]
          by_cases hir : i = r
          · subst i
            simp only [Function.update_self, Option.some.injEq] at hd
            subst d
            exact pivotOperation_column _ r c hr.2.1 j
          · rw [Function.update_of_ne hir] at hd
            have hri : r ≠ i := Ne.symm hir
            rw [pivotOperation_mul]
            by_cases hjr : j = r <;> simp [ih.pivot_column i d hd, hri, hjr]
        · intro i hi j
          change Function.update s.pivot r (some c) i = none at hi
          change (pivotOperation (s.transform * M) r c * s.transform) j i = _
          have hir : i ≠ r := by
            intro h; subst i; simp at hi
          rw [Function.update_of_ne hir] at hi
          rw [pivotOperation_mul]
          by_cases hjr : j = r <;> simp [ih.unused_column i hi, Ne.symm hir, hjr]
        · intro i hi d hd
          change Function.update s.pivot r (some c) i = none at hi
          change ((pivotOperation (s.transform * M) r c * s.transform) * M) i d = _
          have hir : i ≠ r := by
            intro h; subst i; simp at hi
          rw [Function.update_of_ne hir] at hi
          rw [Matrix.mul_assoc, pivotOperation_mul, ite_eq_right hir]
          by_cases hdt : d.val < t
          · simp [ih.processed i hi d hdt, ih.processed r hr.1 d hdt]
          · have hdc : d = c := Fin.ext (by change d.val = t; omega)
            subst d
            simp [hr.2.1]
    · simp only [eliminationPrefix, dite_eq_right ht]
      exact ⟨fun i c hc => Nat.lt_succ_of_lt (ih.pivot_lt i c hc),
        ih.pivot_column, ih.unused_column,
        fun i hi c _ => ih.processed i hi c (lt_of_lt_of_le c.isLt (Nat.le_of_not_gt ht))⟩

namespace EliminationData

omit [DecidableEq K]

/-- Rows selected by the pivot search, retaining their original labels. -/
abbrev PivotRows (s : EliminationData K m n) := {i : Fin m // s.pivot i ≠ none}

/-- Read a selected column directly from the recorded pivot. -/
def pivotIndex (s : EliminationData K m n) (i : s.PivotRows) : Fin n :=
  (s.pivot i).get (Option.isSome_iff_ne_none.mpr i.property)

omit [Field K] in
theorem pivotIndex_spec (s : EliminationData K m n) (i : s.PivotRows) :
    s.pivot i = some (s.pivotIndex i) := (Option.some_get _).symm

/-- Complete the selected input columns by the unused coordinate columns. -/
def completion (s : EliminationData K m n) (M : Matrix (Fin m) (Fin n) K) :
    Matrix (Fin m) (Fin m) K :=
  fun i j => match s.pivot j with
    | none => (1 : Matrix (Fin m) (Fin m) K) i j
    | some c => M i c

/-- The selected square minor of the input matrix. -/
def minor (s : EliminationData K m n) (M : Matrix (Fin m) (Fin n) K) :
    Matrix s.PivotRows s.PivotRows K :=
  M.submatrix Subtype.val s.pivotIndex

theorem transform_completion (M : Matrix (Fin m) (Fin n) K)
    (s : EliminationData K m n) (h : EliminationInvariant M n s) :
    s.transform * s.completion M = 1 := by
  ext i j
  cases hp : s.pivot j with
  | none =>
    simpa [Matrix.mul_apply, completion, hp, Matrix.one_apply] using h.unused_column j hp i
  | some c =>
    simpa [Matrix.mul_apply, completion, hp] using h.pivot_column j c hp i

theorem completion_transform (M : Matrix (Fin m) (Fin n) K)
    (s : EliminationData K m n) (h : EliminationInvariant M n s) :
    s.completion M * s.transform = 1 :=
  mul_eq_one_comm.mp (s.transform_completion M h)

theorem minor_leftInverse (M : Matrix (Fin m) (Fin n) K)
    (s : EliminationData K m n) (h : EliminationInvariant M n s) :
    s.transform.submatrix Subtype.val Subtype.val * s.minor M = 1 := by
  classical
  ext i j
  change (∑ x : s.PivotRows, s.transform i x * M x (s.pivotIndex j)) = _
  rw [← Finset.sum_subtype (Finset.univ.filter (fun x => s.pivot x ≠ none)) (by simp)
    (fun x : Fin m => s.transform i x * M x (s.pivotIndex j))]
  have hz : ∀ x : Fin m, s.pivot x = none → s.transform i x = 0 := by
    intro x hx
    rw [h.unused_column x hx i]
    have hix : i.val ≠ x := by intro heq; exact i.property (heq ▸ hx)
    simp [hix]
  rw [Finset.sum_subset (Finset.filter_subset _ _) (by
    intro x _ hx
    have hpx : s.pivot x = none := by simpa using hx
    simp [hz x hpx])]
  change (s.transform * M) i (s.pivotIndex j) = _
  rw [h.pivot_column j _ (s.pivotIndex_spec j)]
  simp [Matrix.one_apply, Subtype.ext_iff]

theorem minor_det_ne_zero (M : Matrix (Fin m) (Fin n) K)
    (s : EliminationData K m n) (h : EliminationInvariant M n s) :
    (s.minor M).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (s.minor_leftInverse M h)

theorem rank_eq (M : Matrix (Fin m) (Fin n) K)
    (s : EliminationData K m n) (h : EliminationInvariant M n s) :
    M.rank = Fintype.card s.PivotRows := by
  classical
  apply le_antisymm
  · have hrec : s.completion M * (s.transform * M) = M := by
      rw [← Matrix.mul_assoc, s.completion_transform M h, Matrix.one_mul]
    calc M.rank = (s.completion M * (s.transform * M)).rank := congrArg Matrix.rank hrec.symm
      _ ≤ (s.transform * M).rank := Matrix.rank_mul_le_right _ _
      _ ≤ (Finset.univ.filter (fun i => s.pivot i ≠ none)).card := by
        apply Matrix.rank_le_card_of_support_subset
        apply Function.support_subset_iff'.mpr
        intro i hi
        have hp : s.pivot i = none := by simpa using hi
        funext c
        exact h.processed i hp c c.isLt
      _ = Fintype.card s.PivotRows := by simp [Fintype.card_subtype]
  · calc Fintype.card s.PivotRows = (s.minor M).rank :=
          (Matrix.rank_of_det_ne_zero (s.minor_det_ne_zero M h)).symm
      _ ≤ M.rank := Matrix.rank_submatrix_le M Subtype.val s.pivotIndex

end EliminationData

theorem eliminationPrefix_zero (t : Nat) :
    eliminationPrefix (0 : Matrix (Fin m) (Fin n) K) t = ⟨1, fun _ => none⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hf : (List.finRange m).find? (fun _ => false) = none :=
      List.find?_eq_none.mpr (by simp)
    simp [eliminationPrefix, ih, eliminationStep, firstPivot, hf]

end Elimination

/-- Eliminate a residue matrix using fixed column and row orders. -/
noncomputable def orderedElimination (C : CoefficientInput) {m n : Nat}
    (M : Matrix (Fin m) (Fin n) C.k) : EliminationData C.k m n :=
  letI : DecidableEq C.k := C.enumeration.symm.decidableEq
  eliminationPrefix M n

/-- The recorded row operations recover the input, its rank, and a coordinate complement. -/
theorem orderedElimination_spec (C : CoefficientInput) {m n : Nat}
    (M : Matrix (Fin m) (Fin n) C.k) :
    let s := orderedElimination C M
    s.transform * s.completion M = 1 ∧
    s.completion M * s.transform = 1 ∧
    s.completion M * (s.transform * M) = M ∧
    M.rank = Fintype.card s.PivotRows ∧
    (s.minor M).det ≠ 0 ∧
    (∀ i c, s.pivot i = some c → ∀ j,
      (s.transform * M) j c = (1 : Matrix (Fin m) (Fin m) C.k) j i) ∧
    (∀ i, s.pivot i = none → ∀ c, (s.transform * M) i c = 0) := by
  let : DecidableEq C.k := C.enumeration.symm.decidableEq
  let s := orderedElimination C M
  have h : EliminationInvariant M n s := eliminationPrefix_invariant M n
  refine ⟨s.transform_completion M h, s.completion_transform M h, ?_, s.rank_eq M h,
    s.minor_det_ne_zero M h, h.pivot_column, fun i hi c => h.processed i hi c c.isLt⟩
  rw [← Matrix.mul_assoc, s.completion_transform M h, Matrix.one_mul]

theorem orderedElimination_zero (C : CoefficientInput) (m n : Nat) :
    orderedElimination C (0 : Matrix (Fin m) (Fin n) C.k) = ⟨1, fun _ => none⟩ := by
  let : DecidableEq C.k := C.enumeration.symm.decidableEq
  exact eliminationPrefix_zero n

theorem orderedElimination_empty_columns (C : CoefficientInput) {m : Nat}
    (M : Matrix (Fin m) (Fin 0) C.k) :
    orderedElimination C M = ⟨1, fun _ => none⟩ := rfl

theorem orderedElimination_empty_rows (C : CoefficientInput) {n : Nat}
    (M : Matrix (Fin 0) (Fin n) C.k) :
    orderedElimination C M = ⟨1, fun _ => none⟩ := by
  have hM : M = 0 := by ext i; exact Fin.elim0 i
  simpa only [hM] using orderedElimination_zero C 0 n

/-- Reduction to the residue field at positive precision. -/
noncomputable def coefficientResidue (C : CoefficientInput) {j : Nat} (hj : 0 < j) :
    A C j →+* C.k :=
  RingHom.liftOfRightInverse (WittVector.truncate j) (representative C)
    (representative_spec C) ⟨WittVector.constantCoeff, by
      intro x hx
      rw [WittVector.mem_ker_truncate] at hx
      exact hx 0 hj⟩

@[simp]
theorem coefficientResidue_apply (C : CoefficientInput) {j : Nat} (hj : 0 < j)
    (x : A C j) : coefficientResidue C hj x = x.coeff ⟨0, hj⟩ := by
  change (representative C x).coeff 0 = _
  simp [representative_coeff, hj]

/-- Search for the determinant inverse, then multiply the adjugate by it. -/
noncomputable def finiteUnitMinorInverse (C : CoefficientInput) {j : Nat}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι (A C j)) :
    Option (Matrix ι ι (A C j)) :=
  (unitInverse C B.det).map (fun d => d • B.adjugate)

theorem finiteUnitMinorInverse_of_isUnit (C : CoefficientInput) {j : Nat}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι (A C j))
    (hB : IsUnit B.det) :
    ∃ Q, finiteUnitMinorInverse C B = some Q ∧ B * Q = 1 ∧ Q * B = 1 := by
  obtain ⟨d, hd, hmul⟩ := unitInverse_spec C B.det hB
  refine ⟨d • B.adjugate, by simp [finiteUnitMinorInverse, hd], ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
      mul_comm d, hmul, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
      mul_comm d, hmul, one_smul]

theorem finiteUnitMinorInverse_zero_precision (C : CoefficientInput)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι (A C 0)) :
    finiteUnitMinorInverse C B = some 0 := by
  simp [finiteUnitMinorInverse, unitInverse_zero_precision]

/-- The minor selected over the residue field has a two-sided inverse at finite precision. -/
theorem finiteUnitMinorInverse_spec (C : CoefficientInput) {j m n : Nat}
    (hj : 0 < j) (B : Matrix (Fin m) (Fin n) (A C j)) :
    let s := orderedElimination C (B.map (coefficientResidue C hj))
    let D := B.submatrix Subtype.val s.pivotIndex
    ∃ Q, finiteUnitMinorInverse C D = some Q ∧ D * Q = 1 ∧ Q * D = 1 := by
  dsimp only
  apply finiteUnitMinorInverse_of_isUnit
  apply isUnit_of_coeff_zero_ne_zero C hj
  rw [← coefficientResidue_apply C hj, RingHom.map_det]
  exact (orderedElimination_spec C (B.map (coefficientResidue C hj))).2.2.2.2.1

end Projective.VerifiedAlgorithm
