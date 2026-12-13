import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Module
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Data.Finset.Max
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Integer models for finitely many ordered-group signs

Eliminating one variable at a time transfers finite homogeneous linear constraints
to rational coordinates. Clearing denominators then gives integer coordinates.
-/

noncomputable section
open scoped BigOperators
set_option autoImplicit false

namespace Projective.ToricChart

private lemma rational_between {I J : Type} [Finite I] [Finite J]
    (a : I -> ℚ) (b : J -> ℚ) (h : ∀ i j, a i < b j) :
    ∃ t : ℚ, (∀ i, a i < t) ∧ (∀ j, t < b j) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let A := Finset.univ.image a
  let B := Finset.univ.image b
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · have hab : A.max' hA < B.min' hB := by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem A hA)
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem B hB)
        simpa [← hi, ← hj] using h i j
      obtain ⟨t, ht, th⟩ := exists_between hab
      exact ⟨t, fun i => lt_of_le_of_lt (Finset.le_max' A _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_univ _, rfl⟩)) ht,
        fun j => lt_of_lt_of_le th (Finset.min'_le B _ (Finset.mem_image.mpr
          ⟨j, Finset.mem_univ _, rfl⟩))⟩
    · refine ⟨A.max' hA + 1, ?_, ?_⟩
      · intro i
        have := Finset.le_max' A _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        linarith
      · intro j
        exact (hB ⟨b j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩).elim
  · by_cases hB : B.Nonempty
    · refine ⟨B.min' hB - 1, ?_, ?_⟩
      · intro i
        exact (hA ⟨a i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩).elim
      · intro j
        have := Finset.min'_le B _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        linarith
    · refine ⟨0, ?_, ?_⟩
      · intro i
        exact (hA ⟨a i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩).elim
      · intro j
        exact (hB ⟨b j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩).elim

private def rowValue {I Γ : Type*} [Fintype I] [AddCommGroup Γ]
    (a : I -> ℤ) (x : I -> Γ) : Γ := ∑ i, a i • x i

private lemma rowValue_sub {I Γ : Type*} [Fintype I] [AddCommGroup Γ]
    (a b : I -> ℤ) (x : I -> Γ) (p q : ℤ) :
    rowValue (fun i => p * a i - q * b i) x =
      p • rowValue a x - q • rowValue b x := by
  simp [rowValue, sub_smul, mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]

private lemma rowValue_scale {I Γ : Type*} [Fintype I] [AddCommGroup Γ]
    (a : I -> ℤ) (x : I -> Γ) (p : ℤ) :
    rowValue (fun i => p * a i) x = p • rowValue a x := by
  simp [rowValue, mul_smul, Finset.smul_sum]

private lemma rowValue_cons {n : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (a : Fin (n + 1) -> ℤ) (x : Fin (n + 1) -> Γ) :
    rowValue a x = a 0 • x 0 +
      rowValue (fun i : Fin n => a i.succ) (fun i : Fin n => x i.succ) := by
  exact Fin.sum_univ_succ _

private theorem rational_solution {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] :
    ∀ n : ℕ, ∀ {I J : Type} [Finite I] [Finite J]
      (a : I -> Fin n -> ℤ) (b : J -> Fin n -> ℤ) (x : Fin n -> Γ),
      (∀ i, 0 < rowValue (a i) x) -> (∀ j, rowValue (b j) x = 0) ->
      ∃ z : Fin n -> ℚ, (∀ i, 0 < rowValue (a i) z) ∧
        (∀ j, rowValue (b j) z = 0) := by
  intro n
  induction n with
  | zero =>
    intro I J _ _ a b x ha hb
    refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
    · intro i
      simpa [rowValue] using ha i
    · intro j
      simp [rowValue]
  | succ n ih =>
    intro I J _ _ a b x ha hb
    classical
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    by_cases he : ∃ k, b k 0 ≠ 0
    · obtain ⟨k, hk⟩ := he
      let p := b k 0
      let a' : I -> Fin n -> ℤ := fun i j =>
        p * (p * a i j.succ - a i 0 * b k j.succ)
      let b' : J -> Fin n -> ℤ := fun i j =>
        p * b i j.succ - b i 0 * b k j.succ
      have htail : rowValue (fun j : Fin n => b k j.succ) (fun j : Fin n => x j.succ) =
          -(p • x 0) := by
        have := hb k
        rw [rowValue_cons] at this
        exact eq_neg_of_add_eq_zero_right this
      have ha' (i : I) : 0 < rowValue (a' i) (fun j : Fin n => x j.succ) := by
        have h := smul_pos (sq_pos_of_ne_zero hk) (ha i)
        rw [rowValue_cons] at h
        dsimp only [a']
        rw [rowValue_scale, rowValue_sub, htail]
        (convert h using 1; module)
      have hb' (i : J) : rowValue (b' i) (fun j : Fin n => x j.succ) = 0 := by
        have h := congrArg (fun z => p • z) (hb i)
        rw [rowValue_cons] at h
        dsimp only [b']
        rw [rowValue_sub, htail]
        convert h using 1 <;> module
      obtain ⟨z, hz, hzb⟩ := ih a' b' (fun j : Fin n => x j.succ) ha' hb'
      let t : ℚ := -rowValue (fun j : Fin n => b k j.succ) z / p
      have hp : (p : ℚ) ≠ 0 := by exact_mod_cast hk
      have ht : (p : ℚ) * t = -rowValue (fun j : Fin n => b k j.succ) z := by
        dsimp [t]
        field_simp
      have ht' : rowValue (fun j : Fin n => b k j.succ) z = -(p : ℚ) * t := by
        linarith only [ht]
      refine ⟨Fin.cons t z, ?_, ?_⟩
      · intro i
        have hi := hz i
        dsimp only [a'] at hi
        rw [rowValue_scale, rowValue_sub] at hi
        simp only [zsmul_eq_mul] at hi
        rw [rowValue_cons]
        simp only [Fin.cons_zero, Fin.cons_succ, zsmul_eq_mul]
        have hsq : 0 < (p : ℚ) ^ 2 := sq_pos_of_ne_zero hp
        apply (mul_pos_iff_of_pos_left hsq).mp
        rw [ht'] at hi
        (convert hi using 1; ring)
      · intro i
        have hi := hzb i
        dsimp only [b'] at hi
        rw [rowValue_sub] at hi
        simp only [zsmul_eq_mul] at hi
        rw [rowValue_cons]
        simp only [Fin.cons_zero, Fin.cons_succ, zsmul_eq_mul]
        apply (mul_eq_zero.mp (show (p : ℚ) *
          ((b i 0 : ℚ) * t + rowValue (fun j => b i j.succ) z) = 0 by
            rw [ht'] at hi
            linear_combination hi)).resolve_left hp
    · push Not at he
      let L := {i : I // 0 < a i 0}
      let U := {i : I // a i 0 < 0}
      let Z := {i : I // a i 0 = 0}
      let a' : Z ⊕ (L × U) -> Fin n -> ℤ := fun v j =>
        match v with
        | Sum.inl i => a i j.succ
        | Sum.inr (i, k) => (-a k 0) * a i j.succ + a i 0 * a k j.succ
      let b' : J -> Fin n -> ℤ := fun i j => b i j.succ
      have ha' (v : Z ⊕ (L × U)) : 0 < rowValue (a' v) (fun j : Fin n => x j.succ) := by
        cases v with
        | inl i =>
          have hi := ha i
          rw [rowValue_cons, i.property, zero_smul, zero_add] at hi
          exact hi
        | inr v =>
          obtain ⟨i, k⟩ := v
          have hi := smul_pos (neg_pos.mpr k.property) (ha i)
          have hk := smul_pos i.property (ha k)
          have h := add_pos hi hk
          rw [rowValue_cons, rowValue_cons] at h
          dsimp only [a']
          simp only [rowValue, add_smul, mul_smul, Finset.sum_add_distrib,
            ← Finset.smul_sum]
          dsimp only [rowValue] at h
          (convert h using 1; module)
      have hb' (i : J) : rowValue (b' i) (fun j : Fin n => x j.succ) = 0 := by
        have hi := hb i
        simpa only [rowValue_cons, he i, zero_smul, zero_add] using hi
      obtain ⟨z, hz, hzb⟩ := ih a' b' (fun j : Fin n => x j.succ) ha' hb'
      let lo : L -> ℚ := fun i => -rowValue (fun j => a i j.succ) z / a i 0
      let up : U -> ℚ := fun i => rowValue (fun j => a i j.succ) z / (-a i 0)
      have hlu (i : L) (k : U) : lo i < up k := by
        have hi := hz (Sum.inr (i, k))
        dsimp only [a'] at hi
        simp only [rowValue, add_smul, mul_smul, Finset.sum_add_distrib,
          zsmul_eq_mul, Int.cast_neg, ← Finset.mul_sum] at hi
        have hp : (0 : ℚ) < a i 0 := by exact_mod_cast i.property
        have hq : (0 : ℚ) < -(a k 0 : ℚ) := by exact_mod_cast neg_pos.mpr k.property
        dsimp only [lo, up]
        rw [div_lt_div_iff₀ hp hq]
        dsimp only [rowValue]
        simp only [zsmul_eq_mul]
        nlinarith
      obtain ⟨t, ht, th⟩ := rational_between lo up hlu
      refine ⟨Fin.cons t z, ?_, ?_⟩
      · intro i
        rw [rowValue_cons]
        simp only [Fin.cons_zero, Fin.cons_succ, zsmul_eq_mul]
        rcases lt_trichotomy (a i 0) 0 with hi | hi | hi
        · have h := th ⟨i, hi⟩
          have hp : (0 : ℚ) < -(a i 0 : ℚ) := by exact_mod_cast neg_pos.mpr hi
          dsimp only [up] at h
          rw [lt_div_iff₀ hp] at h
          linarith
        · simpa only [hi, Int.cast_zero, zero_mul, zero_add] using hz (Sum.inl ⟨i, hi⟩)
        · have h := ht ⟨i, hi⟩
          have hp : (0 : ℚ) < a i 0 := by exact_mod_cast hi
          dsimp only [lo] at h
          rw [div_lt_iff₀ hp] at h
          linarith
      · intro i
        rw [rowValue_cons]
        simpa only [Fin.cons_zero, Fin.cons_succ, he i, zero_smul, zero_add] using hzb i

private lemma rowValue_equiv {I J Γ : Type*} [Fintype I] [Fintype J] [AddCommGroup Γ]
    (e : I ≃ J) (a : J -> ℤ) (x : J -> Γ) :
    rowValue (fun i => a (e i)) (fun i => x (e i)) = rowValue a x := by
  exact e.sum_comp (fun i => a i • x i)

/-- Finite homogeneous integer inequalities and equations with an ordered-group
solution have an integer solution. Elimination gives rationals; a common denominator
and its square preserve the strict signs. -/
theorem integer_solution_of_ordered_group_solution
    {σ I J : Type} {Γ : Type*} [Fintype σ] [Finite I] [Finite J]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (A : I -> σ -> ℤ) (B : J -> σ -> ℤ) (x : σ -> Γ)
    (hA : ∀ i, 0 < ∑ j, A i j • x j)
    (hB : ∀ k, (∑ j, B k j • x j) = 0) :
    ∃ z : σ -> ℤ, (∀ i, 0 < ∑ j, A i j * z j) ∧
      (∀ k, (∑ j, B k j * z j) = 0) := by
  classical
  let e := Fintype.equivFin σ
  obtain ⟨q, hqA, hqB⟩ := rational_solution (Γ := Γ) (Fintype.card σ)
    (fun i j => A i (e.symm j)) (fun k j => B k (e.symm j)) (fun j => x (e.symm j))
    (fun i => by rw [rowValue_equiv]; exact hA i)
    (fun k => by rw [rowValue_equiv]; exact hB k)
  let r : σ -> ℚ := fun i => q (e i)
  have hrA (i : I) : 0 < rowValue (A i) r := by
    have := hqA i
    rw [← rowValue_equiv e.symm (A i) r]
    simpa only [r, e.apply_symm_apply] using this
  have hrB (k : J) : rowValue (B k) r = 0 := by
    have := hqB k
    rw [← rowValue_equiv e.symm (B k) r]
    simpa only [r, e.apply_symm_apply] using this
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) r
  choose y hy using hd
  let z : σ -> ℤ := fun i => (d : ℤ) * y i
  have hd0 : (d : ℤ) ≠ 0 := nonZeroDivisors.ne_zero d.property
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have hz (i : σ) : (z i : ℚ) = (d : ℚ) ^ 2 * r i := by
    have hi : (y i : ℚ) = (d : ℚ) * r i := by simpa using hy i
    dsimp only [z]
    rw [Int.cast_mul, hi]
    ring
  have hrow (a : σ -> ℤ) :
      ((∑ i, a i * z i : ℤ) : ℚ) = (d : ℚ) ^ 2 * rowValue a r := by
    simp only [Int.cast_sum, Int.cast_mul, hz, rowValue, zsmul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨z, ?_, ?_⟩
  · intro i
    have h : (0 : ℚ) < ((∑ j, A i j * z j : ℤ) : ℚ) := by
      rw [hrow]
      exact mul_pos (sq_pos_of_ne_zero hdq) (hrA i)
    exact_mod_cast h
  · intro k
    have h : ((∑ j, B k j * z j : ℤ) : ℚ) = 0 := by rw [hrow, hrB, mul_zero]
    exact_mod_cast h

/-- Integer coordinates can preserve the signs and zeros of finitely many integer
linear forms evaluated in an ordered abelian group. -/
theorem exists_integer_sign_model
    {ι κ : Type} {Γ : Type*} [Finite ι] [Fintype κ]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (a : ι -> κ -> ℤ) (g : κ -> Γ) :
    ∃ z : κ -> ℤ, ∀ t,
      ((0 <= ∑ i, a t i * z i) ↔ (0 <= ∑ i, a t i • g i)) ∧
      (((∑ i, a t i * z i) = 0) ↔ ((∑ i, a t i • g i) = 0)) := by
  classical
  let := Fintype.ofFinite ι
  let P := {t : ι // 0 < rowValue (a t) g}
  let N := {t : ι // rowValue (a t) g < 0}
  let Z := {t : ι // rowValue (a t) g = 0}
  let A : P ⊕ N -> κ -> ℤ := fun t i =>
    match t with
    | Sum.inl t => a t i
    | Sum.inr t => -a t i
  obtain ⟨z, hzA, hzZ⟩ := integer_solution_of_ordered_group_solution
    A (fun t : Z => a t) g (fun t => by
      cases t with
      | inl t => exact t.property
      | inr t => simpa [A, neg_smul, ← Finset.sum_neg_distrib, rowValue]
          using neg_pos.mpr t.property)
    (fun t => t.property)
  refine ⟨z, fun t => ?_⟩
  rcases lt_trichotomy (rowValue (a t) g) 0 with h | h | h
  · have hz : (∑ i, a t i * z i) < 0 := by
      have := hzA (Sum.inr ⟨t, h⟩)
      simpa [A, neg_mul, Finset.sum_neg_distrib] using this
    exact ⟨iff_of_false (not_le.mpr hz) (not_le.mpr h),
      iff_of_false (ne_of_lt hz) (ne_of_lt h)⟩
  · have hz := hzZ ⟨t, h⟩
    exact ⟨iff_of_true (le_of_eq hz.symm) (le_of_eq h.symm), iff_of_true hz h⟩
  · have hz := hzA (Sum.inl ⟨t, h⟩)
    exact ⟨iff_of_true (le_of_lt hz) (le_of_lt h),
      iff_of_false (ne_of_gt hz) (ne_of_gt h)⟩

end Projective.ToricChart

