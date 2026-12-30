/-
Copyright (c) 2026 Edgar Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edgar Costa
-/
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import PoleReduction.Arithmetic.FrobeniusProductPrecision

/-!
# Normalized precision for Frobenius coefficients

The squared Weil bound determines the number of digits needed to recover a coefficient.
Each Frobenius factor contributes the sum of the smallest `i` column weights in degree `i`.
-/

namespace Section9.Budget

open Projective.FrobeniusPrecision

/-- For prime `p` and `i <= b`, the least `N` with `p ^ N` above twice the Weil bound. -/
def weilDigits (p a b weight i : Nat) : Nat :=
  Nat.log (p ^ 2) (4 * (b.choose i) ^ 2 * p ^ (a * weight * i)) + 1

/-- The sum of the first `i` column weights. -/
def hodgeSum {b : Nat} (h : Fin b -> Nat) (i : Nat) : Nat :=
  (Finset.univ.filter (fun j : Fin b => j.val < i)).sum h

/-- The recovery precision after accounting for the column weights of all factors. -/
def normalizedDigits {b : Nat} (p a weight : Nat) (h : Fin b -> Nat) (i : Nat) : Nat :=
  weilDigits p a b weight i - a * hodgeSum h i

private theorem hodgeSum_zero {b : Nat} (h : Fin b → Nat) : hodgeSum h 0 = 0 := by
  simp [hodgeSum]

private theorem hodgeSum_succ {i b : Nat} (h : Fin b → Nat) (hi : i < b) :
    hodgeSum h (i + 1) = hodgeSum h i + h ⟨i, hi⟩ := by
  unfold hodgeSum
  have heq : Finset.univ.filter (fun j : Fin b => j.val < i + 1) =
      insert ⟨i, hi⟩ (Finset.univ.filter (fun j : Fin b => j.val < i)) := by
    ext j
    simp [Fin.ext_iff]
    omega
  rw [heq, Finset.sum_insert (by simp), add_comm]

private theorem hodgeSum_complement {b weight : Nat} {h : Fin b → Nat}
    (hsym : ∀ j, h j + h j.rev = weight) {i : Nat} (hi : i ≤ b) :
    hodgeSum h (b - i) + weight * i = hodgeSum h b + hodgeSum h i := by
  induction i with
  | zero => simp [hodgeSum_zero]
  | succ i ih =>
    have hit : i < b := hi
    have hbt : b - (i + 1) < b := by omega
    have hrev : (⟨i, hit⟩ : Fin b).rev = ⟨b - (i + 1), hbt⟩ := by
      ext
      simp [Fin.rev]
    have hp := hsym ⟨i, hit⟩
    rw [hrev] at hp
    have hs := hodgeSum_succ h hbt
    rw [show b - (i + 1) + 1 = b - i by omega] at hs
    rw [hodgeSum_succ h hit, Nat.mul_succ]
    have := ih hit.le
    omega

private theorem log_mul_base_pow {q n : Nat} (hq : 1 < q) (hn : n ≠ 0) (k : Nat) :
    Nat.log q (n * q ^ k) = Nat.log q n + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, Nat.log_mul_base hq (by positivity), ih]
    omega

private theorem normalizedDigits_reflect {p a b weight : Nat} (hp : p.Prime)
    (h : Fin b → Nat) (hsym : ∀ j, h j + h j.rev = weight) {i : Nat} (hi : i ≤ b) :
    normalizedDigits p a weight h (b - i) = normalizedDigits p a weight h i := by
  have htotal := hodgeSum_complement hsym (Nat.le_refl b)
  simp only [Nat.sub_self, hodgeSum_zero, Nat.zero_add] at htotal
  have hcomp := hodgeSum_complement hsym hi
  have hw := congrArg (weight * ·) (Nat.sub_add_cancel hi)
  rw [Nat.mul_add] at hw
  have hbal : weight * (b - i) + 2 * hodgeSum h i =
      weight * i + 2 * hodgeSum h (b - i) := by omega
  have hexp := congrArg (a * ·) hbal
  let C := 4 * (b.choose i) ^ 2
  have hp0 := hp.pos
  have hC : 0 < C := by
    dsimp [C]
    have := Nat.choose_pos hi
    positivity
  have hq := one_lt_pow₀ hp.one_lt (by decide : (2 : Nat) ≠ 0)
  have hd : C * p ^ (a * weight * (b - i)) * (p ^ 2) ^ (a * hodgeSum h i) =
      C * p ^ (a * weight * i) * (p ^ 2) ^ (a * hodgeSum h (b - i)) := by
    simp only [← pow_mul, mul_assoc, ← pow_add]
    congr 2
    simpa only [mul_add, mul_assoc, mul_left_comm, mul_comm] using hexp
  have heq := congrArg (Nat.log (p ^ 2)) hd
  rw [log_mul_base_pow hq (by positivity), log_mul_base_pow hq (by positivity)] at heq
  unfold normalizedDigits weilDigits
  rw [Nat.choose_symm hi]
  dsimp [C] at heq
  omega

/-- Hodge symmetry gives equal normalized budgets for the low half and for all degrees. -/
theorem normalized_budget_comparison {p a b weight : Nat}
    (hp : p.Prime) (ha : 0 < a) (hb : 2 <= b)
    (h : Fin b -> Nat) (hsort : Monotone h)
    (hsym : forall j, h j + h j.rev = weight) :
    let d := normalizedDigits p a weight h
    (forall i, 1 <= i -> i < b -> d (b - i) = d i) /\
      d b = (if p = 2 then 2 else 1) /\
      (Finset.Icc 1 b).sup d = (Finset.Icc 1 (b / 2)).sup d := by
  intro d
  have href {i} (hi : i ≤ b) : d (b - i) = d i := normalizedDigits_reflect hp h hsym hi
  have hdet : d b = Nat.log (p ^ 2) 4 + 1 := by
    simpa [d, normalizedDigits, weilDigits, hodgeSum_zero] using href (Nat.zero_le b)
  refine ⟨fun i _ hi => href hi.le, ?_, le_antisymm ?_ ?_⟩
  · rw [hdet]
    split_ifs with htwo
    · subst p
      decide
    · have ht : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm htwo)
      rw [Nat.log_of_lt (show 4 < p ^ 2 by nlinarith)]
  · let j : Fin b := ⟨0, by omega⟩
    have hmin : h j ≤ h j.rev := hsort (show j ≤ j.rev from Nat.zero_le _)
    have hpair := hsym j
    have hweight : 2 * (a * h j) ≤ a * weight := by
      rw [mul_left_comm]
      exact (mul_le_mul_iff_right₀ ha).mpr (by omega)
    have hp0 := hp.pos
    have hq := one_lt_pow₀ hp.one_lt (by decide : (2 : Nat) ≠ 0)
    have hbound : 4 * (p ^ 2) ^ (a * h j) ≤ 4 * b ^ 2 * p ^ (a * weight) := by
      rw [← pow_mul]
      exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_right hp0 hweight)
    have hlog := Nat.log_mono_right (b := p ^ 2) hbound
    rw [log_mul_base_pow hq (by decide)] at hlog
    have hfirst : d b ≤ d 1 := by
      rw [hdet]
      simp only [d, normalizedDigits, weilDigits, Nat.choose_one_right, mul_one,
        hodgeSum_succ h (show 0 < b by omega), hodgeSum_zero, zero_add]
      dsimp [j] at hlog
      omega
    apply Finset.sup_le
    intro i hi
    obtain ⟨hi1, hib⟩ := Finset.mem_Icc.mp hi
    by_cases hlow : i ≤ b / 2
    · exact Finset.le_sup (f := d) (Finset.mem_Icc.mpr ⟨hi1, hlow⟩)
    · by_cases he : i = b
      · subst i
        exact hfirst.trans (Finset.le_sup (f := d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      · change d i ≤ _
        rw [← href hib]
        exact Finset.le_sup (f := d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · exact Finset.sup_mono (Finset.Icc_subset_Icc_right (by omega))

private theorem hodgeSum_eq_sum {b i : Nat} (h : Fin b → Nat) (hi : i ≤ b) :
    hodgeSum h i = ∑ j : Fin i, h (j.castLE hi) := by
  induction i with
  | zero => simp [hodgeSum_zero]
  | succ i ih =>
    rw [hodgeSum_succ h hi, Fin.sum_univ_castSucc, ih (by omega)]
    rfl

private theorem hodgeSum_le_minor {b i : Nat} {h : Fin b → Nat} (hsort : Monotone h)
    (hi : i ≤ b) (e : Fin i ↪o Fin b) :
    hodgeSum h i ≤ ∑ j, h (e j) := by
  rw [hodgeSum_eq_sum h hi]
  apply Finset.sum_le_sum
  intro j hj
  clear hj
  apply hsort
  change j.val ≤ (e j).val
  cases i with
  | zero => exact j.elim0
  | succ n =>
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.lt_of_le_of_lt ih (e.strictMono Fin.castSucc_lt_succ)

section Minors

open Set.powersetCard

variable {R : Type*} [CommRing R] {b : Nat}

private noncomputable def minors (i : Nat) (A : Matrix (Fin b) (Fin b) R) :
    Matrix (Set.powersetCard (Fin b) i) (Set.powersetCard (Fin b) i) R :=
  let B := (Pi.basisFun R (Fin b)).exteriorPower i
  LinearMap.toMatrix B B (exteriorPower.map i (Matrix.toLin' A))

private theorem minors_apply (i : Nat) (A : Matrix (Fin b) (Fin b) R)
    (s t : Set.powersetCard (Fin b) i) :
    minors i A s t = (A.submatrix (ofFinEmbEquiv.symm s) (ofFinEmbEquiv.symm t)).det := by
  rw [minors, LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply,
    exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
  congr 1
  ext j k
  simp [Module.Basis.coord_apply, Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.col_apply]

private theorem minors_product (i : Nat) (sigma : R →+* R) (A : Matrix (Fin b) (Fin b) R)
    (a : Nat) : minors i (frobeniusProduct sigma A a) = frobeniusProduct sigma (minors i A) a := by
  induction a with
  | zero => simp only [frobeniusProduct, minors, Matrix.toLin'_one, exteriorPower.map_id,
      LinearMap.toMatrix_id]
  | succ a ih =>
    rw [frobeniusProduct, frobeniusProduct]
    have hmul (B C : Matrix (Fin b) (Fin b) R) : minors i (B * C) = minors i B * minors i C := by
      simp only [minors, Matrix.toLin'_mul, exteriorPower.map_comp]
      exact LinearMap.toMatrix_comp _ _ _ _ _
    rw [hmul, ← ih]
    congr 1
    ext s t
    simp only [minors_apply, RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.map_det]
    rfl

private theorem minors_divisible (p : R) {h : Fin b → Nat} (hsort : Monotone h)
    {F : Matrix (Fin b) (Fin b) R} {i : Nat} (hi : i ≤ b) (hF : ColumnDivisible p h F) :
    ColumnDivisible p (fun _ => hodgeSum h i) (minors i F) := by
  intro s t
  let e := ofFinEmbEquiv.symm t
  rw [minors_apply]
  refine (pow_dvd_pow p (hodgeSum_le_minor hsort hi e)).trans ?_
  let U : Matrix (Fin i) (Fin i) R := fun k j =>
    Classical.choose (hF (ofFinEmbEquiv.symm s k) (e j))
  have heq : F.submatrix (ofFinEmbEquiv.symm s) e =
      Matrix.of (fun k j => p ^ h (e j) * U k j) := by
    ext k j
    exact Classical.choose_spec (hF _ _)
  change _ ∣ (F.submatrix _ e).det
  rw [heq, Matrix.det_mul_row, Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _

private theorem minors_congruent (p : R) {h : Fin b → Nat} (hsort : Monotone h)
    {F G : Matrix (Fin b) (Fin b) R} {r i : Nat} (hi : i ≤ b) (hF : ColumnDivisible p h F)
    (hG : ColumnCongruent p (fun j => h j + r) F G) :
    ColumnCongruent p (fun _ => hodgeSum h i + r) (minors i F) (minors i G) := by
  intro s t
  rw [minors_apply, minors_apply]
  let e := ofFinEmbEquiv.symm t
  apply det_congr_weighted (w := fun j => h (e j)) (c := fun j => h (e j) + r)
    (fun k j => hF _ _) (fun j => Nat.le_add_right _ _) (fun k j => hG _ _)
  intro j
  have := hodgeSum_le_minor hsort hi e
  dsimp only
  omega

/-- Each Frobenius factor supplies the sum of the smallest `i` weights to coefficient `i`. -/
theorem normalized_product_precision {R : Type*} [CommRing R] {b : Nat}
    (p : Nat) (sigma : RingHom R R) (h : Fin b -> Nat) (hsort : Monotone h)
    (F G : Matrix (Fin b) (Fin b) R) (a r i : Nat) (ha : 0 < a) (hi : i <= b)
    (hF : ColumnDivisible (p : R) h F)
    (hG : ColumnCongruent (p : R) (fun j => h j + r) F G) :
    Dvd.dvd ((p : R) ^ (a * hodgeSum h i + r))
      ((frobeniusProduct sigma F a).charpolyRev.coeff i -
        (frobeniusProduct sigma G a).charpolyRev.coeff i) := by
  classical
  nontriviality R
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hm := frobeniusProduct_uniform_weighted_precision sigma (map_natCast _ _)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => Nat.le_add_right _ _)
    (minors_divisible (p : R) hsort hi hF) (minors_congruent (p : R) hsort hi hF hG) k
  rw [← minors_product, ← minors_product] at hm
  have hcoeff (A : Matrix (Fin b) (Fin b) R) :
      A.charpolyRev.coeff i = A.charpoly.coeff (Fintype.card (Fin b) - i) := by
    simp [← A.reverse_charpoly, Polynomial.coeff_reverse, A.charpoly_natDegree_eq_dim, hi]
  rw [hcoeff, hcoeff, Matrix.charpoly_coeff_eq_sum_minors _ i (by simpa using hi),
    Matrix.charpoly_coeff_eq_sum_minors _ i (by simpa using hi), ← mul_sub,
    ← Finset.sum_sub_distrib]
  apply dvd_mul_of_dvd_right
  apply Finset.dvd_sum
  intro s hs
  have hcard := (Finset.mem_powersetCard.mp hs).2
  let t : Set.powersetCard (Fin b) i := ⟨s, hcard⟩
  have hminor := hm t t
  rw [minors_apply, minors_apply] at hminor
  let e := (s.orderIsoOfFin hcard).toEquiv
  have hdet (A : Matrix (Fin b) (Fin b) R) :
      (A.submatrix (ofFinEmbEquiv.symm t) (ofFinEmbEquiv.symm t)).det =
      (A.submatrix (Subtype.val : s → Fin b) Subtype.val).det :=
    Matrix.det_submatrix_equiv_self e (A.submatrix Subtype.val Subtype.val)
  simpa only [hdet, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hminor

end Minors

end Section9.Budget
