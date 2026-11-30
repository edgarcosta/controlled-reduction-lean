import PoleReduction.Toric.FanConstruction.WeightDescent
import PoleReduction.Arithmetic
import PoleReduction.Toric.FanConstruction.Basic

/-! # Boundary cases, the quartic example, and Frobenius precision -/

open Projective

example (p m : Nat) : poleExponent p 1 m = 0 :=
  poleExponent_eq_zero_of_dim_le_one (by omega)

example (p n : Nat) : poleExponent p n 1 = 0 := by
  simp [poleExponent]

example {p n : Nat} (hp : p.Prime) (hn : 1 <= n) (hnp : n < p) :
    And (poleExponent p n (n * p + 1) = n - 1)
      (padicValNat p (Nat.factorial (n * p)) = n) :=
  poleExponent_first_improvement hp hn hnp

example : And (poleExponent 5 3 16 = 2)
    (padicValNat 5 (Nat.factorial 15) = 3) := by
  simpa using poleExponent_first_improvement (p := 5) (n := 3)
    (by decide) (by decide) (by decide)

example {t : ℕ} (ht : 1 ≤ t) :
    poleExponent 5 3 (5 * t) = min 2 (t - 1) + poleExponent 5 3 t := by
  simpa using poleExponent_prime_mul (p := 5) (n := 3) (by decide) ht

example {t : ℕ} (ht : 1 ≤ t) : poleExponent 5 3 (5 * t) ≤ t - 1 :=
  poleExponent_prime_mul_le (by decide) (by decide) ht

example : frobeniusGap 5 3 3 = 0 ∧ frobeniusGap 5 3 4 = 1 := by decide

example : frobeniusGap 5 3 5 = frobeniusGap 5 3 6 ∧
    frobeniusGap 5 3 7 = frobeniusGap 5 3 6 + 1 := by decide

example {s t : ℕ} (hst : s ≤ t) : frobeniusGap 5 3 s ≤ frobeniusGap 5 3 t :=
  frobeniusGap_monotone (by decide) (by decide) hst

example {r t : ℕ} (ht : 5 ^ r ≤ t) : r ≤ frobeniusGap 5 3 t :=
  frobeniusGap_ge_of_pow_le (by decide) (by decide) ht

example (p t : ℕ) : frobeniusGap p 0 t = t - 1 := by
  rw [frobeniusGap, poleExponent_eq_zero_of_dim_le_one (by omega), Nat.sub_zero]

example {i : ℕ} (hi : 6 ≤ i) : 5 ≤ 3 - 1 + i - poleExponent 5 3 (5 * (3 + i)) := by
  exact frobenius_precision_tail (p := 5) (n := 3) (m := 3) (k := 6)
    (by decide) (by decide) (by decide) (by decide) i hi

open Projective.FrobeniusPrecision

example (A : Matrix (Fin 2) (Fin 2) ℤ) : frobeniusProduct (RingHom.id ℤ) A 0 = 1 := rfl

example (A : Matrix (Fin 2) (Fin 2) ℤ) : frobeniusProduct (RingHom.id ℤ) A 1 = A :=
  frobeniusProduct_one _ _

example {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (h : ∀ i j, (125 : ℤ) ∣ A i j - B i j) :
    ColumnCongruent (5 : ℤ) (fun _ => 3)
      (frobeniusProduct (RingHom.id ℤ) A 7) (frobeniusProduct (RingHom.id ℤ) B 7) := by
  apply frobeniusProduct_uniform_precision (RingHom.id ℤ) rfl
    (c := fun _ => 3) (fun _ => le_rfl)
  simpa [ColumnCongruent] using h

example : ColumnCongruent (3 : ℤ) (fun _ => 4)
    (frobeniusProduct (RingHom.id ℤ) (Matrix.diagonal (fun _ : Fin 2 => (3 : ℤ))) 3)
    (frobeniusProduct (RingHom.id ℤ) (Matrix.diagonal (fun _ : Fin 2 => (12 : ℤ))) 3) := by
  simpa using frobeniusProduct_uniform_weighted_precision (p := (3 : ℤ))
    (w := fun _ : Fin 2 => 1) (c := fun _ => 2) (d := 1) (e := 2)
    (A := Matrix.diagonal (fun _ => (3 : ℤ)))
    (B := Matrix.diagonal (fun _ => (12 : ℤ))) (RingHom.id ℤ) rfl
    (by decide) (by decide) (by decide)
    (by intro i j; by_cases hij : i = j <;> norm_num [Matrix.diagonal_apply, hij])
    (by intro i j; by_cases hij : i = j <;> norm_num [Matrix.diagonal_apply, hij]) 2

example : (2 : ℤ) ^ 4 ∣
    (Matrix.diagonal (fun _ : Fin 2 => (2 : ℤ))).charpolyRev.coeff 2 -
      (Matrix.diagonal (fun _ : Fin 2 => (10 : ℤ))).charpolyRev.coeff 2 := by
  simpa using charpolyRev_coeff_congr_uniform_weight (p := (2 : ℤ)) (d := 1) (c := 3)
    (A := Matrix.diagonal (fun _ : Fin 2 => (2 : ℤ)))
    (B := Matrix.diagonal (fun _ : Fin 2 => (10 : ℤ)))
    (by intro i j; by_cases hij : i = j <;> norm_num [Matrix.diagonal_apply, hij])
    (by decide)
    (by intro i j; by_cases hij : i = j <;> norm_num [Matrix.diagonal_apply, hij]) 1

example : (2 : ℤ) ^ 6 ∣
    (Matrix.diagonal (fun j : Fin 2 => if j = 0 then (2 : ℤ) else 4)).charpolyRev.coeff 2 -
      (Matrix.diagonal (fun j : Fin 2 => if j = 0 then (18 : ℤ) else 4)).charpolyRev.coeff 2 := by
  apply charpolyRev_coeff_congr_weighted
    (w := fun j : Fin 2 => if j = 0 then 1 else 2)
    (c := fun j : Fin 2 => if j = 0 then 4 else 5)
    (by
      intro i j
      by_cases hij : i = j
      · subst j
        by_cases hi : i = 0 <;> norm_num [Matrix.diagonal_apply, hi]
      · norm_num [Matrix.diagonal_apply, hij])
    (by intro j; by_cases hj : j = 0 <;> norm_num [hj])
    (by
      intro i j
      by_cases hij : i = j
      · subst j
        by_cases hi : i = 0 <;> norm_num [Matrix.diagonal_apply, hi]
      · norm_num [Matrix.diagonal_apply, hij])
  decide

example {x y : ℤ} (hx : |x| ≤ 12) (hy : |y| ≤ 12)
    (hxy : (5 : ℤ) ^ 2 ∣ x - y) : x = y :=
  int_eq_of_pow_dvd_sub_of_abs_le 5 2 hx hy (by decide) hxy

example : |(2 : ℤ)| ≤ 2 ∧ |(-2 : ℤ)| ≤ 2 ∧
    (4 : ℤ) ∣ 2 - (-2) ∧ (2 : ℤ) ≠ -2 := by decide

open Projective.ToricChart.FanConstruction

example : Nonempty (Fan (Fin 0)) := orthants_exist (Fin 0)

example : (orthantFan (Fin 0)).cones.card = 1 := by
  classical
  simp [orthantFan, Finset.univ_unique]

example (w : Fin 0 -> Int) :
    exists b, Membership.mem (orthantFan (Fin 0)).cones b /\ InCone b w :=
  (orthantFan (Fin 0)).complete w

example :
    (width (Function.update (![2, 2, -2, -2] : Fin 4 -> Int) 0 0) =
      width (![2, 2, -2, -2] : Fin 4 -> Int) /\
    width (Function.update (![2, 2, -2, -2] : Fin 4 -> Int) 2 0) =
      width (![2, 2, -2, -2] : Fin 4 -> Int)) /\
    (score (Function.update (![2, 2, -2, -2] : Fin 4 -> Int) 0 0) <
      score (![2, 2, -2, -2] : Fin 4 -> Int) /\
    score (Function.update (![2, 2, -2, -2] : Fin 4 -> Int) 2 0) <
      score (![2, 2, -2, -2] : Fin 4 -> Int)) := by
  refine And.intro (by decide) ?_
  apply score_decreases (Fin 4) _ 0 2
  all_goals decide
