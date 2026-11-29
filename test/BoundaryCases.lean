import PoleReduction.Arithmetic.PoleExponentFactorial

/-! # Boundary cases `n = 1` and `m = 1`, and the quartic example from the README -/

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
