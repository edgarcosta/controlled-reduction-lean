import PoleReduction.DifferentialForms.ControlledRemark116
import PoleReduction.Arithmetic
import PoleReduction.DifferentialForms.FrobeniusColumnPrecision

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

open Projective.FrobeniusColumn
open scoped BigOperators

/-- An exact clearing exponent can admit a cutoff rejected by the pole-exponent bound. -/
example {x : ℤ} {omega : ℕ → ℤ}
    (hexp : Expansion (fun _ => (⊤ : Submodule ℤ ℤ)) ⊤ 5 2 x omega) (u v : ℕ → ℤ)
    (hregroup : (∑ i ∈ Finset.range 1, u i) = ∑ i ∈ Finset.range 1, omega i)
    (herr : ∀ i, i < 1 → u i - v i ∈ powerLattice (⊤ : Submodule ℤ ℤ) 5 2) :
    (¬1 ≤ frobeniusGap 5 3 (2 + 1)) ∧
      x - ∑ i ∈ Finset.range 1, v i ∈ powerLattice (⊤ : Submodule ℤ ℤ) 5 1 := by
  constructor
  · decide
  · exact coefficient_truncation_of_tail (by decide) (by decide) (fun _ => 0)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => Submodule.mem_top)
      hexp (by intro i hi; omega) u v hregroup herr

open Projective.DifferentialForms Projective.DifferentialForms.Remark116 MvPolynomial

example (R : Type*) [CommRing R] (g : Polynomial R 1) :
    (monomial (controlledShift Finset.univ) (1 : R) ∣
        monomial (Finsupp.single 0 2) 1 * g ↔
        monomial (controlledShift ({1, 2} : Finset (Vars 1))) (1 : R) ∣ g) := by
  have hm : missing (Finset.univ : Finset (Vars 1)) (Finsupp.single 0 2) = {1, 2} := by
    ext i
    fin_cases i <;> simp [missing]
  simpa [hm] using polynomial_domain_iff R 1 Finset.univ (Finsupp.single 0 2) g

example (u : Exponent 1) :
    (∀ i ∈ missing Finset.univ (Finsupp.single 0 2 : Exponent 1), u i = 0) ↔
      u 1 = 0 ∧ u 2 = 0 := by
  have hm : missing (Finset.univ : Finset (Vars 1)) (Finsupp.single 0 2) = {1, 2} := by
    ext i
    fin_cases i <;> simp [missing]
  simp [hm]

example (R : Type*) [CommRing R]
    (g : Numerators R 0 1 Finset.univ (Finsupp.single 0 1)) : g = 0 :=
  linear_degree_domain_zero R 0 Finset.univ (Finsupp.single 0 1)
    (Finsupp.degree_single _ _) (by decide) g

example (p : Nat) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    (hmac : MacaulayCutoff k) (f : Polynomial (WittVector p k) 1)
    (hf : f.IsHomogeneous 2)
    (hT : IsControlledSmooth (map (WittVector.constantCoeff : WittVector p k →+* k) f)
      Finset.univ) : Nonempty (ControlledSplitting f 2 Finset.univ 1) := by
  simpa using witt_exact_controlledSplitting p k 1 2 hmac f hf (by decide) Finset.univ hT

example (R : Type*) [CommRing R] (f : Polynomial R 1)
    (s : ControlledSplitting f 2 Finset.univ 1)
    (q : SeedMap R 1 2 1 Finset.univ (Finsupp.single 0 2))
    (c : Vars 1 → R) (h1 : c 1 = 0) (h2 : c 2 = 0)
    (g : Numerators R 1 2 Finset.univ (Finsupp.single 0 2)) :
    monomial (controlledShift ({1, 2} : Finset (Vars 1))) (1 : R) ∣ rawMatrix s q c g := by
  have hm : missing (Finset.univ : Finset (Vars 1)) (Finsupp.single 0 2) = {1, 2} := by
    ext i
    fin_cases i <;> simp [missing]
  have hmem := rawMatrix_mem s q (by simp [baseDegree]) c (by simpa [hm] using And.intro h1 h2) g
  simpa [hm] using domain_dvd (⟨rawMatrix s q c g, hmem⟩ :
    Numerators R 1 2 Finset.univ (Finsupp.single 0 2))

section Remark116Boundary

universe uRemark
variable (p : Nat) [Fact p.Prime] (k S : Type uRemark) [Field k] [CharP k p] [PerfectRing k p]
  [CommRing S] [Algebra (WittVector p k) S]
local notation "W" => WittVector p k

example (hmac : MacaulayCutoff k) (f : Polynomial W 1) (hf : f.IsHomogeneous 2)
    (hT : IsControlledSmooth (map (WittVector.constantCoeff : W →+* k) f) Finset.univ) :
    ∃ (A : Module.End W (Numerators W 1 2 Finset.univ (Finsupp.single 0 2)))
      (B : Vars 1 → Module.End W (Numerators W 1 2 Finset.univ (Finsupp.single 0 2))),
      ∀ u : Exponent 1, u 1 = 0 → u 2 = 0 → ∀ m : Nat,
      u.degree + 4 = (m + 1) * 2 →
      ∀ (g : Numerators W 1 2 Finset.univ (Finsupp.single 0 2))
        (b : complementNumeratorSpace W 1 2 (m + 1)),
      b.val * monomial (controlledShift Finset.univ) 1 =
        monomial (u + Finsupp.single 0 2) 1 * g.val →
      ∃ b' : complementNumeratorSpace W 1 2 m,
        b'.val * monomial (controlledShift Finset.univ) 1 =
          monomial u 1 * (A g + ∑ i, (u i : W) • B i g).val ∧
        m • complementNumeratorClass W S f hf (by decide) (m + 1) b =
          complementNumeratorClass W S f hf (by decide) m b' := by
  obtain ⟨A, B, h⟩ := witt_remark116 p k S 1 2 hmac f hf (by decide) Finset.univ hT
    (Finsupp.single 0 2) (Finsupp.degree_single _ _) (by decide)
  refine ⟨A, B, ?_⟩
  intro u h1 h2 m hm g b hb
  apply h u ?_ m ?_ g b hb
  · intro i hi
    fin_cases i <;> simp_all [missing]
  · simpa [baseDegree, Nat.add_assoc] using hm

end Remark116Boundary
