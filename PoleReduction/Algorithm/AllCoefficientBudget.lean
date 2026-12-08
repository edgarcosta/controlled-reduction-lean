import PoleReduction.Arithmetic.FrobeniusProductPrecision
import PoleReduction.Algorithm.ComputedGriffithsBasis
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Coefficient moduli and uniform relative precision

The integer Weil bound rounds the half-integral exponent upward.
A bounded search supplies each modulus. Their finite maximum suffices for the
weighted determinant inequalities because the column weights are nonnegative.
-/

namespace Projective.VerifiedAlgorithm

open scoped BigOperators

/-- An integer upper bound for a coefficient of a rank `k` pure weight `N - 1` polynomial. -/
def coefficientBound (N k q i : Nat) : Nat :=
  k.choose i * q ^ (((N - 1) * i + 1) / 2)

@[simp] theorem coefficientBound_zero (N k q : Nat) : coefficientBound N k q 0 = 1 := by
  simp [coefficientBound]

theorem coefficientBound_eq_ceil (N k q i : Nat) :
    coefficientBound N k q i =
      k.choose i * q ^ ⌈((((N - 1) * i : Nat) : Real) / 2)⌉₊ := by
  have hceil (t : Nat) : ⌈((t : Real) / 2)⌉₊ = (t + 1) / 2 := by
    apply le_antisymm
    · apply Nat.ceil_le.mpr
      have ht : t ≤ 2 * ((t + 1) / 2) := by omega
      have ht' : (t : Real) ≤ 2 * (((t + 1) / 2 : Nat) : Real) := by exact_mod_cast ht
      linarith
    · have ht := Nat.le_ceil ((t : Real) / 2)
      have ht' : t ≤ 2 * ⌈((t : Real) / 2)⌉₊ := by
        exact_mod_cast (show (t : Real) ≤ 2 * (⌈((t : Real) / 2)⌉₊ : Real) by linarith)
      omega
  simp only [coefficientBound, hceil]

/-- Rounding the exponent also bounds the odd-weight coefficients. -/
theorem coefficientBound_of_weil {N k q i : Nat} {z : Int} (hq : 1 ≤ q)
    (hweil : |(z : Real)| ≤ (k.choose i : Real) *
      (q : Real) ^ ((((N - 1) * i : Nat) : Real) / 2)) :
    |z| ≤ (coefficientBound N k q i : Int) := by
  rw [coefficientBound_eq_ceil]
  have hp := Real.rpow_le_rpow_of_exponent_le (x := (q : Real))
    (by exact_mod_cast hq) (Nat.le_ceil ((((N - 1) * i : Nat) : Real) / 2))
  have hz := hweil.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
  rw [Real.rpow_natCast] at hz
  exact_mod_cast hz

/-- Search the interval `1, ..., 2 * c + 1` in order; zero records failure. -/
def coefficientPrecision (p c : Nat) : Nat :=
  ((List.range' 1 (2 * c + 1)).find? (fun nu => decide (2 * c < p ^ nu))).getD 0

theorem coefficientPrecision_search {p c : Nat} (hp : 2 ≤ p) :
    (List.range' 1 (2 * c + 1)).find? (fun nu => decide (2 * c < p ^ nu)) =
      some (coefficientPrecision p c) := by
  have hlast : 2 * c < p ^ (2 * c + 1) :=
    (Nat.lt_succ_self _).trans (Nat.lt_pow_self (by omega))
  cases h : (List.range' 1 (2 * c + 1)).find?
      (fun nu => decide (2 * c < p ^ nu)) with
  | none =>
    have hh := List.find?_eq_none.mp h (2 * c + 1) (by simp)
    simp [hlast] at hh
  | some nu => simp [coefficientPrecision, h]

theorem coefficientPrecision_valid {p c : Nat} (hp : 2 ≤ p) :
    1 ≤ coefficientPrecision p c ∧ coefficientPrecision p c ≤ 2 * c + 1 ∧
      2 * c < p ^ coefficientPrecision p c := by
  have hs := coefficientPrecision_search (c := c) hp
  have hm := List.mem_of_find?_eq_some hs
  have hv := List.find?_some hs
  simp only [List.mem_range'_1] at hm
  exact ⟨hm.1, by omega, by simpa using hv⟩

theorem coefficientPrecision_minimal {p c nu : Nat} (hp : 2 ≤ p)
    (hnu : 1 ≤ nu) (hlt : nu < coefficientPrecision p c) : p ^ nu ≤ 2 * c := by
  obtain ⟨_, j, hj, heq, hbefore⟩ :=
    List.find?_eq_some_iff_getElem.mp (coefficientPrecision_search (c := c) hp)
  simp only [List.length_range', List.getElem_range', Nat.one_mul] at hj heq hbefore
  have hindex : nu - 1 < j := by omega
  have h := hbefore (nu - 1) hindex
  have hn : 1 + (nu - 1) = nu := by omega
  simpa [hn] using h

/-- Maximum over the requested degrees, with value zero for an empty request. -/
def uniformCoefficientPrecision (p : Nat) (bound : Nat → Nat) (degrees : Finset Nat) : Nat :=
  degrees.sup (fun i => coefficientPrecision p (bound i))

@[simp] theorem uniformCoefficientPrecision_empty (p : Nat) (bound : Nat → Nat) :
    uniformCoefficientPrecision p bound ∅ = 0 := by
  simp [uniformCoefficientPrecision]

theorem coefficientPrecision_le_uniform {p : Nat} {bound : Nat → Nat}
    {degrees : Finset Nat} {i : Nat} (hi : i ∈ degrees) :
    coefficientPrecision p (bound i) ≤ uniformCoefficientPrecision p bound degrees := by
  exact Finset.le_sup (f := fun i => coefficientPrecision p (bound i)) hi

/-- The constant coefficient is exact, so the budget requests degrees `1, ..., k`. -/
def allCoefficientBudget (N k q p : Nat) : Nat :=
  uniformCoefficientPrecision p (coefficientBound N k q) (Finset.Icc 1 k)

@[simp] theorem allCoefficientBudget_rank_zero (N q p : Nat) :
    allCoefficientBudget N 0 q p = 0 := by
  simp [allCoefficientBudget, uniformCoefficientPrecision]

/-- Natural-valued weights give the same sufficient budget for every extension degree. -/
theorem uniformCoefficientPrecision_weighted {ι : Type*}
    (p : Nat) (bound : Nat → Nat) (degrees : Finset Nat) (w : ι → Nat) :
    (∀ j, uniformCoefficientPrecision p bound degrees ≤
      w j + uniformCoefficientPrecision p bound degrees) ∧
    ∀ a : Nat, 1 ≤ a → ∀ i ∈ degrees, ∀ s : Finset ι, ∀ _j : s,
      coefficientPrecision p (bound i) ≤ (∑ l : s, w l.val) +
        (if a = 1 then uniformCoefficientPrecision p bound degrees
         else min (uniformCoefficientPrecision p bound degrees)
           (uniformCoefficientPrecision p bound degrees)) := by
  constructor
  · intro j; omega
  · intro a _ i hi s _
    simpa only [min_self, ite_self] using
      (coefficientPrecision_le_uniform hi).trans (Nat.le_add_left _ _)

/-- The finite budget controls the actual reciprocal characteristic polynomial after twisting. -/
theorem uniformCoefficientPrecision_coeff_congr {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing R] (p : Nat) (bound : Nat → Nat) (degrees : Finset Nat)
    (w : ι → Nat) (σ : R →+* R) (hσ : σ (p : R) = (p : R))
    {A B : Matrix ι ι R}
    (hA : FrobeniusPrecision.ColumnDivisible (p : R) w A)
    (hAB : FrobeniusPrecision.ColumnCongruent (p : R)
      (fun j => w j + uniformCoefficientPrecision p bound degrees) A B)
    {a : Nat} (ha : 1 ≤ a) {i : Nat} (hi : i ∈ degrees) :
    (p : R) ^ coefficientPrecision p (bound i) ∣
      (FrobeniusPrecision.frobeniusProduct σ A a).charpolyRev.coeff i -
        (FrobeniusPrecision.frobeniusProduct σ B a).charpolyRev.coeff i := by
  obtain ⟨hcol, hsub⟩ := uniformCoefficientPrecision_weighted p bound degrees w
  by_cases ha1 : a = 1
  · subst a
    rw [FrobeniusPrecision.frobeniusProduct_one, FrobeniusPrecision.frobeniusProduct_one]
    apply FrobeniusPrecision.charpolyRev_coeff_congr_weighted hA
      (fun j => Nat.le_add_right (w j) _) hAB
    intro s _ j
    have h := hsub 1 (by omega) i hi s j
    simp only [ite_true] at h
    omega
  · have ha2 : 2 ≤ a := by omega
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha2
    have h := FrobeniusPrecision.frobeniusProduct_charpolyRev_coeff_congr_relative
      (r := fun _ => uniformCoefficientPrecision p bound degrees) σ hσ hcol hA hAB
      (s := coefficientPrecision p (bound i)) (k := i)
      (fun s _ j => by simpa using hsub 2 (by omega) i hi s j) b
    simpa only [Nat.add_comm 2 b] using h

/-- Every searched modulus succeeds, and `r_m = kappa = R` satisfies all subset inequalities. -/
theorem allCoefficientBudget_valid {ι : Type*} [Fintype ι]
    (N k q p : Nat) (hp : 2 ≤ p) (w : ι → Nat) :
    (∀ i, i ≤ k →
      1 ≤ coefficientPrecision p (coefficientBound N k q i) ∧
      coefficientPrecision p (coefficientBound N k q i) ≤ 2 * coefficientBound N k q i + 1 ∧
      2 * coefficientBound N k q i < p ^ coefficientPrecision p (coefficientBound N k q i)) ∧
    (∀ j, allCoefficientBudget N k q p ≤ w j + allCoefficientBudget N k q p) ∧
    ∀ a : Nat, 1 ≤ a → ∀ i, 1 ≤ i → i ≤ k →
      ∀ s ∈ (Finset.univ : Finset ι).powersetCard i, ∀ _j : s,
        coefficientPrecision p (coefficientBound N k q i) ≤ (∑ l : s, w l.val) +
          (if a = 1 then allCoefficientBudget N k q p
           else min (allCoefficientBudget N k q p) (allCoefficientBudget N k q p)) := by
  refine ⟨fun _ _ => coefficientPrecision_valid hp, ?_⟩
  obtain ⟨hcol, hsub⟩ := uniformCoefficientPrecision_weighted p (coefficientBound N k q)
    (Finset.Icc 1 k) w
  refine ⟨hcol, ?_⟩
  intro a ha i hi hik s _ j
  exact hsub a ha i (Finset.mem_Icc.mpr ⟨hi, hik⟩) s j

/-- The reciprocal determinant has exact constant coefficient, including in rank zero. -/
theorem allCoefficientBudget_constant {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : Matrix ι ι R) : A.charpolyRev.coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]

/-- The common precision for the constructed Griffiths basis of actual cohomology. -/
noncomputable def computedAllCoefficientBudget (C : CoefficientInput) {n d : Nat}
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k)) : Nat :=
  allCoefficientBudget (n + 1) (Fintype.card (ComputedGriffithsIndex C (d := d) f))
    (C.p ^ C.a) C.p

theorem computedGriffithsWeight_add_pole (C : CoefficientInput) {n d : Nat}
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k))
    (j : ComputedGriffithsIndex C (d := d) f) :
    (n + 1 - computedGriffithsPole C f j) + computedGriffithsPole C f j = n + 1 :=
  Nat.sub_add_cancel (computedGriffithsPole_bounds C f j).2

theorem computedAllCoefficientBudget_valid (C : CoefficientInput) {n d : Nat}
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k)) :
    let k := Fintype.card (ComputedGriffithsIndex C (d := d) f)
    let R := computedAllCoefficientBudget C (d := d) f
    (∀ j : ComputedGriffithsIndex C (d := d) f, R ≤ n + 1 - computedGriffithsPole C f j + R) ∧
    ∀ a : Nat, 1 ≤ a → ∀ i, 1 ≤ i → i ≤ k →
      ∀ s ∈ (Finset.univ : Finset (ComputedGriffithsIndex C (d := d) f)).powersetCard i,
        ∀ _j : s,
          coefficientPrecision C.p (coefficientBound (n + 1) k (C.p ^ C.a) i) ≤
            (∑ l : s, (n + 1 - computedGriffithsPole C f l.val)) +
              (if a = 1 then R else min R R) := by
  exact (allCoefficientBudget_valid (n + 1) _ (C.p ^ C.a) C.p
    (Nat.Prime.two_le C.prime.out) (fun j => n + 1 - computedGriffithsPole C f j)).2

end Projective.VerifiedAlgorithm
