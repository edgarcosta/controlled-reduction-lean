import PoleReduction.Algorithm.ExactModularDivision
import PoleReduction.Arithmetic.FrobeniusWorkingPrecision
import PoleReduction.Projective.WittCharacteristicZero

/-!
# Factorial normalization of finite Frobenius columns

Both algorithms use the factorial denominator `projectiveDenominator`.
`normalizedProjectiveColumn` uses exact division and unit inversion to restore the column weight.
Over a fraction field of the Witt coefficient ring, `projectiveNormalization_scalar`
identifies the scalar with `p^(n+1-m)` for `1 <= m <= n + 1` and a positive cutoff.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open FrobeniusColumn

variable (C : CoefficientInput.{0}) {n : Nat}
local notation "W" => WittVector C.p C.k

/-- The common factorial denominator `(C.p * (cutoff + m - 1) - 1)!`,
with subtraction in the natural numbers. -/
def projectiveDenominator (m cutoff : Nat) : Nat :=
  (C.p * (cutoff + m - 1) - 1).factorial

/-- The division loss `v_p(D) + 1 - m`, truncated at zero,
where `D` is the common factorial denominator. -/
def projectiveDivisionLoss (m cutoff : Nat) : Nat :=
  padicValNat C.p (projectiveDenominator C m cutoff) + 1 - m

theorem projectiveDivisionLoss_bounds {m cutoff r M : Nat}
    (hm : 1 ≤ m) (hc : 1 ≤ cutoff)
    (hM : r + padicValNat C.p (projectiveDenominator C m cutoff) + 1 - m ≤ M) :
    m - 1 ≤ padicValNat C.p (projectiveDenominator C m cutoff) ∧
      (projectiveDivisionLoss C m cutoff : Int) =
        (padicValNat C.p (projectiveDenominator C m cutoff) : Int) - m + 1 ∧
      r + projectiveDivisionLoss C m cutoff ≤ M := by
  have h := workingPrecision_summand_cast (r := 0) C.prime.out hm hc
  dsimp only [projectiveDenominator, projectiveDivisionLoss] at *
  omega

theorem projectiveDivisionLoss_nonneg {m cutoff : Nat} (hm : 1 ≤ m) (hc : 1 ≤ cutoff) :
    0 ≤ (padicValNat C.p (projectiveDenominator C m cutoff) : Int) - m + 1 := by
  have h := projectiveDivisionLoss_bounds C (r := 0) hm hc (le_refl _)
  omega

theorem projectiveDivisionLoss_le_workingPrecision (r cutoff : Nat → Nat) {m : Nat}
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hc : 1 ≤ cutoff m) :
    r m + projectiveDivisionLoss C m (cutoff m) ≤ workingPrecision C.p n r cutoff :=
  (projectiveDivisionLoss_bounds C hm hc (le_workingPrecision r cutoff hm hmn)).2.2

private theorem denominatorUnit_nonzero (m cutoff : Nat) :
    ((projectiveDenominator C m cutoff).divMaxPow C.p : C.k) ≠ 0 := by
  rw [ne_eq, CharP.cast_eq_zero_iff C.k C.p]
  exact Nat.not_dvd_divMaxPow C.prime.out.one_lt (Nat.factorial_ne_zero _)

/-- Recursive Witt inversion fixes the unit part of the common factorial. -/
def projectiveDenominatorUnit (m cutoff : Nat) : Wˣ :=
  WittVector.mkUnit (a := Units.mk0 _ (denominatorUnit_nonzero C m cutoff))
    (map_natCast (WittVector.constantCoeff : W →+* C.k) _)

theorem projectiveDenominator_factorization (m cutoff : Nat) :
    (projectiveDenominator C m cutoff : W) =
      (C.p : W) ^ padicValNat C.p (projectiveDenominator C m cutoff) *
        (projectiveDenominatorUnit C m cutoff : W) := by
  change _ = (C.p : W) ^ padicValNat C.p (projectiveDenominator C m cutoff) *
    ((projectiveDenominator C m cutoff).divMaxPow C.p : W)
  simpa only [Nat.cast_mul, Nat.cast_pow] using
    congrArg (fun a : Nat => (a : W))
      (Nat.pow_padicValNat_mul_divMaxPow C.p (projectiveDenominator C m cutoff)).symm

/-- Divide in the finite ring, invert the unit part, and restore the column weight. -/
def normalizedProjectiveColumn {ι : Type*} (N m cutoff r M : Nat)
    (hM : r + projectiveDivisionLoss C m cutoff ≤ M)
    (x : ι → A C M)
    (hx : ∀ i, (C.p : A C M) ^ projectiveDivisionLoss C m cutoff ∣ x i) :
    ι → A C (N - m + r) :=
  fun i => multiplyPrimePower C (e := N - m) (M := N - m + r)
    (TruncatedWittVector.truncate
      (show N - m + r - (N - m) ≤ M - projectiveDivisionLoss C m cutoff by omega)
      ((unitInverse C
        ((projectiveDenominator C m cutoff).divMaxPow C.p :
          A C (M - projectiveDivisionLoss C m cutoff))).getD 0 *
        dividePrimePower C (show projectiveDivisionLoss C m cutoff ≤ M by omega) ⟨x i, hx i⟩))

private theorem denominator_inverse_truncate (m cutoff j : Nat) :
    (unitInverse C ((projectiveDenominator C m cutoff).divMaxPow C.p : A C j)).getD 0 =
      WittVector.truncate j (↑(projectiveDenominatorUnit C m cutoff)⁻¹ : W) := by
  let u := projectiveDenominatorUnit C m cutoff
  have hu : (u : W) = ((projectiveDenominator C m cutoff).divMaxPow C.p : W) := rfl
  have hmul : ((projectiveDenominator C m cutoff).divMaxPow C.p : A C j) *
      WittVector.truncate j (↑u⁻¹ : W) = 1 := by
    rw [← map_natCast (WittVector.truncate (p := C.p) (R := C.k) j), ← hu,
      ← map_mul, Units.mul_inv, map_one]
  obtain ⟨v, hv, he⟩ := unitInverse_spec C _ (IsUnit.of_mul_eq_one _ hmul)
  rw [hv, Option.getD_some]
  calc
    v = v * (((projectiveDenominator C m cutoff).divMaxPow C.p : A C j) *
        WittVector.truncate j (↑u⁻¹ : W)) := by rw [hmul, mul_one]
    _ = _ := by rw [← mul_assoc, mul_comm v, he, one_mul]

/-- Exact division agrees with every integral quotient of the lifted vector. -/
theorem normalizedProjectiveColumn_truncate {ι : Type*} (N m cutoff r M : Nat)
    (hM : r + projectiveDivisionLoss C m cutoff ≤ M) (x : ι → A C M)
    (hx : ∀ i, (C.p : A C M) ^ projectiveDivisionLoss C m cutoff ∣ x i)
    (z : ι → W)
    (hz : ∀ i, x i = WittVector.truncate M ((C.p : W) ^ projectiveDivisionLoss C m cutoff * z i))
    (i : ι) :
    normalizedProjectiveColumn C N m cutoff r M hM x hx i =
      WittVector.truncate (N - m + r)
        ((C.p : W) ^ (N - m) * ((↑(projectiveDenominatorUnit C m cutoff)⁻¹ : W) * z i)) := by
  have he : projectiveDivisionLoss C m cutoff ≤ M := by omega
  have hdiv := dividePrimePower_spec C he ⟨x i, hx i⟩ (z i) (hz i)
  simp only [normalizedProjectiveColumn, hdiv, denominator_inverse_truncate]
  rw [← map_mul, TruncatedWittVector.truncate_wittVector_truncate]
  simpa only [Nat.add_sub_cancel_left] using
    multiplyPrimePower_truncate C (e := N - m) (M := N - m + r)
      (Nat.le_add_right _ _) ((↑(projectiveDenominatorUnit C m cutoff)⁻¹ : W) * z i)

variable (F : Type) [Field F] [Algebra (WittVector C.p C.k) F]
  [IsFractionRing (WittVector C.p C.k) F]

/-- For `1 <= m <= n + 1` and positive `cutoff`, the scalar `p^n / D * (p^loss * u)`
equals `p^(n + 1 - m)` in the fraction field of the Witt coefficient ring.
Here `D` is the common factorial denominator, `loss` is its division loss, and `u`
is its unit part. -/
theorem projectiveNormalization_scalar {m cutoff : Nat}
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hc : 1 ≤ cutoff) :
    ((C.p : F) ^ n / (projectiveDenominator C m cutoff : F)) *
      ((C.p : F) ^ projectiveDivisionLoss C m cutoff *
        algebraMap W F (projectiveDenominatorUnit C m cutoff : W)) =
      (C.p : F) ^ (n + 1 - m) := by
  have : CharZero F := wittFractionField_charZero (p := C.p) (k := C.k) F
  have hA : (projectiveDenominator C m cutoff : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hbounds := projectiveDivisionLoss_bounds C (r := 0) hm hc (le_refl _)
  have hfactor := congrArg (algebraMap W F) (projectiveDenominator_factorization C m cutoff)
  simp only [map_natCast, map_mul, map_pow] at hfactor
  rw [div_mul_eq_mul_div, div_eq_iff hA, hfactor]
  have he : n + projectiveDivisionLoss C m cutoff =
      n + 1 - m + padicValNat C.p (projectiveDenominator C m cutoff) := by omega
  rw [← mul_assoc, ← pow_add, he, pow_add, mul_assoc]

end Projective.VerifiedAlgorithm
