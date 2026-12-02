import PoleReduction.Algorithm.FiniteCoefficientOperations
import PoleReduction.Arithmetic.FrobeniusProductPrecision

/-!
# Twisted Frobenius products at finite precision

The finite product uses the actual Witt Frobenius and the recursion
`P (a + 1) = B * sigma(P a)`. Truncation preserves this order.
Column congruences give weight `w j + r j` for one factor and
`w j + min (r j) kappa` for two or more factors. Zero extension of the
finite result preserves these congruences up to the storage precision.
-/

namespace Projective.VerifiedAlgorithm

open FrobeniusPrecision

variable (C : CoefficientInput) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ordered product `B * sigma(B) * ... * sigma^(a-1)(B)` in `A C j`. -/
noncomputable def finiteFrobeniusProduct (j : Nat) (B : Matrix ι ι (A C j))
    (a : Nat) : Matrix ι ι (A C j) :=
  frobeniusProduct (finiteFrobenius C j).toRingHom B a

@[simp] theorem finiteFrobeniusProduct_zero (j : Nat) (B : Matrix ι ι (A C j)) :
    finiteFrobeniusProduct C j B 0 = 1 := rfl

@[simp] theorem finiteFrobeniusProduct_one (j : Nat) (B : Matrix ι ι (A C j)) :
    finiteFrobeniusProduct C j B 1 = B :=
  frobeniusProduct_one _ _

theorem finiteFrobeniusProduct_succ (j : Nat) (B : Matrix ι ι (A C j)) (a : Nat) :
    finiteFrobeniusProduct C j B (a + 1) =
      B * (finiteFrobenius C j).toRingHom.mapMatrix (finiteFrobeniusProduct C j B a) := rfl

/-- Reducing the integral twisted product gives the defined finite product. -/
theorem finiteFrobeniusProduct_map (j : Nat) (B : Matrix ι ι (WittVector C.p C.k))
    (a : Nat) :
    (frobeniusProduct WittVector.frobenius B a).map (WittVector.truncate j) =
      finiteFrobeniusProduct C j (B.map (WittVector.truncate j)) a := by
  induction a with
  | zero => exact map_one (WittVector.truncate j).mapMatrix
  | succ a ih =>
    rw [frobeniusProduct, finiteFrobeniusProduct_succ]
    change (WittVector.truncate j).mapMatrix
      (B * WittVector.frobenius.mapMatrix (frobeniusProduct WittVector.frobenius B a)) = _
    rw [map_mul]
    congr 1
    rw [← ih]
    apply Matrix.ext
    intro i k
    exact (finiteFrobenius_truncate C j _).symm

/-- Column weights survive twisting for every nonempty product. -/
theorem finiteFrobeniusProduct_column_divisible (j : Nat) {w : ι → Nat}
    {F : Matrix ι ι (WittVector C.p C.k)}
    (hF : ColumnDivisible (C.p : WittVector C.p C.k) w F)
    {a : Nat} (ha : 1 ≤ a) :
    ColumnDivisible (C.p : A C j) w
      ((frobeniusProduct WittVector.frobenius F a).map (WittVector.truncate j)) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  have hw := frobeniusProduct_column_divisible WittVector.frobenius
    (map_natCast _ C.p) (d := 0) (fun _ => Nat.zero_le _) hF b
  intro i k
  have h := map_dvd (WittVector.truncate j) (hw i k)
  simpa only [Nat.mul_zero, Nat.add_zero, Nat.add_comm 1 b, map_pow, map_natCast,
    Matrix.map_apply] using h

/-- The input relative precisions give weighted product congruences over the Witt ring.
The stored finite product is interpreted by the specified zero extension. -/
theorem finiteFrobeniusProduct_precision_truncated (j : Nat) {w r : ι → Nat} {kappa : Nat}
    {F : Matrix ι ι (WittVector C.p C.k)} (B : Matrix ι ι (A C j))
    (hkappa : ∀ k, kappa ≤ w k + r k)
    (hF : ColumnDivisible (C.p : WittVector C.p C.k) w F)
    (hFB : ColumnCongruent (C.p : WittVector C.p C.k) (fun k => w k + r k)
      F (B.map (representative C))) {a : Nat} (ha : 1 ≤ a) :
    ColumnCongruent (C.p : WittVector C.p C.k)
      (fun k => min j (w k + if a = 1 then r k else min (r k) kappa))
      (frobeniusProduct WittVector.frobenius F a)
      ((finiteFrobeniusProduct C j B a).map (representative C)) := by
  have hprec : ColumnCongruent (C.p : WittVector C.p C.k)
      (fun k => w k + if a = 1 then r k else min (r k) kappa)
      (frobeniusProduct WittVector.frobenius F a)
      (frobeniusProduct WittVector.frobenius (B.map (representative C)) a) := by
    by_cases ha1 : a = 1
    · subst a
      simpa only [frobeniusProduct_one, ite_true] using hFB
    · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a by omega)
      subst a
      have h := frobeniusProduct_column_precision WittVector.frobenius
        (map_natCast _ C.p) (d := 0) (fun _ => Nat.zero_le _) hkappa
        (fun k => Nat.le_add_right (w k) (r k)) hF hFB b
      simpa only [Nat.add_comm 2 b, Nat.mul_zero, Nat.add_zero,
        ite_eq_right (show b + 2 ≠ 1 by omega), Nat.add_min_add_left] using h
  have hmap : (frobeniusProduct WittVector.frobenius (B.map (representative C)) a).map
      (WittVector.truncate j) = finiteFrobeniusProduct C j B a := by
    rw [finiteFrobeniusProduct_map]
    congr 1
    apply Matrix.ext
    intro i k
    exact representative_spec C _
  intro i k
  have hstore : (C.p : WittVector C.p C.k) ^ j ∣
      (frobeniusProduct WittVector.frobenius (B.map (representative C)) a) i k -
        representative C (finiteFrobeniusProduct C j B a i k) := by
    apply (truncate_eq_iff_dvd C j _ _).mp
    rw [representative_spec]
    exact congrArg (fun M => M i k) hmap
  have hleft := (pow_dvd_pow (C.p : WittVector C.p C.k) (Nat.min_le_right j _)).trans
    (hprec i k)
  have hright := (pow_dvd_pow (C.p : WittVector C.p C.k)
    (Nat.min_le_left j (w k + if a = 1 then r k else min (r k) kappa))).trans hstore
  simpa only [sub_add_sub_cancel, Matrix.map_apply] using dvd_add hleft hright

/-- If storage covers the input column precisions, it also covers the weighted product bound. -/
theorem finiteFrobeniusProduct_precision (j : Nat) {w r : ι → Nat} {kappa : Nat}
    {F : Matrix ι ι (WittVector C.p C.k)} (B : Matrix ι ι (A C j))
    (hstorage : ∀ k, w k + r k ≤ j)
    (hkappa : ∀ k, kappa ≤ w k + r k)
    (hF : ColumnDivisible (C.p : WittVector C.p C.k) w F)
    (hFB : ColumnCongruent (C.p : WittVector C.p C.k) (fun k => w k + r k)
      F (B.map (representative C))) {a : Nat} (ha : 1 ≤ a) :
    ColumnCongruent (C.p : WittVector C.p C.k)
      (fun k => w k + if a = 1 then r k else min (r k) kappa)
      (frobeniusProduct WittVector.frobenius F a)
      ((finiteFrobeniusProduct C j B a).map (representative C)) := by
  have h := finiteFrobeniusProduct_precision_truncated C j B hkappa hF hFB ha
  intro i k
  have hk : w k + (if a = 1 then r k else min (r k) kappa) ≤ j := by
    split <;> have := hstorage k <;> omega
  simpa only [Nat.min_eq_right hk] using h i k

end Projective.VerifiedAlgorithm
