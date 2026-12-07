import PoleReduction.Algorithm.TruncatedCoefficients
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Finite coefficient operations

Representatives extend Witt coordinates by zero. Frobenius raises each coordinate
to the prime power, and its inverse uses the field degree. Unit inverses are
found by searching the specified coefficient order.
-/

namespace Projective.VerifiedAlgorithm

/-- Extend the finite Witt coordinates by zero. -/
def representative (C : CoefficientInput) {j : Nat} (x : A C j) : WittVector C.p C.k :=
  x.out

@[simp]
theorem representative_spec (C : CoefficientInput) {j : Nat} (x : A C j) :
    WittVector.truncate j (representative C x) = x :=
  TruncatedWittVector.truncateFun_out x

theorem representative_coeff (C : CoefficientInput) {j : Nat} (x : A C j) (i : Nat) :
    (representative C x).coeff i = if h : i < j then x.coeff ⟨i, h⟩ else 0 := rfl

theorem representative_add (C : CoefficientInput) {j : Nat} (x y : A C j) :
    WittVector.truncate j (representative C x + representative C y) = x + y := by
  rw [map_add, representative_spec, representative_spec]

theorem representative_mul (C : CoefficientInput) {j : Nat} (x y : A C j) :
    WittVector.truncate j (representative C x * representative C y) = x * y := by
  rw [map_mul, representative_spec, representative_spec]

private noncomputable def finiteFrobeniusHom (C : CoefficientInput) (j : Nat) :
    A C j →+* A C j :=
  RingHom.liftOfRightInverse (WittVector.truncate j) (representative C)
    (representative_spec C) ⟨(WittVector.truncate j).comp WittVector.frobenius, by
      intro x hx
      rw [WittVector.mem_ker_truncate] at hx
      change WittVector.truncate j (WittVector.frobenius x) = 0
      rw [← RingHom.mem_ker, WittVector.mem_ker_truncate]
      intro i hi
      simp only [WittVector.coeff_frobenius_charP, hx i hi]
      exact zero_pow (Fact.out : C.p.Prime).ne_zero⟩

private theorem finiteFrobeniusHom_coeff (C : CoefficientInput) {j : Nat}
    (x : A C j) (i : Fin j) :
    (finiteFrobeniusHom C j x).coeff i = x.coeff i ^ C.p := by
  change (WittVector.frobenius (representative C x)).coeff i = _
  simp only [representative, WittVector.coeff_frobenius_charP,
    TruncatedWittVector.coeff_out]

private theorem coefficient_pow_card (C : CoefficientInput) (x : C.k) :
    x ^ (C.p ^ C.a) = x := by
  have hc : Fintype.card C.k = C.p ^ C.a := by
    rw [← Nat.card_eq_fintype_card, C.card]
  rw [← hc, FiniteField.pow_card]

/-- Witt Frobenius at finite precision. The inverse raises coordinates to `p^(a-1)`. -/
noncomputable def finiteFrobenius (C : CoefficientInput) (j : Nat) : A C j ≃+* A C j :=
  { finiteFrobeniusHom C j with
    invFun := fun x => TruncatedWittVector.mk C.p (fun i => x.coeff i ^ (C.p ^ (C.a - 1)))
    left_inv := fun x => by
      ext i
      change (finiteFrobeniusHom C j x).coeff i ^ (C.p ^ (C.a - 1)) = x.coeff i
      rw [finiteFrobeniusHom_coeff, ← pow_mul, ← pow_succ',
        Nat.sub_add_cancel C.degree_pos, coefficient_pow_card]
    right_inv := fun x => by
      ext i
      change (finiteFrobeniusHom C j
        (TruncatedWittVector.mk C.p (fun i => x.coeff i ^ (C.p ^ (C.a - 1))))).coeff i = _
      rw [finiteFrobeniusHom_coeff]
      change (x.coeff i ^ (C.p ^ (C.a - 1))) ^ C.p = x.coeff i
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel C.degree_pos, coefficient_pow_card] }

@[simp]
theorem finiteFrobenius_coeff (C : CoefficientInput) {j : Nat} (x : A C j) (i : Fin j) :
    (finiteFrobenius C j x).coeff i = x.coeff i ^ C.p :=
  finiteFrobeniusHom_coeff C x i

@[simp]
theorem finiteFrobenius_symm_coeff (C : CoefficientInput) {j : Nat}
    (x : A C j) (i : Fin j) :
    ((finiteFrobenius C j).symm x).coeff i = x.coeff i ^ (C.p ^ (C.a - 1)) := rfl

theorem finiteFrobenius_truncate (C : CoefficientInput) (j : Nat)
    (x : WittVector C.p C.k) :
    finiteFrobenius C j (WittVector.truncate j x) =
      WittVector.truncate j (WittVector.frobenius x) := by
  ext i
  simp only [finiteFrobenius_coeff, WittVector.coeff_truncate,
    WittVector.coeff_frobenius_charP]

theorem finiteFrobenius_transition (C : CoefficientInput) {j M : Nat} (h : j ≤ M)
    (x : A C M) :
    finiteFrobenius C j (TruncatedWittVector.truncate h x) =
      TruncatedWittVector.truncate h (finiteFrobenius C M x) := by
  ext i
  simp only [finiteFrobenius_coeff, TruncatedWittVector.coeff_truncate]

theorem finiteFrobenius_symm_truncate (C : CoefficientInput) (j : Nat)
    (x : WittVector C.p C.k) :
    (finiteFrobenius C j).symm (WittVector.truncate j x) =
      WittVector.truncate j ((WittVector.frobeniusEquiv C.p C.k).symm x) := by
  apply (finiteFrobenius C j).injective
  rw [RingEquiv.apply_symm_apply, finiteFrobenius_truncate]
  exact congrArg (WittVector.truncate j)
    ((WittVector.frobeniusEquiv C.p C.k).apply_symm_apply x).symm

theorem finiteFrobenius_symm_transition (C : CoefficientInput) {j M : Nat} (h : j ≤ M)
    (x : A C M) :
    (finiteFrobenius C j).symm (TruncatedWittVector.truncate h x) =
      TruncatedWittVector.truncate h ((finiteFrobenius C M).symm x) := by
  ext i
  simp only [finiteFrobenius_symm_coeff, TruncatedWittVector.coeff_truncate]

/-- Search the ordered coefficient list for the first multiplicative inverse. -/
noncomputable def unitInverse (C : CoefficientInput) {j : Nat} (x : A C j) : Option (A C j) :=
  letI : DecidableEq (A C j) := (aEnumeration C j).symm.decidableEq
  (orderedElements C j).find? (fun y => decide (x * y = 1))

theorem unitInverse_spec (C : CoefficientInput) {j : Nat} (x : A C j) (hx : IsUnit x) :
    ∃ y, unitInverse C x = some y ∧ x * y = 1 := by
  classical
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have hs : (unitInverse C x).isSome = true := by
    apply List.find?_isSome.mpr
    exact ⟨y, mem_orderedElements C j y, by simpa using hy⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨z, hz, ?_⟩
  simpa using List.find?_some hz

theorem unitInverse_eq_some_iff (C : CoefficientInput) {j : Nat} (x y : A C j) :
    unitInverse C x = some y ↔
      x * y = 1 ∧ ∃ before after, orderedElements C j = before ++ y :: after ∧
        ∀ z ∈ before, x * z ≠ 1 := by
  classical
  simp [unitInverse, List.find?_eq_some_iff_append]

theorem unitInverse_eq_none_iff (C : CoefficientInput) {j : Nat} (x : A C j) :
    unitInverse C x = none ↔ ¬ IsUnit x := by
  constructor
  · intro h hx
    obtain ⟨y, hy, _⟩ := unitInverse_spec C x hx
    rw [h] at hy
    contradiction
  · intro hx
    classical
    apply List.find?_eq_none.mpr
    intro y _ hy
    exact hx (IsUnit.of_mul_eq_one y (by simpa using hy))

theorem isUnit_of_coeff_zero_ne_zero (C : CoefficientInput) {j : Nat} (hj : 0 < j)
    (x : A C j) (hx : x.coeff ⟨0, hj⟩ ≠ 0) : IsUnit x := by
  have hu : IsUnit (representative C x) :=
    WittVector.isUnit_of_coeff_zero_ne_zero _ (by
      simpa only [representative_coeff, dite_eq_left hj] using hx)
  simpa only [representative_spec] using hu.map (WittVector.truncate j)

theorem unitInverse_of_coeff_zero_ne_zero (C : CoefficientInput) {j : Nat} (hj : 0 < j)
    (x : A C j) (hx : x.coeff ⟨0, hj⟩ ≠ 0) :
    ∃ y, unitInverse C x = some y ∧ x * y = 1 :=
  unitInverse_spec C x (isUnit_of_coeff_zero_ne_zero C hj x hx)

theorem unitInverse_zero_precision (C : CoefficientInput) (x : A C 0) :
    unitInverse C x = some 0 := by
  have hu : IsUnit x := IsUnit.of_mul_eq_one 0 (by ext i; exact Fin.elim0 i)
  obtain ⟨y, hy, _⟩ := unitInverse_spec C x hu
  rw [hy, zero_precision C y]

end Projective.VerifiedAlgorithm
