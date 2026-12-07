import PoleReduction.Algorithm.CoefficientInput
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.WittVector.Complete

/-!
# Finite Witt coefficients modulo powers of the prime

Over the supplied finite field, vanishing of the first `j` Witt coefficients
is equivalent to divisibility by `p^j`. Truncation therefore identifies the
quotient with mathlib's finite Witt ring, including at precision zero.
-/

namespace Projective.VerifiedAlgorithm

/-- Coefficients at precision `j`, with mathlib's Witt ring operations. -/
abbrev A (C : CoefficientInput) (j : Nat) := TruncatedWittVector C.p j C.k

/-- Enumerate coefficient tuples using the supplied field order. -/
def aEnumeration (C : CoefficientInput) (j : Nat) :
    (Fin j -> Fin (C.p ^ C.a)) ≃ A C j :=
  Equiv.piCongrRight (fun _ => C.enumeration)

theorem aEnumeration_coeff (C : CoefficientInput) (j : Nat)
    (v : Fin j -> Fin (C.p ^ C.a)) (i : Fin j) :
    (aEnumeration C j v).coeff i = C.enumeration (v i) := rfl

/-- List all coefficient tuples in base `p^a`, with coefficient zero varying fastest. -/
def orderedElements (C : CoefficientInput) (j : Nat) : List (A C j) :=
  List.ofFn (fun i : Fin ((C.p ^ C.a) ^ j) =>
    aEnumeration C j (finFunctionFinEquiv.symm i))

theorem orderedElements_nodup (C : CoefficientInput) (j : Nat) :
    (orderedElements C j).Nodup := by
  apply List.nodup_ofFn.mpr
  exact (aEnumeration C j).injective.comp finFunctionFinEquiv.symm.injective

theorem mem_orderedElements (C : CoefficientInput) (j : Nat) (x : A C j) :
    x ∈ orderedElements C j := by
  apply List.mem_ofFn.mpr
  exact ⟨finFunctionFinEquiv ((aEnumeration C j).symm x), by simp⟩

theorem truncate_eq_iff_dvd (C : CoefficientInput) (j : Nat)
    (x y : WittVector C.p C.k) :
    WittVector.truncate j x = WittVector.truncate j y ↔
      (C.p : WittVector C.p C.k) ^ j ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
    WittVector.mem_ker_truncate, ← WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
    Ideal.mem_span_singleton]

theorem ker_truncate (C : CoefficientInput) (j : Nat) :
    RingHom.ker (WittVector.truncate (p := C.p) (R := C.k) j) =
      Ideal.span {(C.p : WittVector C.p C.k) ^ j} := by
  ext x
  rw [WittVector.mem_ker_truncate, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]

theorem zero_precision (C : CoefficientInput) (x : A C 0) : x = 0 := by
  ext i
  exact Fin.elim0 i

/-- The quotient isomorphism uses zero extension as its specified inverse. -/
noncomputable def quotientEquiv (C : CoefficientInput) (j : Nat) :
    (WittVector C.p C.k ⧸ Ideal.span {(C.p : WittVector C.p C.k) ^ j}) ≃+* A C j :=
  (Ideal.quotEquivOfEq (ker_truncate C j).symm).trans
    (RingHom.quotientKerEquivOfRightInverse
      (f := WittVector.truncate j) (g := TruncatedWittVector.out)
      (fun x => TruncatedWittVector.truncateFun_out x))

@[simp]
theorem quotientEquiv_mk (C : CoefficientInput) (j : Nat) (x : WittVector C.p C.k) :
    quotientEquiv C j (Ideal.Quotient.mk _ x) = WittVector.truncate j x := rfl

@[simp]
theorem quotientEquiv_symm_apply (C : CoefficientInput) (j : Nat) (x : A C j) :
    (quotientEquiv C j).symm x = Ideal.Quotient.mk _ x.out := rfl

/-- Reduce quotient coefficients from precision `M` to precision `j`. -/
noncomputable def quotientTransition (C : CoefficientInput) {j M : Nat} (h : j ≤ M) :
    (WittVector C.p C.k ⧸ Ideal.span {(C.p : WittVector C.p C.k) ^ M}) →+*
      (WittVector C.p C.k ⧸ Ideal.span {(C.p : WittVector C.p C.k) ^ j}) :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h))

@[simp]
theorem quotientTransition_mk (C : CoefficientInput) {j M : Nat} (h : j ≤ M)
    (x : WittVector C.p C.k) :
    quotientTransition C h (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := rfl

theorem quotientEquiv_transition (C : CoefficientInput) {j M : Nat} (h : j ≤ M)
    (x : WittVector C.p C.k ⧸ Ideal.span {(C.p : WittVector C.p C.k) ^ M}) :
    quotientEquiv C j (quotientTransition C h x) =
      TruncatedWittVector.truncate h (quotientEquiv C M x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (TruncatedWittVector.truncate_wittVector_truncate h x).symm

end Projective.VerifiedAlgorithm
