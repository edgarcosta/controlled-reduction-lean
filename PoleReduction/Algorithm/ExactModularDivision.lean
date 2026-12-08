import PoleReduction.Algorithm.FiniteCoefficientOperations

/-!
# Exact division with a loss of precision

For `e <= M`, multiplication by `p^e` embeds residues modulo `p^(M-e)`
into residues modulo `p^M`.
Division searches the supplied coefficient order for the unique preimage.
Cancellation takes place in the Witt domain before passing to the quotient.
-/

namespace Projective.VerifiedAlgorithm

private theorem primePower_mul_congr_iff (C : CoefficientInput) {e M : Nat}
    (h : e ≤ M) (y z : WittVector C.p C.k) :
    WittVector.truncate M ((C.p : WittVector C.p C.k) ^ e * y) =
        WittVector.truncate M ((C.p : WittVector C.p C.k) ^ e * z) ↔
      WittVector.truncate (M - e) y = WittVector.truncate (M - e) z := by
  have hp : (C.p : WittVector C.p C.k) ^ M =
      (C.p : WittVector C.p C.k) ^ e * (C.p : WittVector C.p C.k) ^ (M - e) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  rw [truncate_eq_iff_dvd, truncate_eq_iff_dvd, ← mul_sub, hp,
    mul_dvd_mul_iff_left (pow_ne_zero e (WittVector.irreducible C.p).ne_zero)]

/-- Multiply a residue at precision `M-e` by `p^e`, using its zero extension. -/
noncomputable def multiplyPrimePower (C : CoefficientInput) {e M : Nat}
    (y : A C (M - e)) : A C M :=
  WittVector.truncate M ((C.p : WittVector C.p C.k) ^ e * representative C y)

theorem multiplyPrimePower_truncate (C : CoefficientInput) {e M : Nat}
    (h : e ≤ M) (y : WittVector C.p C.k) :
    multiplyPrimePower C (WittVector.truncate (M - e) y) =
      WittVector.truncate M ((C.p : WittVector C.p C.k) ^ e * y) := by
  apply (primePower_mul_congr_iff C h _ _).mpr
  exact representative_spec C _

theorem multiplyPrimePower_injective (C : CoefficientInput) {e M : Nat}
    (h : e ≤ M) : Function.Injective (multiplyPrimePower C (e := e) (M := M)) := by
  intro y z hyz
  have ht := (primePower_mul_congr_iff C h _ _).mp hyz
  simpa only [representative_spec] using ht

private noncomputable def divisionSearch (C : CoefficientInput) {e M : Nat}
    (x : A C M) : Option (A C (M - e)) :=
  letI : DecidableEq (A C M) := (aEnumeration C M).symm.decidableEq
  (orderedElements C (M - e)).find? (fun y => decide (multiplyPrimePower C y = x))

private theorem divisionSearch_exists (C : CoefficientInput) {e M : Nat}
    (h : e ≤ M) (x : A C M) (hx : (C.p : A C M) ^ e ∣ x) :
    (divisionSearch C (e := e) x).isSome = true := by
  classical
  obtain ⟨z, hz⟩ := hx
  apply List.find?_isSome.mpr
  refine ⟨WittVector.truncate (M - e) (representative C z),
    mem_orderedElements C _ _, ?_⟩
  simp only [multiplyPrimePower_truncate C h, map_mul, map_pow, map_natCast,
    representative_spec, hz, decide_true]

/-- Divide a certified multiple of `p^e`, losing `e` digits of precision.
The value is the first preimage in the supplied coefficient order. -/
noncomputable def dividePrimePower (C : CoefficientInput) {e M : Nat} (h : e ≤ M)
    (x : {x : A C M // (C.p : A C M) ^ e ∣ x}) : A C (M - e) :=
  (divisionSearch C (e := e) x.val).get (divisionSearch_exists C h x.val x.property)

theorem dividePrimePower_mul (C : CoefficientInput) {e M : Nat} (h : e ≤ M)
    (x : {x : A C M // (C.p : A C M) ^ e ∣ x}) :
    multiplyPrimePower C (dividePrimePower C h x) = x.val := by
  classical
  have hs : divisionSearch C (e := e) x.val = some (dividePrimePower C h x) :=
    (Option.some_get (divisionSearch_exists C h x.val x.property)).symm
  simpa using List.find?_some hs

theorem dividePrimePower_spec (C : CoefficientInput) {e M : Nat} (h : e ≤ M)
    (x : {x : A C M // (C.p : A C M) ^ e ∣ x}) (y : WittVector C.p C.k)
    (hx : x.val = WittVector.truncate M ((C.p : WittVector C.p C.k) ^ e * y)) :
    dividePrimePower C h x = WittVector.truncate (M - e) y := by
  apply multiplyPrimePower_injective C h
  rw [dividePrimePower_mul, multiplyPrimePower_truncate C h, hx]

theorem dividePrimePower_independent (C : CoefficientInput) {e M : Nat}
    (h : e ≤ M) (y z : WittVector C.p C.k)
    (hyz : (C.p : WittVector C.p C.k) ^ M ∣
      (C.p : WittVector C.p C.k) ^ e * y - (C.p : WittVector C.p C.k) ^ e * z) :
    WittVector.truncate (M - e) y = WittVector.truncate (M - e) z := by
  apply (primePower_mul_congr_iff C h y z).mp
  exact (truncate_eq_iff_dvd C M _ _).mpr hyz

end Projective.VerifiedAlgorithm
