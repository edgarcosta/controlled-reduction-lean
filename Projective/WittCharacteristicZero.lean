import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Basic

/-! # Characteristic zero of Witt fraction fields

The constant coefficient map detects every prime other than the residue
characteristic, while the first Witt coefficient detects the residue prime.
Consequently a fraction field of the Witt DVR has characteristic zero without
requiring a separate characteristic-zero hypothesis.
-/

namespace Projective

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

/-- The Witt DVR has characteristic zero. -/
theorem wittVector_charZero : CharZero (WittVector p k) := by
  apply (CharZero.charZero_iff_forall_prime_ne_zero (WittVector p k)).mpr
  intro q hq hzero
  have hqk : (q : k) = 0 := by
    simpa only [map_natCast, map_zero] using
      congrArg (WittVector.constantCoeff : WittVector p k →+* k) hzero
  have hpq : p ∣ q := (CharP.cast_eq_zero_iff k p q).mp hqk
  have heq : p = q := (Nat.dvd_prime hq).mp hpq |>.resolve_left ((Fact.out : Nat.Prime p).ne_one)
  subst q
  exact WittVector.p_nonzero p k hzero

/-- Any fraction field of the Witt DVR automatically has characteristic zero. -/
theorem wittFractionField_charZero (F : Type*) [Field F]
    [Algebra (WittVector p k) F] [IsFractionRing (WittVector p k) F] : CharZero F := by
  let := wittVector_charZero (p := p) (k := k)
  exact IsFractionRing.charZero_of_isFractionRing (WittVector p k)

end Projective
