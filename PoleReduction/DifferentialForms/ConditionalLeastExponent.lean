import PoleReduction.Arithmetic.PoleExponentDigits
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Submodule.Basic

/-! # Conditional clearing exponents for abstract submodules -/

namespace Projective

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- `p ^ t` carries the lattice `P m` into the lattice `L`. -/
def Clears (P : ℕ → Submodule R V) (L : Submodule R V) (p m t : ℕ) : Prop :=
  ∀ x ∈ P m, ((p : R) ^ t) • x ∈ L

/-- Clearing is upward closed in the exponent, since `L` is an `R`-submodule. -/
theorem Clears.mono {P : ℕ → Submodule R V} {L : Submodule R V} {p m t t' : ℕ}
    (h : Clears P L p m t) (htt' : t ≤ t') : Clears P L p m t' := by
  intro x hx
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le htt'
  rw [pow_add, mul_comm, mul_smul]
  exact L.smul_mem _ (h x hx)

/-- The least exponent `t` with `p ^ t • P m ⊆ L`, given that one exists. -/
noncomputable def leastClearingExponent (P : ℕ → Submodule R V) (L : Submodule R V)
    (p m : ℕ) (h : ∃ t, Clears P L p m t) : ℕ := by
  classical exact Nat.find h

/-- The least exponent clears. -/
theorem clears_leastClearingExponent {P : ℕ → Submodule R V} {L : Submodule R V}
    {p m : ℕ} (h : ∃ t, Clears P L p m t) :
    Clears P L p m (leastClearingExponent P L p m h) := by
  classical exact Nat.find_spec h

/-- An exponent clears exactly when it is at least the least one. -/
theorem leastClearingExponent_le_iff {P : ℕ → Submodule R V} {L : Submodule R V}
    {p m t : ℕ} (h : ∃ t, Clears P L p m t) :
    leastClearingExponent P L p m h ≤ t ↔ Clears P L p m t := by
  classical
  refine ⟨fun ht => (clears_leastClearingExponent h).mono ht, fun ht => ?_⟩
  exact Nat.find_min' h ht

/-- The two displayed geometric inclusions give the clearing witness `e_n(m)`. -/
theorem clears_poleExponent {P : ℕ → Submodule R V} {L : Submodule R V} {p n m : ℕ}
    (hm : 1 ≤ m)
    (hA1 : ∀ m, 1 ≤ m → ∀ x ∈ P m, ((p : R) ^ poleExponent p n m) • x ∈ P n)
    (hA3 : P n ≤ L) :
    Clears P L p m (poleExponent p n m) :=
  fun x hx => hA3 (hA1 m hm x hx)

end Projective
