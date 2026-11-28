import Projective.PoleExponentDigits
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Intermediate conditional result: the least clearing exponent

**This is not the geometric theorem.** The two geometric inclusions of the blueprint
`docs/blueprints/varphi/plan.md` appear here as explicit hypotheses:

* `hA1` (the lattice form of Theorem A.1): `p ^ e_n(m) • P m ⊆ P n` for every `m ≥ 1`;
* `hA3` (the inclusion of Corollary A.3): `P n ⊆ L`.

Here `V` is a vector space over a field `K`, `R` maps to `K`, `P m` and `L` are
`R`-submodules of `V`, and `p` acts through its image in `R`. In the application
`V = H^n_dR(U_K / K)`, `P m` is the image of integral top forms of pole at most `m`,
and `L` is the span of the Griffiths basis classes. This file treats P and L
abstractly. GriffithsNumeratorLattice constructs the actual homogeneous-numerator
filtration and the finite span of selected residue-Jacobian monomial lifts. It
proves the cutoff inclusion hA3 when p exceeds the projective dimension, so its
specialized least-clearing theorem retains only the sharp numerator inclusion
hA1. Equality with every geometric bounded-pole section, independence of the
selected cohomology classes, and sharp hA1 remain separate obligations.

The deduction itself uses only the `R`-module structure; the three
headline theorems still take the field `K` and the scalar tower `R → K → V`, so that
they are stated for the objects of the blueprint.

`Clears P L p m t` says `p ^ t • P m ⊆ L`. Given a witness, `leastClearingExponent`
is the least such `t`, defined with `Nat.find`. Under `hA1` and `hA3` the witness is
`poleExponent p n m`, so the least exponent is at most `e_n(m)`; it vanishes in the
zero range and satisfies the leading-digit bound.
-/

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

/-- **Intermediate conditional result.** For `R`-submodules `P m` and `L` of a
`K`-vector space, the inclusions `hA1` (Theorem A.1) and `hA3` (Corollary A.3),
assumed here and not proved, give a clearing exponent for every `m ≥ 1`, and the
least one, `φ(m)`, is at most `e_n(m)`. -/
theorem leastClearingExponent_le_poleExponent (K : Type*) [Field K] [Algebra R K]
    [Module K V] [IsScalarTower R K V]
    {P : ℕ → Submodule R V} {L : Submodule R V} {p n m : ℕ} (hm : 1 ≤ m)
    (hA1 : ∀ m, 1 ≤ m → ∀ x ∈ P m, ((p : R) ^ poleExponent p n m) • x ∈ P n)
    (hA3 : P n ≤ L) :
    ∃ h : ∃ t, Clears P L p m t,
      leastClearingExponent P L p m h ≤ poleExponent p n m :=
  ⟨⟨_, clears_poleExponent hm hA1 hA3⟩,
    (leastClearingExponent_le_iff _).mpr (clears_poleExponent hm hA1 hA3)⟩

/-- **Intermediate conditional result, zero range.** Under the assumed inclusions
`hA1` and `hA3`, `φ(m) = 0` for `1 ≤ m ≤ p`: already `P m ⊆ L`. -/
theorem leastClearingExponent_eq_zero (K : Type*) [Field K] [Algebra R K]
    [Module K V] [IsScalarTower R K V]
    {P : ℕ → Submodule R V} {L : Submodule R V} {p n m : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) (hmp : m ≤ p)
    (hA1 : ∀ m, 1 ≤ m → ∀ x ∈ P m, ((p : R) ^ poleExponent p n m) • x ∈ P n)
    (hA3 : P n ≤ L) :
    ∃ h : ∃ t, Clears P L p m t, leastClearingExponent P L p m h = 0 := by
  obtain ⟨h, hle⟩ := leastClearingExponent_le_poleExponent K hm hA1 hA3
  exact ⟨h, by rw [poleExponent_eq_zero_of_le hp.one_lt hmp] at hle; omega⟩

/-- **Intermediate conditional result, leading-digit bound.** Let `p` be prime with
`p > n`, and `m - 1 = b * p ^ h + r` with `h ≥ 1`, `1 ≤ b < p` and `r < p ^ h`.
Under the assumed inclusions `hA1` and `hA3`,
`φ(m) ≤ (h - 1) * (n - 1) + min (n - 1) b`. -/
theorem leastClearingExponent_le_digit (K : Type*) [Field K] [Algebra R K]
    [Module K V] [IsScalarTower R K V]
    {P : ℕ → Submodule R V} {L : Submodule R V} {p n m h b r : ℕ} (hp : p.Prime)
    (hnp : n < p) (hh : 1 ≤ h) (hb : 1 ≤ b) (hbp : b < p) (hr : r < p ^ h)
    (hdec : m - 1 = b * p ^ h + r)
    (hA1 : ∀ m, 1 ≤ m → ∀ x ∈ P m, ((p : R) ^ poleExponent p n m) • x ∈ P n)
    (hA3 : P n ≤ L) :
    ∃ hc : ∃ t, Clears P L p m t,
      leastClearingExponent P L p m hc ≤ (h - 1) * (n - 1) + min (n - 1) b := by
  have hm : 1 ≤ m := by
    have : 0 < p ^ h := pow_pos hp.pos h
    have : p ^ h ≤ b * p ^ h := Nat.le_mul_of_pos_left _ hb
    omega
  obtain ⟨hc, hle⟩ := leastClearingExponent_le_poleExponent K hm hA1 hA3
  exact ⟨hc, by rwa [poleExponent_eq_digit_of_lt hp hnp hh hb hbp hr hdec] at hle⟩

end Projective
