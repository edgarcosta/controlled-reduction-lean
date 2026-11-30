import PoleReduction.DifferentialForms.FrobeniusColumnPrecision
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Convergence of Frobenius column expansions

The term bounds force convergence in a precomplete lattice and uniqueness in
a Hausdorff lattice for `p > n + 1` and positive initial pole order.
-/

noncomputable section

open scoped BigOperators

namespace Projective.FrobeniusColumn

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- Ideal divisibility in a finite free module can be checked in each coordinate. -/
private theorem basis_mem_ideal_smul_iff {ι M : Type*} [Finite ι]
    [AddCommGroup M] [Module R M] (b : Module.Basis ι R M) (J : Ideal R) (x : M) :
    x ∈ J • (⊤ : Submodule R M) ↔ ∀ i, b.repr x i ∈ J := by
  let := Fintype.ofFinite ι
  constructor
  · intro hx i
    refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) (fun y z hy hz => ?_)
    · simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using J.mul_mem_right _ hr
    · simpa only [map_add, Finsupp.add_apply] using J.add_mem hy hz
  · intro hx
    rw [← b.sum_repr x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hx i) Submodule.mem_top

/-- A module with a finite basis over an `I`-adically precomplete ring is precomplete. -/
theorem isPrecomplete_of_basis {ι M : Type*} [Finite ι] [AddCommGroup M] [Module R M]
    (I : Ideal R) [IsPrecomplete I R] (b : Module.Basis ι R M) : IsPrecomplete I M := by
  classical
  let := Fintype.ofFinite ι
  rw [isPrecomplete_iff]
  intro f hf
  have hc (i : ι) : ∃ x : R, ∀ n,
      b.repr (f n) i ≡ x [SMOD (I ^ n • ⊤ : Submodule R R)] := by
    apply IsPrecomplete.prec (inferInstance : IsPrecomplete I R)
    intro m n hmn
    rw [SModEq.sub_mem]
    have h := (basis_mem_ideal_smul_iff b (I ^ m) (f m - f n)).mp
      (SModEq.sub_mem.mp (hf hmn)) i
    simpa only [map_sub, Finsupp.sub_apply, smul_eq_mul, Ideal.mul_top] using h
  choose x hx using hc
  refine ⟨∑ i : ι, x i • b i, fun n => ?_⟩
  rw [SModEq.sub_mem, basis_mem_ideal_smul_iff b]
  intro i
  simpa [map_sub, Finsupp.sub_apply, SModEq.sub_mem, smul_eq_mul,
    Ideal.mul_top, Finsupp.single_apply] using hx i n

/-- The adic filtration on a lattice is its filtration by scalar powers. -/
private theorem mem_adic_iff (L : Submodule R H) (p r : ℕ) (x : L) :
    x ∈ (Ideal.span {(p : R)}) ^ r • (⊤ : Submodule R L) ↔
      (x : H) ∈ powerLattice L p r := by
  rw [Submodule.mem_smul_top_iff, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  rfl

/-- A difference of partial sums contains only terms after the smaller index. -/
private theorem partial_sum_sub_mem (S : Submodule R H) (u : ℕ → H) {k I : ℕ}
    (hkI : k ≤ I) (hu : ∀ i, k ≤ i → u i ∈ S) :
    (∑ i ∈ Finset.range I, u i) - ∑ i ∈ Finset.range k, u i ∈ S := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkI
  clear hkI
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, Finset.sum_range_succ]
    convert S.add_mem ih (hu (k + j) (by omega)) using 1
    abel

/-- The term field of `Expansion` already forces convergence when the lattice is
`p`-adically precomplete: under `p > n + 1` the terms lie in `p ^ frobeniusGap L`
(`term_mem`), and `frobeniusGap` tends to infinity. -/
theorem exists_expansion {P : ℕ → Submodule R H} {L : Submodule R H} {p n m : ℕ}
    (hp : p.Prime) (hnp : n + 1 < p) (hm : 1 ≤ m)
    (hclear : ∀ t, 1 ≤ t → Clears P L p t (poleExponent p (n + 1) t))
    (hL : IsPrecomplete (Ideal.span {(p : R)}) L) {omega : ℕ → H}
    (hterms : ∀ i, omega i ∈ powerLattice (P (p * (m + i))) p (m - 1 + i)) :
    ∃ x, Expansion P L p m x omega := by
  classical
  have hgap (i : ℕ) : omega i ∈ powerLattice L p (frobeniusGap p (n + 1) (m + i)) := by
    have hmi : 1 ≤ m + i := by omega
    have hpi : 1 ≤ p * (m + i) := Nat.mul_pos hp.pos hmi
    have he := poleExponent_prime_mul_le hp hnp hmi
    apply powerLattice_transfer (hclear _ hpi) _ (hterms i)
    unfold frobeniusGap
    omega
  have hmem (i : ℕ) : omega i ∈ L := powerLattice_le L p _ (hgap i)
  let s (I : ℕ) : L := ⟨∑ i ∈ Finset.range I, omega i, L.sum_mem (fun i _ => hmem i)⟩
  have htail (r k I : ℕ) (hk : p ^ r ≤ k) (hI : k ≤ I) :
      (s I : H) - (s k : H) ∈ powerLattice L p r := by
    apply partial_sum_sub_mem _ _ hI
    intro i hi
    apply powerLattice_antitone L p _ (hgap i)
    exact frobeniusGap_ge_of_pow_le hp hnp (by omega)
  have hc {a b : ℕ} (hab : a ≤ b) :
      s (p ^ a) ≡ s (p ^ b)
        [SMOD ((Ideal.span {(p : R)}) ^ a • (⊤ : Submodule R L))] := by
    rw [SModEq.sub_mem, mem_adic_iff]
    simpa only [Submodule.coe_sub, neg_sub] using
      (powerLattice L p a).neg_mem
        (htail a (p ^ a) (p ^ b) le_rfl (Nat.pow_le_pow_right hp.one_le hab))
  obtain ⟨y, hy⟩ := hL.prec @hc
  refine ⟨(y : H), hterms, fun r J => ?_⟩
  refine ⟨max J (p ^ r), le_max_left _ _, ?_⟩
  have hy' : (s (p ^ r) : H) - (y : H) ∈ powerLattice L p r :=
    (mem_adic_iff L p r _).mp (SModEq.sub_mem.mp (hy r))
  have ht := htail r (p ^ r) (max J (p ^ r)) le_rfl (le_max_right _ _)
  convert (powerLattice L p r).neg_mem ((powerLattice L p r).add_mem hy' ht) using 1
  change (y : H) - (s (max J (p ^ r)) : H) = _
  abel

/-- The sum of an expansion is unique when the lattice is `p`-adically Hausdorff. -/
theorem Expansion.unique {P : ℕ → Submodule R H} {L : Submodule R H} {p n m : ℕ}
    (hp : p.Prime) (hnp : n + 1 < p) (hm : 1 ≤ m)
    (hclear : ∀ t, 1 ≤ t → Clears P L p t (poleExponent p (n + 1) t))
    (hL : IsHausdorff (Ideal.span {(p : R)}) L) {omega : ℕ → H} {x y : H}
    (hx : Expansion P L p m x omega) (hy : Expansion P L p m y omega) : x = y := by
  have hxy (r : ℕ) : x - y ∈ powerLattice L p r := by
    have hg : r ≤ frobeniusGap p (n + 1) (m + p ^ r) :=
      frobeniusGap_ge_of_pow_le hp hnp (Nat.le_add_left _ _)
    have hx' := truncation hp hnp hm hclear hx hg
    have hy' := truncation hp hnp hm hclear hy hg
    convert (powerLattice L p r).sub_mem hx' hy' using 1
    abel
  have hmem : x - y ∈ L := by simpa using hxy 0
  have hz : (⟨x - y, hmem⟩ : L) = 0 := by
    apply hL.haus
    intro r
    rw [SModEq.sub_mem, sub_zero, mem_adic_iff]
    exact hxy r
  exact sub_eq_zero.mp (congrArg Subtype.val hz)

/-- A chosen sum of the series `omega`: a class satisfying `Expansion`, or `0` if none exists. -/
def seriesSum (P : ℕ → Submodule R H) (L : Submodule R H) (p m : ℕ) (omega : ℕ → H) : H := by
  classical
  exact if h : ∃ x, Expansion P L p m x omega then h.choose else 0

/-- When some class satisfies `Expansion`, so does the chosen sum. -/
theorem expansion_seriesSum {P : ℕ → Submodule R H} {L : Submodule R H} {p m : ℕ}
    {omega : ℕ → H} (h : ∃ x, Expansion P L p m x omega) :
    Expansion P L p m (seriesSum P L p m omega) omega := by
  classical
  unfold seriesSum
  split_ifs
  exact h.choose_spec

end Projective.FrobeniusColumn
