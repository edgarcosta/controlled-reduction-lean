import PoleReduction.DifferentialForms.FrobeniusColumnPrecision
import Mathlib.RingTheory.AdicCompletion.Functoriality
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

/-- A module with a finite basis over an `I`-adically precomplete ring is precomplete. -/
theorem isPrecomplete_of_basis {ι M : Type*} [Finite ι] [AddCommGroup M] [Module R M]
    (I : Ideal R) [IsPrecomplete I R] (b : Module.Basis ι R M) : IsPrecomplete I M := by
  classical
  let := Fintype.ofFinite ι
  let e := (AdicCompletion.congr I b.equivFun).trans
    (AdicCompletion.piEquivOfFintype I (fun _ : ι => R))
  apply AdicCompletion.of_surjective_iff.mp
  intro y
  choose x hx using fun i => AdicCompletion.of_surjective I R (e y i)
  refine ⟨b.equivFun.symm x, e.injective ?_⟩
  simp only [e, LinearEquiv.trans_apply, AdicCompletion.congr_apply,
    AdicCompletion.piEquivOfFintype_apply, AdicCompletion.map_of,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  funext i
  simpa only [e, LinearEquiv.trans_apply, AdicCompletion.congr_apply,
    AdicCompletion.piEquivOfFintype_apply, AdicCompletion.pi, LinearMap.pi_apply,
    AdicCompletion.map_of, LinearMap.proj_apply] using hx i

/-- The adic filtration on a lattice is its filtration by scalar powers. -/
private theorem mem_adic_iff (L : Submodule R H) (p r : ℕ) (x : L) :
    x ∈ (Ideal.span {(p : R)}) ^ r • (⊤ : Submodule R L) ↔
      (x : H) ∈ powerLattice L p r := by
  rw [Submodule.mem_smul_top_iff, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  rfl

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
    rw [← Finset.sum_Ico_eq_sub _ hI]
    apply Submodule.sum_mem
    intro i hi
    apply powerLattice_antitone L p _ (hgap i)
    exact frobeniusGap_ge_of_pow_le hp hnp (by have := (Finset.mem_Ico.mp hi).1; omega)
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
