import PoleReduction.Projective.GriffithsPrecision
import PoleReduction.DifferentialForms.FrobeniusColumnPrecision
import PoleReduction.Projective.InitialNumeratorPoleBound

/-!
# Frobenius column precision for the specified Witt lattice

The abstract column theorem applies to the actual numerator filtration and the
specified Griffiths lattice. Its clearing and cutoff inclusions are proved by
the existing geometric theorems. A scalar map supplies integral scaled
reduction; the expansion and finite regrouping remain explicit hypotheses.

Generic-fiber Griffiths coordinates take values in the fraction field `F`.
Consequently divisibility in the Witt ring means that every coordinate has a
Witt representative divisible by the indicated power of `p`. The coordinate
criterion below proves that this is exactly membership in `powerLattice`.

The projective dimension is `n + 1`. Literature inputs are Costa (2015),
equation (1.7), Lemma 1.10, Lemma 1.7 and Propositions 1.15/1.18, together with
the Frobenius construction of Abbott--Kedlaya--Roe, as documented by
`FrobeniusColumn.column_precision`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Module AlgebraicGeometry
open scoped BigOperators

namespace Projective

/-- The capped pole exponent never exceeds the factorial valuation (Legendre). -/
theorem poleExponent_le_padicValNat_factorial (p N m : ℕ) [Fact p.Prime] :
    poleExponent p N m ≤ padicValNat p (m - 1).factorial := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [poleExponent]
  · rw [padicValNat_factorial (p := p) (b := m)
      ((Nat.log_le_self p (m - 1)).trans_lt (by omega))]
    unfold poleExponent
    exact Finset.sum_le_sum fun j _ => min_le_right _ _

end Projective

namespace Projective.DifferentialForms

open Hypersurface FrobeniusColumn
universe u
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
variable (F : Type u) [Field F] [Algebra (WittVector p k) F]
  [IsFractionRing (WittVector p k) F] {n d : ℕ}
local notation "W" => WittVector p k
variable (f : MvPolynomial (Fin (n + 2)) (WittVector p k))
  (hf : f.IsHomogeneous d) (hd : 0 < d)
variable (h0 : f ≠ 0) [hSmooth : Smooth (divisorToBase (WittVector p k) (n + 1) f hf)]

local notation "H" => HomologicalComplex.homology (C := ModuleCat F)
  (complementGlobalDeRhamComplex F (MvPolynomial.map (algebraMap W F) f)
    (hf.map (algebraMap W F)) hd) (n + 1)
local notation "P" => complementNumeratorPoleSubmodule W F f hf hd
local notation "L" => wittGriffithsNumeratorLattice F f hf hd

include h0 hSmooth in
/-- The actual Witt numerator filtration satisfies the abstract column theorem.
The clearing inclusion and the cutoff inclusion are discharged using the proved
geometric results. `hexp`, `hregroup`, and `red` retain the literature hypotheses
of `FrobeniusColumn.column_precision`; `hcoeff` and `hround` specify the executed
computation modulo `workingPrecision`. The common factorial's unit decomposition
is supplied by `witt_natCast_factorization`. No hypothesis `p ∤ d` is needed here. -/
theorem witt_column_precision_of_tail {m : ℕ} (hnp : n + 1 < p)
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (r cutoff : ℕ → ℕ)
    {x : H} {omega : ℕ → H} (hexp : Expansion P L p m x omega)
    (e : ℕ → ℕ) (he : ∀ t, 1 ≤ t → Clears P L p t (e t))
    (htail : ∀ i, cutoff m ≤ i → r m + e (p * (m + i)) ≤ m - 1 + i)
    (red : ∀ i, i < cutoff m → IntegralReduction P p (m + i) (n + 1))
    {a b : ℕ → H} {carried : H}
    (hregroup : (p : W) ^ (m - 1) • (∑ i ∈ Finset.range (cutoff m), a i) =
      ∑ i ∈ Finset.range (cutoff m), omega i)
    (hcoeff : ∀ i, i < cutoff m → b i - a i ∈
      powerLattice (P (p * (m + i))) p (workingPrecision p n r cutoff))
    (hround : carried - (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : W) •
      (∑ i ∈ Finset.range (cutoff m), b i) ∈
        powerLattice L p (workingPrecision p n r cutoff)) :
    (p : W) ^ (n + 1 - m) • x ∈ powerLattice L p (n + 1 - m) ∧
      (p : W) ^ (n + 1 - m) • x -
          ((p : F) ^ n / (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : F)) •
            carried ∈ powerLattice L p (n + 1 - m + r m) := by
  have : CharZero F := wittFractionField_charZero (p := p) (k := k) F
  obtain ⟨u, hu⟩ : ∃ u : Wˣ,
      (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : W) =
        (p : W) ^ padicValNat p (p * (cutoff m + m - 1) - 1).factorial * u :=
    witt_natCast_factorization _ (Nat.factorial_ne_zero _)
  have hD : (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : F) =
      (p : F) ^ padicValNat p (p * (cutoff m + m - 1) - 1).factorial *
        algebraMap W F (u : W) := by
    simpa only [map_natCast, map_mul, map_pow] using congrArg (algebraMap W F) hu
  exact column_precision_of_tail (R := W) (K := F) (Fact.out : p.Prime) hnp
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hm hmn r cutoff
    (fun t _ => complementNumeratorPoleSubmodule_poleExponent_clears_lattice
      F f hf hd h0 hnp.le t)
    hexp e he htail red
    (complementNumeratorPoleSubmodule_projectiveDimension F f hf hd hnp).le
    u hD hregroup hcoeff hround

include h0 hSmooth in
/-- The Witt column theorem with the sufficient pole-exponent cutoff. -/
theorem witt_column_precision {m : ℕ} (hnp : n + 1 < p)
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (r cutoff : ℕ → ℕ)
    {x : H} {omega : ℕ → H} (hexp : Expansion P L p m x omega)
    (hgap : r m ≤ frobeniusGap p (n + 1) (m + cutoff m))
    (red : ∀ i, i < cutoff m → IntegralReduction P p (m + i) (n + 1))
    {a b : ℕ → H} {carried : H}
    (hregroup : (p : W) ^ (m - 1) • (∑ i ∈ Finset.range (cutoff m), a i) =
      ∑ i ∈ Finset.range (cutoff m), omega i)
    (hcoeff : ∀ i, i < cutoff m → b i - a i ∈
      powerLattice (P (p * (m + i))) p (workingPrecision p n r cutoff))
    (hround : carried - (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : W) •
      (∑ i ∈ Finset.range (cutoff m), b i) ∈
        powerLattice L p (workingPrecision p n r cutoff)) :
    (p : W) ^ (n + 1 - m) • x ∈ powerLattice L p (n + 1 - m) ∧
      (p : W) ^ (n + 1 - m) • x -
          ((p : F) ^ n / (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : F)) •
            carried ∈ powerLattice L p (n + 1 - m + r m) :=
  witt_column_precision_of_tail F f hf hd h0 hnp hm hmn r cutoff hexp
    (poleExponent p (n + 1))
    (fun t _ => complementNumeratorPoleSubmodule_poleExponent_clears_lattice
      F f hf hd h0 hnp.le t)
    (tail_bound_of_gap (Fact.out : p.Prime) hnp hm _ (fun _ => le_rfl) hgap)
    red hregroup hcoeff hround

include h0 hSmooth in
/-- The scaled Griffiths--Dwork inclusion `((m - 1)! / n!) P m <= P (n + 1)`,
for `n + 1 < p`. It follows from the all-pole clearing theorem. -/
theorem complementNumeratorPoleSubmodule_scaledFactorial_clears (hnp : n + 1 < p)
    (m : ℕ) (hm : n + 1 ≤ m) {z : H} (hz : z ∈ P m) :
    ((((m - 1).factorial / n.factorial : ℕ) : W)) • z ∈ P (n + 1) := by
  set c := (m - 1).factorial / n.factorial with hc
  have hdvd : n.factorial ∣ (m - 1).factorial :=
    Nat.factorial_dvd_factorial (by omega)
  have hcmul : n.factorial * c = (m - 1).factorial := Nat.mul_div_cancel' hdvd
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, mul_zero] at hcmul
    exact Nat.factorial_ne_zero _ hcmul.symm
  have hnfac : padicValNat p n.factorial = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    rw [(Fact.out : p.Prime).dvd_factorial]
    omega
  have hval : padicValNat p c = padicValNat p (m - 1).factorial := by
    rw [← hcmul, padicValNat.mul (Nat.factorial_ne_zero _) hc0, hnfac, zero_add]
  have hle : poleExponent p (n + 1) m ≤ padicValNat p c := by
    rw [hval]
    exact poleExponent_le_padicValNat_factorial p (n + 1) m
  obtain ⟨u, hu⟩ := witt_natCast_factorization (K := k) (p := p) c hc0
  have hclear := complementNumeratorPoleSubmodule_all_poleExponent_clears
    F f hf hd h0 m (by omega) z hz
  have hsplit : (c : W) = ((u : W) * (p : W) ^ (padicValNat p c - poleExponent p (n + 1) m)) *
      (p : W) ^ poleExponent p (n + 1) m := by
    rw [hu, mul_assoc, ← pow_add, Nat.sub_add_cancel hle, mul_comm]
  rw [hsplit, mul_smul]
  exact Submodule.smul_mem _ _ hclear

include h0 hSmooth in
/-- The literature hypothesis `IntegralReduction` holds for the actual Witt
numerator filtration: the scalar map `(p e - 1)! / n!` is an integral scaled
reduction to pole order `n + 1`. -/
def wittIntegralReduction (hnp : n + 1 < p) (e : ℕ) (he : 1 ≤ e) :
    IntegralReduction P p e (n + 1) where
  reduce := ((((p * e - 1).factorial / n.factorial : ℕ) : W)) • LinearMap.id
  integral z hz := by
    have hpe : n + 1 ≤ p * e := le_trans hnp.le (Nat.le_mul_of_pos_right p he)
    exact complementNumeratorPoleSubmodule_scaledFactorial_clears F f hf hd h0 hnp
      (p * e) hpe hz
  represents z _ := by
    have hpe : n + 1 ≤ p * e := le_trans hnp.le (Nat.le_mul_of_pos_right p he)
    have hdvd : n.factorial ∣ (p * e - 1).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    change ((n + 1 - 1).factorial : W) •
        ((((p * e - 1).factorial / n.factorial : ℕ) : W) • z) = _
    rw [smul_smul, Nat.add_sub_cancel, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]

include h0 hSmooth in
/-- `witt_column_precision` with the integral reduction hypothesis discharged. -/
theorem witt_column_precision_unconditional_reduction {m : ℕ} (hnp : n + 1 < p)
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (r cutoff : ℕ → ℕ)
    {x : H} {omega : ℕ → H} (hexp : Expansion P L p m x omega)
    (hgap : r m ≤ frobeniusGap p (n + 1) (m + cutoff m))
    {a b : ℕ → H} {carried : H}
    (hregroup : (p : W) ^ (m - 1) • (∑ i ∈ Finset.range (cutoff m), a i) =
      ∑ i ∈ Finset.range (cutoff m), omega i)
    (hcoeff : ∀ i, i < cutoff m → b i - a i ∈
      powerLattice (P (p * (m + i))) p (workingPrecision p n r cutoff))
    (hround : carried - (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : W) •
      (∑ i ∈ Finset.range (cutoff m), b i) ∈
        powerLattice L p (workingPrecision p n r cutoff)) :
    (p : W) ^ (n + 1 - m) • x ∈ powerLattice L p (n + 1 - m) ∧
      (p : W) ^ (n + 1 - m) • x -
          ((p : F) ^ n / (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : F)) •
            carried ∈ powerLattice L p (n + 1 - m + r m) :=
  witt_column_precision F f hf hd h0 hnp hm hmn r cutoff hexp hgap
    (fun i _ => wittIntegralReduction F f hf hd h0 hnp (m + i) (by omega))
    hregroup hcoeff hround


variable (hpd : ¬p ∣ d)

/-- A class lies in `p ^ c` times the specified Witt lattice exactly when each
generic-fiber Griffiths coordinate is the image of a Witt scalar divisible by
`p ^ c`. This asserts divisibility in `W`, rather than in its fraction field. -/
theorem mem_powerLattice_wittGriffithsNumeratorLattice_iff_coordinates (x : H) (c : ℕ) :
    x ∈ powerLattice L p c ↔
      ∀ i, ∃ a : W,
        algebraMap W F a = (wittGriffithsCohomologyBasis F f hf hd h0 hpd).repr x i ∧
          (p : W) ^ c ∣ a := by
  have : CharZero F := wittFractionField_charZero (p := p) (k := k) F
  have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpc : (p : F) ^ c ≠ 0 := pow_ne_zero _ hpF
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    obtain ⟨a, ha⟩ :=
      (mem_wittGriffithsNumeratorLattice_iff_coordinates F f hf hd h0 hpd y).mp hy i
    refine ⟨(p : W) ^ c * a, ?_, ⟨a, rfl⟩⟩
    rw [← algebraMap_smul F ((p : W) ^ c) y, map_smul, Finsupp.smul_apply,
      smul_eq_mul, map_mul, ha]
  · intro h
    refine ⟨((p : F) ^ c)⁻¹ • x, ?_, ?_⟩
    · apply (mem_wittGriffithsNumeratorLattice_iff_coordinates
        F f hf hd h0 hpd _).mpr
      intro i
      obtain ⟨a, ha, b, hb⟩ := h i
      refine ⟨b, ?_⟩
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← ha, hb,
        map_mul, map_pow, map_natCast]
      simp only [← mul_assoc, inv_mul_cancel₀ hpc, one_mul]
    · rw [← algebraMap_smul F ((p : W) ^ c), map_pow, map_natCast,
        smul_smul, mul_inv_cancel₀ hpc, one_smul]

/-- The two lattice conclusions of the Witt column theorem are exactly the
corresponding coordinate divisibilities for the true column and its error. -/
theorem witt_column_precision_iff_coordinates (x y : H) (w c : ℕ) :
    (x ∈ powerLattice L p w ∧ x - y ∈ powerLattice L p c) ↔
      (∀ i, ∃ a : W,
        algebraMap W F a = (wittGriffithsCohomologyBasis F f hf hd h0 hpd).repr x i ∧
          (p : W) ^ w ∣ a) ∧
      (∀ i, ∃ a : W,
        algebraMap W F a =
            (wittGriffithsCohomologyBasis F f hf hd h0 hpd).repr (x - y) i ∧
          (p : W) ^ c ∣ a) := by
  rw [mem_powerLattice_wittGriffithsNumeratorLattice_iff_coordinates
    F f hf hd h0 hpd x w,
    mem_powerLattice_wittGriffithsNumeratorLattice_iff_coordinates F f hf hd h0 hpd (x - y) c]

end Projective.DifferentialForms
