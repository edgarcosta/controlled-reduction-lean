import PoleReduction.DifferentialForms.GriffithsNumeratorLattice
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.Nat.Prime.Factorial

/-! # Coarse denominator clearing for actual global numerator classes

For a smooth Witt hypersurface of degree at least two, prime to the residue
characteristic, repeated integral Jacobian reduction clears the pole-m
numerator stage by `(m-1)!`. Its p-adic valuation therefore gives an actual
clearing exponent. This is a coarse bound, not the sharp pole bound of A.1.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial AlgebraicGeometry
open scoped BigOperators

namespace Projective.DifferentialForms

open Hypersurface
universe u
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [CharP K p] [PerfectRing K p]
variable (S : Type u) [CommRing S] [Algebra (WittVector p K) S] {n d : ℕ}
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

local notation "W" => WittVector p K
variable (f : Coordinates (WittVector p K) (n + 1))
variable (hf : f.IsHomogeneous d) (hd : 0 < d)
include hf

/-- Above the projective cutoff, smoothness supplies one integral lower-pole
numerator for every actual numerator class. The integer pole factor is retained. -/
theorem complementNumeratorClass_smooth_step (h0 : f ≠ 0)
    [Smooth (divisorToBase W (n + 1) f hf)] (hpd : ¬p ∣ d) (hd2 : 2 ≤ d)
    (j : ℕ) (hj : n + 1 ≤ j) (b : complementNumeratorSpace W n d (j + 1)) :
    ∃ c : complementNumeratorSpace W n d j,
      j • complementNumeratorClass W S f hf hd (j + 1) b =
        complementNumeratorClass W S f hf hd j c := by
  let m := (j + 1) * d - (n + 2)
  have hN : n + 2 ≤ j + 1 := by omega
  have hprod : n + 2 ≤ (j + 1) * d := by
    exact hN.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (j + 1) hd)
  have hm : m + (n + 2) = (j + 1) * d := Nat.sub_add_cancel hprod
  have hcut : (n + 2) * (d - 2) < m := by
    have hD := Nat.sub_add_cancel hd2
    have hmul := Nat.mul_le_mul_right d hN
    nlinarith
  have hmz : (m : ℤ) = ((j + 1 : ℕ) : ℤ) * (d : ℤ) - (n + 2 : ℕ) := by
    have he : (m : ℤ) + (n + 2 : ℕ) = ((j + 1 : ℕ) : ℤ) * (d : ℤ) := by
      exact_mod_cast hm
    omega
  let b' : Koszul.coefficientSpace W (Fin (n + 2)) (m : ℤ) :=
    ⟨b.val, by simpa only [hmz] using b.property⟩
  obtain ⟨s⟩ := witt_homogeneousSplitting_of_smooth f hf h0 hpd m hcut
  let a := fun i => s.coefficient i b'
  have ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((j : ℤ) * (d : ℤ) - (n + 1 : ℕ)) :=
    splittingCoefficient_pole_degree W f hd hf s b' j hm
  refine ⟨complementNumeratorDivergence W j a ha, ?_⟩
  exact complementNumeratorClass_jacobian_reduction W S f hf hd j b a ha (s.equation b')

/-- The factorial product of all preceding pole factors clears each displayed
numerator class into the projective cutoff stage. -/
theorem complementNumeratorClass_factorial_mem (h0 : f ≠ 0)
    [Smooth (divisorToBase W (n + 1) f hf)] (hpd : ¬p ∣ d) (hd2 : 2 ≤ d)
    (m : ℕ) (b : complementNumeratorSpace W n d m) :
    (((m - 1).factorial : ℕ) : W) • complementNumeratorClass W S f hf hd m b ∈
      complementNumeratorPoleSubmodule W S f hf hd (n + 1) := by
  induction m with
  | zero =>
    have hb : b = 0 := complementNumeratorSpace_eq_zero_of_neg W 0 (by
      simp only [Nat.cast_zero, zero_mul, zero_sub]
      omega) b
    rw [hb, map_zero, smul_zero]
    exact Submodule.zero_mem _
  | succ j ih =>
    by_cases hlow : j + 1 ≤ n + 1
    · exact Submodule.smul_mem _ _
        (complementNumeratorClass_mem_poleSubmodule W S f hf hd hlow b)
    · have hj : n + 1 ≤ j := by omega
      have hjpos : 0 < j := by omega
      obtain ⟨c, hc⟩ := complementNumeratorClass_smooth_step S f hf hd h0 hpd hd2 j hj b
      have hfactor : (j.factorial : W) = ((j - 1).factorial : W) * (j : W) := by
        rw [← Nat.mul_factorial_pred (Nat.ne_of_gt hjpos), Nat.cast_mul, mul_comm]
      have hcR : (j : W) • complementNumeratorClass W S f hf hd (j + 1) b =
          complementNumeratorClass W S f hf hd j c := by
        simpa only [Nat.cast_smul_eq_nsmul] using hc
      change (j.factorial : W) • complementNumeratorClass W S f hf hd (j + 1) b ∈ _
      rw [hfactor, mul_smul, hcR]
      exact ih c

/-- The coarse factorial bound holds for the entire actual numerator submodule. -/
theorem complementNumeratorPoleSubmodule_factorial_clears (h0 : f ≠ 0)
    [Smooth (divisorToBase W (n + 1) f hf)] (hpd : ¬p ∣ d) (hd2 : 2 ≤ d)
    (m : ℕ)
    (x : (complementGlobalDeRhamComplex S (map (algebraMap W S) f)
      (hf.map (algebraMap W S)) hd).homology (n + 1))
    (hx : x ∈ complementNumeratorPoleSubmodule W S f hf hd m) :
    (((m - 1).factorial : ℕ) : W) • x ∈
      complementNumeratorPoleSubmodule W S f hf hd (n + 1) := by
  rw [complementNumeratorPoleSubmodule_eq_range] at hx
  obtain ⟨b, rfl⟩ := hx
  exact complementNumeratorClass_factorial_mem S f hf hd h0 hpd hd2 m b

omit hf [PerfectRing K p] in
/-- Natural integers prime to the residue characteristic are units in the Witt ring. -/
theorem witt_natCast_isUnit_of_not_dvd (r : ℕ) (hr : ¬p ∣ r) : IsUnit (r : W) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have he : (r : W).coeff 0 = (r : K) :=
    map_natCast (WittVector.constantCoeff : W →+* K) r
  rw [he, ne_eq, CharP.cast_eq_zero_iff K p]
  exact hr

omit hf [PerfectRing K p] in
/-- The exact p-part of a natural integer factors off from an integral unit. -/
theorem witt_natCast_factorization (r : ℕ) (hr : r ≠ 0) :
    ∃ u : Wˣ, (r : W) = (p : W) ^ padicValNat p r * u := by
  obtain ⟨u, hu⟩ := witt_natCast_isUnit_of_not_dvd (K := K) (p := p) (r.divMaxPow p)
    (Nat.not_dvd_divMaxPow (Fact.out : p.Prime).one_lt hr)
  refine ⟨u, ?_⟩
  rw [hu]
  simpa only [Nat.cast_mul, Nat.cast_pow] using congrArg (fun a : ℕ => (a : W))
    (Nat.pow_padicValNat_mul_divMaxPow p r).symm

/-- The p-adic valuation of the factorial is an actual clearing exponent
for the numerator filtration, with the prime-to-p unit removed integrally. -/
theorem complementNumeratorPoleSubmodule_padic_factorial_clears (h0 : f ≠ 0)
    [Smooth (divisorToBase W (n + 1) f hf)] (hpd : ¬p ∣ d) (hd2 : 2 ≤ d)
    (m : ℕ) :
    Clears (complementNumeratorPoleSubmodule W S f hf hd)
      (complementNumeratorPoleSubmodule W S f hf hd (n + 1)) p m
      (padicValNat p (m - 1).factorial) := by
  intro x hx
  obtain ⟨u, hu⟩ := witt_natCast_factorization (K := K) (p := p)
    (m - 1).factorial (Nat.factorial_ne_zero _)
  have h := (complementNumeratorPoleSubmodule W S f hf hd (n + 1)).smul_mem
    (↑(u⁻¹) : W) (complementNumeratorPoleSubmodule_factorial_clears S f hf hd h0 hpd hd2 m x hx)
  have he : (↑(u⁻¹) : W) * ((m - 1).factorial : W) =
      (p : W) ^ padicValNat p (m - 1).factorial := by
    rw [hu]
    calc
      _ = (p : W) ^ padicValNat p (m - 1).factorial * ((↑(u⁻¹) : W) * u) := by ring
      _ = _ := by rw [Units.inv_mul, mul_one]
  simpa only [smul_smul, he] using h

/-- Under the large-prime condition, the actual selected Griffiths span has a
least clearing exponent, bounded coarsely by the factorial valuation. -/
theorem complementNumerator_leastClearingExponent_le_factorial (h0 : f ≠ 0)
    [Smooth (divisorToBase W (n + 1) f hf)] (hpd : ¬p ∣ d) (hd2 : 2 ≤ d)
    (hp : n + 1 < p) (m : ℕ) :
    ∃ h : ∃ t, Clears (complementNumeratorPoleSubmodule W S f hf hd)
      (wittGriffithsNumeratorLattice S f hf hd) p m t,
      leastClearingExponent (complementNumeratorPoleSubmodule W S f hf hd)
        (wittGriffithsNumeratorLattice S f hf hd) p m h ≤
          padicValNat p (m - 1).factorial := by
  have hc : Clears (complementNumeratorPoleSubmodule W S f hf hd)
      (wittGriffithsNumeratorLattice S f hf hd) p m (padicValNat p (m - 1).factorial) :=
    fun x hx => complementNumerator_hA3 S f hf hd hp
      (complementNumeratorPoleSubmodule_padic_factorial_clears S f hf hd h0 hpd hd2 m x hx)
  exact ⟨⟨_, hc⟩, (leastClearingExponent_le_iff _).mpr hc⟩

/-- In the range `m <= p`, the actual numerator least-clearing exponent is zero
without the unproved sharp global pole hypothesis. -/
theorem complementNumerator_leastClearingExponent_smooth_eq_zero (h0 : f ≠ 0)
    [Smooth (divisorToBase W (n + 1) f hf)] (hpd : ¬p ∣ d) (hd2 : 2 ≤ d)
    (hp : n + 1 < p) (m : ℕ) (hmp : m ≤ p) :
    ∃ h : ∃ t, Clears (complementNumeratorPoleSubmodule W S f hf hd)
      (wittGriffithsNumeratorLattice S f hf hd) p m t,
      leastClearingExponent (complementNumeratorPoleSubmodule W S f hf hd)
        (wittGriffithsNumeratorLattice S f hf hd) p m h = 0 := by
  obtain ⟨h, hle⟩ := complementNumerator_leastClearingExponent_le_factorial
    S f hf hd h0 hpd hd2 hp m
  have hnot : ¬p ∣ (m - 1).factorial := by
    rw [(Fact.out : p.Prime).dvd_factorial]
    omega
  have hz : padicValNat p (m - 1).factorial = 0 := by
    simp only [padicValNat, Nat.maxPowDvdDiv_of_not_dvd hnot]
  exact ⟨h, by rw [hz] at hle; omega⟩

end Projective.DifferentialForms
