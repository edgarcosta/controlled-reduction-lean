import PoleReduction.Projective.WittAllPolePrecision
import PoleReduction.Projective.GeometricPoleNumeratorEquality
import PoleReduction.DifferentialForms.CoarseNumeratorClearing
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # The specified numerator pole bound in the initial range

For `1 <= m <= r*p`, Legendre's factorial sum has no term exceeding `r-1`.
Consequently the coarse factorial valuation is exactly the specified pole
exponent in this range. Applied to the actual numerator filtration, this
proves the pole bound here without assuming the unproved global A.1 bound.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial AlgebraicGeometry
open scoped BigOperators

namespace Projective

/-- In the initial range the factorial valuation equals the specified capped pole sum. -/
theorem padicValNat_factorial_eq_poleExponent_initial {p r m : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hmp : m ≤ r * p) :
    padicValNat p (m - 1).factorial = poleExponent p r m := by
  have hlog : Nat.log p (m - 1) < m :=
    (Nat.log_le_self p (m - 1)).trans_lt (by omega)
  rw [padicValNat_factorial (p := p) hlog]
  unfold poleExponent
  apply Finset.sum_congr rfl
  intro j hj
  have hj0 : j ≠ 0 := by have h := (Finset.mem_Ico.mp hj).1; omega
  have hpow : p ≤ p ^ j := Nat.le_self_pow hj0 p
  have hmul : r * p ≤ r * p ^ j := Nat.mul_le_mul_left r hpow
  have hlt : (m - 1) / p ^ j < r :=
    (Nat.div_lt_iff_lt_mul (pow_pos (Fact.out : p.Prime).pos j)).mpr (by omega)
  exact (min_eq_right (by omega : (m - 1) / p ^ j ≤ r - 1)).symm

/-- A nonzero instance at the upper endpoint of the proved arithmetic range. -/
theorem initial_pole_bound_five_two_ten :
    padicValNat 5 (10 - 1).factorial = 1 ∧ poleExponent 5 2 10 = 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have he := padicValNat_factorial_eq_poleExponent_initial
    (p := 5) (r := 2) (m := 10) (by decide) (by decide)
  constructor
  · rw [he]
    decide
  · decide

/-- Immediately beyond that range the factorial bound can be strictly larger. -/
theorem factorial_bound_strictly_larger_after_initial_range :
    poleExponent 5 2 11 = 1 ∧ padicValNat 5 (11 - 1).factorial = 2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor
  · decide
  · rw [padicValNat_factorial (p := 5) (b := 11)
      ((Nat.log_le_self 5 (11 - 1)).trans_lt (by decide))]
    decide

namespace DifferentialForms

open Hypersurface
universe u
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [CharP K p] [PerfectRing K p]
variable (S : Type u) [CommRing S] [Algebra (WittVector p K) S] {n d : ℕ}
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

local notation "W" => WittVector p K
variable (f : Coordinates (WittVector p K) (n + 1))
variable (hf : f.IsHomogeneous d) (hd : 0 < d)

/-- The actual numerator-filtration A.1 inclusion holds through pole order `(n+1)*p`. -/
theorem complementNumeratorPoleSubmodule_initial_poleExponent_clears (h0 : f ≠ 0)
    [Smooth (divisorToBase W (n + 1) f hf)] (hpd : ¬p ∣ d) (hd2 : 2 ≤ d)
    (m : ℕ) (hm : 1 ≤ m) (hmp : m ≤ (n + 1) * p) :
    Clears (complementNumeratorPoleSubmodule W S f hf hd)
      (complementNumeratorPoleSubmodule W S f hf hd (n + 1)) p m
      (poleExponent p (n + 1) m) := by
  rw [← padicValNat_factorial_eq_poleExponent_initial hm hmp]
  exact complementNumeratorPoleSubmodule_padic_factorial_clears S f hf hd h0 hpd hd2 m

/-- The least clearing exponent for the actual selected Griffiths span satisfies
the specified pole bound in the initial range, with no global A.1 premise. -/
theorem complementNumerator_leastClearingExponent_le_initial_poleExponent (h0 : f ≠ 0)
    [Smooth (divisorToBase W (n + 1) f hf)] (hpd : ¬p ∣ d) (hd2 : 2 ≤ d)
    (hp : n + 1 < p) (m : ℕ) (hm : 1 ≤ m) (hmp : m ≤ (n + 1) * p) :
    ∃ h : ∃ t, Clears (complementNumeratorPoleSubmodule W S f hf hd)
      (wittGriffithsNumeratorLattice S f hf hd) p m t,
      leastClearingExponent (complementNumeratorPoleSubmodule W S f hf hd)
        (wittGriffithsNumeratorLattice S f hf hd) p m h ≤ poleExponent p (n + 1) m := by
  obtain ⟨h, hle⟩ := complementNumerator_leastClearingExponent_le_factorial
    S f hf hd h0 hpd hd2 hp m
  exact ⟨h, hle.trans_eq (padicValNat_factorial_eq_poleExponent_initial hm hmp)⟩

end DifferentialForms
end Projective


namespace Projective.DifferentialForms

section AllPoleFractionField

open Hypersurface
universe u
variable {p : Nat} [Fact p.Prime] {K : Type u} [Field K] [CharP K p] [PerfectRing K p]
variable (F : Type u) [Field F] [Algebra (WittVector p K) F]
  [IsFractionRing (WittVector p K) F] {n d : Nat}
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

local notation "W" => WittVector p K
variable (f : Coordinates (WittVector p K) (n + 1))
variable (hf : f.IsHomogeneous d) (hd : 0 < d)

/-- The actual all-pole numerator inclusion over the Witt fraction field,
transported from the proved geometric inclusion through equality of filtrations. -/
theorem complementNumeratorPoleSubmodule_all_poleExponent_clears (h0 : f ≠ 0)
    [Smooth (divisorToBase W (n + 1) f hf)] (hpd : ¬p ∣ d) (hd2 : 2 ≤ d)
    (m : Nat) (hm : 1 ≤ m) :
    Clears (complementNumeratorPoleSubmodule W F f hf hd)
      (complementNumeratorPoleSubmodule W F f hf hd (n + 1)) p m
      (poleExponent p (n + 1) m) := by
  have _ := hpd
  have _ := hd2
  intro x hx
  rw [complementNumeratorPoleSubmodule_eq_geometric W f hf h0 F hd m] at hx
  rw [complementNumeratorPoleSubmodule_eq_geometric W f hf h0 F hd (n + 1)]
  exact wittAllPoleGeometricClearing F f hf hd h0 m hm x hx

/-- The specified Griffiths lattice has the all-pole least-clearing-exponent
bound over the fraction field when the projective dimension is below p. -/
theorem complementNumerator_leastClearingExponent_le_all_poleExponent (h0 : f ≠ 0)
    [Smooth (divisorToBase W (n + 1) f hf)] (hpd : ¬p ∣ d) (hd2 : 2 ≤ d)
    (hp : n + 1 < p) (m : Nat) (hm : 1 ≤ m) :
    ∃ h : ∃ t, Clears (complementNumeratorPoleSubmodule W F f hf hd)
      (wittGriffithsNumeratorLattice F f hf hd) p m t,
      leastClearingExponent (complementNumeratorPoleSubmodule W F f hf hd)
        (wittGriffithsNumeratorLattice F f hf hd) p m h ≤ poleExponent p (n + 1) m := by
  have hclear := complementNumeratorPoleSubmodule_all_poleExponent_clears
    F f hf hd h0 hpd hd2 m hm
  rw [complementNumeratorPoleSubmodule_projectiveDimension F f hf hd hp] at hclear
  let h : ∃ t, Clears (complementNumeratorPoleSubmodule W F f hf hd)
      (wittGriffithsNumeratorLattice F f hf hd) p m t :=
    ⟨poleExponent p (n + 1) m, hclear⟩
  exact ⟨h, (leastClearingExponent_le_iff h).mpr hclear⟩

end AllPoleFractionField

end Projective.DifferentialForms
