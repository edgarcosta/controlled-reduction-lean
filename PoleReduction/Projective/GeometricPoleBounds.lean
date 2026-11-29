import PoleReduction.Projective.GeometricPoleNumeratorEquality
import PoleReduction.Projective.InitialNumeratorPoleBound

/-! # Actual geometric pole bounds over the Witt ring

The independently defined geometric filtration is now identified with the
homogeneous numerator filtration. Consequently the proved low-pole generation,
factorial clearing, and specified initial-range bound apply to actual bounded
global top forms. The sharp bound beyond that range is still not asserted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial AlgebraicGeometry

namespace Projective.DifferentialForms

open Hypersurface
universe u

section Comparison

variable (R S : Type u) [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] {n d : ℕ}
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

/-- Equality of the full geometric and numerator filtrations, as functions of pole order. -/
theorem complementGeometricPoleFiltration_eq_numerator (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (h0 : f ≠ 0) (hd : 0 < d) :
    complementGeometricPoleSubmodule R f hf S hd =
      complementNumeratorPoleSubmodule R S f hf hd := by
  funext m
  exact (complementNumeratorPoleSubmodule_eq_geometric R f hf h0 S hd m).symm

end Comparison

section Witt

variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [CharP K p] [PerfectRing K p]
variable (S : Type u) [CommRing S] [Algebra (WittVector p K) S] {n d : ℕ}
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

local notation "W" => WittVector p K
variable (f : Coordinates (WittVector p K) (n + 1))
variable (hf : f.IsHomogeneous d) (h0 : f ≠ 0) (hd : 0 < d)
include f hf h0

/-- The actual geometric cutoff stage is the selected integral monomial span. -/
theorem complementGeometricPoleSubmodule_projectiveDimension (hp : n + 1 < p) :
    complementGeometricPoleSubmodule W f hf S hd (n + 1) =
      wittGriffithsNumeratorLattice S f hf hd := by
  rw [complementGeometricPoleFiltration_eq_numerator W S f hf h0 hd]
  exact complementNumeratorPoleSubmodule_projectiveDimension S f hf hd hp

/-- The geometric low-pole inclusion hA3 follows without an assumed basis or sharp bound. -/
theorem complementGeometric_hA3 (hp : n + 1 < p) :
    complementGeometricPoleSubmodule W f hf S hd (n + 1) ≤
      wittGriffithsNumeratorLattice S f hf hd :=
  (complementGeometricPoleSubmodule_projectiveDimension S f hf h0 hd hp).le

/-- The factorial valuation clears every actual geometric pole stage to the cutoff. -/
theorem complementGeometricPoleSubmodule_padic_factorial_clears
    [Smooth (divisorToBase W (n + 1) f hf)] (hpd : ¬p ∣ d) (hd2 : 2 ≤ d) (m : ℕ) :
    Clears (complementGeometricPoleSubmodule W f hf S hd)
      (complementGeometricPoleSubmodule W f hf S hd (n + 1)) p m
      (padicValNat p (m - 1).factorial) := by
  rw [complementGeometricPoleFiltration_eq_numerator W S f hf h0 hd]
  exact complementNumeratorPoleSubmodule_padic_factorial_clears S f hf hd h0 hpd hd2 m

/-- Every geometric pole stage has a least exponent clearing it into the selected span. -/
theorem complementGeometric_leastClearingExponent_le_factorial
    [Smooth (divisorToBase W (n + 1) f hf)] (hpd : ¬p ∣ d) (hd2 : 2 ≤ d)
    (hp : n + 1 < p) (m : ℕ) :
    ∃ h : ∃ t, Clears (complementGeometricPoleSubmodule W f hf S hd)
      (wittGriffithsNumeratorLattice S f hf hd) p m t,
      leastClearingExponent (complementGeometricPoleSubmodule W f hf S hd)
        (wittGriffithsNumeratorLattice S f hf hd) p m h ≤
          padicValNat p (m - 1).factorial := by
  rw [complementGeometricPoleFiltration_eq_numerator W S f hf h0 hd]
  exact complementNumerator_leastClearingExponent_le_factorial S f hf hd h0 hpd hd2 hp m

/-- The specified geometric pole inclusion holds through pole order `(n+1)*p`. -/
theorem complementGeometricPoleSubmodule_initial_poleExponent_clears
    [Smooth (divisorToBase W (n + 1) f hf)] (hpd : ¬p ∣ d) (hd2 : 2 ≤ d)
    (m : ℕ) (hm : 1 ≤ m) (hmp : m ≤ (n + 1) * p) :
    Clears (complementGeometricPoleSubmodule W f hf S hd)
      (complementGeometricPoleSubmodule W f hf S hd (n + 1)) p m
      (poleExponent p (n + 1) m) := by
  rw [complementGeometricPoleFiltration_eq_numerator W S f hf h0 hd]
  exact complementNumeratorPoleSubmodule_initial_poleExponent_clears
    S f hf hd h0 hpd hd2 m hm hmp

/-- The actual geometric least-clearing exponent satisfies the specified initial-range bound. -/
theorem complementGeometric_leastClearingExponent_le_initial_poleExponent
    [Smooth (divisorToBase W (n + 1) f hf)] (hpd : ¬p ∣ d) (hd2 : 2 ≤ d)
    (hp : n + 1 < p) (m : ℕ) (hm : 1 ≤ m) (hmp : m ≤ (n + 1) * p) :
    ∃ h : ∃ t, Clears (complementGeometricPoleSubmodule W f hf S hd)
      (wittGriffithsNumeratorLattice S f hf hd) p m t,
      leastClearingExponent (complementGeometricPoleSubmodule W f hf S hd)
        (wittGriffithsNumeratorLattice S f hf hd) p m h ≤ poleExponent p (n + 1) m := by
  rw [complementGeometricPoleFiltration_eq_numerator W S f hf h0 hd]
  exact complementNumerator_leastClearingExponent_le_initial_poleExponent
    S f hf hd h0 hpd hd2 hp m hm hmp

end Witt

end Projective.DifferentialForms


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
variable (hf : f.IsHomogeneous d) (h0 : f ≠ 0) (hd : 0 < d)
include f hf h0

/-- The actual geometric all-pole inclusion over the Witt fraction field.
The integral bounded representative and global generic primitive are proved. -/
theorem complementGeometricPoleSubmodule_all_poleExponent_clears
    [Smooth (divisorToBase W (n + 1) f hf)] (hpd : ¬p ∣ d) (hd2 : 2 ≤ d)
    (m : Nat) (hm : 1 ≤ m) :
    Clears (complementGeometricPoleSubmodule W f hf F hd)
      (complementGeometricPoleSubmodule W f hf F hd (n + 1)) p m
      (poleExponent p (n + 1) m) := by
  have _ := hpd
  have _ := hd2
  exact wittAllPoleGeometricClearing F f hf hd h0 m hm

/-- The specified geometric Griffiths-coordinate bound holds for every
positive pole order over the fraction field when the projective dimension is below p. -/
theorem complementGeometric_leastClearingExponent_le_all_poleExponent
    [Smooth (divisorToBase W (n + 1) f hf)] (hpd : ¬p ∣ d) (hd2 : 2 ≤ d)
    (hp : n + 1 < p) (m : Nat) (hm : 1 ≤ m) :
    ∃ h : ∃ t, Clears (complementGeometricPoleSubmodule W f hf F hd)
      (wittGriffithsNumeratorLattice F f hf hd) p m t,
      leastClearingExponent (complementGeometricPoleSubmodule W f hf F hd)
        (wittGriffithsNumeratorLattice F f hf hd) p m h ≤ poleExponent p (n + 1) m := by
  have hclear := complementGeometricPoleSubmodule_all_poleExponent_clears
    F f hf h0 hd hpd hd2 m hm
  rw [complementGeometricPoleSubmodule_projectiveDimension F f hf h0 hd hp] at hclear
  let h : ∃ t, Clears (complementGeometricPoleSubmodule W f hf F hd)
      (wittGriffithsNumeratorLattice F f hf hd) p m t :=
    ⟨poleExponent p (n + 1) m, hclear⟩
  exact ⟨h, (leastClearingExponent_le_iff h).mpr hclear⟩

end AllPoleFractionField

end Projective.DifferentialForms
