import PoleReduction.Projective.GriffithsCohomologyBasis
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-! # Precision in the specified Griffiths coordinates

The lattice is the Witt span of the chosen residue-Jacobian monomial classes,
which form the specified Griffiths basis. A class is integral precisely when
every coordinate belongs to the image of the Witt ring in its fraction field.

`griffithsPhi` is the least nonnegative exponent clearing all integral
numerator classes at a given pole order. This is the convention intended by
Costa's Definition 1.6: read "positive" there as "nonnegative", since Lemma 1.7
gives zero at pole order one. Finite generation of each numerator stage and
coordinate denominator clearing give existence under the basis hypotheses at
every prime. The cutoff `n + 1 ≤ p` is used only for the stated upper bounds.

The filtration by pole order at most `m` equals the image of the numerator
space with displayed denominator `f ^ m`. Thus it gives the same precision
function as Definition 1.6, which imposes no noncancellation condition on the
numerator. The leading-digit formula is an arithmetic consequence of the
proved pole-exponent bound, not an additional geometric input.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Module AlgebraicGeometry
open scoped BigOperators

namespace Projective.DifferentialForms

open Hypersurface
universe u
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
variable (F : Type u) [Field F] [Algebra (WittVector p k) F]
  [IsFractionRing (WittVector p k) F] {n d : ℕ}
local notation "W" => WittVector p k
variable (f : MvPolynomial (Fin (n + 2)) (WittVector p k))
  (hf : f.IsHomogeneous d) (hd : 0 < d)

/-- The capped pole exponent clears the numerator filtration into the specified
Witt lattice. The cutoff only requires `n + 1 ≤ p`; neither `p ∤ d` nor `2 ≤ d`
is used. The zero pole stage is included because it is the zero submodule. -/
theorem complementNumeratorPoleSubmodule_poleExponent_clears_lattice (h0 : f ≠ 0)
    [Smooth (divisorToBase W (n + 1) f hf)] (hp : n + 1 ≤ p) (m : ℕ) :
    Clears (complementNumeratorPoleSubmodule W F f hf hd)
      (wittGriffithsNumeratorLattice F f hf hd) p m (poleExponent p (n + 1) m) := by
  by_cases hm : m = 0
  · subst m
    intro x hx
    have hx0 : x = 0 := by
      simpa only [complementNumeratorPoleSubmodule_zero, Submodule.mem_bot] using hx
    rw [hx0, smul_zero]
    exact Submodule.zero_mem _
  · have hclear := complementNumeratorPoleSubmodule_all_poleExponent_clears
      F f hf hd h0 m (by omega)
    rw [complementNumeratorPoleSubmodule_eq_wittGriffiths F f hf hd (n + 1) hp] at hclear
    exact hclear

variable (h0 : f ≠ 0)
  [hSmooth : Smooth (divisorToBase (WittVector p k) (n + 1) f hf)]
  (hpd : ¬p ∣ d)

/-- The specified integral lattice is exactly the Witt span of the specified
cohomology basis, with the selected monomial representatives unchanged. -/
theorem wittGriffithsNumeratorLattice_eq_span_basis :
    wittGriffithsNumeratorLattice F f hf hd =
      Submodule.span W (Set.range (wittGriffithsCohomologyBasis F f hf hd h0 hpd)) := by
  simpa only [wittGriffithsCohomologyBasis, Basis.coe_mk] using
    wittGriffithsNumeratorSubmodule_eq_span F f hf hd (n + 1)

/-- All coordinates of `p ^ t` times every integral numerator class of pole
order at most `m` are integral Witt scalars. -/
def GriffithsCoordinatesClear (m t : ℕ) : Prop :=
  ∀ x ∈ complementNumeratorPoleSubmodule W F f hf hd m,
    ∀ i, (wittGriffithsCohomologyBasis F f hf hd h0 hpd).repr
      (((p : W) ^ t) • x) i ∈ Set.range (algebraMap W F)

/-- Coordinate integrality is exactly clearing into the specified Witt lattice. -/
theorem griffithsCoordinatesClear_iff_clears (m t : ℕ) :
    GriffithsCoordinatesClear F f hf hd h0 hpd m t ↔
      Clears (complementNumeratorPoleSubmodule W F f hf hd)
        (wittGriffithsNumeratorLattice F f hf hd) p m t := by
  constructor
  · intro h x hx
    exact (mem_wittGriffithsNumeratorLattice_iff_coordinates F f hf hd h0 hpd _).mpr
      (h x hx)
  · intro h x hx
    exact (mem_wittGriffithsNumeratorLattice_iff_coordinates F f hf hd h0 hpd _).mp
      (h x hx)

/-- Testing the whole bounded-pole submodule is equivalent to testing all
integral numerators with displayed denominator `f ^ m`, as in Definition 1.6.
Denominator raising is already proved by `complementNumeratorClass_raise`. -/
theorem griffithsCoordinatesClear_iff_exact_pole (m t : ℕ) :
    GriffithsCoordinatesClear F f hf hd h0 hpd m t ↔
      ∀ b : complementNumeratorSpace W n d m,
        ∀ i, (wittGriffithsCohomologyBasis F f hf hd h0 hpd).repr
          (((p : W) ^ t) • complementNumeratorClass W F f hf hd m b) i ∈
            Set.range (algebraMap W F) := by
  constructor
  · intro h b
    exact h _ (complementNumeratorClass_mem_poleSubmodule W F f hf hd le_rfl b)
  · intro h x hx
    rw [complementNumeratorPoleSubmodule_eq_range W F f hf hd m] at hx
    obtain ⟨b, rfl⟩ := hx
    exact h b

/-- The capped pole exponent clears every specified Griffiths coordinate. -/
theorem griffithsCoordinatesClear_poleExponent (hp : n + 1 ≤ p) (m : ℕ) :
    GriffithsCoordinatesClear F f hf hd h0 hpd m (poleExponent p (n + 1) m) :=
  (griffithsCoordinatesClear_iff_clears F f hf hd h0 hpd m _).mpr
    (complementNumeratorPoleSubmodule_poleExponent_clears_lattice F f hf hd h0 hp m)

omit hSmooth in
/-- A common denominator for the coordinates of finite numerator generators
clears the whole stage into the Witt span of any finite field basis. -/
theorem exists_clears_span_basis {ι : Type*} [Finite ι]
    (B : Basis ι F ((complementGlobalDeRhamComplex F (map (algebraMap W F) f)
      (hf.map (algebraMap W F)) hd).homology (n + 1))) (m : ℕ) :
    ∃ t, Clears (complementNumeratorPoleSubmodule W F f hf hd)
      (Submodule.span W (Set.range B)) p m t := by
  classical
  let H := (complementGlobalDeRhamComplex F (map (algebraMap W F) f)
    (hf.map (algebraMap W F)) hd).homology (n + 1)
  let P : Submodule W H := complementNumeratorPoleSubmodule W F f hf hd m
  let L : Submodule W H := Submodule.span W (Set.range B)
  -- Clear one finite matrix: generators of the numerator stage versus basis coordinates.
  obtain ⟨s, hs⟩ := (Submodule.FG.of_finite : P.FG)
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors W) (fun z : s × ι => B.repr z.1.val z.2)
  have hgen (x : H) (hx : x ∈ s) : a.val • x ∈ L := by
    apply (B.mem_span_iff_repr_mem W _).mpr
    intro i
    change B.repr (a.val • x) i ∈ Set.range (algebraMap W F)
    rw [LinearMapClass.map_smul_of_tower, Finsupp.smul_apply]
    exact ha (⟨x, hx⟩, i)
  -- The inverse image of the lattice under scalar multiplication is a submodule.
  have hclear : ∀ x ∈ P, a.val • x ∈ L := by
    have hle : P ≤ L.comap (LinearMap.lsmul W H a.val) := by
      rw [← hs]
      exact Submodule.span_le.mpr hgen
    exact fun x hx => hle hx
  -- Cancel the unit part of the common denominator inside the Witt lattice.
  obtain ⟨t, u, hu⟩ := WittVector.exists_eq_pow_p_mul' a.val
    (mem_nonZeroDivisors_iff_ne_zero.mp a.property)
  have hcancel : (↑(u⁻¹) : W) * a.val = (p : W) ^ t := by
    rw [hu, mul_left_comm, Units.inv_mul, mul_one]
  refine ⟨t, ?_⟩
  intro x hx
  have hmem := L.smul_mem (↑(u⁻¹) : W) (hclear x hx)
  simpa only [← mul_smul, hcancel] using hmem

/-- Under the basis hypotheses, each numerator stage admits a clearing exponent.
Clear the finitely many coordinates of a finite generating set, then write
that common nonzero denominator as a power of `p` times a Witt unit. -/
theorem griffithsCoordinatesClear_exists (m : ℕ) :
    ∃ t, GriffithsCoordinatesClear F f hf hd h0 hpd m t := by
  obtain ⟨t, ht⟩ := exists_clears_span_basis F f hf hd
    (wittGriffithsCohomologyBasis F f hf hd h0 hpd) m
  rw [← wittGriffithsNumeratorLattice_eq_span_basis] at ht
  exact ⟨t, (griffithsCoordinatesClear_iff_clears F f hf hd h0 hpd m t).mpr ht⟩

/-- Costa's precision function, with nonnegative exponents, for the specified
Griffiths basis. Existence holds at every prime, and the definition minimizes
coordinate integrality rather than a chosen reduction procedure. -/
def griffithsPhi (m : ℕ) : ℕ := by
  classical
  exact Nat.find (griffithsCoordinatesClear_exists F f hf hd h0 hpd m)

/-- The exponent selected by `griffithsPhi` clears every Griffiths coordinate. -/
theorem griffithsCoordinatesClear_phi (m : ℕ) :
    GriffithsCoordinatesClear F f hf hd h0 hpd m (griffithsPhi F f hf hd h0 hpd m) := by
  classical
  exact Nat.find_spec (griffithsCoordinatesClear_exists F f hf hd h0 hpd m)

/-- The coordinate definition gives the existing least lattice-clearing exponent,
independently of which proof of existence is supplied to that exponent. -/
theorem griffithsPhi_eq_leastClearingExponent (m : ℕ)
    (h : ∃ t, Clears (complementNumeratorPoleSubmodule W F f hf hd)
      (wittGriffithsNumeratorLattice F f hf hd) p m t) :
    griffithsPhi F f hf hd h0 hpd m =
      leastClearingExponent (complementNumeratorPoleSubmodule W F f hf hd)
        (wittGriffithsNumeratorLattice F f hf hd) p m h := by
  classical
  apply Nat.le_antisymm
  · exact Nat.find_min' (griffithsCoordinatesClear_exists F f hf hd h0 hpd m)
      ((griffithsCoordinatesClear_iff_clears F f hf hd h0 hpd m _).mpr
        (clears_leastClearingExponent h))
  · exact (leastClearingExponent_le_iff h).mpr
      ((griffithsCoordinatesClear_iff_clears F f hf hd h0 hpd m _).mp
        (griffithsCoordinatesClear_phi F f hf hd h0 hpd m))

/-- An exponent clears every coordinate exactly when it is at least `griffithsPhi`. -/
theorem griffithsPhi_le_iff (m t : ℕ) :
    griffithsPhi F f hf hd h0 hpd m ≤ t ↔
      GriffithsCoordinatesClear F f hf hd h0 hpd m t := by
  constructor
  · intro h
    exact (griffithsCoordinatesClear_iff_clears F f hf hd h0 hpd m t).mpr
      (((griffithsCoordinatesClear_iff_clears F f hf hd h0 hpd m _).mp
        (griffithsCoordinatesClear_phi F f hf hd h0 hpd m)).mono h)
  · intro h
    classical
    exact Nat.find_min' (griffithsCoordinatesClear_exists F f hf hd h0 hpd m) h

/-- The thesis's precision function increases with the pole filtration. -/
theorem griffithsPhi_monotone : Monotone (griffithsPhi F f hf hd h0 hpd) := by
  intro a b hab
  apply (griffithsPhi_le_iff F f hf hd h0 hpd a _).mpr
  intro x hx
  exact griffithsCoordinatesClear_phi F f hf hd h0 hpd b x
    (complementNumeratorPoleSubmodule_mono W F f hf hd hab hx)

/-- The precision function is at most the proved capped pole exponent, with no
existential wrapper and no unnecessary lower bound on the degree. -/
theorem griffithsPhi_le_poleExponent (hp : n + 1 ≤ p) (m : ℕ) :
    griffithsPhi F f hf hd h0 hpd m ≤ poleExponent p (n + 1) m :=
  (griffithsPhi_le_iff F f hf hd h0 hpd m _).mpr
    (griffithsCoordinatesClear_poleExponent F f hf hd h0 hpd hp m)

/-- In the zero range, every integral numerator already has integral coordinates. -/
theorem griffithsPhi_eq_zero_of_le (hp : n + 1 ≤ p) (m : ℕ) (hm : m ≤ p) :
    griffithsPhi F f hf hd h0 hpd m = 0 := by
  have h := griffithsPhi_le_poleExponent F f hf hd h0 hpd hp m
  rw [poleExponent_eq_zero_of_le (Fact.out : p.Prime).one_lt hm] at h
  exact Nat.eq_zero_of_le_zero h

/-- For `m > p`, the leading base-`p` digit of `m - 1` gives an explicit
precision bound. Here `n` is one less than the projective dimension. -/
theorem griffithsPhi_le_log (hp : n + 1 ≤ p) (m : ℕ) (hm : p < m) :
    griffithsPhi F f hf hd h0 hpd m ≤
      (Nat.log p (m - 1) - 1) * n + min n ((m - 1) / p ^ Nat.log p (m - 1)) := by
  calc
    griffithsPhi F f hf hd h0 hpd m ≤ poleExponent p (n + 1) m :=
      griffithsPhi_le_poleExponent F f hf hd h0 hpd hp m
    _ = _ := by
      simpa only [Nat.add_sub_cancel] using
        (poleExponent_eq_log (p := p) (n := n + 1) (m := m)
          (Fact.out : p.Prime).one_lt (by omega) hm)

/-- The proved precision bound implies the logarithmic sum of Costa's
Proposition 1.8 in the present cutoff range; this uses only the arithmetic
comparison with `poleExponent`, not the literature result as a premise. -/
theorem griffithsPhi_le_log_sum (hp : n + 1 ≤ p) (m : ℕ) :
    griffithsPhi F f hf hd h0 hpd m ≤
      ∑ i ∈ Finset.Icc 1 (n + 1), Nat.log p (max 1 (m - i)) :=
  (griffithsPhi_le_poleExponent F f hf hd h0 hpd hp m).trans
    (poleExponent_le_log_sum (Fact.out : p.Prime).one_lt)

namespace GriffithsLiftingFamily

variable {f}
variable (B : GriffithsLiftingFamily d f)

local notation "P" => complementNumeratorPoleSubmodule W F f hf hd
local notation "L" => Submodule.span W (Set.range (B.family F hf hd))
local notation "basis" => B.cohomologyBasis F hf hd h0 hpd

include h0 hpd

theorem clears_exists (m : ℕ) : ∃ t, Clears P L p m t := by
  simpa only [show (⇑basis) = B.family F hf hd from funext (B.cohomologyBasis_apply F hf hd h0 hpd)]
    using exists_clears_span_basis F f hf hd basis m

/-- The least exponent clearing the numerator stage into this family's Witt span. -/
def phi (m : ℕ) : ℕ :=
  leastClearingExponent P L p m (B.clears_exists F hf hd h0 hpd m)

theorem phi_le_iff_coordinates (m t : ℕ) :
    B.phi F hf hd h0 hpd m ≤ t ↔
      ∀ x ∈ P m, ∀ i, (basis).repr (((p : W) ^ t) • x) i ∈ Set.range (algebraMap W F) := by
  rw [phi, leastClearingExponent_le_iff]
  unfold Clears
  rw [← show (⇑basis) = B.family F hf hd from funext (B.cohomologyBasis_apply F hf hd h0 hpd)]
  simp only [(basis).mem_span_iff_repr_mem W]

theorem phi_le_iff_exact_pole (m t : ℕ) :
    B.phi F hf hd h0 hpd m ≤ t ↔
      ∀ b : complementNumeratorSpace W n d m, ∀ i,
        (basis).repr (((p : W) ^ t) • complementNumeratorClass W F f hf hd m b) i ∈
          Set.range (algebraMap W F) := by
  rw [B.phi_le_iff_coordinates F hf hd h0 hpd m t, complementNumeratorPoleSubmodule_eq_range]
  exact ⟨fun h b => h _ ⟨b, rfl⟩, fun h _ ⟨b, hb⟩ => hb ▸ h b⟩

theorem phi_monotone : Monotone (B.phi F hf hd h0 hpd) := by
  intro a b hab
  apply (leastClearingExponent_le_iff _).mpr
  intro x hx
  exact clears_leastClearingExponent (B.clears_exists F hf hd h0 hpd b) x
    (complementNumeratorPoleSubmodule_mono W F f hf hd hab hx)

theorem phi_le_poleExponent (hp : n + 1 ≤ p) (m : ℕ) :
    B.phi F hf hd h0 hpd m ≤ poleExponent p (n + 1) m := by
  apply (leastClearingExponent_le_iff _).mpr
  rw [B.span_eq_lattice F hf hd hp]
  exact complementNumeratorPoleSubmodule_poleExponent_clears_lattice F f hf hd h0 hp m

/-- Scaled geometric pole classes have integral coordinates in the supplied basis. -/
theorem geometric_coordinates (hp : n + 1 ≤ p) (m : ℕ) :
    ∀ x ∈ complementGeometricPoleSubmodule W f hf F hd m,
      ∀ i, (basis).repr (((p : W) ^ poleExponent p (n + 1) m) • x) i ∈
        Set.range (algebraMap W F) := by
  rw [complementGeometricPoleFiltration_eq_numerator W F f hf h0 hd]
  exact (B.phi_le_iff_coordinates F hf hd h0 hpd m _).mp
    (B.phi_le_poleExponent F hf hd h0 hpd hp m)

theorem phi_eq_zero_of_le (hp : n + 1 ≤ p) (m : ℕ) (hm : m ≤ p) :
    B.phi F hf hd h0 hpd m = 0 := by
  have h := B.phi_le_poleExponent F hf hd h0 hpd hp m
  rw [poleExponent_eq_zero_of_le (Fact.out : p.Prime).one_lt hm] at h
  exact Nat.eq_zero_of_le_zero h

theorem phi_le_log (hp : n + 1 ≤ p) (m : ℕ) (hm : p < m) :
    B.phi F hf hd h0 hpd m ≤
      (Nat.log p (m - 1) - 1) * n + min n ((m - 1) / p ^ Nat.log p (m - 1)) := by
  apply (B.phi_le_poleExponent F hf hd h0 hpd hp m).trans_eq
  simpa only [Nat.add_sub_cancel] using
    poleExponent_eq_log (p := p) (n := n + 1) (m := m) (Fact.out : p.Prime).one_lt (by omega) hm

theorem phi_le_log_sum (hp : n + 1 ≤ p) (m : ℕ) :
    B.phi F hf hd h0 hpd m ≤ ∑ i ∈ Finset.Icc 1 (n + 1), Nat.log p (max 1 (m - i)) :=
  (B.phi_le_poleExponent F hf hd h0 hpd hp m).trans
    (poleExponent_le_log_sum (Fact.out : p.Prime).one_lt)

end GriffithsLiftingFamily
end Projective.DifferentialForms
