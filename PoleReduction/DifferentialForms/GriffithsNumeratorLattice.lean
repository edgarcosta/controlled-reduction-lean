import PoleReduction.DifferentialForms.MonomialJacobianSplitting
import PoleReduction.DifferentialForms.ComplementNumeratorReduction
import PoleReduction.DifferentialForms.ConditionalLeastExponent

/-! # Integral generation of the bounded numerator filtration

The selected special-fiber Jacobian monomials generate the actual global
numerator classes through every pole order whose preceding positive indices
are units. This concerns the displayed homogeneous numerator filtration.
It does not identify that filtration with all geometric bounded-pole sections,
and it does not assert independence of the selected cohomology classes.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial
open scoped BigOperators

namespace Projective.DifferentialForms

open Hypersurface Koszul
universe u
variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k]
variable [CharP k p] [PerfectRing k p]
variable (S : Type u) [CommRing S] [Algebra (WittVector p k) S] {n d : ℕ}

attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

local notation "W" => WittVector p k

local instance griffithsMonomialIndexFintype
    (f : MvPolynomial (Fin (n + 2)) (WittVector p k)) (q : ℤ) :
    Fintype (wittJacobianMonomialIndex f q) := Fintype.ofFinite _

variable (f : MvPolynomial (Fin (n + 2)) (WittVector p k))
variable (hf : f.IsHomogeneous d) (hd : 0 < d)

/-- A selected lifted monomial, regarded as an actual global de Rham class. -/
def wittGriffithsNumeratorClass (j : ℕ)
    (u : wittJacobianMonomialIndex (p := p) (k := k) f
      ((j : ℤ) * (d : ℤ) - (n + 2 : ℕ))) :
    (complementGlobalDeRhamComplex S (map (algebraMap W S) f)
      (hf.map (algebraMap W S)) hd).homology (n + 1) :=
  complementNumeratorClass W S f hf hd j
    (wittJacobianMonomialLift f ((j : ℤ) * (d : ℤ) - (n + 2 : ℕ)) u)

/-- The integral span of selected Griffiths monomial classes through pole order `m`. -/
def wittGriffithsNumeratorSubmodule (m : ℕ) :
    Submodule W ((complementGlobalDeRhamComplex S (map (algebraMap W S) f)
      (hf.map (algebraMap W S)) hd).homology (n + 1)) :=
  ⨆ (j : ℕ) (_ : j ≤ m), Submodule.span W
    (Set.range (wittGriffithsNumeratorClass S f hf hd j))

omit [CharP k p] [PerfectRing k p] in
/-- Each selected class at an allowed pole order belongs to its integral span. -/
theorem wittGriffithsNumeratorClass_mem {j m : ℕ} (hjm : j ≤ m)
    (u : wittJacobianMonomialIndex f ((j : ℤ) * (d : ℤ) - (n + 2 : ℕ))) :
    wittGriffithsNumeratorClass S f hf hd j u ∈
      wittGriffithsNumeratorSubmodule S f hf hd m := by
  have h : Submodule.span W (Set.range (wittGriffithsNumeratorClass S f hf hd j)) ≤
      wittGriffithsNumeratorSubmodule S f hf hd m :=
    le_iSup_of_le j (le_iSup_of_le hjm le_rfl)
  exact h (Submodule.subset_span ⟨u, rfl⟩)

omit [CharP k p] [PerfectRing k p] in
/-- All selected classes are displayed homogeneous numerator classes. -/
theorem wittGriffithsNumeratorSubmodule_le (m : ℕ) :
    wittGriffithsNumeratorSubmodule S f hf hd m ≤
      complementNumeratorPoleSubmodule W S f hf hd m := by
  apply iSup_le
  intro j
  apply iSup_le
  intro hj
  apply Submodule.span_le.mpr
  rintro z ⟨u, rfl⟩
  exact complementNumeratorClass_mem_poleSubmodule W S f hf hd hj _

/-- A monomial decomposition and one actual Jacobian reduction suffice for one
step of integral generation; at pole one all Jacobian coefficients have negative degree. -/
theorem complementNumeratorClass_mem_of_monomial_and_lower
    (L : Submodule W ((complementGlobalDeRhamComplex S (map (algebraMap W S) f)
      (hf.map (algebraMap W S)) hd).homology (n + 1)))
    (j : ℕ)
    (hmonomial : ∀ u, wittGriffithsNumeratorClass S f hf hd (j + 1) u ∈ L)
    (hlower : ∀ b : complementNumeratorSpace W n d j,
      complementNumeratorClass W S f hf hd j b ∈ L)
    (hunit : j = 0 ∨ IsUnit (j : W))
    (b : complementNumeratorSpace W n d (j + 1)) :
    complementNumeratorClass W S f hf hd (j + 1) b ∈ L := by
  classical
  let q : ℤ := ((j + 1 : ℕ) : ℤ) * (d : ℤ) - (n + 2 : ℕ)
  obtain ⟨c, a, ha, hsum⟩ := exists_witt_monomialJacobian_decomposition f hf q b
  let r : complementNumeratorSpace W n d (j + 1) :=
    ∑ u, c u • wittJacobianMonomialLift f q u
  have hrval : r.val = ∑ u, c u • (wittJacobianMonomialLift f q u).val := by
    simp only [r, Submodule.coe_sum, Submodule.coe_smul]
  have hr : complementNumeratorClass W S f hf hd (j + 1) r ∈ L := by
    change complementNumeratorClass W S f hf hd (j + 1)
      (∑ u, c u • wittJacobianMonomialLift f q u) ∈ L
    rw [map_sum]
    apply L.sum_mem
    intro u _
    rw [map_smul]
    exact L.smul_mem _ (hmonomial u)
  have hadegree : q - ((d - 1 : ℕ) : ℤ) =
      (j : ℤ) * (d : ℤ) - (n + 1 : ℕ) := by
    dsimp only [q]
    rw [Nat.cast_sub hd]
    push_cast
    ring
  have ha' : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((j : ℤ) * (d : ℤ) - (n + 1 : ℕ)) := by
    intro i
    simpa only [hadegree] using ha i
  have hsum' : ∑ i, a i * pderiv i f = (b - r).val := by
    change _ = b.val - r.val
    rw [hrval]
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hsum)
  have hrest : complementNumeratorClass W S f hf hd (j + 1) (b - r) ∈ L := by
    rcases hunit with rfl | hunit
    · have ha0 : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
          (-(n + 1 : ℕ)) := by
        simpa only [Nat.cast_zero, zero_mul, zero_sub] using ha'
      rw [complementNumeratorClass_jacobian_one_eq_zero W S f hf hd (b - r) a ha0 hsum']
      exact L.zero_mem
    · obtain ⟨u, hu⟩ := hunit
      have hinv : (↑(u⁻¹) : W) * (j : W) = 1 := by
        rw [← hu]
        exact Units.inv_mul u
      rw [complementNumeratorClass_jacobian_reduction_unit W S f hf hd j (b - r)
        a ha' hsum' (↑(u⁻¹) : W) hinv]
      exact L.smul_mem _ (hlower _)
  rw [map_sub] at hrest
  exact (L.sub_mem_iff_left hr).mp hrest

omit [PerfectRing k p] in
/-- Positive integral pole factors below the residue characteristic are units. -/
theorem witt_natCast_isUnit_of_pos_of_lt {j : ℕ} (hj : 0 < j) (hjp : j < p) :
    IsUnit (j : W) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have he : (j : W).coeff 0 = (j : k) :=
    map_natCast (WittVector.constantCoeff : W →+* k) j
  rw [he, ne_eq, CharP.cast_eq_zero_iff k p]
  exact Nat.not_dvd_of_pos_of_lt hj hjp

/-- Every bounded numerator class is an integral combination of the selected
monomials, provided the positive preceding pole indices are units. -/
theorem complementNumeratorClass_mem_wittGriffithsNumeratorSubmodule
    (m : ℕ) (hunit : ∀ j : ℕ, 0 < j → j < m → IsUnit (j : W))
    (j : ℕ) (hjm : j ≤ m) (b : complementNumeratorSpace W n d j) :
    complementNumeratorClass W S f hf hd j b ∈
      wittGriffithsNumeratorSubmodule S f hf hd m := by
  induction j with
  | zero =>
      have hb : b = 0 := complementNumeratorSpace_eq_zero_of_neg W 0 (by
        simp only [Nat.cast_zero, zero_mul, zero_sub]
        omega) b
      rw [hb, map_zero]
      exact Submodule.zero_mem _
  | succ j ih =>
      apply complementNumeratorClass_mem_of_monomial_and_lower S f hf hd _ j
        (fun u => wittGriffithsNumeratorClass_mem S f hf hd hjm u)
        (fun z => ih (Nat.le_of_succ_le hjm) z) _ b
      by_cases hj : j = 0
      · exact Or.inl hj
      · exact Or.inr (hunit j (Nat.pos_of_ne_zero hj) (Nat.lt_of_succ_le hjm))

/-- The selected monomial span is exactly the bounded actual numerator submodule. -/
theorem complementNumeratorPoleSubmodule_eq_wittGriffiths_of_units
    (m : ℕ) (hunit : ∀ j : ℕ, 0 < j → j < m → IsUnit (j : W)) :
    complementNumeratorPoleSubmodule W S f hf hd m =
      wittGriffithsNumeratorSubmodule S f hf hd m := by
  apply le_antisymm
  · apply iSup_le
    intro j
    apply iSup_le
    intro hjm
    rintro z ⟨b, rfl⟩
    exact complementNumeratorClass_mem_wittGriffithsNumeratorSubmodule S f hf hd m
      hunit j hjm b
  · exact wittGriffithsNumeratorSubmodule_le S f hf hd m

/-- In particular the integral generation assertion holds through every pole order at most `p`. -/
theorem complementNumeratorPoleSubmodule_eq_wittGriffiths
    (m : ℕ) (hmp : m ≤ p) :
    complementNumeratorPoleSubmodule W S f hf hd m =
      wittGriffithsNumeratorSubmodule S f hf hd m := by
  apply complementNumeratorPoleSubmodule_eq_wittGriffiths_of_units S f hf hd m
  intro j hj hjm
  exact witt_natCast_isUnit_of_pos_of_lt hj (lt_of_lt_of_le hjm hmp)

/-- At the Griffiths cutoff, the large-prime hypothesis supplies every unit needed
for integral generation of the displayed numerator filtration. -/
theorem complementNumeratorPoleSubmodule_projectiveDimension
    (hp : n + 1 < p) :
    complementNumeratorPoleSubmodule W S f hf hd (n + 1) =
      wittGriffithsNumeratorSubmodule S f hf hd (n + 1) :=
  complementNumeratorPoleSubmodule_eq_wittGriffiths S f hf hd (n + 1) hp.le

/-- A single finite index type for the chosen classes through pole order `m`. -/
def wittGriffithsNumeratorIndex (m : ℕ) :=
  Σ j : Fin (m + 1),
    wittJacobianMonomialIndex f ((j.val : ℤ) * (d : ℤ) - (n + 2 : ℕ))

instance wittGriffithsNumeratorIndex_finite (m : ℕ) :
    Finite (wittGriffithsNumeratorIndex (d := d) f m) := by
  unfold wittGriffithsNumeratorIndex
  infer_instance

/-- The finite family consists of the specified coefficient-one lifted monomials. -/
def wittGriffithsNumeratorFamily (m : ℕ)
    (u : wittGriffithsNumeratorIndex (d := d) f m) :=
  wittGriffithsNumeratorClass S f hf hd u.1.val u.2

omit [CharP k p] [PerfectRing k p] in
/-- The bounded selected span is the span of one finite monomial family. -/
theorem wittGriffithsNumeratorSubmodule_eq_span (m : ℕ) :
    wittGriffithsNumeratorSubmodule S f hf hd m =
      Submodule.span W (Set.range (wittGriffithsNumeratorFamily S f hf hd m)) := by
  apply le_antisymm
  · apply iSup_le
    intro j
    apply iSup_le
    intro hjm
    apply Submodule.span_le.mpr
    rintro z ⟨u, rfl⟩
    exact Submodule.subset_span ⟨⟨⟨j, Nat.lt_succ_of_le hjm⟩, u⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro z ⟨u, rfl⟩
    exact wittGriffithsNumeratorClass_mem S f hf hd (Nat.le_of_lt_succ u.1.isLt) u.2

/-- Every bounded numerator stage up to `p` is generated by this finite monomial family. -/
theorem complementNumeratorPoleSubmodule_eq_span_wittGriffiths
    (m : ℕ) (hmp : m ≤ p) :
    complementNumeratorPoleSubmodule W S f hf hd m =
      Submodule.span W (Set.range (wittGriffithsNumeratorFamily S f hf hd m)) := by
  rw [complementNumeratorPoleSubmodule_eq_wittGriffiths S f hf hd m hmp,
    wittGriffithsNumeratorSubmodule_eq_span]

/-- The specified integral span at the Griffiths cutoff. No independence is asserted. -/
abbrev wittGriffithsNumeratorLattice :=
  wittGriffithsNumeratorSubmodule S f hf hd (n + 1)

/-- The numerator-filtration instance of the inclusion required as `hA3`. -/
theorem complementNumerator_hA3 (hp : n + 1 < p) :
    complementNumeratorPoleSubmodule W S f hf hd (n + 1) ≤
      wittGriffithsNumeratorLattice S f hf hd :=
  (complementNumeratorPoleSubmodule_projectiveDimension S f hf hd hp).le

/-- For the actual numerator filtration and specified selected-monomial span,
the least-clearing bound needs only the sharp numerator pole inclusion `hA1`.
The low-pole inclusion is supplied by the proved integral generation theorem. -/
theorem complementNumerator_leastClearingExponent_le_poleExponent
    (hp : n + 1 < p) (m : ℕ) (hm : 1 ≤ m)
    (hA1 : ∀ l, 1 ≤ l → ∀ x ∈ complementNumeratorPoleSubmodule W S f hf hd l,
      ((p : W) ^ poleExponent p (n + 1) l) • x ∈
        complementNumeratorPoleSubmodule W S f hf hd (n + 1)) :
    ∃ h : ∃ t, Clears (complementNumeratorPoleSubmodule W S f hf hd)
      (wittGriffithsNumeratorLattice S f hf hd) p m t,
      leastClearingExponent (complementNumeratorPoleSubmodule W S f hf hd)
        (wittGriffithsNumeratorLattice S f hf hd) p m h ≤ poleExponent p (n + 1) m := by
  have hc : Clears (complementNumeratorPoleSubmodule W S f hf hd)
      (wittGriffithsNumeratorLattice S f hf hd) p m (poleExponent p (n + 1) m) :=
    clears_poleExponent hm hA1 (complementNumerator_hA3 S f hf hd hp)
  exact ⟨⟨_, hc⟩, (leastClearingExponent_le_iff _).mpr hc⟩

/-- The actual numerator least-clearing exponent vanishes up to `p`, conditional
only on the stated sharp numerator pole inclusion. -/
theorem complementNumerator_leastClearingExponent_eq_zero
    (hp : n + 1 < p) (m : ℕ) (hm : 1 ≤ m) (hmp : m ≤ p)
    (hA1 : ∀ l, 1 ≤ l → ∀ x ∈ complementNumeratorPoleSubmodule W S f hf hd l,
      ((p : W) ^ poleExponent p (n + 1) l) • x ∈
        complementNumeratorPoleSubmodule W S f hf hd (n + 1)) :
    ∃ h : ∃ t, Clears (complementNumeratorPoleSubmodule W S f hf hd)
      (wittGriffithsNumeratorLattice S f hf hd) p m t,
      leastClearingExponent (complementNumeratorPoleSubmodule W S f hf hd)
        (wittGriffithsNumeratorLattice S f hf hd) p m h = 0 := by
  obtain ⟨h, hle⟩ := complementNumerator_leastClearingExponent_le_poleExponent
    S f hf hd hp m hm hA1
  exact ⟨h, by rw [poleExponent_eq_zero_of_le (Fact.out : p.Prime).one_lt hmp] at hle
               omega⟩

end Projective.DifferentialForms
