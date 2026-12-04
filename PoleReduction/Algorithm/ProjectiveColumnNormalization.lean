import PoleReduction.Algorithm.ProjectiveTerminalCoordinates
import PoleReduction.Algorithm.ProjectiveSparseCongruence
import PoleReduction.Algorithm.ExactModularDivision

/-!
# Exact normalization of finite projective columns

The carried vector is computed before division. Series integrality and the
tail bound put its class in `p^eta L`, so its computed coordinates are divisible.
Writing the common factorial as `p^v * u` identifies exact division and unit
inversion with multiplication by `p^(N-1)/A`, where `N = n + 1`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open MvPolynomial Koszul DifferentialForms Module FrobeniusColumn
open scoped BigOperators

attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

variable (C : CoefficientInput.{0}) {n d : Nat}
local notation "W" => WittVector C.p C.k

def projectiveDenominator (m cutoff : Nat) : Nat :=
  (C.p * (cutoff + m - 1) - 1).factorial

def projectiveDivisionLoss (m cutoff : Nat) : Nat :=
  padicValNat C.p (projectiveDenominator C m cutoff) + 1 - m

theorem projectiveDivisionLoss_bounds {m cutoff r M : Nat}
    (hm : 1 ≤ m) (hc : 1 ≤ cutoff)
    (hM : r + padicValNat C.p (projectiveDenominator C m cutoff) + 1 - m ≤ M) :
    m - 1 ≤ padicValNat C.p (projectiveDenominator C m cutoff) ∧
      (projectiveDivisionLoss C m cutoff : Int) =
        (padicValNat C.p (projectiveDenominator C m cutoff) : Int) - m + 1 ∧
      r + projectiveDivisionLoss C m cutoff ≤ M := by
  have h := workingPrecision_summand_cast (r := 0) C.prime.out hm hc
  dsimp only [projectiveDenominator, projectiveDivisionLoss] at *
  omega

theorem projectiveDivisionLoss_nonneg {m cutoff : Nat} (hm : 1 ≤ m) (hc : 1 ≤ cutoff) :
    0 ≤ (padicValNat C.p (projectiveDenominator C m cutoff) : Int) - m + 1 := by
  have h := projectiveDivisionLoss_bounds C (r := 0) hm hc (le_refl _)
  omega

theorem projectiveDivisionLoss_le_workingPrecision (r cutoff : Nat → Nat) {m : Nat}
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hc : 1 ≤ cutoff m) :
    r m + projectiveDivisionLoss C m (cutoff m) ≤ workingPrecision C.p n r cutoff :=
  (projectiveDivisionLoss_bounds C hm hc (le_workingPrecision r cutoff hm hmn)).2.2

private theorem denominatorUnit_nonzero (m cutoff : Nat) :
    ((projectiveDenominator C m cutoff).divMaxPow C.p : C.k) ≠ 0 := by
  rw [ne_eq, CharP.cast_eq_zero_iff C.k C.p]
  exact Nat.not_dvd_divMaxPow C.prime.out.one_lt (Nat.factorial_ne_zero _)

/-- Recursive Witt inversion fixes the unit part of the common factorial. -/
def projectiveDenominatorUnit (m cutoff : Nat) : Wˣ :=
  WittVector.mkUnit (a := Units.mk0 _ (denominatorUnit_nonzero C m cutoff))
    (map_natCast (WittVector.constantCoeff : W →+* C.k) _)

theorem projectiveDenominator_factorization (m cutoff : Nat) :
    (projectiveDenominator C m cutoff : W) =
      (C.p : W) ^ padicValNat C.p (projectiveDenominator C m cutoff) *
        (projectiveDenominatorUnit C m cutoff : W) := by
  change _ = (C.p : W) ^ padicValNat C.p (projectiveDenominator C m cutoff) *
    ((projectiveDenominator C m cutoff).divMaxPow C.p : W)
  simpa only [Nat.cast_mul, Nat.cast_pow] using
    congrArg (fun a : Nat => (a : W))
      (Nat.pow_padicValNat_mul_divMaxPow C.p (projectiveDenominator C m cutoff)).symm

/-- Divide in the finite ring, invert the unit part, and restore the column weight. -/
def normalizedProjectiveColumn {ι : Type*} (N m cutoff r M : Nat)
    (hM : r + projectiveDivisionLoss C m cutoff ≤ M)
    (x : ι → A C M)
    (hx : ∀ i, (C.p : A C M) ^ projectiveDivisionLoss C m cutoff ∣ x i) :
    ι → A C (N - m + r) :=
  fun i => multiplyPrimePower C (e := N - m) (M := N - m + r)
    (TruncatedWittVector.truncate
      (show N - m + r - (N - m) ≤ M - projectiveDivisionLoss C m cutoff by omega)
      ((unitInverse C
        ((projectiveDenominator C m cutoff).divMaxPow C.p :
          A C (M - projectiveDivisionLoss C m cutoff))).getD 0 *
        dividePrimePower C (show projectiveDivisionLoss C m cutoff ≤ M by omega) ⟨x i, hx i⟩))

private theorem denominator_inverse_truncate (m cutoff j : Nat) :
    (unitInverse C ((projectiveDenominator C m cutoff).divMaxPow C.p : A C j)).getD 0 =
      WittVector.truncate j (↑(projectiveDenominatorUnit C m cutoff)⁻¹ : W) := by
  let u := projectiveDenominatorUnit C m cutoff
  have hu : (u : W) = ((projectiveDenominator C m cutoff).divMaxPow C.p : W) := rfl
  have hmul : ((projectiveDenominator C m cutoff).divMaxPow C.p : A C j) *
      WittVector.truncate j (↑u⁻¹ : W) = 1 := by
    rw [← map_natCast (WittVector.truncate (p := C.p) (R := C.k) j), ← hu,
      ← map_mul, Units.mul_inv, map_one]
  obtain ⟨v, hv, he⟩ := unitInverse_spec C _ (IsUnit.of_mul_eq_one _ hmul)
  rw [hv, Option.getD_some]
  calc
    v = v * (((projectiveDenominator C m cutoff).divMaxPow C.p : A C j) *
        WittVector.truncate j (↑u⁻¹ : W)) := by rw [hmul, mul_one]
    _ = _ := by rw [← mul_assoc, mul_comm v, he, one_mul]

/-- Exact division agrees with every integral quotient of the lifted vector. -/
theorem normalizedProjectiveColumn_truncate {ι : Type*} (N m cutoff r M : Nat)
    (hM : r + projectiveDivisionLoss C m cutoff ≤ M) (x : ι → A C M)
    (hx : ∀ i, (C.p : A C M) ^ projectiveDivisionLoss C m cutoff ∣ x i)
    (z : ι → W)
    (hz : ∀ i, x i = WittVector.truncate M ((C.p : W) ^ projectiveDivisionLoss C m cutoff * z i))
    (i : ι) :
    normalizedProjectiveColumn C N m cutoff r M hM x hx i =
      WittVector.truncate (N - m + r)
        ((C.p : W) ^ (N - m) * ((↑(projectiveDenominatorUnit C m cutoff)⁻¹ : W) * z i)) := by
  have he : projectiveDivisionLoss C m cutoff ≤ M := by omega
  have hdiv := dividePrimePower_spec C he ⟨x i, hx i⟩ (z i) (hz i)
  simp only [normalizedProjectiveColumn, hdiv, denominator_inverse_truncate]
  rw [← map_mul, TruncatedWittVector.truncate_wittVector_truncate]
  simpa only [Nat.add_sub_cancel_left] using
    multiplyPrimePower_truncate C (e := N - m) (M := N - m + r)
      (Nat.le_add_right _ _) ((↑(projectiveDenominatorUnit C m cutoff)⁻¹ : W) * z i)

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Put one homogeneous block in its displayed terminal pole. -/
def terminalBlockInput (j : Fin (n + 2))
    (b : complementNumeratorSpace R n d j.val) :
    TerminalInputIndex (n := n) (d := d) → R :=
  fun col => if col.1 = j then b.val.coeff
    (homogeneousMonomialIndex (n + 1)
      ((col.1.val : Int) * d - (n + 2 : Nat)) col.2).val else 0

theorem terminalBlockInput_map (φ : R →+* S) (j : Fin (n + 2))
    (b : complementNumeratorSpace R n d j.val) :
    terminalBlockInput j (mapHomogeneous φ _ b) = fun col => φ (terminalBlockInput j b col) := by
  funext col
  by_cases h : col.1 = j
  · simp [terminalBlockInput, h, mapHomogeneous, coeff_map]
  · simp [terminalBlockInput, h]

variable (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k))

/-- Convert all carried blocks by the computed finite terminal matrix. -/
def projectiveCarriedVector {cutoff M : Nat}
    (out : Fin cutoff → (j : Nat) × complementNumeratorSpace (A C M) n d j)
    (hout : ∀ i, (out i).1 ≤ n + 1) : ComputedGriffithsIndex C (d := d) f → A C M :=
  ∑ i, (terminalCoordinates C (d := d) f M).mulVec
    (terminalBlockInput ⟨(out i).1, Nat.lt_succ_of_le (hout i)⟩ (out i).2)

/-- An integral lift of the same terminal matrix calculation. -/
def projectiveCarriedLift (hp : n + 1 < C.p) {cutoff M : Nat}
    (out : Fin cutoff → (j : Nat) × complementNumeratorSpace (A C M) n d j)
    (hout : ∀ i, (out i).1 ≤ n + 1) : ComputedGriffithsIndex C (d := d) f → W :=
  ∑ i, (exactTerminalCoordinates C (d := d) f hp).mulVec
    (terminalBlockInput ⟨(out i).1, Nat.lt_succ_of_le (hout i)⟩
      (homogeneousRepresentative C (n + 1) _ (out i).2))

theorem projectiveCarriedVector_truncate (hp : n + 1 < C.p) {cutoff M : Nat}
    (out : Fin cutoff → (j : Nat) × complementNumeratorSpace (A C M) n d j)
    (hout : ∀ i, (out i).1 ≤ n + 1) :
    projectiveCarriedVector C f out hout =
      fun j => WittVector.truncate M (projectiveCarriedLift C f hp out hout j) := by
  classical
  rw [projectiveCarriedVector, terminalCoordinates_truncate C f hp M]
  funext j
  simp only [projectiveCarriedLift, Finset.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he := terminalBlockInput_map (WittVector.truncate (p := C.p) (R := C.k) M)
    (⟨(out i).1, Nat.lt_succ_of_le (hout i)⟩ : Fin (n + 2))
    (homogeneousRepresentative C (n + 1) _ (out i).2)
  rw [homogeneousRepresentative_truncate] at he
  rw [he]
  exact (RingHom.map_mulVec (WittVector.truncate M) _ _ j).symm

variable (F : Type) [Field F] [Algebra (WittVector C.p C.k) F]
  [IsFractionRing (WittVector C.p C.k) F]
variable (hf : f.IsHomogeneous d) (hd : 0 < d)

local notation "cl" => complementNumeratorClass W F f hf hd
local notation "L" => wittGriffithsNumeratorLattice F f hf hd
local notation "H" => HomologicalComplex.homology (C := ModuleCat F)
  (complementGlobalDeRhamComplex F (map (algebraMap W F) f) (hf.map _) hd) (n + 1)

omit [IsFractionRing (WittVector C.p C.k) F] in
theorem terminalBlockInput_spec (hp : n + 1 < C.p) (j : Fin (n + 2))
    (b : complementNumeratorSpace W n d j.val) :
    terminalClassMap C f F hf hd
      ((exactTerminalCoordinates C (d := d) f hp).mulVec (terminalBlockInput j b)) =
        cl j.val b := by
  classical
  rw [exactTerminalCoordinates_spec C f F hf hd hp]
  have he (a : Fin (n + 2)) :
      cl a.val (homogeneousSynthesis W (n + 1) _
        (fun col => terminalBlockInput j b ⟨a, col⟩)) =
        if a = j then cl j.val b else 0 := by
    by_cases h : a = j
    · subst a
      simp only [terminalBlockInput, ↓reduceIte]
      change cl j.val ((homogeneousCoefficientCoordinates W (n + 1) _)
        ((homogeneousCoefficientCoordinates W (n + 1) _).symm b)) = _
      rw [LinearEquiv.apply_symm_apply]
    · simp [terminalBlockInput, h, homogeneousSynthesis]
  simp_rw [he]
  simp

omit [IsFractionRing (WittVector C.p C.k) F] in
theorem projectiveCarriedLift_spec (hd2 : 2 ≤ d) (hp : n + 1 < C.p) {cutoff M : Nat}
    (out : Fin cutoff → (j : Nat) × complementNumeratorSpace (A C M) n d j)
    (hout : ∀ i, (out i).1 ≤ n + 1) :
    terminalClassMap C f F hf hd (projectiveCarriedLift C f hp out hout) =
      projectiveCarriedClass C f hd2 F hf out := by
  classical
  rw [projectiveCarriedLift, map_sum, projectiveCarriedClass]
  apply Finset.sum_congr rfl
  intro i _
  exact terminalBlockInput_spec C f F hf hd hp _ _

variable (T : Finset (Fin (n + 2))) (hT : T.Nonempty) (hd2 : 2 ≤ d) (hcard : T.card ≤ d)

/-- Evaluate and reduce the sparse numerators at working precision `M`. -/
def projectiveCarriedBlocks (M m cutoff : Nat)
    (b : complementNumeratorSpace W n d m) :
    Fin cutoff → (j : Nat) × complementNumeratorSpace (A C M) n d j :=
  finiteProjectiveCarried C f T hT hd2 hcard M (projectiveDenominator C m cutoff)
    (fun i => C.p * (m + i.val))
    (fun i => mapHomogeneous (WittVector.truncate M) _
      (finiteProjectiveSparseLift C (d := d) M m cutoff
        (map (WittVector.truncate M) f) (map (WittVector.truncate M) b.val) i))

theorem projectiveCarriedBlocks_pole (M m cutoff : Nat)
    (b : complementNumeratorSpace W n d m) (i : Fin cutoff) :
    (projectiveCarriedBlocks C f T hT hd2 hcard M m cutoff b i).1 ≤ n + 1 :=
  finiteProjectiveCarried_pole C f T hT hd2 hcard _ _ _ _ i

local notation "out" => projectiveCarriedBlocks C f T hT hd2 hcard
local notation "bound" => projectiveCarriedBlocks_pole C f T hT hd2 hcard
local notation "carried" M:max m:max cutoff:max b:max =>
  projectiveCarriedClass C f hd2 F hf (out M m cutoff b)

variable (h0 : f ≠ 0)
  [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector C.p C.k) (n + 1) f hf)]
  (hcheck : controlledRankCheck C f T d = true)

omit [IsFractionRing (WittVector C.p C.k) F]
  [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector C.p C.k) (n + 1) f hf)] in
include hT hcard hcheck in
/-- Source congruences and the reduction invariant prove the carried-class error. -/
theorem projectiveCarried_rounding (hp : n + 1 < C.p) (M m cutoff : Nat)
    (b : complementNumeratorSpace W n d m) :
    carried M m cutoff b - (projectiveDenominator C m cutoff : W) •
      (∑ i : Fin cutoff, lemma110Term F f hf hd m cutoff b i.val) ∈
        powerLattice L C.p M := by
  classical
  let a := fun i : Fin cutoff => finiteProjectiveSparseLift C (d := d) M m cutoff
    (map (WittVector.truncate M) f) (map (WittVector.truncate M) b.val) i
  have hdiv (i : Fin cutoff) : (C.p * (m + i.val) - 1).factorial ∣
      projectiveDenominator C m cutoff := by
    apply Nat.factorial_dvd_factorial
    have hi := i.isLt
    have hmul := Nat.mul_le_mul_left C.p (show m + i.val ≤ cutoff + m - 1 by omega)
    omega
  have hr := finiteProjectiveCarried_source_congr C f T hT hd2 hcard F hf
    hcheck hp M (projectiveDenominator C m cutoff)
    (fun i : Fin cutoff => C.p * (m + i.val)) a hdiv
  have he : (projectiveDenominator C m cutoff : W) •
      (∑ i : Fin cutoff, cl (C.p * (m + i.val)) (a i) -
        ∑ i : Fin cutoff, lemma110Term F f hf hd m cutoff b i.val) ∈
        powerLattice L C.p M := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    apply Submodule.sum_mem
    intro i _
    exact projectiveSourceError_carried C f T hT hd2 hcard F hf hcheck hp
      M (projectiveDenominator C m cutoff) _ (hdiv i) _
      (finiteProjectiveSparse_class_congr C F f hf hd M m cutoff b i)
  have h := (powerLattice L C.p M).add_mem hr he
  simpa only [smul_sub, sub_add_sub_cancel, projectiveCarriedBlocks, a] using h

include h0 hT hcard hcheck in
/-- The actual Dwork series and the proved carried invariant give the column error. -/
theorem projectiveCarried_precision (hp : n + 1 < C.p)
    {M m cutoff r : Nat} (hm : 1 ≤ m) (hmn : m ≤ n + 1)
    (b : complementNumeratorSpace W n d m)
    (hgap : r ≤ frobeniusGap C.p (n + 1) (m + cutoff))
    (hM : r + padicValNat C.p (projectiveDenominator C m cutoff) + 1 - m ≤ M) :
    (C.p : W) ^ (n + 1 - m) • dworkSeries F f hf hd m b -
      ((C.p : F) ^ n / (projectiveDenominator C m cutoff : F)) • carried M m cutoff b ∈
        powerLattice L C.p (n + 1 - m + r) := by
  classical
  have : CharZero F := wittFractionField_charZero (p := C.p) (k := C.k) F
  have hfactor : (projectiveDenominator C m cutoff : F) =
      (C.p : F) ^ padicValNat C.p (projectiveDenominator C m cutoff) *
        algebraMap W F (projectiveDenominatorUnit C m cutoff : W) := by
    simpa only [map_natCast, map_pow, map_mul] using
      congrArg (algebraMap W F) (projectiveDenominator_factorization C m cutoff)
  apply working_precision_of_reduction (R := W) (K := F)
    (Nat.cast_ne_zero.mpr C.prime.out.ne_zero) hm hmn
    (fun i _ => wittIntegralReduction F f hf hd h0 hp (m + i) (by omega))
    (complementNumeratorPoleSubmodule_projectiveDimension F f hf hd hp).le
    (projectiveDenominatorUnit C m cutoff) hfactor hM
      (a := lemma110Term F f hf hd m cutoff b)
      (b := lemma110Term F f hf hd m cutoff b)
  · rw [lemma110_regroup F f hf hd m cutoff b]
    exact truncation C.prime.out hp hm
      (fun t _ => complementNumeratorPoleSubmodule_poleExponent_clears_lattice
        F f hf hd h0 hp.le t) (expansion_dworkSeries F f hf hd h0 hp hm b) hgap
  · intro i _
    simp only [sub_self]
    exact Submodule.zero_mem _
  · rw [← Fin.sum_univ_eq_sum_range]
    exact projectiveCarried_rounding C f F hf hd T hT hd2 hcard hcheck hp M m cutoff b

variable (hpd : ¬C.p ∣ d)

include h0 hpd in
private theorem terminalClassMap_mem_power_iff (hp : n + 1 < C.p)
    (x : ComputedGriffithsIndex C (d := d) f → W) (e : Nat) :
    terminalClassMap C f F hf hd x ∈ powerLattice L C.p e ↔
      ∀ i, (C.p : W) ^ e ∣ x i := by
  classical
  constructor
  · rintro ⟨z, hz, he⟩
    let B := computedGriffithsBasis C f F hf hd h0 hpd hp
    let y := fun i => B.repr ⟨z, hz⟩ i
    have hy : terminalClassMap C f F hf hd y = z := by
      have h := congrArg Subtype.val (B.sum_repr ⟨z, hz⟩)
      simpa only [terminalClassMap, Fintype.linearCombination_apply,
        Submodule.coe_sum, Submodule.coe_smul, B, computedGriffithsBasis_apply, y] using h
    have hx : (C.p : W) ^ e • y = x := by
      have hli := computedGriffithsFamily_linearIndependent C f F hf hd h0 hpd hp
      apply hli.fintypeLinearCombination_injective
      change terminalClassMap C f F hf hd ((C.p : W) ^ e • y) = _
      rw [map_smul, hy]
      exact he
    intro i
    exact ⟨y i, (congrFun hx i).symm⟩
  · intro hx
    have hmem : ∀ i, (x i) • computedGriffithsFamily C f F hf hd i ∈ powerLattice L C.p e := by
      intro i
      obtain ⟨z, hz⟩ := hx i
      rw [hz, mul_smul]
      refine ⟨z • computedGriffithsFamily C f F hf hd i, ?_, rfl⟩
      apply Submodule.smul_mem L
      rw [← computedGriffithsFamily_span C f F hf hd hp]
      exact Submodule.subset_span (Set.mem_range_self i)
    exact Submodule.sum_mem _ (fun i _ => hmem i)

theorem projectiveNormalization_scalar {m cutoff : Nat}
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hc : 1 ≤ cutoff) :
    ((C.p : F) ^ n / (projectiveDenominator C m cutoff : F)) *
      ((C.p : F) ^ projectiveDivisionLoss C m cutoff *
        algebraMap W F (projectiveDenominatorUnit C m cutoff : W)) =
      (C.p : F) ^ (n + 1 - m) := by
  have : CharZero F := wittFractionField_charZero (p := C.p) (k := C.k) F
  have hA : (projectiveDenominator C m cutoff : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hbounds := projectiveDivisionLoss_bounds C (r := 0) hm hc (le_refl _)
  have hfactor := congrArg (algebraMap W F) (projectiveDenominator_factorization C m cutoff)
  simp only [map_natCast, map_mul, map_pow] at hfactor
  rw [div_mul_eq_mul_div, div_eq_iff hA, hfactor]
  have he : n + projectiveDivisionLoss C m cutoff =
      n + 1 - m + padicValNat C.p (projectiveDenominator C m cutoff) := by omega
  rw [← mul_assoc, ← pow_add, he, pow_add, mul_assoc]

include F hf hd h0 hT hcard hcheck hpd in
/-- The computed terminal coordinates are divisible before exact division. -/
theorem projectiveCarriedLift_divisible (hp : n + 1 < C.p)
    {M m cutoff r : Nat} (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hc : 1 ≤ cutoff)
    (b : complementNumeratorSpace W n d m)
    (hgap : r ≤ frobeniusGap C.p (n + 1) (m + cutoff))
    (hM : r + padicValNat C.p (projectiveDenominator C m cutoff) + 1 - m ≤ M) :
    ∀ i, (C.p : W) ^ projectiveDivisionLoss C m cutoff ∣
      projectiveCarriedLift C f hp (out M m cutoff b) (bound M m cutoff b) i := by
  classical
  have : CharZero F := wittFractionField_charZero (p := C.p) (k := C.k) F
  have hp0 : (C.p : F) ≠ 0 := Nat.cast_ne_zero.mpr C.prime.out.ne_zero
  have hA0 : (projectiveDenominator C m cutoff : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  let scalar := (C.p : F) ^ n / (projectiveDenominator C m cutoff : F)
  have hs0 : scalar ≠ 0 := div_ne_zero (pow_ne_zero _ hp0) hA0
  have hi : dworkSeries F f hf hd m b ∈ L :=
    FrobeniusColumn.integral (R := W) (n := n)
      (P := complementNumeratorPoleSubmodule W F f hf hd) («L» := L)
      (x := dworkSeries F f hf hd m b) (omega := dworkTerm F f hf hd m b)
      C.prime.out hp hm
      (fun t _ => complementNumeratorPoleSubmodule_poleExponent_clears_lattice
        F f hf hd h0 hp.le t) (expansion_dworkSeries F f hf hd h0 hp hm b)
  have he := projectiveCarried_precision C f F hf hd T hT hd2 hcard h0 hcheck
    hp (M := M) (m := m) (cutoff := cutoff) (r := r) hm hmn b hgap hM
  have hy : scalar • carried M m cutoff b ∈ powerLattice L C.p (n + 1 - m) := by
    have hi' : (C.p : W) ^ (n + 1 - m) • dworkSeries F f hf hd m b ∈
        powerLattice L C.p (n + 1 - m) := ⟨_, hi, rfl⟩
    have hh := (powerLattice L C.p (n + 1 - m)).sub_mem hi'
      (powerLattice_antitone L C.p (Nat.le_add_right _ _) he)
    simpa only [sub_sub_cancel] using hh
  obtain ⟨z, hz, hez⟩ := hy
  have hscale := projectiveNormalization_scalar C F hm hmn hc
  have hz' : carried M m cutoff b =
      (C.p : W) ^ projectiveDivisionLoss C m cutoff •
        ((projectiveDenominatorUnit C m cutoff : W) • z) := by
    calc
      _ = scalar⁻¹ • (scalar • carried M m cutoff b) := by
        simp only [smul_smul, inv_mul_cancel₀ hs0, one_smul]
      _ = scalar⁻¹ • ((C.p : W) ^ (n + 1 - m) • z) := by rw [hez]
      _ = _ := by
        rw [← algebraMap_smul F ((C.p : W) ^ (n + 1 - m)) z,
          map_pow, map_natCast, ← hscale,
          ← algebraMap_smul F ((C.p : W) ^ projectiveDivisionLoss C m cutoff),
          map_pow, map_natCast, ← algebraMap_smul F (projectiveDenominatorUnit C m cutoff : W)]
        simp only [smul_smul]
        congr 1
        exact inv_mul_cancel_left₀ hs0 _
  have hcarry : carried M m cutoff b ∈ powerLattice L C.p (projectiveDivisionLoss C m cutoff) :=
    ⟨(projectiveDenominatorUnit C m cutoff : W) • z, Submodule.smul_mem L _ hz, hz'.symm⟩
  rw [← projectiveCarriedLift_spec C f F hf hd hd2 hp
    (out M m cutoff b) (bound M m cutoff b)] at hcarry
  exact (terminalClassMap_mem_power_iff C f F hf hd h0 hpd hp _ _).mp hcarry

include F hf hd h0 hT hcard hcheck hpd in
/-- Truncation preserves divisibility of the computed carried coordinates. -/
theorem projectiveCarried_divisible (hp : n + 1 < C.p)
    {M m cutoff r : Nat} (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hc : 1 ≤ cutoff)
    (b : complementNumeratorSpace W n d m)
    (hgap : r ≤ frobeniusGap C.p (n + 1) (m + cutoff))
    (hM : r + padicValNat C.p (projectiveDenominator C m cutoff) + 1 - m ≤ M) :
    ∀ i, (C.p : A C M) ^ projectiveDivisionLoss C m cutoff ∣
      projectiveCarriedVector C f (out M m cutoff b) (bound M m cutoff b) i := by
  have hcoords := projectiveCarriedLift_divisible C f F hf hd T hT hd2 hcard
    h0 hcheck hpd hp hm hmn hc b hgap hM
  intro i
  obtain ⟨y, hy⟩ := hcoords i
  rw [projectiveCarriedVector_truncate C f hp]
  change (C.p : A C M) ^ projectiveDivisionLoss C m cutoff ∣
    WittVector.truncate M (projectiveCarriedLift C f hp (out M m cutoff b) (bound M m cutoff b) i)
  rw [hy, map_mul, map_pow, map_natCast]
  exact dvd_mul_right _ _

include F hf hd h0 hT hcard hcheck hpd in
/-- The finite column represents the fraction-field scalar modulo `p^(N-m+r)`.
The integral representative and its congruence are proved for the computed vector. -/
theorem normalizedProjectiveColumn_spec (hp : n + 1 < C.p)
    {M m cutoff r : Nat} (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hc : 1 ≤ cutoff)
    (b : complementNumeratorSpace W n d m)
    (hgap : r ≤ frobeniusGap C.p (n + 1) (m + cutoff))
    (hM : r + padicValNat C.p (projectiveDenominator C m cutoff) + 1 - m ≤ M) :
    let x := projectiveCarriedVector C f (out M m cutoff b) (bound M m cutoff b)
    let col := normalizedProjectiveColumn C (n + 1) m cutoff r M
      (projectiveDivisionLoss_bounds C hm hc hM).2.2 x
      (projectiveCarried_divisible C f F hf hd T hT hd2 hcard h0 hcheck hpd
        hp hm hmn hc b hgap hM)
    ∃ y : ComputedGriffithsIndex C (d := d) f → W,
      terminalClassMap C f F hf hd y =
        ((C.p : F) ^ n / (projectiveDenominator C m cutoff : F)) • carried M m cutoff b ∧
      (∀ i, col i = WittVector.truncate (n + 1 - m + r) (y i)) ∧
      terminalClassMap C f F hf hd (fun i => representative C (col i)) -
        ((C.p : F) ^ n / (projectiveDenominator C m cutoff : F)) • carried M m cutoff b ∈
          powerLattice L C.p (n + 1 - m + r) := by
  classical
  let x := projectiveCarriedVector C f (out M m cutoff b) (bound M m cutoff b)
  let hbudget := (projectiveDivisionLoss_bounds C hm hc hM).2.2
  let hdiv := projectiveCarried_divisible C f F hf hd T hT hd2 hcard h0 hcheck hpd
    hp hm hmn hc b hgap hM
  let col := normalizedProjectiveColumn C (n + 1) m cutoff r M hbudget x hdiv
  have hcoords := projectiveCarriedLift_divisible C f F hf hd T hT hd2 hcard
    h0 hcheck hpd hp hm hmn hc b hgap hM
  choose z hz using hcoords
  let y := fun i => (C.p : W) ^ (n + 1 - m) *
    ((↑(projectiveDenominatorUnit C m cutoff)⁻¹ : W) * z i)
  have hlift : projectiveCarriedLift C f hp (out M m cutoff b) (bound M m cutoff b) =
      (C.p : W) ^ projectiveDivisionLoss C m cutoff • z := funext hz
  have hs := congrArg (fun a : F => a *
    algebraMap W F (↑(projectiveDenominatorUnit C m cutoff)⁻¹ : W))
    (projectiveNormalization_scalar C F hm hmn hc)
  simp only [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one] at hs
  have hy : terminalClassMap C f F hf hd y =
      ((C.p : F) ^ n / (projectiveDenominator C m cutoff : F)) • carried M m cutoff b := by
    calc
      _ = ((C.p : F) ^ (n + 1 - m) *
          algebraMap W F (↑(projectiveDenominatorUnit C m cutoff)⁻¹ : W)) •
          terminalClassMap C f F hf hd z := by
        have hey : y = ((C.p : W) ^ (n + 1 - m) *
            (↑(projectiveDenominatorUnit C m cutoff)⁻¹ : W)) • z := by
          funext i
          exact (mul_assoc ((C.p : W) ^ (n + 1 - m))
            (↑(projectiveDenominatorUnit C m cutoff)⁻¹ : W) (z i)).symm
        rw [hey, map_smul, ← algebraMap_smul F, map_mul, map_pow, map_natCast]
      _ = _ := by
        rw [← projectiveCarriedLift_spec C f F hf hd hd2 hp (out M m cutoff b) (bound M m cutoff b),
          hlift, map_smul, ← algebraMap_smul F ((C.p : W) ^ projectiveDivisionLoss C m cutoff),
          map_pow, map_natCast, smul_smul, hs]
  have hcol (i) : col i = WittVector.truncate (n + 1 - m + r) (y i) := by
    apply normalizedProjectiveColumn_truncate C (n + 1) m cutoff r M hbudget x hdiv z
    intro j
    change projectiveCarriedVector C f (out M m cutoff b) (bound M m cutoff b) j = _
    rw [projectiveCarriedVector_truncate C f hp]
    exact congrArg (WittVector.truncate M) (hz j)
  refine ⟨y, hy, hcol, ?_⟩
  rw [← hy, ← map_sub]
  apply (terminalClassMap_mem_power_iff C f F hf hd h0 hpd hp _ _).mpr
  intro i
  apply (truncate_eq_iff_dvd C (n + 1 - m + r) _ _).mp
  rw [representative_spec, ← hcol]

end Projective.VerifiedAlgorithm
