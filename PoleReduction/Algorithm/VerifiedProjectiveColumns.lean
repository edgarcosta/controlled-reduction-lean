import PoleReduction.Algorithm.ProjectiveColumnNormalization
import PoleReduction.Projective.ThesisPublicEndpoints

/-!
# Finite projective Frobenius columns

The input specifies the equation and its controlled smoothness hypotheses.
A valid budget supplies positive cutoffs and relative precisions. The computed
basis, sparse numerators, reduction schedule, and exact division determine the
matrix. Zero extension stores its columns modulo `p^(M+N-1)` while preserving
column j modulo `p^(N-m_j+r_mj)`.

The Dwork comparison identifies the actual normalized Frobenius column with
the series used by the column theorem. Source congruences and the carried
invariant discharge its computational hypotheses; exact division transfers
its error to the finite matrix in the computed Griffiths basis.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open MvPolynomial DifferentialForms FrobeniusColumn
open scoped BigOperators

attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

/-- Polynomial input with its chosen controlled coordinate set. -/
structure ProjectiveColumnInput (C : CoefficientInput.{0}) extends ProjectiveInput C where
  coordinates : Finset (Fin (N - 1 + 2))
  coordinates_card : coordinates.card ≤ d
  controlled : IsControlledSmooth
    (map WittVector.constantCoeff (projectiveScheduleEquation C toProjectiveInput)) coordinates

/-- Cutoffs and precisions satisfying the sufficient projective tail bound. -/
structure ProjectiveColumnBudget (C : CoefficientInput.{0}) (N : Nat) where
  relative : Nat → Nat
  cutoff : Nat → Nat
  cutoff_pos : ∀ m, 1 ≤ m → m ≤ N → 1 ≤ cutoff m
  gap : ∀ m, 1 ≤ m → m ≤ N → relative m ≤ frobeniusGap C.p N (m + cutoff m)

variable (C : CoefficientInput.{0}) (I : ProjectiveColumnInput C)
local notation "W" => WittVector C.p C.k
local notation "f" => projectiveScheduleEquation C I.toProjectiveInput
local notation "hf" => projectiveScheduleEquation_homogeneous C I.toProjectiveInput

private theorem columnInput_degree : 0 < I.d := by
  have h := I.degree_ge_two
  omega

local notation "hd" => columnInput_degree C I
local notation "U" => scheduleCoordinates I.coordinates
local notation "hU" => scheduleCoordinates_nonempty I.coordinates
local notation "hUd" => scheduleCoordinates_card I.coordinates I.degree_ge_two I.coordinates_card
local notation "hctrl" => scheduleCoordinates_smooth _ I.coordinates I.controlled

private theorem columnInput_dimension : I.N - 1 + 1 = I.N := by
  have h := I.dimension_pos
  omega

private theorem columnInput_characteristic : I.N - 1 + 1 < C.p := by
  rw [columnInput_dimension]
  exact lt_of_le_of_lt (le_max_right 2 I.N) I.characteristic_gt

private theorem columnInput_nonzero : f ≠ 0 := by
  intro h
  apply (projectiveLift_homogeneous I.toProjectiveInput).1
  apply rename_injective _ (Fin.cast_injective _)
  simpa only [projectiveScheduleEquation, map_zero] using h

private theorem columnInput_smooth : AlgebraicGeometry.Smooth
    (Hypersurface.divisorToBase W (I.N - 1 + 1) f hf) := by
  rcases I with ⟨⟨N, d, hN, hdeg, hp, hpd, g, hg, h0, hs⟩, T, hcard, hscope⟩
  cases N with
  | zero => omega
  | succ n =>
    have he : projectiveScheduleEquation C
        ⟨n + 1, d, hN, hdeg, hp, hpd, g, hg, h0, hs⟩ =
        projectiveLift ⟨n + 1, d, hN, hdeg, hp, hpd, g, hg, h0, hs⟩ := by
      unfold projectiveScheduleEquation
      change rename (Fin.cast (by omega) : Fin (n + 2) → Fin (n + 2)) _ = _
      rw [Fin.cast_refl, rename_id]
      rfl
    suffices ∀ (a : MvPolynomial (Fin (n + 2)) W) (ha : a.IsHomogeneous d),
        a = projectiveLift ⟨n + 1, d, hN, hdeg, hp, hpd, g, hg, h0, hs⟩ →
          AlgebraicGeometry.Smooth (Hypersurface.divisorToBase W (n + 1) a ha) from
      this _ _ he
    intro a ha he
    subst a
    exact projectiveLift_smooth (C := C)
      ⟨n + 1, d, hN, hdeg, hp, hpd, g, hg, h0, hs⟩

/-- The ordered, computed Griffiths monomials index both rows and columns. -/
abbrev ProjectiveColumnIndex := ComputedGriffithsIndex C (d := I.d) f

/-- The displayed pole order of a computed basis monomial. -/
def projectiveColumnPole (j : ProjectiveColumnIndex C I) : Nat :=
  computedGriffithsPole C f j

variable (B : ProjectiveColumnBudget C I.N)
local notation "M" => workingPrecision C.p (I.N - 1) B.relative B.cutoff
local notation "m" j:max => projectiveColumnPole C I j
local notation "num" j:max => computedGriffithsMonomial C f _ j.2
local notation "out" j:max => projectiveCarriedBlocks C f U hU I.degree_ge_two hUd
  M (m j) (B.cutoff (m j)) (num j)
local notation "bound" j:max => projectiveCarriedBlocks_pole C f U hU I.degree_ge_two hUd
  M (m j) (B.cutoff (m j)) (num j)

private theorem columnPole_bounds (j : ProjectiveColumnIndex C I) :
    1 ≤ m j ∧ m j ≤ I.N - 1 + 1 := computedGriffithsPole_bounds C f j

private theorem columnCutoff_pos (j : ProjectiveColumnIndex C I) : 1 ≤ B.cutoff (m j) :=
  B.cutoff_pos _ (columnPole_bounds C I j).1
    (by simpa only [columnInput_dimension] using (columnPole_bounds C I j).2)

private theorem columnGap (j : ProjectiveColumnIndex C I) :
    B.relative (m j) ≤ frobeniusGap C.p (I.N - 1 + 1) (m j + B.cutoff (m j)) := by
  rw [columnInput_dimension]
  exact B.gap _ (columnPole_bounds C I j).1
    (by simpa only [columnInput_dimension] using (columnPole_bounds C I j).2)

private theorem columnWorkingPrecision (j : ProjectiveColumnIndex C I) :
    B.relative (m j) + padicValNat C.p (projectiveDenominator C (m j) (B.cutoff (m j))) +
      1 - m j ≤ M :=
  le_workingPrecision B.relative B.cutoff (columnPole_bounds C I j).1
    (columnPole_bounds C I j).2

/-- Check the controlled generator matrix at the schedule degree before reducing columns. -/
def projectiveColumnRankCheck : Bool := controlledRankCheck C f U I.d

variable (hcheck : projectiveColumnRankCheck C I = true)

/-- Normalize the defined finite carried vector at its own column modulus. -/
def projectiveFiniteColumn (j : ProjectiveColumnIndex C I) :
    ProjectiveColumnIndex C I → A C (I.N - 1 + 1 - m j + B.relative (m j)) := by
  let := columnInput_smooth C I
  let hp := columnInput_characteristic C I
  let hm := columnPole_bounds C I j
  let hc := columnCutoff_pos C I B j
  let x := projectiveCarriedVector C f (out j) (bound j)
  let hx := projectiveCarried_divisible C f (FractionRing W) hf hd U hU I.degree_ge_two hUd
    (columnInput_nonzero C I) hcheck I.degree_prime_to_p hp hm.1 hm.2 hc
    (num j) (columnGap C I B j) (columnWorkingPrecision C I B j)
  exact normalizedProjectiveColumn C (I.N - 1 + 1) (m j) (B.cutoff (m j)) (B.relative (m j)) M
    (projectiveDivisionLoss_bounds C hm.1 hc (columnWorkingPrecision C I B j)).2.2 x hx

private theorem columnModulus_le (j : ProjectiveColumnIndex C I) :
    I.N - 1 + 1 - m j + B.relative (m j) ≤ M + (I.N - 1) := by
  have hw := projectiveDivisionLoss_le_workingPrecision C B.relative B.cutoff
    (columnPole_bounds C I j).1 (columnPole_bounds C I j).2 (columnCutoff_pos C I B j)
  have hm := (columnPole_bounds C I j).1
  omega

/-- The normalized finite matrix in the computed basis, stored at one common modulus. -/
def projectiveColumnsOfRank : Matrix (ProjectiveColumnIndex C I) (ProjectiveColumnIndex C I)
    (A C (M + (I.N - 1))) :=
  fun i j => WittVector.truncate (M + (I.N - 1))
    (representative C (projectiveFiniteColumn C I B hcheck j i))

private theorem representative_extend {e j : Nat} (h : e ≤ j) (x : A C e) :
    representative C (WittVector.truncate j (representative C x)) = representative C x := by
  ext i
  by_cases hi : i < j
  · rw [representative_coeff, dite_eq_left hi]
    rfl
  · have he : ¬i < e := by omega
    rw [representative_coeff, dite_eq_right hi, representative_coeff, dite_eq_right he]

/-- Storage at the common modulus leaves the zero extensions unchanged. -/
theorem projectiveColumnsOfRank_representative (i j : ProjectiveColumnIndex C I) :
    representative C (projectiveColumnsOfRank C I B hcheck i j) =
      representative C (projectiveFiniteColumn C I B hcheck j i) :=
  representative_extend C (columnModulus_le C I B j) _

omit hcheck in
/-- Return the finite matrix only when the controlled residue matrix has full row rank. -/
def projectiveColumns : Option (Matrix (ProjectiveColumnIndex C I) (ProjectiveColumnIndex C I)
    (A C (M + (I.N - 1)))) :=
  if hcheck : projectiveColumnRankCheck C I = true then
    some (projectiveColumnsOfRank C I B hcheck) else none

omit hcheck in
theorem projectiveColumns_eq_none_iff :
    projectiveColumns C I B = none ↔ projectiveColumnRankCheck C I = false := by
  simp [projectiveColumns, Bool.not_eq_true]

omit hcheck in
theorem projectiveColumns_some_check
    {result : Matrix (ProjectiveColumnIndex C I) (ProjectiveColumnIndex C I)
      (A C (M + (I.N - 1)))}
    (hout : projectiveColumns C I B = some result) : projectiveColumnRankCheck C I = true := by
  unfold projectiveColumns at hout
  split_ifs at hout with h
  · exact h

omit hcheck in
/-- A returned entry is the zero extension of its normalized finite column. -/
theorem projectiveColumns_representative
    {result : Matrix (ProjectiveColumnIndex C I) (ProjectiveColumnIndex C I)
      (A C (M + (I.N - 1)))}
    (hout : projectiveColumns C I B = some result) (i j : ProjectiveColumnIndex C I) :
    representative C (result i j) = representative C
      (projectiveFiniteColumn C I B (projectiveColumns_some_check C I B hout) j i) := by
  have hc := projectiveColumns_some_check C I B hout
  have he : projectiveColumnsOfRank C I B hc = result := by
    simpa only [projectiveColumns, dite_eq_left hc, Option.some.injEq] using hout
  subst result
  exact projectiveColumnsOfRank_representative C I B hc i j

omit hcheck in
/-- S-smooth inputs pass the rank check under the separate cited cutoff theorem. -/
theorem projectiveColumns_isSome_of_smooth (hmac : MacaulayCutoff C.k) :
    (projectiveColumns C I B).isSome = true := by
  have hc : projectiveColumnRankCheck C I = true :=
    controlledRankCheck_of_smooth C hmac f hf I.degree_ge_two U hctrl
  simp only [projectiveColumns, dite_eq_left hc, Option.isSome_some]

omit hcheck in
/-- Controlling every coordinate gives completeness from the proved equal-degree theorem. -/
theorem projectiveColumns_isSome_of_univ (hcoordinates : I.coordinates = Finset.univ) :
    (projectiveColumns C I B).isSome = true := by
  have hne : (Finset.univ : Finset (Fin (I.N - 1 + 2))).Nonempty := ⟨0, Finset.mem_univ _⟩
  have hcoordinates_eq : U = Finset.univ := by
    simp only [scheduleCoordinates, hcoordinates, hne.ne_empty, ite_false]
  have hc : projectiveColumnRankCheck C I = true := by
    change controlledRankCheck C f U I.d = true
    rw [hcoordinates_eq]
    apply controlledRankCheck_univ_of_smooth C f hf I.degree_ge_two
    simpa only [hcoordinates] using I.controlled
  simp only [projectiveColumns, dite_eq_left hc, Option.isSome_some]

omit hcheck in
/-- Every returned matrix has the controlled decompositions at all required degrees and moduli. -/
theorem projectiveColumns_decompositions
    {result : Matrix (ProjectiveColumnIndex C I) (ProjectiveColumnIndex C I)
      (A C (M + (I.N - 1)))}
    (hout : projectiveColumns C I B = some result)
    (q : Nat) (hq : DifferentialForms.Remark116.baseDegree (I.N - 1) I.d + I.d - (U).card ≤ q)
    (j : Nat) (b : Koszul.coefficientSpace (A C j) (Fin (I.N - 1 + 2)) q) :
    ∑ i, ((computedFiniteProjectiveSplittings C (controlledGenerator f U)
      (controlledGeneratorDegree I.d U) q j).2 i b).val *
        map (WittVector.truncate j) (controlledGenerator f U i) = b.val :=
  (controlledRankCheck_decompositions C f hf U
    (projectiveColumns_some_check C I B hout) q hq).2 j b

variable (F : Type) [Field F] [Algebra (WittVector C.p C.k) F]
  [IsFractionRing (WittVector C.p C.k) F]
local notation "H" => HomologicalComplex.homology (C := ModuleCat F)
  (complementGlobalDeRhamComplex F (map (algebraMap W F) f)
    (MvPolynomial.IsHomogeneous.map hf (algebraMap W F)) hd) (I.N - 1 + 1)
local notation "L" => wittGriffithsNumeratorLattice F f hf hd
local notation "cl" => complementNumeratorClass W F f hf hd

set_option backward.isDefEq.respectTransparency false in
/-- The actual normalized Frobenius columns have the weights of their computed basis poles
and agree with the interpreted finite matrix at the budget's relative precisions. -/
theorem projectiveColumnsOfRank_precision (frob : H → H) (hfrob : DworkComparison F f hf hd frob)
    (j : ProjectiveColumnIndex C I) :
    (C.p : F)⁻¹ • frob (computedGriffithsFamily C f F hf hd j) ∈
        powerLattice L C.p (I.N - m j) ∧
      (C.p : F)⁻¹ • frob (computedGriffithsFamily C f F hf hd j) -
        terminalClassMap C f F hf hd
          (fun i => representative C (projectiveColumnsOfRank C I B hcheck i j)) ∈
          powerLattice L C.p (I.N - m j + B.relative (m j)) := by
  classical
  let := columnInput_smooth C I
  let hp := columnInput_characteristic C I
  let hm := columnPole_bounds C I j
  let hc := columnCutoff_pos C I B j
  let b := num j
  let a := fun i : Fin (B.cutoff (m j)) => finiteProjectiveSparseLift C (d := I.d)
    M (m j) (B.cutoff (m j)) (map (WittVector.truncate M) f)
      (map (WittVector.truncate M) b.val) i
  let c : Nat → H := fun i => if hi : i < B.cutoff (m j) then
    cl (C.p * (m j + i)) (a ⟨i, hi⟩) else 0
  let carried := projectiveCarriedClass C f I.degree_ge_two F hf (out j)
  have hcoeff (i : Nat) (hi : i < B.cutoff (m j)) :
      c i - lemma110Term F f hf hd (m j) (B.cutoff (m j)) b i ∈
        powerLattice (complementNumeratorPoleSubmodule W F f hf hd (C.p * (m j + i))) C.p M := by
    simp only [c, dite_eq_left hi]
    exact finiteProjectiveSparse_class_congr C F f hf hd M (m j) (B.cutoff (m j)) b ⟨i, hi⟩
  have hround : carried - (projectiveDenominator C (m j) (B.cutoff (m j)) : W) •
      (∑ i ∈ Finset.range (B.cutoff (m j)), c i) ∈ powerLattice L C.p M := by
    have hdiv (i : Fin (B.cutoff (m j))) : (C.p * (m j + i.val) - 1).factorial ∣
        projectiveDenominator C (m j) (B.cutoff (m j)) := by
      apply Nat.factorial_dvd_factorial
      have hi := i.isLt
      have hmul := Nat.mul_le_mul_left C.p
        (show m j + i.val ≤ B.cutoff (m j) + m j - 1 by omega)
      omega
    rw [← Fin.sum_univ_eq_sum_range]
    have hcval (i : Fin (B.cutoff (m j))) : c i.val = cl (C.p * (m j + i.val)) (a i) := by
      simp only [c, dite_eq_left i.isLt, Fin.eta]
    simp_rw [hcval]
    exact finiteProjectiveCarried_source_congr C f U hU I.degree_ge_two hUd F hf hcheck
      hp M (projectiveDenominator C (m j) (B.cutoff (m j)))
      (fun i => C.p * (m j + i.val)) a hdiv
  have hactual := thesis_frobenius_column F f hf hd (columnInput_nonzero C I) frob hfrob
    hp hm.1 hm.2 B.relative B.cutoff b (columnGap C I B j) hcoeff hround
  obtain ⟨_, _, _, herr⟩ := normalizedProjectiveColumn_spec C f F hf hd
    U hU I.degree_ge_two hUd (columnInput_nonzero C I) hcheck I.degree_prime_to_p
    hp hm.1 hm.2 hc b (columnGap C I B j) (columnWorkingPrecision C I B j)
  have he : terminalClassMap C f F hf hd
      (fun i => representative C (projectiveColumnsOfRank C I B hcheck i j)) -
      ((C.p : F) ^ (I.N - 1) / (projectiveDenominator C (m j) (B.cutoff (m j)) : F)) •
        carried ∈ powerLattice L C.p (I.N - m j + B.relative (m j)) := by
    simp_rw [projectiveColumnsOfRank_representative]
    simpa only [projectiveFiniteColumn, columnInput_dimension, b, carried,
      projectiveColumnPole, computedGriffithsPole] using herr
  have hN := columnInput_dimension C I
  constructor
  · simpa only [computedGriffithsFamily, b, hN, projectiveColumnPole, computedGriffithsPole]
      using hactual.1
  · have h := (powerLattice L C.p (I.N - m j + B.relative (m j))).sub_mem
      (by simpa only [hN, projectiveDenominator] using hactual.2) he
    simpa only [projectiveDenominator, sub_sub_sub_cancel_right, computedGriffithsFamily, b,
      projectiveColumnPole, computedGriffithsPole] using h

omit hcheck in
/-- A returned matrix agrees with normalized Frobenius at the budget precision. -/
theorem projectiveColumns_precision (frob : H → H) (hfrob : DworkComparison F f hf hd frob)
    {result : Matrix (ProjectiveColumnIndex C I) (ProjectiveColumnIndex C I)
      (A C (M + (I.N - 1)))}
    (hout : projectiveColumns C I B = some result) (j : ProjectiveColumnIndex C I) :
    (C.p : F)⁻¹ • frob (computedGriffithsFamily C f F hf hd j) ∈
        powerLattice L C.p (I.N - m j) ∧
      (C.p : F)⁻¹ • frob (computedGriffithsFamily C f F hf hd j) -
        terminalClassMap C f F hf hd (fun i => representative C (result i j)) ∈
          powerLattice L C.p (I.N - m j + B.relative (m j)) := by
  have hc := projectiveColumns_some_check C I B hout
  have he : projectiveColumnsOfRank C I B hc = result := by
    simpa only [projectiveColumns, dite_eq_left hc, Option.some.injEq] using hout
  subst result
  exact projectiveColumnsOfRank_precision C I B hc F frob hfrob j

end Projective.VerifiedAlgorithm
