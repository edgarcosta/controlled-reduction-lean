import PoleReduction.Algorithm.CompactStableCoordinates
import PoleReduction.Algorithm.FiniteCutoffs

/-!
# Precision for the compact toric determinant

The pure weight N-1 bound determines every coefficient modulus. The common
column precision adds the proved source denominator exponent to their maximum.
Extraction and scaling cost zero digits on the saturated compact lattice.
The existing bounded searches then give cutoffs and a common working modulus.
-/

noncomputable section

set_option maxSynthPendingDepth 8

namespace Projective.VerifiedAlgorithm

open Projective.FrobeniusColumn Projective.FrobeniusPrecision
open scoped BigOperators

variable {C : CoefficientInput} (I : ToricInput C)

local notation "W" => WittVector C.p C.k
local notation "K" => FractionRing W
local notation "H" => ToricOpenCohomology I

local instance : Module W H := Module.compHom _ (algebraMap W K)
local instance : IsScalarTower W K H :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- All nonconstant coefficients of the selected compact target are requested. -/
def toricCoefficientBudget : Nat :=
  allCoefficientBudget I.N (compactRank I) (C.p ^ C.a) C.p

variable (hcheck : toricRankCheck I = true) (hcomp : ToricFilteredComparison I)
  (hint : CompactInteriorComparison I)

/-- Source denominators are paid before the integral compact extraction. -/
def toricRelativeBudget : Nat :=
  max 1 (toricCoefficientBudget I) + compactSourceExponent I hcheck hcomp hint

/-- Ordered finite cutoff searches with the common factorial working modulus. -/
def toricAlgorithmBudget : ToricColumnBudget I where
  relative := fun _ => toricRelativeBudget I hcheck hcomp hint
  cutoff := columnCutoff C.p I.N (toricRelativeBudget I hcheck hcomp hint)
  working := workingBudget C.p I.N (toricRelativeBudget I hcheck hcomp hint)
  cutoff_pos := fun m _ _ =>
    (columnCutoff_spec C.prime.out
      ((le_max_right 2 I.N).trans_lt I.characteristic_gt) m).1
  gap := fun m _ _ =>
    (columnCutoff_spec C.prime.out
      ((le_max_right 2 I.N).trans_lt I.characteristic_gt) m).2.2 _ le_rfl
  precision := by
    intro m hm hmN
    rw [toricDenominator_valuation I hm (columnCutoff_spec C.prime.out
      ((le_max_right 2 I.N).trans_lt I.characteristic_gt) m).1]
    simpa only [projectiveDenominator, Nat.add_comm
      (columnCutoff C.p I.N (toricRelativeBudget I hcheck hcomp hint) m) m] using
      (workingBudget_valid (R := toricRelativeBudget I hcheck hcomp hint) C.prime.out
        ((le_max_right 2 I.N).trans_lt I.characteristic_gt) I.dimension_pos m hm hmN).2.2.2.2.2.2.1

include hint in
/-- The cited target bound uses the rank computed from the interior comparison. -/
theorem toricCoefficientBound (T : ToricOutputContract I) (i : Nat) :
    |T.determinant.coeff i| <= (coefficientBound I.N (compactRank I) (C.p ^ C.a) i : Int) := by
  have hr := hint.dimension
  rw [compactInteriorSpace_eq] at hr
  have h := toricTarget_bound I T i
  rw [hr] at h
  simpa only [coefficientBound, Nat.cast_mul, Nat.cast_pow] using h

/-- The budget pays the source loss in the actual compact lattice. -/
theorem toricInteriorAlgorithmBudget_loss (L : LaurentInteriorFrobeniusComparison I)
    (j : Fin (compactRank I))
    (errors : Fin (compactRank I) -> H)
    (herr : ∀ k, errors k ∈ powerLattice (toricOpenLattice I) C.p
      ((toricAlgorithmBudget I hcheck hcomp hint).relative
        (compactSourcePole I hcheck hcomp hint k))) :
    compactExtraction I hcheck hcomp hint
        (∑ k, compactCoefficientFrobenius
          (compactSourceCoordinates I hcheck hcomp hint k j) • errors k) ∈
      powerLattice (compactLattice I hcheck hcomp hint) C.p (toricCoefficientBudget I) := by
  apply (interiorNormalization_loss I hcheck hcomp hint L (toricCoefficientBudget I)
    j errors ?_).1
  intro k
  apply powerLattice_antitone (toricOpenLattice I) C.p _ (herr k)
  change toricCoefficientBudget I + compactSourceExponent I hcheck hcomp hint <=
    max 1 (toricCoefficientBudget I) + compactSourceExponent I hcheck hcomp hint
  exact Nat.add_le_add_right (le_max_right _ _) _

/-- The budget pays the source loss in the actual compact lattice. -/
theorem toricAlgorithmBudget_loss (T : ToricOutputContract I)
    (P : CompactPResidueComparison I T) (j : Fin (compactRank I))
    (errors : Fin (compactRank I) -> H)
    (herr : ∀ k, errors k ∈ powerLattice (toricOpenLattice I) C.p
      ((toricAlgorithmBudget I hcheck hcomp hint).relative
        (compactSourcePole I hcheck hcomp hint k))) :
    compactExtraction I hcheck hcomp hint
        (∑ k, compactCoefficientFrobenius
          (compactSourceCoordinates I hcheck hcomp hint k j) • errors k) ∈
      powerLattice (compactLattice I hcheck hcomp hint) C.p (toricCoefficientBudget I) :=
  toricInteriorAlgorithmBudget_loss I hcheck hcomp hint (compactLaurentComparison I T P)
    j errors herr

/-- The policy meets every coefficient, product, tail, working, and conversion bound. -/
theorem toricAlgorithmBudget_valid (T : ToricOutputContract I)
    (P : CompactPResidueComparison I T) :
    let B := toricAlgorithmBudget I hcheck hcomp hint
    let R := toricCoefficientBudget I
    let delta := compactSourceExponent I hcheck hcomp hint
    (∀ i, i <= compactRank I ->
      |T.determinant.coeff i| <= (coefficientBound I.N (compactRank I) (C.p ^ C.a) i : Int) ∧
      (List.range' 1 (2 * coefficientBound I.N (compactRank I) (C.p ^ C.a) i + 1)).find?
        (fun nu => decide (2 * coefficientBound I.N (compactRank I) (C.p ^ C.a) i < C.p ^ nu)) =
          some (coefficientPrecision C.p (coefficientBound I.N (compactRank I) (C.p ^ C.a) i)) ∧
      1 <= coefficientPrecision C.p (coefficientBound I.N (compactRank I) (C.p ^ C.a) i) ∧
      coefficientPrecision C.p (coefficientBound I.N (compactRank I) (C.p ^ C.a) i) <=
        2 * coefficientBound I.N (compactRank I) (C.p ^ C.a) i + 1 ∧
      2 * coefficientBound I.N (compactRank I) (C.p ^ C.a) i <
        C.p ^ coefficientPrecision C.p (coefficientBound I.N (compactRank I) (C.p ^ C.a) i)) ∧
    (∀ j : Fin (compactRank I), R <= compactColumnWeight I j + R) ∧
    (∀ a : Nat, 1 <= a -> ∀ i, 1 <= i -> i <= compactRank I ->
      ∀ s ∈ (Finset.univ : Finset (Fin (compactRank I))).powersetCard i, ∀ _j : s,
        coefficientPrecision C.p (coefficientBound I.N (compactRank I) (C.p ^ C.a) i) <=
          (∑ l : s, compactColumnWeight I l.val) + (if a = 1 then R else min R R)) ∧
    (∀ m, 1 <= m -> m <= I.N ->
      (List.range' 1 (C.p ^ (max 1 R + delta))).find?
        (fun k => decide (max 1 R + delta <= frobeniusGap C.p I.N (m + k))) = some (B.cutoff m) ∧
      1 <= B.cutoff m ∧ B.cutoff m <= C.p ^ (max 1 R + delta) ∧
      (∀ i, B.cutoff m <= i ->
        max 1 R + delta <= m - 1 + i - poleExponent C.p I.N (C.p * (m + i))) ∧
      R + delta <= I.N - m + B.relative m ∧
      ((B.relative m + padicValNat C.p (toricDenominator I m (B.cutoff m)) + 1 - m : Nat) : Int) =
        (B.relative m : Int) + padicValNat C.p (toricDenominator I m (B.cutoff m)) - m + 1 ∧
      B.relative m + padicValNat C.p (toricDenominator I m (B.cutoff m)) + 1 - m <= B.working ∧
      B.relative m + projectiveDivisionLoss C m (B.cutoff m) <= B.working) ∧
    1 <= B.working ∧
    (∀ j : Fin (compactRank I),
      1 <= compactSourcePole I hcheck hcomp hint j ∧
        compactSourcePole I hcheck hcomp hint j <= I.N) ∧
    compactExtractionExponent = 0 ∧ compactScalingExponent = 0 ∧
    (∀ i j : Fin (compactRank I), ∃ z : W, algebraMap W K z =
      (C.p : K) ^ delta * compactCoefficientFrobenius
        (compactSourceCoordinates I hcheck hcomp hint i j)) ∧
    (∀ j : Fin (compactRank I), ∀ errors : Fin (compactRank I) -> H,
      (∀ k, errors k ∈ powerLattice (toricOpenLattice I) C.p
        (B.relative (compactSourcePole I hcheck hcomp hint k))) ->
      compactExtraction I hcheck hcomp hint
          (∑ k, compactCoefficientFrobenius
            (compactSourceCoordinates I hcheck hcomp hint k j) • errors k) ∈
        powerLattice (compactLattice I hcheck hcomp hint) C.p R) := by
  dsimp only
  have hp := C.prime.out
  have hNp : I.N < C.p := (le_max_right 2 I.N).trans_lt I.characteristic_gt
  obtain ⟨_, hcol, hprod⟩ := allCoefficientBudget_valid I.N (compactRank I) (C.p ^ C.a)
    C.p hp.two_le (compactColumnWeight I)
  refine ⟨?_, hcol, hprod, ?_, ?_, compactSourcePole_bound I hcheck hcomp hint,
    rfl, rfl, compactSourceCoordinates_frobenius_bound I hcheck hcomp hint,
    toricAlgorithmBudget_loss I hcheck hcomp hint T P⟩
  · intro i _
    exact ⟨toricCoefficientBound I hint T i, coefficientPrecision_search hp.two_le,
      coefficientPrecision_valid hp.two_le⟩
  · intro m hm hmN
    have hw := workingBudget_valid (R := toricRelativeBudget I hcheck hcomp hint)
      hp hNp I.dimension_pos m hm hmN
    dsimp only at hw
    refine ⟨columnCutoff_search hp hNp m, hw.1, hw.2.1,
      columnCutoff_tail hp hNp hm, ?_, ?_, ?_, ?_⟩
    · change toricCoefficientBudget I + compactSourceExponent I hcheck hcomp hint <=
        I.N - m + (max 1 (toricCoefficientBudget I) + compactSourceExponent I hcheck hcomp hint)
      omega
    · dsimp only [toricAlgorithmBudget]
      rw [toricDenominator_valuation I hm hw.1]
      simpa only [projectiveDenominator, Nat.add_comm
        (columnCutoff C.p I.N (toricRelativeBudget I hcheck hcomp hint) m) m] using
        hw.2.2.2.2.2.1
    · exact (toricAlgorithmBudget I hcheck hcomp hint).precision m hm hmN
    · apply (projectiveDivisionLoss_bounds C hm hw.1 _).2.2
      rw [← toricDenominator_valuation I hm hw.1]
      exact (toricAlgorithmBudget I hcheck hcomp hint).precision m hm hmN
  · apply workingBudget_pos hp hNp I.dimension_pos
    unfold toricRelativeBudget
    omega

end Projective.VerifiedAlgorithm
