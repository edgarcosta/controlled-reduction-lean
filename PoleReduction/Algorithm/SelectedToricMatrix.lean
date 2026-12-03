import Mathlib.Algebra.BigOperators.Field
import PoleReduction.Algorithm.ToricAlgorithmBudget
import PoleReduction.Algorithm.FiniteFrobeniusProduct

/-!
# The finite toric interior matrix

Finite Laurent columns are combined with the adjugate of the selected interior
minor. A search modulo p^(R+delta) cancels its denominator and returns R digits.
The saturated coordinates have weight zero. The cited p-to-q comparison identifies
the twisted product with the interior determinant, with no further Tate factor.
-/

noncomputable section

set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open Projective.FrobeniusColumn Projective.FrobeniusPrecision
open scoped BigOperators

variable {C : CoefficientInput}

private def finiteQuotient (r e : Nat) (x y : A C (r + e)) : A C r :=
  letI : DecidableEq (A C (r + e)) := (aEnumeration C (r + e)).symm.decidableEq
  ((orderedElements C r).find? (fun z =>
    decide (y * WittVector.truncate (r + e) (representative C z) = x))).getD 0

private theorem finiteQuotient_spec (r e : Nat) (u : (WittVector C.p C.k)ˣ)
    (z : WittVector C.p C.k) :
    finiteQuotient (C := C) r e
      (WittVector.truncate (r + e) ((C.p : WittVector C.p C.k) ^ e * (u : WittVector C.p C.k) * z))
      (WittVector.truncate (r + e) ((C.p : WittVector C.p C.k) ^ e * (u : WittVector C.p C.k))) =
        WittVector.truncate r z := by
  classical
  let : DecidableEq (A C (r + e)) := (aEnumeration C (r + e)).symm.decidableEq
  have heq (v : A C r) :
      WittVector.truncate (r + e) ((C.p : WittVector C.p C.k) ^ e * (u : WittVector C.p C.k)) *
          WittVector.truncate (r + e) (representative C v) =
        WittVector.truncate (r + e)
          ((C.p : WittVector C.p C.k) ^ e * (u : WittVector C.p C.k) * z) ↔
      v = WittVector.truncate r z := by
    rw [← map_mul, truncate_eq_iff_dvd, ← mul_sub,
      show r + e = e + r from Nat.add_comm _ _, pow_add]
    rw [mul_assoc, mul_dvd_mul_iff_left
      (pow_ne_zero e (WittVector.p_nonzero C.p C.k)), IsUnit.dvd_mul_left u.isUnit,
      ← truncate_eq_iff_dvd, representative_spec]
  have hs : ((orderedElements C r).find? (fun v => decide
      (WittVector.truncate (r + e) ((C.p : WittVector C.p C.k) ^ e * (u : WittVector C.p C.k)) *
        WittVector.truncate (r + e) (representative C v) =
          WittVector.truncate (r + e)
            ((C.p : WittVector C.p C.k) ^ e * (u : WittVector C.p C.k) * z)))).isSome := by
    apply List.find?_isSome.mpr
    refine ⟨WittVector.truncate r z, mem_orderedElements C _ _, ?_⟩
    simpa only [decide_eq_true_eq] using (heq (WittVector.truncate r z)).mpr rfl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  have hvz : v = WittVector.truncate r z := (heq v).mp (by simpa using List.find?_some hv)
  unfold finiteQuotient
  rw [hv]
  exact hvz

variable (I : ToricInput C)

local notation "W" => WittVector C.p C.k
local notation "K" => FractionRing W
local notation "H" => ToricOpenCohomology I
local notation "V" => compactInteriorSpace I
local notation "d" => compactRank I

local instance : CharZero K := Projective.wittFractionField_charZero (p := C.p) (k := C.k) _
local instance : Module W H := Module.compHom _ (algebraMap W K)
local instance : IsScalarTower W K H := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable (hcheck : toricRankCheck I = true) (hcomp : ToricFilteredComparison I)
  (hint : CompactInteriorComparison I)

private def sourceMinor : Matrix (Fin d) (Fin d) W :=
  (compactInteriorColumns I).submatrix (compactMinorIndices I hcheck hcomp hint).1
    (compactMinorIndices I hcheck hcomp hint).2

private theorem sourceMinor_factor :
    ∃ u : Wˣ, (sourceMinor I hcheck hcomp hint).det =
      (C.p : W) ^ compactSourceExponent I hcheck hcomp hint * u := by
  exact wittFactor_unit _ ((compactMinor_certificate I hcheck hcomp hint).2 _ _)
    (compactMinor_certificate I hcheck hcomp hint).1

variable (L : LaurentInteriorFrobeniusComparison I)

private def sourceColumn (k : Fin d) :
    ComputedToricIndex I -> A C (I.N - compactSourcePole I hcheck hcomp hint k +
      (toricAlgorithmBudget I hcheck hcomp hint).relative
        (compactSourcePole I hcheck hcomp hint k)) :=
  let hm := compactSourcePole_bound I hcheck hcomp hint k
  let B := toricAlgorithmBudget I hcheck hcomp hint
  toricFiniteColumn I hcheck hcomp L.openFrobenius L.dwork hm.1 hm.2
    (B.cutoff_pos _ hm.1 hm.2) (compactSourceNumerator I hcheck hcomp hint k)
    (B.gap _ hm.1 hm.2) (B.precision _ hm.1 hm.2)

private def sourceApproximation (k : Fin d) : H :=
  toricIntegralCoordinateClass I
    (fun i => representative C (sourceColumn I hcheck hcomp hint L k i))

private def compactApproximation (j : Fin d) : V :=
  compactExtraction I hcheck hcomp hint
    (∑ k, compactCoefficientFrobenius (compactSourceCoordinates I hcheck hcomp hint k j) •
      sourceApproximation I hcheck hcomp hint L k)

private def reducedSourceColumns : Matrix (Fin d) (Fin d)
    (A C (toricCoefficientBudget I + compactSourceExponent I hcheck hcomp hint)) := fun i k =>
  TruncatedWittVector.truncate (by
    dsimp [toricAlgorithmBudget, toricRelativeBudget]
    omega) (sourceColumn I hcheck hcomp hint L k
      ((compactMinorIndices I hcheck hcomp hint).1 i))

/-- Cancel the selected minor denominator by an ordered search in the finite ring. -/
def interiorToricMatrix : Matrix (Fin d) (Fin d) (A C (toricCoefficientBudget I)) :=
  let r := toricCoefficientBudget I
  let e := compactSourceExponent I hcheck hcomp hint
  let D := (sourceMinor I hcheck hcomp hint).map (WittVector.truncate (r + e))
  let numerator := reducedSourceColumns I hcheck hcomp hint L *
    (D.adjugate.map (finiteFrobenius C (r + e)))
  fun i j => finiteQuotient r e (numerator i j) (finiteFrobenius C (r + e) D.det)

private def sourceClass (k : Fin d) : V :=
  ⟨toricNumeratorClass I (compactSourcePole I hcheck hcomp hint k)
    (compactSourceNumerator I hcheck hcomp hint k).val, by
      have hj : compactInteriorPoleMap I (compactSourcePole I hcheck hcomp hint k)
          ((Pi.basisFun K _) ((compactMinorIndices I hcheck hcomp hint).2 k).2) =
          toricNumeratorClass I (compactSourcePole I hcheck hcomp hint k)
            (compactSourceNumerator I hcheck hcomp hint k).val := by
        change (Pi.basisFun K _).constr K _ ((Pi.basisFun K _) _) = _
        exact Module.Basis.constr_basis _ _ _ _
      rw [← hj]
      exact compactInteriorPoleMap_mem I _ _⟩

private theorem compactApproximation_error (j : Fin d) :
    interiorNormalizedPFrobenius I L (compactCohomologyBasis I hcheck hcomp hint j) -
      compactApproximation I hcheck hcomp hint L j ∈
        powerLattice (compactLattice I hcheck hcomp hint) C.p (toricCoefficientBudget I) := by
  classical
  have hb : compactCohomologyBasis I hcheck hcomp hint j =
      ∑ k, compactSourceCoordinates I hcheck hcomp hint k j •
        sourceClass I hcheck hcomp hint k := by
    apply Subtype.ext
    simpa [sourceClass] using compactSourceCoordinates_spec I hcheck hcomp hint j
  have hf : interiorNormalizedPFrobenius I L (compactCohomologyBasis I hcheck hcomp hint j) =
      compactExtraction I hcheck hcomp hint
        (∑ k, compactCoefficientFrobenius (compactSourceCoordinates I hcheck hcomp hint k j) •
          ((C.p : K)⁻¹ • L.openFrobenius (sourceClass I hcheck hcomp hint k).val)) := by
    rw [hb, map_sum]
    simp only [interiorNormalizedPFrobenius_semilinear, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    simpa only [interiorNormalizedPFrobenius, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_smul] using
      (compactExtraction_identity I hcheck hcomp hint
        (interiorNormalizedPFrobenius I L (sourceClass I hcheck hcomp hint k))).symm
  rw [hf, compactApproximation, ← map_sub, ← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  apply toricInteriorAlgorithmBudget_loss I hcheck hcomp hint L
  intro k
  have hm := compactSourcePole_bound I hcheck hcomp hint k
  have hp := (toricFiniteColumn_precision I hcheck hcomp L.openFrobenius L.dwork
    hm.1 hm.2 ((toricAlgorithmBudget I hcheck hcomp hint).cutoff_pos _ hm.1 hm.2)
    (compactSourceNumerator I hcheck hcomp hint k)
    ((toricAlgorithmBudget I hcheck hcomp hint).gap _ hm.1 hm.2)
    ((toricAlgorithmBudget I hcheck hcomp hint).precision _ hm.1 hm.2)).2
  exact powerLattice_antitone (toricOpenLattice I) C.p (Nat.le_add_left _ _) hp

private theorem compactApproximation_integral (j : Fin d) :
    compactApproximation I hcheck hcomp hint L j ∈ compactLattice I hcheck hcomp hint := by
  have he := compactApproximation_error I hcheck hcomp hint L j
  have ha := interiorLattice_stable I hcheck hcomp hint L _
    (compactCohomologyBasis_mem I hcheck hcomp hint j)
  have he' := powerLattice_antitone (compactLattice I hcheck hcomp hint) C.p
    (Nat.zero_le _) he
  rw [powerLattice_zero] at he'
  simpa only [sub_sub_cancel] using (compactLattice I hcheck hcomp hint).sub_mem ha he'

private theorem compactCoordinates_extraction (x : ComputedToricIndex I -> K) :
    compactCoordinates I hcheck hcomp hint
      (compactExtraction I hcheck hcomp hint (toricCoordinateClass I x)) =
        x ∘ (compactMinorIndices I hcheck hcomp hint).1 := by
  change compactCoordinates I hcheck hcomp hint
    (compactSynthesis I hcheck hcomp hint
      ((computedToricCohomologyBasis I hcheck hcomp).equivFun (toricCoordinateClass I x) ∘
        (compactMinorIndices I hcheck hcomp hint).1)) = _
  rw [compactCoordinates_synthesis]
  ext j
  exact DFunLike.congr_fun (toricCoordinateClass_coordinates I hcheck hcomp x)
    ((compactMinorIndices I hcheck hcomp hint).1 j)

private def sourceNumerator (i j : Fin d) : W :=
  ∑ k, WittVector.frobenius ((sourceMinor I hcheck hcomp hint).adjugate k j) *
    representative C (sourceColumn I hcheck hcomp hint L k
      ((compactMinorIndices I hcheck hcomp hint).1 i))

private theorem compactApproximation_coordinates (i j : Fin d) :
    compactCoordinates I hcheck hcomp hint (compactApproximation I hcheck hcomp hint L j) i =
      algebraMap W K (sourceNumerator I hcheck hcomp hint L i j) /
        algebraMap W K (WittVector.frobenius (sourceMinor I hcheck hcomp hint).det) := by
  classical
  have hs (k : Fin d) : compactSourceCoordinates I hcheck hcomp hint k j =
      algebraMap W K ((sourceMinor I hcheck hcomp hint).adjugate k j) /
        algebraMap W K (sourceMinor I hcheck hcomp hint).det := by
    have ha := congrArg (fun M : Matrix (Fin d) (Fin d) K => M k j)
      (RingHom.map_adjugate (algebraMap W K) (sourceMinor I hcheck hcomp hint))
    have hd := (algebraMap W K).map_det (sourceMinor I hcheck hcomp hint)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at ha hd
    change (sourceMinor I hcheck hcomp hint |>.map (algebraMap W K)).det⁻¹ *
      (sourceMinor I hcheck hcomp hint |>.map (algebraMap W K)).adjugate k j = _
    rw [← ha, ← hd, div_eq_mul_inv, mul_comm]
  have hc : (∑ k, compactCoefficientFrobenius (compactSourceCoordinates I hcheck hcomp hint k j) •
      sourceApproximation I hcheck hcomp hint L k) =
      toricCoordinateClass I (∑ k,
        compactCoefficientFrobenius (compactSourceCoordinates I hcheck hcomp hint k j) •
          (fun l => algebraMap W K
            (representative C (sourceColumn I hcheck hcomp hint L k l)))) := by
    simp only [map_sum, map_smul, sourceApproximation, toricIntegralCoordinateClass]
    rfl
  rw [compactApproximation, hc, compactCoordinates_extraction]
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hs,
    map_div₀, compactCoefficientFrobenius_map, sourceNumerator, map_sum, map_mul]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem interiorToricMatrix_truncate (j : Fin d) (z : Fin d -> W)
    (hz : compactCoordinates I hcheck hcomp hint (compactApproximation I hcheck hcomp hint L j) =
      fun i => algebraMap W K (z i)) (i : Fin d) :
    interiorToricMatrix I hcheck hcomp hint L i j =
      WittVector.truncate (toricCoefficientBudget I) (z i) := by
  classical
  obtain ⟨u, hu⟩ := sourceMinor_factor I hcheck hcomp hint
  have hd : algebraMap W K (WittVector.frobenius (sourceMinor I hcheck hcomp hint).det) ≠ 0 := by
    rw [hu, map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr C.prime.out.ne_zero))
      ((u.isUnit.map WittVector.frobenius).map (algebraMap W K)).ne_zero
  have he : sourceNumerator I hcheck hcomp hint L i j =
      WittVector.frobenius (sourceMinor I hcheck hcomp hint).det * z i := by
    apply IsFractionRing.injective W K
    have h := (compactApproximation_coordinates I hcheck hcomp hint L i j).symm.trans
      (congrFun hz i)
    rw [map_mul]
    exact (div_eq_iff hd).mp h |>.trans (mul_comm _ _)
  unfold interiorToricMatrix
  have hn : reducedSourceColumns I hcheck hcomp hint L *
      (((sourceMinor I hcheck hcomp hint).map (WittVector.truncate
        (toricCoefficientBudget I + compactSourceExponent I hcheck hcomp hint))).adjugate.map
          (finiteFrobenius C
            (toricCoefficientBudget I + compactSourceExponent I hcheck hcomp hint))) =
      (fun i j => WittVector.truncate
        (toricCoefficientBudget I + compactSourceExponent I hcheck hcomp hint)
          (sourceNumerator I hcheck hcomp hint L i j)) := by
    apply Matrix.ext
    intro l m
    have ha := RingHom.map_adjugate (WittVector.truncate
      (toricCoefficientBudget I + compactSourceExponent I hcheck hcomp hint))
        (sourceMinor I hcheck hcomp hint)
    simp only [RingHom.mapMatrix_apply] at ha
    rw [← ha]
    simp only [Matrix.mul_apply, Matrix.map_apply, sourceNumerator, map_sum, map_mul,
      ← finiteFrobenius_truncate]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm]
    congr 1
  rw [hn]
  have hdet := (WittVector.truncate
    (toricCoefficientBudget I + compactSourceExponent I hcheck hcomp hint)).map_det
      (sourceMinor I hcheck hcomp hint)
  simp only [RingHom.mapMatrix_apply] at hdet
  rw [← hdet, finiteFrobenius_truncate]
  dsimp only
  rw [he, hu]
  simp only [map_mul, map_pow, map_natCast]
  have hunit : ((Units.map WittVector.frobenius.toMonoidHom u : Wˣ) : W) =
      WittVector.frobenius (u : W) := rfl
  have hresult := finiteQuotient_spec (toricCoefficientBudget I)
    (compactSourceExponent I hcheck hcomp hint) (Units.map WittVector.frobenius.toMonoidHom u) (z i)
  rw [hunit] at hresult
  simpa only [map_mul, map_pow, map_natCast] using hresult

/-- Each interpreted column approximates actual normalized compact Frobenius in its lattice. -/
theorem interiorToricMatrix_precision (j : Fin d) :
    interiorNormalizedPFrobenius I L (compactCohomologyBasis I hcheck hcomp hint j) -
      compactSynthesis I hcheck hcomp hint (fun i => algebraMap W K
        (representative C (interiorToricMatrix I hcheck hcomp hint L i j))) ∈
      powerLattice (compactLattice I hcheck hcomp hint) C.p
        (compactColumnWeight I j + toricCoefficientBudget I) := by
  classical
  obtain ⟨z, hz⟩ := (compactCoordinates_integral_iff I hcheck hcomp hint _).mp
    (compactApproximation_integral I hcheck hcomp hint L j)
  have hstore (i : Fin d) : (C.p : W) ^ toricCoefficientBudget I ∣
      z i - representative C (interiorToricMatrix I hcheck hcomp hint L i j) := by
    apply (truncate_eq_iff_dvd C _ _ _).mp
    rw [representative_spec, interiorToricMatrix_truncate I hcheck hcomp hint L j z hz i]
  choose y hy using hstore
  have he : compactApproximation I hcheck hcomp hint L j -
      compactSynthesis I hcheck hcomp hint (fun i => algebraMap W K
        (representative C (interiorToricMatrix I hcheck hcomp hint L i j))) ∈
      powerLattice (compactLattice I hcheck hcomp hint) C.p (toricCoefficientBudget I) := by
    refine ⟨compactIntegralSynthesis I hcheck hcomp hint y, ⟨y, rfl⟩, ?_⟩
    have hx := compactSynthesis_coordinates I hcheck hcomp hint
      (compactApproximation I hcheck hcomp hint L j)
    rw [hz] at hx
    rw [← hx, ← map_sub]
    change ((C.p : W) ^ toricCoefficientBudget I) •
      compactSynthesis I hcheck hcomp hint (fun i => algebraMap W K (y i)) = _
    rw [← algebraMap_smul K ((C.p : W) ^ toricCoefficientBudget I), ← map_smul]
    congr 1
    ext i
    change algebraMap W K ((C.p : W) ^ toricCoefficientBudget I) * algebraMap W K (y i) =
      algebraMap W K (z i) - algebraMap W K
        (representative C (interiorToricMatrix I hcheck hcomp hint L i j))
    rw [← map_mul, ← map_sub, ← hy i]
  have h := (powerLattice (compactLattice I hcheck hcomp hint) C.p
    (toricCoefficientBudget I)).add_mem (compactApproximation_error I hcheck hcomp hint L j) he
  simpa only [sub_add_sub_cancel, compactColumnWeight, Nat.zero_add] using h

/-- An integral matrix for the actual action has the proved finite column residues. -/
theorem interiorToricMatrix_column_precision :
    ∃ F : Matrix (Fin d) (Fin d) W,
      F.map (algebraMap W K) = interiorNormalizedMatrix I hcheck hcomp hint L ∧
      ColumnDivisible (C.p : W) (compactColumnWeight I) F ∧
      ColumnCongruent (C.p : W) (fun j => compactColumnWeight I j + toricCoefficientBudget I)
        F ((interiorToricMatrix I hcheck hcomp hint L).map (representative C)) := by
  classical
  obtain ⟨F, hF, hw⟩ := interiorNormalizedMatrix_integral I hcheck hcomp hint L
  refine ⟨F, hF, hw, ?_⟩
  intro i j
  obtain ⟨x, hx, he⟩ := interiorToricMatrix_precision I hcheck hcomp hint L j
  obtain ⟨z, hz⟩ := (compactCoordinates_integral_iff I hcheck hcomp hint x).mp hx
  refine ⟨z i, ?_⟩
  apply IsFractionRing.injective W K
  have hc := congrArg (fun v => compactCoordinates I hcheck hcomp hint v i) he
  rw [← algebraMap_smul K ((C.p : W) ^ (compactColumnWeight I j + toricCoefficientBudget I)),
    map_smul] at hc
  simp only [map_sub, compactCoordinates_synthesis, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, hz, map_pow, map_natCast] at hc
  have hf := congrArg (fun M : Matrix (Fin d) (Fin d) K => M i j) hF
  change algebraMap W K (F i j - _) = _
  rw [map_sub, map_mul, map_pow, map_natCast]
  change algebraMap W K (F i j) - _ = _
  rw [show algebraMap W K (F i j) = interiorNormalizedMatrix I hcheck hcomp hint L i j from hf]
  exact hc.symm

/-- Every twisted product retains the requested precision for each coefficient. -/
theorem interiorToricProduct_precision :
    ∃ F : Matrix (Fin d) (Fin d) W,
      F.map (algebraMap W K) = interiorNormalizedMatrix I hcheck hcomp hint L ∧
      ∀ a i : Nat, 1 <= a -> 1 <= i -> i <= d ->
        (C.p : W) ^ coefficientPrecision C.p (coefficientBound I.N d (C.p ^ C.a) i) ∣
          (frobeniusProduct WittVector.frobenius F a).charpolyRev.coeff i -
            representative C ((finiteFrobeniusProduct C (toricCoefficientBudget I)
              (interiorToricMatrix I hcheck hcomp hint L) a).charpolyRev.coeff i) := by
  classical
  obtain ⟨F, hF, hw, hprec⟩ := interiorToricMatrix_column_precision I hcheck hcomp hint L
  refine ⟨F, hF, ?_⟩
  intro a i ha hi hid
  have hp := finiteFrobeniusProduct_precision C (toricCoefficientBudget I)
    (interiorToricMatrix I hcheck hcomp hint L)
    (w := compactColumnWeight I) (r := fun _ => toricCoefficientBudget I)
    (kappa := toricCoefficientBudget I) (by intro j; simp [compactColumnWeight])
    (by intro j; simp [compactColumnWeight]) hw hprec ha
  have he := charpolyRev_coeff_congr (by
    simpa only [ColumnCongruent, compactColumnWeight, Nat.zero_add, min_self, ite_self] using hp) i
  have hs : (C.p : W) ^ toricCoefficientBudget I ∣
      (((finiteFrobeniusProduct C (toricCoefficientBudget I)
        (interiorToricMatrix I hcheck hcomp hint L) a).map
          (representative C)).charpolyRev.coeff i) -
      representative C ((finiteFrobeniusProduct C (toricCoefficientBudget I)
        (interiorToricMatrix I hcheck hcomp hint L) a).charpolyRev.coeff i) := by
    apply (truncate_eq_iff_dvd C _ _ _).mp
    rw [representative_spec]
    have hm : (((finiteFrobeniusProduct C (toricCoefficientBudget I)
        (interiorToricMatrix I hcheck hcomp hint L) a).map (representative C)).map
          (WittVector.truncate (toricCoefficientBudget I))) =
        finiteFrobeniusProduct C (toricCoefficientBudget I)
          (interiorToricMatrix I hcheck hcomp hint L) a := by
      apply Matrix.ext
      intro l m
      exact representative_spec C _
    have hc := congrArg (fun M => M.charpolyRev.coeff i) hm
    rwa [charpolyRev_map, Polynomial.coeff_map] at hc
  have hb : coefficientPrecision C.p (coefficientBound I.N d (C.p ^ C.a) i) <=
      toricCoefficientBudget I := coefficientPrecision_le_uniform (Finset.mem_Icc.mpr ⟨hi, hid⟩)
  apply (pow_dvd_pow (C.p : W) hb).trans
  simpa only [sub_add_sub_cancel] using dvd_add he hs

private theorem compactProductClass (a : Nat) (j : Fin d) :
    compactSynthesis I hcheck hcomp hint (fun i =>
      frobeniusProduct compactCoefficientFrobenius
        (interiorNormalizedMatrix I hcheck hcomp hint L) a i j) =
      ((interiorNormalizedPFrobenius I L)^[a]) (compactCohomologyBasis I hcheck hcomp hint j) := by
  induction a with
  | zero =>
    rw [compactCohomologyBasis_apply]
    congr 1
    ext i
    simp [frobeniusProduct, Matrix.one_apply, Pi.single_apply, eq_comm]
  | succ a ih =>
    rw [Function.iterate_succ_apply', ← ih, interiorNormalizedMatrix_action]
    rfl

private theorem compactSynthesis_repr (x : Fin d -> K) (i : Fin d) :
    (compactCohomologyBasis I hcheck hcomp hint).repr
      (compactSynthesis I hcheck hcomp hint x) i = x i := by
  change (Pi.basisFun K _).repr
    ((compactCoordinateEquiv I hcheck hcomp hint).symm
      (compactCoordinateEquiv I hcheck hcomp hint x)) i = _
  rw [LinearEquiv.symm_apply_apply]
  exact Pi.basisFun_repr K _ x i

private theorem integralProduct_map (F : Matrix (Fin d) (Fin d) W) (a : Nat) :
    (frobeniusProduct WittVector.frobenius F a).map (algebraMap W K) =
      frobeniusProduct compactCoefficientFrobenius (F.map (algebraMap W K)) a := by
  induction a with
  | zero => exact map_one (algebraMap W K).mapMatrix
  | succ a ih =>
    rw [frobeniusProduct, frobeniusProduct]
    change (algebraMap W K).mapMatrix
      (F * WittVector.frobenius.mapMatrix (frobeniusProduct WittVector.frobenius F a)) = _
    rw [map_mul]
    congr 1
    rw [← ih]
    apply Matrix.ext
    intro i j
    exact (compactCoefficientFrobenius_map _).symm

/-- The Laurent iteration comparison identifies the product determinant. -/
theorem interiorToricProduct_determinant
    [Module.Finite K (toricInteriorSpace I)]
    (Q : Module.End K (toricInteriorSpace I))
    (D : Polynomial Int)
    (hiterate : ∀ x : V,
      Q (LinearEquiv.ofEq _ _ (compactInteriorSpace_eq I) x) =
        LinearEquiv.ofEq _ _ (compactInteriorSpace_eq I)
          (((interiorNormalizedPFrobenius I L)^[C.a]) x))
    (hD : D.map (Int.castRingHom K) = toricReciprocalDeterminant Q) :
    ∃ F : Matrix (Fin d) (Fin d) W,
      F.map (algebraMap W K) = interiorNormalizedMatrix I hcheck hcomp hint L ∧
      D.map (Int.castRingHom W) =
        (frobeniusProduct WittVector.frobenius F C.a).charpolyRev := by
  classical
  let e := LinearEquiv.ofEq _ _ (compactInteriorSpace_eq I)
  let b := (compactCohomologyBasis I hcheck hcomp hint).map e
  let := Module.Finite.of_basis b
  have hm : LinearMap.toMatrix b b Q =
      frobeniusProduct compactCoefficientFrobenius
        (interiorNormalizedMatrix I hcheck hcomp hint L) C.a := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply]
    change (compactCohomologyBasis I hcheck hcomp hint).repr
      (e.symm (Q (e (compactCohomologyBasis I hcheck hcomp hint j)))) i = _
    rw [hiterate, LinearEquiv.symm_apply_apply, ← compactProductClass I hcheck hcomp hint L]
    exact compactSynthesis_repr I hcheck hcomp hint _ i
  rw [toricReciprocalDeterminant_toMatrix b, hm] at hD
  obtain ⟨F, hF, _, _⟩ := interiorToricMatrix_column_precision I hcheck hcomp hint L
  refine ⟨F, hF, ?_⟩
  apply Polynomial.map_injective (algebraMap W K) (IsFractionRing.injective W K)
  rw [Polynomial.map_map, ← charpolyRev_map, integralProduct_map, hF]
  have hc : (algebraMap W K).comp (Int.castRingHom W) = Int.castRingHom K := by
    ext n
    simp
  rw [hc]
  exact hD

variable (T : ToricOutputContract I) (P : CompactPResidueComparison I T)

def selectedToricMatrix : Matrix (Fin d) (Fin d) (A C (toricCoefficientBudget I)) :=
  interiorToricMatrix I hcheck hcomp hint (compactLaurentComparison I T P)

theorem selectedToricMatrix_precision (j : Fin d) :
    compactNormalizedPFrobenius I T P (compactCohomologyBasis I hcheck hcomp hint j) -
      compactSynthesis I hcheck hcomp hint (fun i => algebraMap W K
        (representative C (selectedToricMatrix I hcheck hcomp hint T P i j))) ∈
      powerLattice (compactLattice I hcheck hcomp hint) C.p
        (compactColumnWeight I j + toricCoefficientBudget I) :=
  interiorToricMatrix_precision I hcheck hcomp hint (compactLaurentComparison I T P) j

theorem selectedToricMatrix_column_precision :
    ∃ F : Matrix (Fin d) (Fin d) W,
      F.map (algebraMap W K) = compactNormalizedMatrix I hcheck hcomp hint T P ∧
      ColumnDivisible (C.p : W) (compactColumnWeight I) F ∧
      ColumnCongruent (C.p : W) (fun j => compactColumnWeight I j + toricCoefficientBudget I)
        F ((selectedToricMatrix I hcheck hcomp hint T P).map (representative C)) :=
  interiorToricMatrix_column_precision I hcheck hcomp hint (compactLaurentComparison I T P)

theorem selectedToricProduct_precision :
    ∃ F : Matrix (Fin d) (Fin d) W,
      F.map (algebraMap W K) = compactNormalizedMatrix I hcheck hcomp hint T P ∧
      ∀ a i : Nat, 1 <= a -> 1 <= i -> i <= d ->
        (C.p : W) ^ coefficientPrecision C.p (coefficientBound I.N d (C.p ^ C.a) i) ∣
          (frobeniusProduct WittVector.frobenius F a).charpolyRev.coeff i -
            representative C ((finiteFrobeniusProduct C (toricCoefficientBudget I)
              (selectedToricMatrix I hcheck hcomp hint T P) a).charpolyRev.coeff i) :=
  interiorToricProduct_precision I hcheck hcomp hint (compactLaurentComparison I T P)

theorem selectedToricProduct_determinant
    (hiterate : ∀ x : V,
      toricNormalizedFrobenius I T.openFrobenius T.interior_preserved
        (LinearEquiv.ofEq _ _ (compactInteriorSpace_eq I) x) =
      LinearEquiv.ofEq _ _ (compactInteriorSpace_eq I)
        (((compactNormalizedPFrobenius I T P)^[C.a]) x)) :
    ∃ F : Matrix (Fin d) (Fin d) W,
      F.map (algebraMap W K) = compactNormalizedMatrix I hcheck hcomp hint T P ∧
      T.determinant.map (Int.castRingHom W) =
        (frobeniusProduct WittVector.frobenius F C.a).charpolyRev :=
  by
  let := T.finite
  exact interiorToricProduct_determinant I hcheck hcomp hint (compactLaurentComparison I T P)
    (toricNormalizedFrobenius I T.openFrobenius T.interior_preserved) T.determinant hiterate
      T.integral_determinant

end Projective.VerifiedAlgorithm
