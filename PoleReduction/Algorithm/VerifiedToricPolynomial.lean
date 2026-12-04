import PoleReduction.Algorithm.SelectedToricMatrix
import PoleReduction.Algorithm.IntegerResidueDecoding
import PoleReduction.Algorithm.AllCoefficientReconstruction

/-!
# Recovering the toric interior determinant

The finite twisted product gives each coefficient modulo its Weil-bound modulus.
Integer decoding and centered recovery determine every nonconstant coefficient.
The saturated interior lattice has scaling exponent zero, so these coefficients
already belong to the unscaled target.
-/

noncomputable section

set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open Projective.FrobeniusPrecision

variable {C : CoefficientInput} (I : ToricInput C)
  (hcheck : toricRankCheck I = true) (hcomp : ToricFilteredComparison I)
  (hint : CompactInteriorComparison I) (L : LaurentInteriorFrobeniusComparison I)

local notation "W" => WittVector C.p C.k
local notation "K" => FractionRing W
local notation "d" => compactRank I
local notation "nu" => fun i => coefficientPrecision C.p (coefficientBound I.N d (C.p ^ C.a) i)

private def toricResidue (i : Nat) : Int :=
  decodeIntegerResidue C (WittVector.truncate (nu i) (representative C
    ((finiteCharpolyRev C (toricCoefficientBudget I)
      (interiorToricMatrix I hcheck hcomp hint L) C.a).coeff i)))

/-- Recover every coefficient of the finite determinant using the selected bounds. -/
def interiorToricPolynomial : Polynomial Int :=
  1 + reconstructCoefficients (Finset.Icc 1 d) C.p nu
    (toricResidue I hcheck hcomp hint L)

/-- The returned polynomial has the constructed rank bound, constant term one,
and value one when the rank is zero. -/
theorem interiorToricPolynomial_degree :
    (interiorToricPolynomial I hcheck hcomp hint L).natDegree <= d ∧
    (interiorToricPolynomial I hcheck hcomp hint L).coeff 0 = 1 ∧
    (d = 0 -> interiorToricPolynomial I hcheck hcomp hint L = 1) := by
  classical
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_, ?_, ?_⟩
  · intro i hi
    simp only [interiorToricPolynomial, Polynomial.coeff_add, reconstructCoefficients_coeff]
    rw [ite_eq_right (by simp only [Finset.mem_Icc]; omega),
      Polynomial.coeff_one, ite_eq_right (by omega : i ≠ 0), add_zero]
  · simp [interiorToricPolynomial, reconstructCoefficients_coeff]
  · intro hzero
    simp [interiorToricPolynomial, hzero, reconstructCoefficients]

section Intrinsic

variable [Module.Finite (FractionRing (WittVector C.p C.k)) (toricInteriorSpace I)]
  (Q : Module.End (FractionRing (WittVector C.p C.k)) (toricInteriorSpace I)) (D : Polynomial Int)
  (hD : D.map (Int.castRingHom (FractionRing (WittVector C.p C.k))) = toricReciprocalDeterminant Q)
  (hbound : ∀ i, |D.coeff i| <= (coefficientBound I.N (compactRank I) (C.p ^ C.a) i : Int))
  (hiterate : ∀ x : compactInteriorSpace I,
    Q (LinearEquiv.ofEq _ _ (compactInteriorSpace_eq I) x) =
      LinearEquiv.ofEq _ _ (compactInteriorSpace_eq I)
        (((interiorNormalizedPFrobenius I L)^[C.a]) x))

include hD hbound hiterate in
private theorem interiorToricPolynomial_eq :
    interiorToricPolynomial I hcheck hcomp hint L = D := by
  classical
  let := Projective.wittVector_charZero (p := C.p) (k := C.k)
  obtain ⟨F, hF, hprec⟩ := interiorToricProduct_precision I hcheck hcomp hint L
  obtain ⟨G, hG, hdet⟩ := interiorToricProduct_determinant I hcheck hcomp hint L Q D hiterate hD
  have hFG : F = G := by
    apply Matrix.ext
    intro i j
    apply IsFractionRing.injective W K
    exact congrArg (fun M : Matrix (Fin d) (Fin d) K => M i j) (hF.trans hG.symm)
  subst G
  have hdegree : D.natDegree <= d := by
    have hnd : (D.map (Int.castRingHom W)).natDegree = D.natDegree :=
      Polynomial.natDegree_map_eq_of_injective
        (show Function.Injective (Int.castRingHom W) from Int.cast_injective) _
    rw [← hnd, hdet, ← Matrix.reverse_charpoly]
    simpa only [Fintype.card_fin] using
      (Polynomial.reverse_natDegree_le
        (frobeniusProduct WittVector.frobenius F C.a).charpoly).trans
          (le_of_eq (Matrix.charpoly_natDegree_eq_dim _))
  have hzero : D.coeff 0 = 1 := by
    apply (Int.cast_injective (α := W))
    have hc := congrArg (fun Q : Polynomial W => Q.coeff 0) hdet
    simpa only [Polynomial.coeff_map, eq_intCast,
      allCoefficientBudget_constant, Int.cast_one] using hc
  apply Polynomial.ext
  intro i
  rw [interiorToricPolynomial, Polynomial.coeff_add, reconstructCoefficients_coeff]
  by_cases hi : i ∈ Finset.Icc 1 d
  · have hb := Finset.mem_Icc.mp hi
    rw [ite_eq_left hi, Polynomial.coeff_one, ite_eq_right (by omega : i ≠ 0), zero_add]
    apply centeredRepresentative_eq_of_congr_of_abs_le _ (pow_pos C.prime.out.pos _)
      (toricResidue I hcheck hcomp hint L i) (D.coeff i)
      (coefficientBound I.N d (C.p ^ C.a) i)
      (Int.natCast_nonneg _) (hbound i)
    · exact_mod_cast (coefficientPrecision_valid
        (c := coefficientBound I.N d (C.p ^ C.a) i) C.prime.out.two_le).2.2
    · have hc := (truncate_eq_iff_dvd C (nu i) _ _).mpr (hprec C.a i C.degree_pos hb.1 hb.2)
      have hQi := congrArg (fun Q : Polynomial W => Q.coeff i) hdet
      simp only [Polynomial.coeff_map, eq_intCast] at hQi
      have hx : WittVector.truncate (nu i) (representative C
          ((finiteCharpolyRev C (toricCoefficientBudget I)
            (interiorToricMatrix I hcheck hcomp hint L) C.a).coeff i)) =
          (D.coeff i : A C (nu i)) := by
        rw [finiteCharpolyRev, ← hc, ← hQi, map_intCast]
      exact (decodeIntegerResidue_spec C _ (D.coeff i) hx).2.2.1
  · rw [ite_eq_right hi, add_zero]
    by_cases hi0 : i = 0
    · subst i
      simpa using hzero.symm
    · rw [Polynomial.coeff_one, ite_eq_right hi0,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegree (by
          simp only [Finset.mem_Icc, not_and_or] at hi
          omega))]

include hD hbound hiterate in
/-- The recovered polynomial equals the supplied intrinsic interior determinant.
Finiteness, integral coefficients, coefficient bounds, and p-to-q iteration
are explicit inputs. Deligne's smooth-projective theorem does not by itself
identify this Laurent interior subspace for every normal Newton polytope. -/
theorem interiorToricPolynomial_correct :
    (interiorToricPolynomial I hcheck hcomp hint L).map (Int.castRingHom K) =
      toricReciprocalDeterminant Q := by
  rw [interiorToricPolynomial_eq I hcheck hcomp hint L Q D hD hbound hiterate]
  exact hD

omit [Module.Finite (FractionRing (WittVector C.p C.k)) (toricInteriorSpace I)] in
/-- Run the finite residue-rank check before reconstructing the polynomial. -/
def checkedToricAlgorithm : Option (Polynomial Int) :=
  if h : toricRankCheck I = true then
    some (interiorToricPolynomial I h hcomp hint L)
  else none

omit [Module.Finite (FractionRing (WittVector C.p C.k)) (toricInteriorSpace I)] in
/-- Comparison witnesses certify the computation without changing its value. -/
theorem checkedToricAlgorithm_comparison_independent
    (hcomp' : ToricFilteredComparison I) (hint' : CompactInteriorComparison I)
    (L' : LaurentInteriorFrobeniusComparison I) :
    checkedToricAlgorithm I hcomp hint L = checkedToricAlgorithm I hcomp' hint' L' := by
  rfl

omit [Module.Finite (FractionRing (WittVector C.p C.k)) (toricInteriorSpace I)] in
theorem checkedToricAlgorithm_eq_none_iff :
    checkedToricAlgorithm I hcomp hint L = none ↔ toricRankCheck I = false := by
  classical
  simp only [checkedToricAlgorithm]
  split_ifs <;> simp_all

omit [Module.Finite (FractionRing (WittVector C.p C.k)) (toricInteriorSpace I)] in
theorem checkedToricAlgorithm_some_check {result : Polynomial Int}
    (hout : checkedToricAlgorithm I hcomp hint L = some result) :
    toricRankCheck I = true := by
  classical
  unfold checkedToricAlgorithm at hout
  split_ifs at hout with h
  exact h

omit [Module.Finite (FractionRing (WittVector C.p C.k)) (toricInteriorSpace I)] in
theorem checkedToricAlgorithm_some_eq {result : Polynomial Int}
    (hout : checkedToricAlgorithm I hcomp hint L = some result) :
    result = interiorToricPolynomial I
      (checkedToricAlgorithm_some_check I hcomp hint L hout) hcomp hint L := by
  have h := checkedToricAlgorithm_some_check I hcomp hint L hout
  simpa only [checkedToricAlgorithm, dite_eq_left h, Option.some.injEq] using hout.symm

omit [Module.Finite (FractionRing (WittVector C.p C.k)) (toricInteriorSpace I)] in
/-- The residue and terminal vanishing citations guarantee that the check succeeds. -/
theorem checkedToricAlgorithm_complete
    (hres : ToricKoszulExactness I I.equation) (hmac : ToricMacaulayVanishing I) :
    ∃ result, checkedToricAlgorithm I hcomp hint L = some result := by
  simp only [checkedToricAlgorithm, dite_eq_left (toricRankCheck_complete I hres hmac),
    Option.some.injEq, exists_eq']

include hD hbound hiterate in
/-- A returned polynomial is the intrinsic interior determinant, using Laurent
and interior comparisons, integrality, iteration, and coefficient bounds.
Deligne's smooth-projective theorem does not by itself
identify this Laurent interior subspace for every normal Newton polytope. -/
theorem checkedToricAlgorithm_correct {result : Polynomial Int}
    (hout : checkedToricAlgorithm I hcomp hint L = some result) :
    result.map (Int.castRingHom K) = toricReciprocalDeterminant Q ∧
    result.natDegree <= d ∧ result.coeff 0 = 1 ∧ (d = 0 -> result = 1) := by
  rw [checkedToricAlgorithm_some_eq I hcomp hint L hout]
  exact ⟨interiorToricPolynomial_correct I _ hcomp hint L Q D hD hbound hiterate,
    interiorToricPolynomial_degree I _ hcomp hint L⟩

end Intrinsic

section CompactWrappers

variable (T : ToricOutputContract I) (P : CompactPResidueComparison I T)

/-- Recover every coefficient of the finite determinant using the selected bounds. -/
def toricAlgorithm : Polynomial Int :=
  interiorToricPolynomial I hcheck hcomp hint (compactLaurentComparison I T P)

theorem toricAlgorithm_degree :
    (toricAlgorithm I hcheck hcomp hint T P).natDegree <= d ∧
    (toricAlgorithm I hcheck hcomp hint T P).coeff 0 = 1 ∧
    (d = 0 -> toricAlgorithm I hcheck hcomp hint T P = 1) :=
  interiorToricPolynomial_degree I hcheck hcomp hint (compactLaurentComparison I T P)

/-- The cited iteration comparison identifies the recovered polynomial with
the determinant of actual normalized Frobenius on the interior subspace. -/
theorem toricAlgorithm_correct
    (hiterate : ∀ x : compactInteriorSpace I,
      toricNormalizedFrobenius I T.openFrobenius T.interior_preserved
        (LinearEquiv.ofEq _ _ (compactInteriorSpace_eq I) x) =
      LinearEquiv.ofEq _ _ (compactInteriorSpace_eq I)
        (((compactNormalizedPFrobenius I T P)^[C.a]) x)) :
    letI := T.finite
    (toricAlgorithm I hcheck hcomp hint T P).map (Int.castRingHom K) =
      toricReciprocalDeterminant
        (toricNormalizedFrobenius I T.openFrobenius T.interior_preserved) := by
  let := T.finite
  exact interiorToricPolynomial_correct I hcheck hcomp hint (compactLaurentComparison I T P)
    (toricNormalizedFrobenius I T.openFrobenius T.interior_preserved) T.determinant
    T.integral_determinant (toricCoefficientBound I hint T) hiterate

end CompactWrappers

end Projective.VerifiedAlgorithm
