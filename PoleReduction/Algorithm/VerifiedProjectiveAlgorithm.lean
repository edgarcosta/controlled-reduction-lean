import PoleReduction.Algorithm.FiniteCutoffs
import PoleReduction.Algorithm.IntegerResidueDecoding
import PoleReduction.Algorithm.AllCoefficientReconstruction
import Mathlib.Data.List.Sublists
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# The projective polynomial algorithm

Search coordinate subsets in the order of the sublists of `0, ..., N`.
A passing controlled rank check supplies the reduction schedule. The computed
Griffiths basis and budget then determine finite Frobenius columns, their twisted
product, and every integer coefficient by centered recovery.

Correctness uses the Dwork and rigid comparisons, integrality, and Weil bounds
for the actual complement cohomology. The cited Macaulay theorem proves that
the search succeeds for S-smooth inputs with `|S| <= d`.
-/

noncomputable section

namespace Projective.VerifiedAlgorithm

open MvPolynomial DifferentialForms FrobeniusColumn FrobeniusPrecision FrobeniusSummary Hypersurface
open scoped BigOperators RatFunc

attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

variable (C : CoefficientInput.{0}) (I : ProjectiveInput C)

local notation "W" => WittVector C.p C.k
local notation "K" => FractionRing W

local instance : CharZero K := wittFractionField_charZero (p := C.p) (k := C.k) K
local notation "f" => projectiveScheduleEquation C I
local notation "hf" => projectiveScheduleEquation_homogeneous C I

private theorem algorithmDimension : I.N - 1 + 1 = I.N := by
  have := I.dimension_pos
  omega

private theorem algorithmDegree : 0 < I.d := by
  have := I.degree_ge_two
  omega

private theorem algorithmCharacteristic : I.N - 1 + 1 < C.p := by
  rw [algorithmDimension]
  exact lt_of_le_of_lt (le_max_right 2 I.N) I.characteristic_gt

private theorem algorithmNonzero : f ≠ 0 := by
  intro h
  apply (projectiveLift_homogeneous I).1
  apply rename_injective _ (Fin.cast_injective _)
  simpa only [projectiveScheduleEquation, map_zero] using h

private theorem algorithmSmooth : AlgebraicGeometry.Smooth
    (Hypersurface.divisorToBase W (I.N - 1 + 1) f hf) := by
  rcases I with ⟨N, d, hN, hdeg, hp, hpd, g, hg, h0, hs⟩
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
    exact projectiveLift_smooth (C := C) ⟨n + 1, d, hN, hdeg, hp, hpd, g, hg, h0, hs⟩

/-- The rank is the size of the computed monomial basis. -/
def projectiveAlgorithmRank : Nat :=
  Fintype.card (ComputedGriffithsIndex C (d := I.d) f)

/-- Enumerate coordinate subsets by the sublists of the ordered coordinates. -/
def projectiveCoordinateSets : List (Finset (Fin (I.N - 1 + 2))) :=
  (List.finRange (I.N - 1 + 2)).sublists.map List.toFinset

theorem mem_projectiveCoordinateSets (T : Finset (Fin (I.N - 1 + 2))) :
    T ∈ projectiveCoordinateSets C I := by
  let l := (List.finRange (I.N - 1 + 2)).filter (fun i => decide (i ∈ T))
  have hl : l.toFinset = T := by
    ext i
    simp [l]
  exact List.mem_map.mpr ⟨l, List.mem_sublists.mpr (List.filter_sublist), hl⟩

/-- Check the size, the nonempty seed set, and the controlled generator rank. -/
def projectiveCoordinateCheck (T : Finset (Fin (I.N - 1 + 2))) : Bool :=
  decide (T.Nonempty ∧ T.card ≤ I.d) && controlledRankCheck C f T I.d

private theorem coordinateCheck_spec {T : Finset (Fin (I.N - 1 + 2))}
    (h : projectiveCoordinateCheck C I T = true) :
    T.Nonempty ∧ T.card ≤ I.d ∧ controlledRankCheck C f T I.d = true := by
  simpa only [projectiveCoordinateCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

/-- The first passing subset; the empty set records that the search failed. -/
def projectiveSelectedCoordinates : Finset (Fin (I.N - 1 + 2)) :=
  ((projectiveCoordinateSets C I).find? (projectiveCoordinateCheck C I)).getD ∅

private theorem selectedCoordinates_check_iff :
    projectiveCoordinateCheck C I (projectiveSelectedCoordinates C I) = true ↔
      ∃ T, projectiveCoordinateCheck C I T = true := by
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨T, hT⟩
    have hs : ((projectiveCoordinateSets C I).find? (projectiveCoordinateCheck C I)).isSome :=
      List.find?_isSome.mpr ⟨T, mem_projectiveCoordinateSets C I T, hT⟩
    obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hs
    simpa only [projectiveSelectedCoordinates, hU, Option.getD_some] using List.find?_some hU

/-- The completeness scope: some controlled coordinate set has size at most d. -/
def ProjectiveAlgorithmScope : Prop :=
  ∃ T : Finset (Fin (I.N - 1 + 2)), T.card ≤ I.d ∧
    IsControlledSmooth (map WittVector.constantCoeff f) T

/-- Every smooth input with degree greater than the ambient dimension is in scope. -/
theorem projectiveAlgorithmScope_of_degree_gt (hdegree : I.N < I.d) :
    ProjectiveAlgorithmScope C I := by
  rcases I with ⟨N, d, hN, hdeg, hp, hpd, g, hg, h0, hs⟩
  cases N with
  | zero => omega
  | succ n =>
    dsimp only at hdegree
    let I : ProjectiveInput C := ⟨n + 1, d, hN, hdeg, hp, hpd, g, hg, h0, hs⟩
    have he : map WittVector.constantCoeff (projectiveScheduleEquation C I) = g := by
      rw [projectiveScheduleEquation_residue]
      change rename (Fin.cast (by omega) : Fin (n + 2) → Fin (n + 2)) g = g
      rw [Fin.cast_refl, rename_id]
      rfl
    refine ⟨Finset.univ, by simpa using (show n + 2 ≤ d by omega), ?_⟩
    change IsControlledSmooth (map WittVector.constantCoeff (projectiveScheduleEquation C I)) _
    rw [he]
    change IsControlledSmooth (n := n) g Finset.univ
    let := hs
    intro i
    obtain ⟨e, _, he⟩ := coordinate_powers_mem_jacobian_of_smooth C.k (n + 1)
      g hg h0 (L := AlgebraicClosure C.k) (RingHom.id C.k)
      ((CharP.cast_eq_zero_iff (AlgebraicClosure C.k) C.p d).not.mpr hpd) i
    refine ⟨e, ?_⟩
    have hgen : controlledGenerator g Finset.univ = (fun i => pderiv i g) := by
      funext j
      simp [controlledGenerator]
    rw [hgen]
    simpa only [map_id, jacobianIdeal] using he

theorem projectiveSelectedCoordinates_valid (hmac : MacaulayCutoff C.k)
    (hscope : ProjectiveAlgorithmScope C I) :
    projectiveCoordinateCheck C I (projectiveSelectedCoordinates C I) = true := by
  obtain ⟨T, hcard, hT⟩ := hscope
  let U := scheduleCoordinates T
  have hu : projectiveCoordinateCheck C I U = true := by
    rw [projectiveCoordinateCheck, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨scheduleCoordinates_nonempty T, scheduleCoordinates_card T I.degree_ge_two hcard⟩,
      controlledRankCheck_of_smooth C hmac f hf I.degree_ge_two U
        (scheduleCoordinates_smooth _ T hT)⟩
  exact (selectedCoordinates_check_iff C I).mpr ⟨U, hu⟩

/-- A passing finite check supplies the controlled input required by the column API. -/
def projectiveSelectedInput
    (h : projectiveCoordinateCheck C I (projectiveSelectedCoordinates C I) = true) :
    ProjectiveColumnInput C where
  toProjectiveInput := I
  coordinates := projectiveSelectedCoordinates C I
  coordinates_card := (coordinateCheck_spec C I h).2.1
  controlled := controlledRankCheck_smooth C f hf _ (coordinateCheck_spec C I h).2.2

private theorem selectedInput_check
    (h : projectiveCoordinateCheck C I (projectiveSelectedCoordinates C I) = true) :
    projectiveColumnRankCheck C (projectiveSelectedInput C I h) = true := by
  change controlledRankCheck C f
    (scheduleCoordinates (projectiveSelectedCoordinates C I)) I.d = true
  simpa only [scheduleCoordinates, ite_eq_right (coordinateCheck_spec C I h).1.ne_empty] using
    (coordinateCheck_spec C I h).2.2

/-- The uniform relative precision is positive, including when the rank is zero. -/
def projectiveAlgorithmRelative : Nat := max 1 (computedAllCoefficientBudget C (d := I.d) f)

/-- Store the normalized finite columns at their common precision. -/
def projectiveAlgorithmStorage : Nat :=
  workingBudget C.p I.N (projectiveAlgorithmRelative C I) + (I.N - 1)

private def algorithmBudget : ProjectiveColumnBudget C I.N :=
  columnBudget C I.N (projectiveAlgorithmRelative C I)
    (lt_of_le_of_lt (le_max_right 2 I.N) I.characteristic_gt)

/-- The selected pivots, sparse sums, and reduction maps determine this matrix. -/
def projectiveAlgorithmMatrix
    (h : projectiveCoordinateCheck C I (projectiveSelectedCoordinates C I) = true) :
    Matrix (ComputedGriffithsIndex C (d := I.d) f) (ComputedGriffithsIndex C (d := I.d) f)
      (A C (projectiveAlgorithmStorage C I)) :=
  projectiveColumnsOfRank C (projectiveSelectedInput C I h) (algorithmBudget C I)
    (selectedInput_check C I h)

/-- Reduce each coefficient to its own modulus before the ordered integer search. -/
def projectiveAlgorithmResidue (P : Polynomial (A C (projectiveAlgorithmStorage C I)))
    (i : Nat) : Int :=
  decodeIntegerResidue C (WittVector.truncate
    (coefficientPrecision C.p (coefficientBound I.N (projectiveAlgorithmRank C I) (C.p ^ C.a) i))
      (representative C (P.coeff i)))

private def recoverProjectivePolynomial (P : Polynomial (A C (projectiveAlgorithmStorage C I))) :
    Polynomial Int :=
  1 + reconstructCoefficients (Finset.Icc 1 (projectiveAlgorithmRank C I)) C.p
    (fun i => coefficientPrecision C.p
      (coefficientBound I.N (projectiveAlgorithmRank C I) (C.p ^ C.a) i))
    (projectiveAlgorithmResidue C I P)

/-- Compute every coefficient when a controlled coordinate subset passes the check. -/
def projectiveAlgorithm : Option (Polynomial Int) :=
  if h : projectiveCoordinateCheck C I (projectiveSelectedCoordinates C I) = true then
    some (recoverProjectivePolynomial C I
      (finiteCharpolyRev C _ (projectiveAlgorithmMatrix C I h) C.a))
  else none

theorem projectiveAlgorithm_eq_none_iff :
    projectiveAlgorithm C I = none ↔ ∀ T, projectiveCoordinateCheck C I T = false := by
  have hnone : projectiveAlgorithm C I = none ↔
      ¬projectiveCoordinateCheck C I (projectiveSelectedCoordinates C I) = true := by
    unfold projectiveAlgorithm
    split_ifs <;> simp_all
  rw [hnone, selectedCoordinates_check_iff, not_exists]
  simp only [Bool.not_eq_true]

theorem projectiveAlgorithm_some_check {result : Polynomial Int}
    (hout : projectiveAlgorithm C I = some result) :
    projectiveCoordinateCheck C I (projectiveSelectedCoordinates C I) = true := by
  unfold projectiveAlgorithm at hout
  split_ifs at hout with h
  · exact h

/-- Macaulay's cutoff guarantees a returned polynomial in the recorded S-smooth scope. -/
theorem projectiveAlgorithm_complete (hmac : MacaulayCutoff C.k)
    (hscope : ProjectiveAlgorithmScope C I) :
    ∃ result, projectiveAlgorithm C I = some result := by
  have h := projectiveSelectedCoordinates_valid C I hmac hscope
  simp only [projectiveAlgorithm, dite_eq_left h, Option.some.injEq, exists_eq']

theorem projectiveAlgorithm_empty {result : Polynomial Int}
    (hout : projectiveAlgorithm C I = some result)
    (hzero : projectiveAlgorithmRank C I = 0) : result = 1 := by
  have h := projectiveAlgorithm_some_check C I hout
  simp only [projectiveAlgorithm, dite_eq_left h, Option.some.injEq] at hout
  rw [← hout]
  simp [recoverProjectivePolynomial, hzero, reconstructCoefficients]

/-- Actual top cohomology of the complement of the specified Witt lift. -/
abbrev ProjectiveAlgorithmCohomology :=
  (complementGlobalDeRhamComplex K (map (algebraMap W K) f)
    ((hf).map _) (algorithmDegree C I)).homology (I.N - 1 + 1)

local notation "H" => ProjectiveAlgorithmCohomology C I
local notation "L" => wittGriffithsNumeratorLattice K f hf (algorithmDegree C I)
local notation "J" => ComputedGriffithsIndex C (d := I.d) f

private def algorithmLatticeBasis : Module.Basis J W L := by
  let := algorithmSmooth C I
  exact computedGriffithsBasis C f K hf (algorithmDegree C I) (algorithmNonzero C I)
    I.degree_prime_to_p (algorithmCharacteristic C I)

private def algorithmCohomologyBasis : Module.Basis J K H := by
  let := algorithmSmooth C I
  exact computedGriffithsCohomologyBasis C f K hf (algorithmDegree C I) (algorithmNonzero C I)
    I.degree_prime_to_p (algorithmCharacteristic C I)

instance : Module.Finite K H := Module.Finite.of_basis (algorithmCohomologyBasis C I)

local notation "b" => algorithmLatticeBasis C I
local notation "B" => algorithmCohomologyBasis C I
local notation "cl" => terminalClassMap C f K hf (algorithmDegree C I)
local notation "family" => computedGriffithsFamily C f K hf (algorithmDegree C I)

private theorem algorithmClass_coordinates (x : J → W) (i : J) :
    (B).repr (cl x) i = algebraMap W K (x i) := by
  let := algorithmSmooth C I
  have h := computedGriffithsCoordinates C f K hf (algorithmDegree C I)
    (algorithmNonzero C I) I.degree_prime_to_p (algorithmCharacteristic C I)
    (∑ j, x j • b j) i
  simpa [algorithmLatticeBasis, algorithmCohomologyBasis, terminalClassMap,
    Fintype.linearCombination_apply, computedGriffithsBasis_apply, Finsupp.single_apply] using h

section Columns

variable (h : projectiveCoordinateCheck C I (projectiveSelectedCoordinates C I) = true)
variable (frob : ProjectiveAlgorithmCohomology C I →+ ProjectiveAlgorithmCohomology C I)
variable (hfrob : DworkComparison (FractionRing (WittVector C.p C.k))
  (projectiveScheduleEquation C I) (projectiveScheduleEquation_homogeneous C I)
  (algorithmDegree C I) (fun x => frob x))

include h frob hfrob

set_option backward.isDefEq.respectTransparency false in
-- The precision proof must unfold the selected input and budget definitions.
private def algorithmColumnApproximation :
    ColumnApproximation L C.p (I.N - 1)
      (computedGriffithsPole C (d := I.d) f) (fun _ => projectiveAlgorithmRelative C I) where
  column j := (C.p : K)⁻¹ • frob (family j)
  computed j := cl (fun i => representative C (projectiveAlgorithmMatrix C I h i j))
  pole_pos j := (computedGriffithsPole_bounds C f j).1
  pole_le j := (computedGriffithsPole_bounds C f j).2
  precision j := by
    have hp := projectiveColumnsOfRank_precision C (projectiveSelectedInput C I h)
      (algorithmBudget C I) (selectedInput_check C I h) K frob hfrob j
    simpa only [projectiveSelectedInput, projectiveColumnPole, algorithmDimension,
      projectiveAlgorithmMatrix, algorithmBudget, columnBudget] using hp

/-- The exact integral matrix is defined by actual normalized Frobenius columns. -/
def projectiveExactMatrix : Matrix J J W :=
  (algorithmColumnApproximation C I h frob hfrob).matrix b

private theorem algorithmComputedMatrix :
    (algorithmColumnApproximation C I h frob hfrob).computedMatrix b =
      (projectiveAlgorithmMatrix C I h).map (representative C) := by
  apply Matrix.ext
  intro i j
  apply (IsFractionRing.injective W K)
  let := algorithmSmooth C I
  change algebraMap W K
    ((b).repr ((algorithmColumnApproximation C I h frob hfrob).integralComputed j) i) = _
  have hcoord := computedGriffithsCoordinates C f K hf (algorithmDegree C I)
    (algorithmNonzero C I) I.degree_prime_to_p (algorithmCharacteristic C I)
    ((algorithmColumnApproximation C I h frob hfrob).integralComputed j) i
  change (B).repr ((algorithmColumnApproximation C I h frob hfrob).integralComputed j).val i =
    algebraMap W K
      ((b).repr ((algorithmColumnApproximation C I h frob hfrob).integralComputed j) i) at hcoord
  rw [← hcoord]
  exact algorithmClass_coordinates C I _ i

private theorem algorithmExactColumn (j : J) :
    cl (fun i => projectiveExactMatrix C I h frob hfrob i j) =
      (C.p : K)⁻¹ • frob (family j) := by
  have he := congrArg Subtype.val
    ((b).sum_repr ((algorithmColumnApproximation C I h frob hfrob).integralColumn j))
  simpa only [terminalClassMap, Fintype.linearCombination_apply, Submodule.coe_sum,
    Submodule.coe_smul, projectiveExactMatrix,
    ColumnApproximation.matrix, algorithmLatticeBasis, computedGriffithsBasis_apply,
    ColumnApproximation.integralColumn, algorithmColumnApproximation] using he

private theorem algorithmProductClass
    (hsemi : ∀ (c : W) (x : H), frob (c • x) = WittVector.frobenius c • frob x)
    (a : Nat) (j : J) :
    cl (fun i => frobeniusProduct WittVector.frobenius
      (projectiveExactMatrix C I h frob hfrob) a i j) =
        (((C.p : K)⁻¹ • frob : H →+ H)^[a]) (family j) := by
  classical
  let A := projectiveExactMatrix C I h frob hfrob
  let phi : H →+ H := (C.p : K)⁻¹ • frob
  have hphi (c : W) (x : H) : phi (c • x) = WittVector.frobenius c • phi x := by
    change (C.p : K)⁻¹ • frob (c • x) = _
    rw [hsemi, smul_comm]
    rfl
  induction a with
  | zero => simp [frobeniusProduct, terminalClassMap, Fintype.linearCombination_apply,
      Matrix.one_apply]
  | succ a ih =>
    change cl (fun i => (A * WittVector.frobenius.mapMatrix
      (frobeniusProduct WittVector.frobenius A a)) i j) = _
    rw [Function.iterate_succ_apply', ← ih]
    change _ = phi (cl _)
    simp only [terminalClassMap, Fintype.linearCombination_apply,
      map_sum, hphi, Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    change (∑ i, A i l • WittVector.frobenius
      (frobeniusProduct WittVector.frobenius A a l j) • family i) =
        WittVector.frobenius (frobeniusProduct WittVector.frobenius A a l j) •
          ((C.p : K)⁻¹ • frob (family l))
    rw [← algorithmExactColumn C I h frob hfrob l]
    simp only [terminalClassMap, Fintype.linearCombination_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _

private theorem algorithmProduct_toMatrix
    (hsemi : ∀ (c : W) (x : H), frob (c • x) = WittVector.frobenius c • frob x)
    (frobQ : Module.End K H)
    (hiterate : ∀ x, (C.p ^ C.a : K)⁻¹ • frobQ x =
      (((C.p : K)⁻¹ • frob : H →+ H)^[C.a]) x) :
    LinearMap.toMatrix B B ((C.p ^ C.a : K)⁻¹ • frobQ) =
      (frobeniusProduct WittVector.frobenius
        (projectiveExactMatrix C I h frob hfrob) C.a).map (algebraMap W K) := by
  apply Matrix.ext
  intro i j
  rw [LinearMap.toMatrix_apply]
  change (B).repr ((C.p ^ C.a : K)⁻¹ • frobQ (B j)) i = _
  let := algorithmSmooth C I
  have hb : B j = family j := computedGriffithsCohomologyBasis_apply C f K hf
    (algorithmDegree C I) (algorithmNonzero C I) I.degree_prime_to_p (algorithmCharacteristic C I) j
  rw [hiterate, hb, ← algorithmProductClass C I h frob hfrob hsemi]
  exact algorithmClass_coordinates C I _ i

omit h frob hfrob in
private theorem algorithmCoefficientStorage {i : Nat}
    (hi : i ∈ Finset.Icc 1 (projectiveAlgorithmRank C I)) :
    coefficientPrecision C.p (coefficientBound I.N (projectiveAlgorithmRank C I) (C.p ^ C.a) i) ≤
      projectiveAlgorithmStorage C I := by
  have hnu := coefficientPrecision_le_uniform (p := C.p)
    (bound := coefficientBound I.N (projectiveAlgorithmRank C I) (C.p ^ C.a)) hi
  have hR : allCoefficientBudget I.N (projectiveAlgorithmRank C I) (C.p ^ C.a) C.p ≤
      projectiveAlgorithmRelative C I := by
    simpa only [projectiveAlgorithmRelative, computedAllCoefficientBudget,
      algorithmDimension, projectiveAlgorithmRank] using
      (le_max_right 1 (computedAllCoefficientBudget C (d := I.d) f))
  have hw := workingBudget_valid (R := projectiveAlgorithmRelative C I) C.prime.out
    (lt_of_le_of_lt (le_max_right 2 I.N) I.characteristic_gt)
    I.dimension_pos 1 le_rfl I.dimension_pos
  dsimp only at hw
  change coefficientPrecision C.p _ ≤ _ at hnu
  change _ ≤ workingBudget C.p I.N (projectiveAlgorithmRelative C I) + (I.N - 1)
  change coefficientPrecision C.p _ ≤ allCoefficientBudget _ _ _ _ at hnu
  omega

omit h frob hfrob in
private theorem algorithmCoefficientPrecision {i : Nat}
    (hi : i ∈ Finset.Icc 1 (projectiveAlgorithmRank C I)) :
    coefficientPrecision C.p (coefficientBound I.N (projectiveAlgorithmRank C I) (C.p ^ C.a) i) ≤
      projectiveAlgorithmRelative C I := by
  have hnu := coefficientPrecision_le_uniform (p := C.p)
    (bound := coefficientBound I.N (projectiveAlgorithmRank C I) (C.p ^ C.a)) hi
  apply hnu.trans
  change allCoefficientBudget I.N (projectiveAlgorithmRank C I) (C.p ^ C.a) C.p ≤ _
  simpa only [projectiveAlgorithmRelative, computedAllCoefficientBudget,
    algorithmDimension, projectiveAlgorithmRank] using
    (le_max_right 1 (computedAllCoefficientBudget C (d := I.d) f))

private theorem algorithmRecover (Q : Polynomial Int)
    (hQ : Q.map (Int.castRingHom W) =
      (frobeniusProduct WittVector.frobenius
        (projectiveExactMatrix C I h frob hfrob) C.a).charpolyRev)
    (hbound : ∀ i, |Q.coeff i| ≤
      (coefficientBound I.N (projectiveAlgorithmRank C I) (C.p ^ C.a) i : Int)) :
    projectiveAlgorithm C I = some Q := by
  classical
  let := wittVector_charZero (p := C.p) (k := C.k)
  let P := finiteCharpolyRev C _ (projectiveAlgorithmMatrix C I h) C.a
  let nu := fun i => coefficientPrecision C.p
    (coefficientBound I.N (projectiveAlgorithmRank C I) (C.p ^ C.a) i)
  have hcong := (finiteCharpolyRev_precision C _ (projectiveAlgorithmMatrix C I h)
    (w := fun j => I.N - 1 + 1 - computedGriffithsPole C f j)
    (r := fun _ => projectiveAlgorithmRelative C I) (kappa := projectiveAlgorithmRelative C I)
    (fun _ => Nat.le_add_left _ _)
    ((algorithmColumnApproximation C I h frob hfrob).matrix_columnDivisible b)
    (by
      have hc := (algorithmColumnApproximation C I h frob hfrob).matrix_columnCongruent b
      rw [algorithmComputedMatrix C I h frob hfrob] at hc
      exact hc)
    C.degree_pos (Finset.Icc 1 (projectiveAlgorithmRank C I)) nu
    (fun _ hi => algorithmCoefficientStorage C I hi)
    (by
      intro i hi s _ j
      simp only [min_self, ite_self]
      exact (algorithmCoefficientPrecision C I hi).trans (Nat.le_add_left _ _))).1
  have hdegree : Q.natDegree ≤ projectiveAlgorithmRank C I := by
    have hnd : (Q.map (Int.castRingHom W)).natDegree = Q.natDegree :=
      Polynomial.natDegree_map_eq_of_injective
        (show Function.Injective (Int.castRingHom W) from Int.cast_injective) Q
    rw [← hnd, hQ,
      ← Matrix.reverse_charpoly]
    exact (Polynomial.reverse_natDegree_le _).trans (le_of_eq (Matrix.charpoly_natDegree_eq_dim _))
  have hzero : Q.coeff 0 = 1 := by
    apply (Int.cast_injective (α := W))
    have hc := congrArg (fun T : Polynomial W => T.coeff 0) hQ
    simpa only [Polynomial.coeff_map, eq_intCast,
      allCoefficientBudget_constant, Int.cast_one] using hc
  rw [projectiveAlgorithm, dite_eq_left h]
  congr 1
  apply Polynomial.ext
  intro i
  rw [recoverProjectivePolynomial, Polynomial.coeff_add, reconstructCoefficients_coeff]
  by_cases hi : i ∈ Finset.Icc 1 (projectiveAlgorithmRank C I)
  · have hipos := (Finset.mem_Icc.mp hi).1
    rw [ite_eq_left hi, Polynomial.coeff_one, ite_eq_right (by omega : i ≠ 0), zero_add]
    apply centeredRepresentative_eq_of_congr_of_abs_le _ (pow_pos C.prime.out.pos _)
      (projectiveAlgorithmResidue C I P i) (Q.coeff i)
      (coefficientBound I.N (projectiveAlgorithmRank C I) (C.p ^ C.a) i)
      (Int.natCast_nonneg _) (hbound i)
    · exact_mod_cast (coefficientPrecision_valid (c :=
        coefficientBound I.N (projectiveAlgorithmRank C I) (C.p ^ C.a) i) C.prime.out.two_le).2.2
    · have hc := hcong i hi
      have hQi := congrArg (fun T : Polynomial W => T.coeff i) hQ
      simp only [Polynomial.coeff_map, eq_intCast] at hQi
      dsimp only [projectiveExactMatrix] at hQi
      have hx : WittVector.truncate (nu i) (representative C (P.coeff i)) =
          (Q.coeff i : A C (nu i)) := by
        rw [← TruncatedWittVector.truncate_wittVector_truncate
          (algorithmCoefficientStorage C I hi), representative_spec,
          ← hc, ← hQi, map_intCast]
      exact (decodeIntegerResidue_spec C _ (Q.coeff i) hx).2.2.1
  · rw [ite_eq_right hi, add_zero]
    by_cases hi0 : i = 0
    · subst i
      simpa using hzero.symm
    · rw [Polynomial.coeff_one, ite_eq_right hi0,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegree (by
          simp only [Finset.mem_Icc, not_and_or] at hi
          omega))]

end Columns

/-- Cited p- and q-Frobenius comparisons on the actual projective complement.
The series is Costa (1.6), thesis pp. 9-10; the comparison is AKR,
Proposition 2.4.1(a) and Definition 2.4.2, p. 14 of the public preprint.
Functoriality gives Witt semilinearity and the normalized p-to-q iteration. -/
structure ProjectiveFrobeniusComparison where
  frobenius : H →+ H
  dwork : DworkComparison K f hf (algorithmDegree C I) frobenius
  semilinear : ∀ (c : W) (x : H),
    frobenius (c • x) = WittVector.frobenius c • frobenius x
  qFrobenius : Module.End K H
  iterate : ∀ x, (C.p ^ C.a : K)⁻¹ • qFrobenius x =
    (((C.p : K)⁻¹ • frobenius : H →+ H)^[C.a]) x

/-- The reciprocal determinant of normalized q-Frobenius on actual cohomology. -/
def projectiveTarget (T : ProjectiveFrobeniusComparison C I) : Polynomial K :=
  ((C.p ^ C.a : K)⁻¹ • T.qFrobenius).charpoly.reverse

/-- Integrality and weight N-1 bounds for normalized complement Frobenius.
Deligne, Theorem (1.6), p. 276, and Katz-Messing, Theorem 1, p. 74,
apply through the primitive identification in AKR, Section 3.3, pp. 18-19.
The inherited Tate factor is removed from the compact middle determinant. -/
def ProjectiveIntegralWeilBound (T : ProjectiveFrobeniusComparison C I) : Prop :=
  ∃ Q : Polynomial Int, Q.map (Int.castRingHom K) = projectiveTarget C I T ∧
    ∀ i, |(Q.coeff i : Real)| ≤
      ((Module.finrank K H).choose i : Real) *
        (C.p ^ C.a : Real) ^ ((((I.N - 1) * i : Nat) : Real) / 2)

/-- Suppose `projectiveAlgorithm` returns `result`, with the supplied Frobenius comparison
and integral Weil bounds. After mapping to `K`, it equals the reciprocal determinant
of normalized q-Frobenius on complement cohomology. Each chosen modulus exceeds twice
the coefficient bound, so centered reconstruction recovers the integer coefficients. -/
theorem projectiveAlgorithm_correct {result : Polynomial Int}
    (hout : projectiveAlgorithm C I = some result) (T : ProjectiveFrobeniusComparison C I)
    (hintegral : ProjectiveIntegralWeilBound C I T) :
    result.map (Int.castRingHom K) = projectiveTarget C I T := by
  obtain ⟨Q, hint, hweil⟩ := hintegral
  let h := projectiveAlgorithm_some_check C I hout
  have hmatrix := algorithmProduct_toMatrix C I h T.frobenius T.dwork T.semilinear
    T.qFrobenius T.iterate
  have htarget : projectiveTarget C I T =
      (frobeniusProduct WittVector.frobenius
        (projectiveExactMatrix C I h T.frobenius T.dwork) C.a).charpolyRev.map
          (algebraMap W K) := by
    rw [projectiveTarget, ← LinearMap.charpoly_toMatrix _ B, Matrix.reverse_charpoly,
      hmatrix, charpolyRev_map]
  have hQ : Q.map (Int.castRingHom W) =
      (frobeniusProduct WittVector.frobenius
        (projectiveExactMatrix C I h T.frobenius T.dwork) C.a).charpolyRev := by
    apply Polynomial.map_injective (algebraMap W K) (IsFractionRing.injective W K)
    rw [Polynomial.map_map]
    have hc : (algebraMap W K).comp (Int.castRingHom W) = Int.castRingHom K := by
      ext z
      simp
    rw [hc, hint, htarget]
  have hbound (i : Nat) : |Q.coeff i| ≤
      (coefficientBound I.N (projectiveAlgorithmRank C I) (C.p ^ C.a) i : Int) := by
    apply coefficientBound_of_weil (one_le_pow₀ C.prime.out.one_le)
    have hrank : Module.finrank K H = projectiveAlgorithmRank C I :=
      Module.finrank_eq_card_basis B
    simpa only [hrank, Nat.cast_pow] using hweil i
  have he : result = Q := Option.some.inj
    (hout.symm.trans (algorithmRecover C I h T.frobenius T.dwork Q hQ hbound))
  rw [he]
  exact hint

/-- Projective solutions of the input equation over the supplied finite extension. -/
def ProjectiveAlgorithmPoint (E : Type) [Field E] (rho : C.k →+* E) :=
  {P : Projectivization E (Fin (I.N + 1) → E) |
    ∃ x : Fin (I.N + 1) → E, ∃ hx : x ≠ 0,
      Projectivization.mk E x hx = P ∧ MvPolynomial.eval₂ rho x I.equation = 0}

instance projectiveAlgorithmPoint_finite (E : Type) [Field E] [Finite E] (rho : C.k →+* E) :
    Finite (ProjectiveAlgorithmPoint C I E rho) := by
  unfold ProjectiveAlgorithmPoint Projectivization
  infer_instance

/-- The zeta function is regular at zero, and its logarithmic derivative counts points. -/
def ProjectiveAlgorithmZetaFunction (Z : RatFunc K) : Prop :=
  let z := algebraMap _ (LaurentSeries K) Z
  z.coeff 0 = 1 ∧ (∀ j : Int, j < 0 → z.coeff j = 0) ∧
    ∀ (r : Nat) (E : Type) [Field E] [Finite E] (rho : C.k →+* E),
      Nat.card E = (C.p ^ C.a) ^ (r + 1) →
      (LaurentSeries.derivative K z / z).coeff (r : Int) =
        (Nat.card (ProjectiveAlgorithmPoint C I E rho) : K)

/-- The projective ambient factors in degrees zero through `N - 1`. -/
def projectiveTateDenominator : RatFunc K :=
  ∏ j ∈ Finset.range I.N, algebraMap (Polynomial K) (RatFunc K)
    (1 - Polynomial.C ((C.p ^ C.a : K) ^ j) * Polynomial.X)

/-- The supplied zeta comparison is Costa (1.3)-(1.4), thesis p. 6.
AKR, Proposition 2.4.1(b), supplies the residue twist; its Section 3.3
identifies normalized complement Frobenius with compact primitive Frobenius.
The rational point-count zeta function and its comparison are explicit inputs. -/
theorem projectiveAlgorithm_zeta {result : Polynomial Int}
    (hout : projectiveAlgorithm C I = some result) (T : ProjectiveFrobeniusComparison C I)
    (hintegral : ProjectiveIntegralWeilBound C I T)
    (hzeta : ∀ Z : RatFunc K, ProjectiveAlgorithmZetaFunction C I Z →
      Z = (algebraMap (Polynomial K) (RatFunc K) (projectiveTarget C I T)) ^
        ((-1 : Int) ^ I.N) / projectiveTateDenominator C I)
    (Z : RatFunc K) (hZ : ProjectiveAlgorithmZetaFunction C I Z) :
    Z = (algebraMap (Polynomial K) (RatFunc K)
      (result.map (Int.castRingHom K))) ^ ((-1 : Int) ^ I.N) /
        projectiveTateDenominator C I := by
  rw [projectiveAlgorithm_correct C I hout T hintegral]
  exact hzeta Z hZ

end Projective.VerifiedAlgorithm
