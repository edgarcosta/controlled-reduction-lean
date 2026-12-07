import PoleReduction.Algorithm.FiniteToricSparseSum
import PoleReduction.Algorithm.ProjectiveColumnNormalization

/-!
# Finite normalized Laurent columns

The carried reduction uses D_s=(ps-1)!/(N-1)!. The terminal factorial is a
unit since p>N. Multiplying the carried coordinates by this factorial lets
the existing exact division routine normalize by p^(N-1)/D_s. Divisibility
is proved before division, using the actual Laurent series and its tail.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open Projective.Toric Projective.ToricChart Projective.FrobeniusColumn
open scoped BigOperators

variable {C : CoefficientInput} (I : ToricInput C)
local notation "W" => WittVector C.p C.k
local notation "K" => FractionRing W
local notation "H" => ToricOpenCohomology I
local notation "L" => toricOpenLattice I

local instance : CharZero K :=
  Projective.wittFractionField_charZero (p := C.p) (k := C.k) _
local instance : Module W H := Module.compHom _ (algebraMap W K)
local instance : IsScalarTower W K H :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

def toricDenominator (m cutoff : Nat) : Nat :=
  (C.p * (m + cutoff - 1) - 1).factorial / (I.N - 1).factorial

theorem toricTerminalFactorial_isUnit : IsUnit ((I.N - 1).factorial : W) := by
  apply Projective.DifferentialForms.witt_natCast_isUnit_of_not_dvd
  rw [C.prime.out.dvd_factorial]
  have := I.characteristic_gt
  omega

theorem toricDenominator_mul {m cutoff : Nat} (hm : 1 <= m) (hc : 1 <= cutoff) :
    toricDenominator I m cutoff * (I.N - 1).factorial =
      projectiveDenominator C m cutoff := by
  unfold toricDenominator projectiveDenominator
  rw [Nat.add_comm cutoff m]
  apply Nat.div_mul_cancel
  apply Nat.factorial_dvd_factorial
  have hp : I.N < C.p := (le_max_right 2 I.N).trans_lt I.characteristic_gt
  have hs : 1 <= m + cutoff - 1 := by omega
  have hps := Nat.le_mul_of_pos_right C.p hs
  omega

/-- The terminal factorial removes no p-adic digits. -/
theorem toricDenominator_valuation {m cutoff : Nat} (hm : 1 <= m) (hc : 1 <= cutoff) :
    padicValNat C.p (toricDenominator I m cutoff) =
      padicValNat C.p (projectiveDenominator C m cutoff) := by
  have hf : ¬ C.p ∣ (I.N - 1).factorial := by
    rw [C.prime.out.dvd_factorial]
    have := I.characteristic_gt
    omega
  have he := toricDenominator_mul I hm hc
  have hD : toricDenominator I m cutoff ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at he
    exact Nat.factorial_ne_zero _ he.symm
  rw [← he, padicValNat.mul hD (Nat.factorial_ne_zero _),
    padicValNat.eq_zero_of_not_dvd hf, add_zero]

private def terminalPoleUnit (m : Nat) (hm : 1 <= m) (hmN : m < I.N) : Wˣ :=
  WittVector.mkUnit (a := Units.mk0 (m : C.k) (by
    rw [ne_eq, CharP.cast_eq_zero_iff C.k C.p]
    exact Nat.not_dvd_of_pos_of_lt hm
      (hmN.trans ((le_max_right 2 I.N).trans_lt I.characteristic_gt))))
    (map_natCast (WittVector.constantCoeff : W →+* C.k) m)

/-- Integral terminal coordinates use the explicit Witt inverse of each unit pole. -/
def toricIntegralTerminalCoordinates : (m : Nat) -> (hm : m <= I.N) ->
    supportedNumeratorSpace I W m -> (ComputedToricIndex I -> W)
  | 0, _, b => Pi.single none (b.val.coeff 0)
  | m + 1, hm, b =>
      (fun i => computedToricSplitCoordinates I ⟨m, by omega⟩ b i) +
        if h : m = 0 then
          Pi.single none ((computedToricDivisionCoefficients I (m + 1) b none).val.coeff 0)
        else
          toricIntegralTerminalCoordinates m (by omega)
              (computedToricDivisionCoefficients I (m + 1) b none) +
            (↑(terminalPoleUnit I m (by omega) (by omega))⁻¹ : W) •
              toricIntegralTerminalCoordinates m (by omega) (toricTerminalDerivative I m b)

theorem toricIntegralTerminalCoordinates_map (m : Nat) (hm : m <= I.N)
    (b : supportedNumeratorSpace I W m) :
    (fun i => algebraMap W K (toricIntegralTerminalCoordinates I m hm b i)) =
      toricTerminalCoordinates I m hm b := by
  induction m with
  | zero =>
      ext i
      by_cases h : i = none <;>
        simp [toricIntegralTerminalCoordinates, toricTerminalCoordinates,
          h]
  | succ m ih =>
      ext i
      simp only [toricIntegralTerminalCoordinates, toricTerminalCoordinates, Pi.add_apply]
      split_ifs with h
      · by_cases hi : i = none <;>
          simp [hi, toricRemainderVector]
      · have hu : (terminalPoleUnit I m (by omega) (by omega) : W) = (m : W) := rfl
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
          map_units_inv, hu, map_natCast]
        rw [congrFun (ih (by omega) _) i, congrFun (ih (by omega) _) i]
        rfl

def toricIntegralCoordinateClass : (ComputedToricIndex I -> W) →ₗ[W] H :=
  (toricCoordinateClass I).restrictScalars W |>.comp
    (LinearMap.pi fun i => (Algebra.linearMap W K).comp (LinearMap.proj i))

theorem toricIntegralTerminalCoordinates_spec (m : Nat) (hm : m <= I.N)
    (b : supportedNumeratorSpace I W m) :
    toricIntegralCoordinateClass I (toricIntegralTerminalCoordinates I m hm b) =
      toricNumeratorClass I m b.val := by
  change toricCoordinateClass I (fun i => algebraMap W K
    (toricIntegralTerminalCoordinates I m hm b i)) = _
  rw [toricIntegralTerminalCoordinates_map, toricTerminalCoordinates_spec]

/-- The finite matrix evaluates every terminal block in the computed open basis. -/
def toricFiniteTerminalMatrix (M m : Nat) (hm : m <= I.N) :
    Matrix (ComputedToricIndex I) (Fin (laurentMonomials I m).length) (A C M) :=
  fun i j => WittVector.truncate M (toricIntegralTerminalCoordinates I m hm
    (supportedSynthesis I W m (Pi.single j 1)) i)

private def terminalLift (m : Nat) (hm : m <= I.N)
    (b : supportedNumeratorSpace I W m) : ComputedToricIndex I -> W :=
  fun i => ∑ j, toricIntegralTerminalCoordinates I m hm
    (supportedSynthesis I W m (Pi.single j 1)) i *
      ((supportedCoordinates I W m).symm b) j

private theorem terminalLift_spec (m : Nat) (hm : m <= I.N)
    (b : supportedNumeratorSpace I W m) :
    toricIntegralCoordinateClass I (terminalLift I m hm b) = toricNumeratorClass I m b.val := by
  classical
  have he : terminalLift I m hm b = ∑ j,
      ((supportedCoordinates I W m).symm b) j •
        toricIntegralTerminalCoordinates I m hm (supportedSynthesis I W m (Pi.single j 1)) := by
    ext i
    simp [terminalLift, mul_comm]
  rw [he, map_sum]
  simp_rw [map_smul, toricIntegralTerminalCoordinates_spec, ← map_smul]
  rw [← map_sum]
  congr 1
  have hs : (∑ j, ((supportedCoordinates I W m).symm b) j •
      supportedSynthesis I W m (Pi.single j 1)) = b := by
    change (∑ j, ((supportedCoordinates I W m).symm b) j •
      (supportedCoordinates I W m) (Pi.single j 1)) = b
    simp_rw [← map_smul]
    rw [← map_sum]
    apply (supportedCoordinates I W m).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext j
    simp [Pi.single_apply]
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hs

private theorem terminalLift_truncate (M m : Nat) (hm : m <= I.N)
    (b : supportedNumeratorSpace I (A C M) m) :
    (toricFiniteTerminalMatrix I M m hm).mulVec ((supportedCoordinates I (A C M) m).symm b) =
      fun i => WittVector.truncate M
        (terminalLift I m hm (toricNumeratorRepresentative I M m b) i) := by
  classical
  funext i
  simp only [toricFiniteTerminalMatrix, Matrix.mulVec, dotProduct, terminalLift,
    map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change _ = WittVector.truncate M ((toricNumeratorRepresentative I M m b).val.coeff
    ((laurentMonomials I m).get j))
  have h := congrArg (fun q : supportedNumeratorSpace I (A C M) m =>
    q.val.coeff ((laurentMonomials I m).get j))
      (toricNumeratorRepresentative_spec I M m b)
  change b.val.coeff ((laurentMonomials I m).get j) = _
  simpa only [mapToricNumerator, AddMonoidAlgebra.coeff_mapRingHom] using h.symm

private theorem integralCoordinateClass_injective (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) : Function.Injective (toricIntegralCoordinateClass I) := by
  intro x y h
  have he := congrArg (computedToricBasis I hcheck hcomp).basis.repr h
  change (computedToricBasis I hcheck hcomp).basis.repr
    (toricCoordinateClass I (fun i => algebraMap W K (x i))) =
    (computedToricBasis I hcheck hcomp).basis.repr
      (toricCoordinateClass I (fun i => algebraMap W K (y i))) at he
  rw [toricCoordinateClass_coordinates, toricCoordinateClass_coordinates] at he
  funext i
  exact (IsFractionRing.injective W K) (DFunLike.congr_fun he i)

private theorem integralCoordinateClass_mem (x : ComputedToricIndex I -> W) :
    toricIntegralCoordinateClass I x ∈ L := by
  apply (Submodule.mem_span_range_iff_exists_fun W).mpr
  exact ⟨x, by simp [toricIntegralCoordinateClass, toricCoordinateClass, algebraMap_smul]⟩

private theorem integralCoordinateClass_mem_power_iff (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (x : ComputedToricIndex I -> W) (e : Nat) :
    toricIntegralCoordinateClass I x ∈ powerLattice L C.p e ↔
      ∀ i, (C.p : W) ^ e ∣ x i := by
  classical
  constructor
  · rintro ⟨z, hz, he⟩
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun W).mp hz
    have hy' : toricIntegralCoordinateClass I y = z := by
      simpa [toricIntegralCoordinateClass, toricCoordinateClass, algebraMap_smul] using hy
    have hx : (C.p : W) ^ e • y = x := by
      apply integralCoordinateClass_injective I hcheck hcomp
      rw [map_smul, hy']
      exact he
    intro i
    exact ⟨y i, (congrFun hx i).symm⟩
  · intro hx
    choose y hy using hx
    have he : x = (C.p : W) ^ e • y := funext hy
    rw [he, map_smul]
    exact ⟨_, integralCoordinateClass_mem I y, rfl⟩

/-- Remove the known logarithmic factor p^N before the carried reduction. -/
def toricColumnSource (m cutoff : Nat) (g : supportedNumeratorSpace I W m) (j : Fin cutoff) :
    supportedNumeratorSpace I W (C.p * (m + j.val)) :=
  ⟨(DworkLift.lemma110Coeff m cutoff j.val : W) •
    (laurentFrobeniusLift C g.val * laurentFrobeniusLift C (toricLift I) ^ j.val), by
    apply supportedIn_smul
    have hDelta : Convex Real (newtonPolytope I.equation) := convex_convexHull Real _
    apply lifted_product_supported C hDelta g.property
    have hf : SupportedIn (newtonPolytope I.equation) 1 (toricLift I) := by
      rw [← (toricLift_newton I).1]
      exact supportedIn_newtonPolytope _
    simpa only [Nat.mul_one] using laurentFrobeniusLift_supported C hf⟩

private theorem finiteColumnSource_equation (M m cutoff : Nat)
    (g : supportedNumeratorSpace I W m) (j : Fin cutoff) :
    (DworkLift.lemma110Coeff m cutoff j.val : A C M) •
      (finiteLaurentFrobeniusLift C M
        (AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M) g.val) *
        finiteLaurentFrobeniusLift C M
          (AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M) (toricLift I)) ^ j.val) =
      AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M)
        (toricColumnSource I m cutoff g j).val := by
  simp only [toricColumnSource, finiteLaurentFrobeniusLift_truncate,
    Algebra.smul_def, map_mul, map_pow, map_intCast]

def toricFiniteColumnSource (M m cutoff : Nat) (g : supportedNumeratorSpace I W m)
    (j : Fin cutoff) : supportedNumeratorSpace I (A C M) (C.p * (m + j.val)) :=
  ⟨(DworkLift.lemma110Coeff m cutoff j.val : A C M) •
      (finiteLaurentFrobeniusLift C M
        (AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M) g.val) *
        finiteLaurentFrobeniusLift C M
          (AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M) (toricLift I)) ^ j.val), by
    rw [finiteColumnSource_equation I M m cutoff g j]
    exact (mapToricNumerator I (WittVector.truncate M) _
      (toricColumnSource I m cutoff g j)).property⟩

private theorem finiteColumnSource_spec (M m cutoff : Nat)
    (g : supportedNumeratorSpace I W m) (j : Fin cutoff) :
    toricFiniteColumnSource I M m cutoff g j =
      mapToricNumerator I (WittVector.truncate M) _ (toricColumnSource I m cutoff g j) :=
  Subtype.ext (finiteColumnSource_equation I M m cutoff g j)

/-- Restoring p^N gives exactly the earlier finite sparse numerator. -/
theorem toricFiniteColumnSource_volume (M m cutoff : Nat)
    (g : supportedNumeratorSpace I W m) (j : Fin cutoff) :
    finiteToricSparseSupported I M m cutoff g j =
      (C.p : A C M) ^ I.N • toricFiniteColumnSource I M m cutoff g j := by
  apply Subtype.ext
  change _ = (C.p : A C M) ^ I.N • (toricFiniteColumnSource I M m cutoff g j).val
  simp only [finiteToricSparseSupported, finiteToricSparseNumerator,
    toricFiniteColumnSource, mul_smul]

def toricColumnBlocks (M m cutoff : Nat) (g : supportedNumeratorSpace I W m) :=
  finiteToricCarried I M (m + cutoff - 1) (fun i => C.p * (m + i.val))
    (toricFiniteColumnSource I M m cutoff g)

private theorem columnBlocks_pole (M m cutoff : Nat) (g : supportedNumeratorSpace I W m)
    (i : Fin cutoff) : (toricColumnBlocks I M m cutoff g i).1 <= I.N :=
  finiteToricCarried_pole I _ _ _ _ i

def toricColumnCarriedLift (M m cutoff : Nat) (g : supportedNumeratorSpace I W m) :
    ComputedToricIndex I -> W :=
  (I.N - 1).factorial • ∑ i, terminalLift I _ (columnBlocks_pole I M m cutoff g i)
    (toricNumeratorRepresentative I M _ (toricColumnBlocks I M m cutoff g i).2)

def toricColumnCarriedVector (M m cutoff : Nat) (g : supportedNumeratorSpace I W m) :
    ComputedToricIndex I -> A C M :=
  (I.N - 1).factorial • ∑ i,
    (toricFiniteTerminalMatrix I M _ (columnBlocks_pole I M m cutoff g i)).mulVec
      ((supportedCoordinates I (A C M) _).symm (toricColumnBlocks I M m cutoff g i).2)

theorem toricColumnCarriedVector_truncate (M m cutoff : Nat) (g : supportedNumeratorSpace I W m) :
    toricColumnCarriedVector I M m cutoff g =
      fun i => WittVector.truncate M (toricColumnCarriedLift I M m cutoff g i) := by
  classical
  ext i
  simp only [toricColumnCarriedVector, toricColumnCarriedLift, terminalLift_truncate,
    Pi.smul_apply, Finset.sum_apply, map_nsmul, map_sum]

theorem toricColumnCarriedLift_spec (M m cutoff : Nat) (g : supportedNumeratorSpace I W m) :
    toricIntegralCoordinateClass I (toricColumnCarriedLift I M m cutoff g) =
      (I.N - 1).factorial • toricCarriedClass I (toricColumnBlocks I M m cutoff g) := by
  classical
  simp only [toricColumnCarriedLift, map_nsmul, map_sum, terminalLift_spec,
    toricCarriedClass, toricCarriedBlockClass]

private def sourceSum (m cutoff : Nat) (g : supportedNumeratorSpace I W m) : H :=
  ∑ j : Fin cutoff, toricNumeratorClass I (C.p * (m + j.val))
    (toricColumnSource I m cutoff g j).val

theorem toricColumnCarried_rounding (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (M m cutoff : Nat) (hm : 1 <= m) (hc : 1 <= cutoff)
    (g : supportedNumeratorSpace I W m) :
    toricIntegralCoordinateClass I (toricColumnCarriedLift I M m cutoff g) -
      (projectiveDenominator C m cutoff : W) • sourceSum I m cutoff g ∈
        powerLattice L C.p M := by
  classical
  have ht (i : Fin cutoff) : I.N <= C.p * (m + i.val) := by
    have hp := (le_max_right 2 I.N).trans I.characteristic_gt.le
    exact hp.trans (Nat.le_mul_of_pos_right C.p (by omega))
  have hs (i : Fin cutoff) : C.p * (m + i.val) <= C.p * (m + cutoff - 1) := by
    apply Nat.mul_le_mul_left
    have := i.isLt
    omega
  have h := finiteToricCarried_source_congr I hcheck hcomp M (m + cutoff - 1)
    (fun i => C.p * (m + i.val)) ht hs (toricColumnSource I m cutoff g)
  simp_rw [← finiteColumnSource_spec] at h
  change toricCarriedClass I (toricColumnBlocks I M m cutoff g) -
    (toricDenominator I m cutoff : W) • sourceSum I m cutoff g ∈ _ at h
  have h' := (powerLattice L C.p M).smul_mem ((I.N - 1).factorial : W) h
  have hf : ((I.N - 1).factorial : W) * (toricDenominator I m cutoff : W) =
      (projectiveDenominator C m cutoff : W) := by
    rw [mul_comm, ← Nat.cast_mul, toricDenominator_mul I hm hc]
  rw [smul_sub, smul_smul, hf] at h'
  rw [toricColumnCarriedLift_spec]
  change (I.N - 1).factorial • toricCarriedClass I (toricColumnBlocks I M m cutoff g) -
    (projectiveDenominator C m cutoff : W) • sourceSum I m cutoff g ∈ _
  simpa only [Nat.cast_smul_eq_nsmul] using h'

private theorem numeratorClass_common (m cutoff i : Nat) (hi : i < cutoff)
    (a : AddMonoidAlgebra W (Fin I.N -> Int)) :
    toricNumeratorClass I (C.p * (m + cutoff - 1))
      (a * (toricLift I ^ C.p) ^ (cutoff - 1 - i)) =
        toricNumeratorClass I (C.p * (m + i)) a := by
  rw [← pow_mul]
  have he : C.p * (m + cutoff - 1) = C.p * (m + i) + C.p * (cutoff - 1 - i) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [he]
  simpa only [mul_comm] using
    numeratorClass_raise_pow I (C.p * (m + i)) (C.p * (cutoff - 1 - i)) a

/-- The unscaled sparse classes give the retained rescaled Laurent series. -/
theorem toricColumnSource_regroup (m cutoff : Nat) (g : supportedNumeratorSpace I W m) :
    (C.p : W) ^ (m - 1) • sourceSum I m cutoff g =
      ∑ i ∈ Finset.range cutoff, toricFrobeniusTerm I m g.val i := by
  classical
  have he := congrArg (toricNumeratorClass I (C.p * (m + cutoff - 1)))
    (laurentFrobenius_regroup C m cutoff (toricLift I) g.val)
  simp only [map_sum] at he
  have ht : ∀ i ∈ Finset.range cutoff,
      toricNumeratorClass I (C.p * (m + cutoff - 1))
        (laurentFrobeniusTermNumerator C m (toricLift I) g.val i *
          (toricLift I ^ C.p) ^ (cutoff - 1 - i)) =
        toricNumeratorClass I (C.p * (m + i))
          (laurentFrobeniusTermNumerator C m (toricLift I) g.val i) := by
    intro i hi
    exact numeratorClass_common I m cutoff i (Finset.mem_range.mp hi) _
  have hs : ∀ i ∈ Finset.range cutoff,
      toricNumeratorClass I (C.p * (m + cutoff - 1))
        (laurentFrobeniusSparseNumerator C m cutoff (toricLift I) g.val i *
          (toricLift I ^ C.p) ^ (cutoff - 1 - i)) =
        toricNumeratorClass I (C.p * (m + i))
          (laurentFrobeniusSparseNumerator C m cutoff (toricLift I) g.val i) := by
    intro i hi
    exact numeratorClass_common I m cutoff i (Finset.mem_range.mp hi) _
  rw [Finset.sum_congr rfl ht, Finset.sum_congr rfl hs] at he
  simp_rw [← Fin.sum_univ_eq_sum_range] at he
  have hsmall : (∑ i : Fin cutoff, toricNumeratorClass I (C.p * (m + i.val))
      (laurentFrobeniusSparseNumerator C m cutoff (toricLift I) g.val i.val)) =
      (C.p : W) ^ I.N • sourceSum I m cutoff g := by
    simp only [sourceSum, Finset.smul_sum, laurentFrobeniusSparseNumerator,
      toricColumnSource, map_smul, mul_smul]
  rw [hsmall] at he
  have hterms : (C.p : W) ^ (m - 1) • (∑ i : Fin cutoff,
      toricNumeratorClass I (C.p * (m + i.val))
        (laurentFrobeniusTermNumerator C m (toricLift I) g.val i.val)) =
      (C.p : W) ^ I.N • ∑ i : Fin cutoff, toricFrobeniusTerm I m g.val i.val := by
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [laurentFrobeniusTermNumerator_divisible, map_smul, toricFrobeniusTerm,
      map_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    simp only [pow_add]
    ring
  rw [he] at hterms
  have hswap : (C.p : W) ^ (m - 1) • ((C.p : W) ^ I.N • sourceSum I m cutoff g) =
      (C.p : W) ^ I.N • ((C.p : W) ^ (m - 1) • sourceSum I m cutoff g) :=
    smul_comm _ _ _
  rw [hswap] at hterms
  have hp : (C.p : K) ^ I.N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr C.prime.out.ne_zero)
  simp only [← algebraMap_smul K ((C.p : W) ^ I.N), map_pow, map_natCast] at hterms
  have hcancel := congrArg (fun x : H => ((C.p : K) ^ I.N)⁻¹ • x) hterms
  simpa only [smul_smul, inv_mul_cancel₀ hp, one_smul, Fin.sum_univ_eq_sum_range] using hcancel

theorem toricColumnCarried_precision (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (frob : H -> H) (hF : LaurentDworkComparison I frob)
    {M m cutoff r : Nat} (hm : 1 <= m) (hmN : m <= I.N) (hc : 1 <= cutoff)
    (g : supportedNumeratorSpace I W m)
    (hgap : r <= frobeniusGap C.p I.N (m + cutoff))
    (hM : r + padicValNat C.p (toricDenominator I m cutoff) + 1 - m <= M) :
    (C.p : K)⁻¹ • frob (toricNumeratorClass I m g.val) -
      ((C.p : K) ^ (I.N - 1) / (projectiveDenominator C m cutoff : K)) •
        toricIntegralCoordinateClass I (toricColumnCarriedLift I M m cutoff g) ∈
      powerLattice L C.p (I.N - m + r) := by
  have hN := Nat.sub_add_cancel I.dimension_pos
  have hp : I.N - 1 + 1 < C.p := by
    rw [hN]
    exact (le_max_right 2 I.N).trans_lt I.characteristic_gt
  have hfactor := congrArg (algebraMap W K) (projectiveDenominator_factorization C m cutoff)
  simp only [map_natCast, map_pow, map_mul] at hfactor
  have hM' := hM
  rw [toricDenominator_valuation I hm hc] at hM'
  have hex := toricFrobenius_expansion I frob hF hm hmN g
  rw [hex.1]
  have h := working_precision (R := W) (n := I.N - 1)
    (show (C.p : K) ≠ 0 from Nat.cast_ne_zero.mpr C.prime.out.ne_zero)
    hm (by omega : m <= I.N - 1 + 1)
    (projectiveDenominatorUnit C m cutoff) hfactor hM'
    (truncation C.prime.out hp hm
      (fun t _ => by simpa only [hN] using toricSourceLattice_clears I hcheck hcomp t)
      hex.2 (by simpa only [hN] using hgap))
    (carried := toricIntegralCoordinateClass I (toricColumnCarriedLift I M m cutoff g))
  simp only [hN] at h
  apply h
  rw [← toricColumnSource_regroup I m cutoff g,
    ← algebraMap_smul K ((C.p : W) ^ (m - 1)), map_pow, map_natCast, smul_smul,
    div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr C.prime.out.ne_zero)),
    ← map_natCast (algebraMap W K) (projectiveDenominator C m cutoff), algebraMap_smul]
  exact toricColumnCarried_rounding I hcheck hcomp M m cutoff hm hc g

/-- Rescaling by the terminal factorial gives normalization by p^(N-1)/D_s
on the unscaled carried class. -/
theorem toricColumnCarried_normalization {m cutoff M : Nat} (hm : 1 <= m) (hc : 1 <= cutoff)
    (g : supportedNumeratorSpace I W m) :
    ((C.p : K) ^ (I.N - 1) / (projectiveDenominator C m cutoff : K)) •
      toricIntegralCoordinateClass I (toricColumnCarriedLift I M m cutoff g) =
    ((C.p : K) ^ (I.N - 1) / (toricDenominator I m cutoff : K)) •
      toricCarriedClass I (toricColumnBlocks I M m cutoff g) := by
  rw [toricColumnCarriedLift_spec, ← Nat.cast_smul_eq_nsmul W,
    ← algebraMap_smul K ((I.N - 1).factorial : W)
      (toricCarriedClass I (toricColumnBlocks I M m cutoff g)), map_natCast, smul_smul]
  have he := congrArg (fun a : Nat => (a : K)) (toricDenominator_mul I hm hc)
  simp only [Nat.cast_mul] at he
  have hb : ((I.N - 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  congr 1
  rw [← he, div_mul_eq_mul_div, mul_div_mul_right _ _ hb]

/-- The carried coordinates are divisible before the exact modular division. -/
theorem toricColumnCarriedLift_divisible (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (frob : H -> H) (hF : LaurentDworkComparison I frob)
    {M m cutoff r : Nat} (hm : 1 <= m) (hmN : m <= I.N) (hc : 1 <= cutoff)
    (g : supportedNumeratorSpace I W m)
    (hgap : r <= frobeniusGap C.p I.N (m + cutoff))
    (hM : r + padicValNat C.p (toricDenominator I m cutoff) + 1 - m <= M) :
    ∀ i, (C.p : W) ^ projectiveDivisionLoss C m cutoff ∣
      toricColumnCarriedLift I M m cutoff g i := by
  classical
  have hp0 : (C.p : K) ≠ 0 := Nat.cast_ne_zero.mpr C.prime.out.ne_zero
  have hA0 : (projectiveDenominator C m cutoff : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  let scalar := (C.p : K) ^ (I.N - 1) / (projectiveDenominator C m cutoff : K)
  have hs0 : scalar ≠ 0 := div_ne_zero (pow_ne_zero _ hp0) hA0
  have he := toricColumnCarried_precision I hcheck hcomp frob hF hm hmN hc g hgap hM
  have hi := toricFrobenius_divisible I hcheck hcomp frob hF hm hmN g
  have hy : scalar • toricIntegralCoordinateClass I (toricColumnCarriedLift I M m cutoff g) ∈
      powerLattice L C.p (I.N - m) := by
    have hh := (powerLattice L C.p (I.N - m)).sub_mem hi
      (powerLattice_antitone L C.p (Nat.le_add_right _ _) he)
    simpa only [sub_sub_cancel] using hh
  obtain ⟨z, hz, hez⟩ := hy
  have hscale := projectiveNormalization_scalar C K (n := I.N - 1) hm
    (by simpa only [Nat.sub_add_cancel I.dimension_pos] using hmN) hc
  simp only [Nat.sub_add_cancel I.dimension_pos] at hscale
  have hz' : toricIntegralCoordinateClass I (toricColumnCarriedLift I M m cutoff g) =
      (C.p : W) ^ projectiveDivisionLoss C m cutoff •
        ((projectiveDenominatorUnit C m cutoff : W) • z) := by
    calc
      _ = scalar⁻¹ • (scalar • toricIntegralCoordinateClass I
          (toricColumnCarriedLift I M m cutoff g)) := by
        simp only [smul_smul, inv_mul_cancel₀ hs0, one_smul]
      _ = scalar⁻¹ • ((C.p : W) ^ (I.N - m) • z) := by rw [hez]
      _ = _ := by
        rw [← algebraMap_smul K ((C.p : W) ^ (I.N - m)) z,
          map_pow, map_natCast, ← hscale,
          ← algebraMap_smul K ((C.p : W) ^ projectiveDivisionLoss C m cutoff),
          map_pow, map_natCast, ← algebraMap_smul K (projectiveDenominatorUnit C m cutoff : W)]
        simp only [smul_smul]
        congr 1
        exact inv_mul_cancel_left₀ hs0 _
  apply (integralCoordinateClass_mem_power_iff I hcheck hcomp _ _).mp
  exact ⟨(projectiveDenominatorUnit C m cutoff : W) • z,
    Submodule.smul_mem L _ hz, hz'.symm⟩

theorem toricColumnCarried_divisible (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (frob : H -> H) (hF : LaurentDworkComparison I frob)
    {M m cutoff r : Nat} (hm : 1 <= m) (hmN : m <= I.N) (hc : 1 <= cutoff)
    (g : supportedNumeratorSpace I W m)
    (hgap : r <= frobeniusGap C.p I.N (m + cutoff))
    (hM : r + padicValNat C.p (toricDenominator I m cutoff) + 1 - m <= M) :
    ∀ i, (C.p : A C M) ^ projectiveDivisionLoss C m cutoff ∣
      toricColumnCarriedVector I M m cutoff g i := by
  intro i
  obtain ⟨z, hz⟩ := toricColumnCarriedLift_divisible I hcheck hcomp frob hF
    hm hmN hc g hgap hM i
  rw [toricColumnCarriedVector_truncate]
  change (C.p : A C M) ^ projectiveDivisionLoss C m cutoff ∣
    WittVector.truncate M (toricColumnCarriedLift I M m cutoff g i)
  rw [hz, map_mul, map_pow, map_natCast]
  exact dvd_mul_right _ _

private theorem columnDivisionBudget {M m cutoff r : Nat} (hm : 1 <= m) (hc : 1 <= cutoff)
    (hM : r + padicValNat C.p (toricDenominator I m cutoff) + 1 - m <= M) :
    r + projectiveDivisionLoss C m cutoff <= M := by
  rw [toricDenominator_valuation I hm hc] at hM
  exact (projectiveDivisionLoss_bounds C hm hc hM).2.2

/-- Normalize finite carried coordinates by certified division and finite unit inversion. -/
def toricFiniteColumn (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (frob : H -> H) (hF : LaurentDworkComparison I frob)
    {M m cutoff r : Nat} (hm : 1 <= m) (hmN : m <= I.N) (hc : 1 <= cutoff)
    (g : supportedNumeratorSpace I W m)
    (hgap : r <= frobeniusGap C.p I.N (m + cutoff))
    (hM : r + padicValNat C.p (toricDenominator I m cutoff) + 1 - m <= M) :
    ComputedToricIndex I -> A C (I.N - m + r) :=
  normalizedProjectiveColumn C I.N m cutoff r M (columnDivisionBudget I hm hc hM)
    (toricColumnCarriedVector I M m cutoff g)
    (toricColumnCarried_divisible I hcheck hcomp frob hF hm hmN hc g hgap hM)

theorem toricFiniteColumn_precision (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (frob : H -> H) (hF : LaurentDworkComparison I frob)
    {M m cutoff r : Nat} (hm : 1 <= m) (hmN : m <= I.N) (hc : 1 <= cutoff)
    (g : supportedNumeratorSpace I W m)
    (hgap : r <= frobeniusGap C.p I.N (m + cutoff))
    (hM : r + padicValNat C.p (toricDenominator I m cutoff) + 1 - m <= M) :
    (C.p : K)⁻¹ • frob (toricNumeratorClass I m g.val) ∈ powerLattice L C.p (I.N - m) ∧
      (C.p : K)⁻¹ • frob (toricNumeratorClass I m g.val) -
        toricIntegralCoordinateClass I (fun i => representative C
          (toricFiniteColumn I hcheck hcomp frob hF hm hmN hc g hgap hM i)) ∈
        powerLattice L C.p (I.N - m + r) := by
  classical
  refine ⟨toricFrobenius_divisible I hcheck hcomp frob hF hm hmN g, ?_⟩
  have hd := toricColumnCarriedLift_divisible I hcheck hcomp frob hF hm hmN hc g hgap hM
  choose z hz using hd
  let y := fun i => (C.p : W) ^ (I.N - m) *
    ((↑(projectiveDenominatorUnit C m cutoff)⁻¹ : W) * z i)
  have hlift : toricColumnCarriedLift I M m cutoff g =
      (C.p : W) ^ projectiveDivisionLoss C m cutoff • z := funext hz
  have hs := congrArg (fun a : K => a *
    algebraMap W K (↑(projectiveDenominatorUnit C m cutoff)⁻¹ : W))
      (projectiveNormalization_scalar C K (n := I.N - 1) hm
        (by simpa only [Nat.sub_add_cancel I.dimension_pos] using hmN) hc)
  simp only [Nat.sub_add_cancel I.dimension_pos] at hs
  simp only [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one] at hs
  have hy : toricIntegralCoordinateClass I y =
      ((C.p : K) ^ (I.N - 1) / (projectiveDenominator C m cutoff : K)) •
        toricIntegralCoordinateClass I (toricColumnCarriedLift I M m cutoff g) := by
    have hey : y = ((C.p : W) ^ (I.N - m) *
        (↑(projectiveDenominatorUnit C m cutoff)⁻¹ : W)) • z := by
      funext i
      exact (mul_assoc _ _ _).symm
    rw [hey, map_smul, ← algebraMap_smul K, map_mul, map_pow, map_natCast,
      hlift, map_smul, ← algebraMap_smul K ((C.p : W) ^ projectiveDivisionLoss C m cutoff),
      map_pow, map_natCast, smul_smul, hs]
  have hcol (i) : toricFiniteColumn I hcheck hcomp frob hF hm hmN hc g hgap hM i =
      WittVector.truncate (I.N - m + r) (y i) := by
    apply normalizedProjectiveColumn_truncate C I.N m cutoff r M
      (columnDivisionBudget I hm hc hM) _ _ z
    intro j
    rw [toricColumnCarriedVector_truncate]
    exact congrArg (WittVector.truncate M) (hz j)
  have hround : toricIntegralCoordinateClass I (fun i => representative C
      (toricFiniteColumn I hcheck hcomp frob hF hm hmN hc g hgap hM i)) -
        toricIntegralCoordinateClass I y ∈ powerLattice L C.p (I.N - m + r) := by
    rw [← map_sub]
    apply (integralCoordinateClass_mem_power_iff I hcheck hcomp _ _).mpr
    intro i
    apply (truncate_eq_iff_dvd C (I.N - m + r) _ _).mp
    rw [representative_spec, ← hcol]
  rw [hy] at hround
  have he := (powerLattice L C.p (I.N - m + r)).sub_mem
    (toricColumnCarried_precision I hcheck hcomp frob hF hm hmN hc g hgap hM) hround
  simpa only [sub_sub_sub_cancel_right] using he

/-- A proved policy supplies cutoffs, relative digits, and the common working modulus. -/
structure ToricColumnBudget where
  relative : Nat -> Nat
  cutoff : Nat -> Nat
  working : Nat
  cutoff_pos : ∀ m, 1 <= m -> m <= I.N -> 1 <= cutoff m
  gap : ∀ m, 1 <= m -> m <= I.N -> relative m <= frobeniusGap C.p I.N (m + cutoff m)
  precision : ∀ m, 1 <= m -> m <= I.N ->
    relative m + padicValNat C.p (toricDenominator I m (cutoff m)) + 1 - m <= working

abbrev ToricPositiveIndex := Σ j : Fin I.N, ToricComplementRows I (j.val + 1)

def toricBasisColumnSource (j : ToricPositiveIndex I) :
    supportedNumeratorSpace I W (j.1.val + 1) :=
  (computedToricComplementBasis I (j.1.val + 1) j.2).val

/-- Positive columns have their own moduli; the ambient column is an exact integral vector. -/
structure ToricOpenColumnData (B : ToricColumnBudget I) where
  ambient : ComputedToricIndex I -> W
  positive : (j : ToricPositiveIndex I) ->
    ComputedToricIndex I -> A C (I.N - (j.1.val + 1) + B.relative (j.1.val + 1))

/-- Evaluate, reduce, and normalize every positive basis column, keeping pole zero separate. -/
def toricOpenColumns (B : ToricColumnBudget I) (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (frob : H -> H) (hF : LaurentDworkComparison I frob) :
    ToricOpenColumnData I B where
  ambient := Pi.single none ((C.p : W) ^ (I.N - 1))
  positive j :=
    toricFiniteColumn I hcheck hcomp frob hF (by omega) (Nat.succ_le_of_lt j.1.isLt)
      (B.cutoff_pos _ (by omega) (Nat.succ_le_of_lt j.1.isLt)) (toricBasisColumnSource I j)
      (B.gap _ (by omega) (Nat.succ_le_of_lt j.1.isLt))
      (B.precision _ (by omega) (Nat.succ_le_of_lt j.1.isLt))

/-- For each positive basis pole m, the actual column has weight N-m and error N-m+r. -/
theorem toricOpenColumns_precision (B : ToricColumnBudget I) (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (frob : H -> H) (hF : LaurentDworkComparison I frob)
    (j : ToricPositiveIndex I) :
    let m := j.1.val + 1
    let actual := (C.p : K)⁻¹ • frob ((computedToricBasis I hcheck hcomp).basis (some j))
    actual ∈ powerLattice L C.p (I.N - m) ∧
      actual - toricIntegralCoordinateClass I (fun i => representative C
        ((toricOpenColumns I B hcheck hcomp frob hF).positive j i)) ∈
          powerLattice L C.p (I.N - m + B.relative m) := by
  dsimp only
  rw [(computedToricBasis I hcheck hcomp).represents]
  exact toricFiniteColumn_precision I hcheck hcomp frob hF (by omega)
    (Nat.succ_le_of_lt j.1.isLt) (B.cutoff_pos _ (by omega) (Nat.succ_le_of_lt j.1.isLt))
    (toricBasisColumnSource I j) (B.gap _ (by omega) (Nat.succ_le_of_lt j.1.isLt))
    (B.precision _ (by omega) (Nat.succ_le_of_lt j.1.isLt))

/-- The ambient column is exactly p^(N-1) times the ambient coordinate vector. -/
theorem toricOpenColumns_ambient (B : ToricColumnBudget I) (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (frob : H -> H) (hF : LaurentDworkComparison I frob) :
    (toricOpenColumns I B hcheck hcomp frob hF).ambient =
      (C.p : W) ^ (I.N - 1) • Pi.single none 1 := by
  classical
  funext i
  by_cases hi : i = none <;> simp [toricOpenColumns, hi]

/-- The exact ambient vector represents the actual normalized Frobenius class. -/
theorem toricOpenColumns_ambient_spec (B : ToricColumnBudget I) (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (frob : H -> H) (hF : LaurentDworkComparison I frob) :
    toricIntegralCoordinateClass I (toricOpenColumns I B hcheck hcomp frob hF).ambient =
      (C.p : K)⁻¹ • frob (toricNumeratorClass I 0 1) := by
  rw [toricFrobenius_ambient I frob hF]
  rw [← algebraMap_smul K ((C.p : W) ^ (I.N - 1)) (toricNumeratorClass I 0 1)]
  change toricIntegralCoordinateClass I (Pi.single none ((C.p : W) ^ (I.N - 1))) = _
  simp [toricIntegralCoordinateClass, toricCoordinateClass, computedToricPole,
    computedToricNumerator]

/-- The cited Frobenius map is used only to certify division, never to compute a column. -/
theorem toricOpenColumns_frobenius_independent (B : ToricColumnBudget I)
    (hcheck : toricRankCheck I = true) (hcomp : ToricFilteredComparison I)
    (frob frob' : H -> H) (hF : LaurentDworkComparison I frob)
    (hF' : LaurentDworkComparison I frob') :
    toricOpenColumns I B hcheck hcomp frob hF =
      toricOpenColumns I B hcheck hcomp frob' hF' := rfl

end Projective.VerifiedAlgorithm
