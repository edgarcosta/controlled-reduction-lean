import PoleReduction.Algorithm.ToricReductionSchedule
import PoleReduction.DifferentialForms.ModularRounding

/-!
# Factorials and rounding in Laurent reduction

The high-pole schedule carries (t-1)!/(N-1)!. Each source receives its own
factor to reach D_s=(ps-1)!/(N-1)!. The supported terminal blocks represent
actual open cohomology, with all lower-pole coordinates retained.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open Projective.Toric Projective.ToricChart Projective.FrobeniusColumn
open scoped BigOperators

variable {C : CoefficientInput} (I : ToricInput C)

local notation "W" => WittVector C.p C.k
local notation "K" => FractionRing W

local instance : CharZero K :=
  Projective.wittFractionField_charZero (p := C.p) (k := C.k) _

local instance : Module W (ToricOpenCohomology I) :=
  Module.compHom _ (algebraMap W K)

local instance : IsScalarTower W K (ToricOpenCohomology I) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- The exact schedule ends in a supported numerator at pole at most N. -/
def exactToricReduction (t : Nat) (g : supportedNumeratorSpace I W t) :
    (r : Nat) × supportedNumeratorSpace I W r :=
  toricScheduleTerminal I t g (exactToricSchedule I t g)

theorem exactToricReduction_pole (t : Nat) (g : supportedNumeratorSpace I W t) :
    (exactToricReduction I t g).1 = min t I.N := by
  induction t with
  | zero => rfl
  | succ m ih =>
      by_cases hm : I.N <= m
      · simpa only [exactToricReduction, exactToricSchedule, toricScheduleWith,
          dite_eq_left hm, toricScheduleTerminal, Nat.min_eq_right hm,
          Nat.min_eq_right (by omega : I.N <= m + 1)] using ih (toricLower I m hm g)
      · simp only [exactToricReduction, exactToricSchedule, toricScheduleWith,
          dite_eq_right hm, toricScheduleTerminal, Nat.min_eq_left (by omega : m + 1 <= I.N)]

theorem toricScheduleMultiplier_factorial (t : Nat) (g : supportedNumeratorSpace I W t) :
    toricScheduleMultiplier I (exactToricSchedule I t g) *
      ((exactToricReduction I t g).1 - 1).factorial = (t - 1).factorial := by
  have hN := I.dimension_pos
  induction t with
  | zero => rfl
  | succ m ih =>
      by_cases hm : I.N <= m
      · simp only [exactToricSchedule, toricScheduleWith, dite_eq_left hm,
          toricScheduleMultiplier, exactToricReduction, toricScheduleTerminal]
        change (m * toricScheduleMultiplier I (exactToricSchedule I m _)) *
          ((exactToricReduction I m _).1 - 1).factorial = m.factorial
        rw [mul_assoc, ih]
        conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 <= m), Nat.factorial_succ]
        rw [Nat.sub_add_cancel (by omega : 1 <= m)]
      · simp only [exactToricSchedule, toricScheduleWith, dite_eq_right hm,
          toricScheduleMultiplier, exactToricReduction, toricScheduleTerminal, one_mul]

/-- R_t is the constructed numerator at pole N, with no division by a pole factor. -/
def toricReduction (t : Nat) (ht : I.N <= t) (g : supportedNumeratorSpace I W t) :
    supportedNumeratorSpace I W I.N :=
  cast (congrArg (fun r => ↥(supportedNumeratorSpace I W r))
    ((exactToricReduction_pole I t g).trans (Nat.min_eq_right ht)))
      (exactToricReduction I t g).2

theorem toricReduction_exact (hcheck : toricRankCheck I = true)
    (t : Nat) (ht : I.N <= t) (g : supportedNumeratorSpace I W t) :
    toricNumeratorClass I I.N (toricReduction I t ht g).val =
      ((t - 1).factorial / (I.N - 1).factorial : K) • toricNumeratorClass I t g.val := by
  have h := IsToricSchedule_class I hcheck
    (toricScheduleWith_chain I (exactToricMatrices I) t g)
  have hf := toricScheduleMultiplier_factorial I t g
  have hp := (exactToricReduction_pole I t g).trans (Nat.min_eq_right ht)
  have he : toricNumeratorClass I I.N (toricReduction I t ht g).val =
      toricNumeratorClass I (exactToricReduction I t g).1
        (exactToricReduction I t g).2.val := by
    have hc (r n : Nat) (h : r = n) (b : supportedNumeratorSpace I W r) :
        toricNumeratorClass I n
            (cast (congrArg (fun r => ↥(supportedNumeratorSpace I W r)) h) b).val =
          toricNumeratorClass I r b.val := by
      subst n
      rfl
    exact hc _ _ hp _
  change toricScheduleMultiplier I (exactToricSchedule I t g) •
    toricNumeratorClass I t g.val =
      toricNumeratorClass I (exactToricReduction I t g).1
        (exactToricReduction I t g).2.val at h
  rw [he, ← h]
  rw [hp] at hf
  have hn : ((I.N - 1).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have heq : (toricScheduleMultiplier I (exactToricSchedule I t g) : K) =
      (t - 1).factorial / (I.N - 1).factorial := by
    apply (eq_div_iff hn).mpr
    exact_mod_cast hf
  rw [← heq, Nat.cast_smul_eq_nsmul]

/-- Terminal coordinates retain the ambient class and each positive-pole remainder. -/
theorem toricReduction_coordinates (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (t : Nat) (ht : I.N <= t)
    (g : supportedNumeratorSpace I W t) :
    (computedToricBasis I hcheck hcomp).basis.repr
      (((t - 1).factorial / (I.N - 1).factorial : K) • toricNumeratorClass I t g.val) =
        Finsupp.equivFunOnFinite.symm
          (toricTerminalCoordinates I I.N le_rfl (toricReduction I t ht g)) := by
  rw [← toricReduction_exact I hcheck t ht g,
    ← toricTerminalCoordinates_spec I I.N le_rfl,
    toricCoordinateClass_coordinates]

/-- Displayed matrix errors stay in p^M before the pole multiplier is divided out. -/
theorem toricMoveOutputWith_rounding (M : Nat) (B B' : ToricReductionMatrices I W)
    (hB : ∀ m w v hv i j, (C.p : W) ^ M ∣ B m w v hv i j - B' m w v hv i j)
    (m : Nat) (hm : I.N <= m) (u : ToricWindow I (m + 1)) :
    mapToricNumerator I (WittVector.truncate M) I.N (toricMoveOutputWith I B m hm u) =
      mapToricNumerator I (WittVector.truncate M) I.N (toricMoveOutputWith I B' m hm u) := by
  unfold toricMoveOutputWith
  rw [mapToricNumerator_synthesis, mapToricNumerator_synthesis]
  congr 1
  apply funext
  intro i
  apply (truncate_eq_iff_dvd C M _ _).mpr
  exact Matrix.mulVec_congr_mod_pow C.p M _ _ _ _ (hB _ _ _ _) (by simp) i

private theorem toricLowerWith_rounding (M : Nat) (B B' : ToricReductionMatrices I W)
    (hB : ∀ m w v hv i j, (C.p : W) ^ M ∣ B m w v hv i j - B' m w v hv i j)
    (m : Nat) (hm : I.N <= m) (a b : supportedNumeratorSpace I W (m + 1))
    (hab : mapToricNumerator I (WittVector.truncate M) (m + 1) a =
      mapToricNumerator I (WittVector.truncate M) (m + 1) b) :
    mapToricNumerator I (WittVector.truncate M) m (toricLowerWith I B m hm a) =
      mapToricNumerator I (WittVector.truncate M) m (toricLowerWith I B' m hm b) := by
  classical
  have hmat : (fun m w v hv => (B m w v hv).map (WittVector.truncate M)) =
      (fun m w v hv => (B' m w v hv).map (WittVector.truncate M)) := by
    funext k w v hv i j
    apply (truncate_eq_iff_dvd C M _ _).mpr
    have h := Matrix.mulVec_congr_mod_pow C.p M (B k w v hv) (B' k w v hv)
      (Pi.single j 1) (Pi.single j 1) (hB k w v hv) (by simp) i
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using h
  rw [toricLowerWith_map, toricLowerWith_map, hmat, hab]

/-- Induction follows every full-numerator move, propagating displayed row errors. -/
theorem toricSchedule_rounding (M : Nat) (B B' : ToricReductionMatrices I W)
    (hB : ∀ m w v hv i j, (C.p : W) ^ M ∣ B m w v hv i j - B' m w v hv i j)
    (t : Nat) (a b : supportedNumeratorSpace I W t)
    (hab : mapToricNumerator I (WittVector.truncate M) t a =
      mapToricNumerator I (WittVector.truncate M) t b) :
    truncateToricTerminal I M (toricScheduleTerminal I t a (toricScheduleWith I B t a)) =
      truncateToricTerminal I M (toricScheduleTerminal I t b (toricScheduleWith I B' t b)) := by
  induction t with
  | zero => exact congrArg (fun x => (⟨0, x⟩ :
      (r : Nat) × supportedNumeratorSpace I (A C M) r)) hab
  | succ m ih =>
      by_cases hm : I.N <= m
      · simp only [toricScheduleWith, dite_eq_left hm, toricScheduleTerminal]
        exact ih _ _ (toricLowerWith_rounding I M B B' hB m hm a b hab)
      · rw [show toricScheduleWith I B (m + 1) a = [] by
            rw [toricScheduleWith, dite_eq_right hm],
          show toricScheduleWith I B' (m + 1) b = [] by
            rw [toricScheduleWith, dite_eq_right hm]]
        dsimp only [toricScheduleTerminal, truncateToricTerminal]
        exact congrArg (fun x => (⟨m + 1, x⟩ :
          (r : Nat) × supportedNumeratorSpace I (A C M) r)) hab

/-- Each block is weighted by D_s divided by its own reduction multiplier. -/
def finiteToricCarried {cutoff : Nat} (M s : Nat) (pole : Fin cutoff -> Nat)
    (g : (i : Fin cutoff) -> supportedNumeratorSpace I (A C M) (pole i)) :
    Fin cutoff -> (r : Nat) × supportedNumeratorSpace I (A C M) r := fun i =>
  let out := toricScheduleTerminal I (pole i) (g i) (toricSchedule I M (pole i) (g i))
  ⟨out.1, (((C.p * s - 1).factorial / (pole i - 1).factorial : Nat) : A C M) • out.2⟩

def toricCarriedBlockClass {M : Nat}
    (out : (r : Nat) × supportedNumeratorSpace I (A C M) r) : ToricOpenCohomology I :=
  toricNumeratorClass I out.1 (toricNumeratorRepresentative I M out.1 out.2).val

def toricCarriedClass {cutoff M : Nat}
    (out : Fin cutoff -> (r : Nat) × supportedNumeratorSpace I (A C M) r) :
    ToricOpenCohomology I := ∑ i, toricCarriedBlockClass I (out i)

theorem finiteToricCarried_pole {cutoff : Nat} (M s : Nat) (pole : Fin cutoff -> Nat)
    (g : (i : Fin cutoff) -> supportedNumeratorSpace I (A C M) (pole i)) (i : Fin cutoff) :
    (finiteToricCarried I M s pole g i).1 <= I.N :=
  IsToricSchedule_terminal I _ (toricScheduleWith_chain I _ (pole i) (g i))

private theorem mapToricNumerator_smul (M r : Nat) (a : Nat)
    (g : supportedNumeratorSpace I W r) :
    mapToricNumerator I (WittVector.truncate M) r ((a : W) • g) =
      (a : A C M) • mapToricNumerator I (WittVector.truncate M) r g := by
  apply Subtype.ext
  simp only [mapToricNumerator, Submodule.coe_smul]
  simp only [Nat.cast_smul_eq_nsmul, map_nsmul]

theorem finiteToricCarried_truncate {cutoff : Nat} (M s : Nat) (pole : Fin cutoff -> Nat)
    (g : (i : Fin cutoff) -> supportedNumeratorSpace I W (pole i)) (i : Fin cutoff) :
    finiteToricCarried I M s pole
      (fun i => mapToricNumerator I (WittVector.truncate M) (pole i) (g i)) i =
        let out := exactToricReduction I (pole i) (g i)
        (⟨out.1, mapToricNumerator I (WittVector.truncate M) out.1
          ((((C.p * s - 1).factorial / (pole i - 1).factorial : Nat) : W) • out.2)⟩ :
            (r : Nat) × supportedNumeratorSpace I (A C M) r) := by
  dsimp only [finiteToricCarried]
  rw [toricSchedule_truncate]
  dsimp only
  congr 1
  exact (mapToricNumerator_smul I M _ _ _).symm

/-- Equal finite rows differ by p^M times a supported integral numerator. -/
theorem toricNumerator_sub_divisible (M r : Nat)
    (a b : supportedNumeratorSpace I W r)
    (hab : mapToricNumerator I (WittVector.truncate M) r a =
      mapToricNumerator I (WittVector.truncate M) r b) :
    ∃ q : supportedNumeratorSpace I W r, a - b = (C.p : W) ^ M • q := by
  classical
  let c := (supportedCoordinates I W r).symm (a - b)
  have hc (i) : (C.p : W) ^ M ∣ c i := by
    apply (truncate_eq_iff_dvd C M _ _).mp
    have h := congrArg (fun x => x.val.coeff ((laurentMonomials I r).get i)) hab
    simpa only [c, supportedCoordinates_symm_apply, Submodule.coe_sub,
      mapToricNumerator, AddMonoidAlgebra.coeff_mapRingHom,
      AddMonoidAlgebra.coeffEquiv] using h
  choose z hz using hc
  refine ⟨supportedSynthesis I W r z, ?_⟩
  apply (supportedCoordinates I W r).symm.injective
  apply funext
  intro i
  change c i = _
  rw [map_smul]
  change c i = (C.p : W) ^ M *
    ((supportedCoordinates I W r).symm (supportedSynthesis I W r z) i)
  rw [show supportedSynthesis I W r z = supportedCoordinates I W r z from rfl,
    LinearEquiv.symm_apply_apply]
  exact hz i

/-- Coefficient errors at terminal poles lie in the actual open lattice. -/
theorem toricNumerator_congr (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (M r : Nat) (hr : r <= I.N)
    (a b : supportedNumeratorSpace I W r)
    (hab : mapToricNumerator I (WittVector.truncate M) r a =
      mapToricNumerator I (WittVector.truncate M) r b) :
    toricNumeratorClass I r a.val - toricNumeratorClass I r b.val ∈
      powerLattice (toricOpenLattice I) C.p M := by
  obtain ⟨q, hq⟩ := toricNumerator_sub_divisible I M r a b hab
  rw [← map_sub, ← Submodule.coe_sub, hq, Submodule.coe_smul, map_smul]
  refine ⟨toricNumeratorClass I r q.val, ?_, rfl⟩
  rw [toricOpenLattice_eq_boundedPole I hcheck hcomp]
  apply Submodule.subset_span
  exact ⟨r, toricTopNumerator I q.val, hr,
    (toricTopNumerator_supported I r q.val).mpr q.property, rfl⟩

/-- The rounded schedule error belongs to p^M times the actual open lattice. -/
theorem toricSchedule_rounding_class (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (M : Nat) (B B' : ToricReductionMatrices I W)
    (hB : ∀ m w v hv i j, (C.p : W) ^ M ∣ B m w v hv i j - B' m w v hv i j)
    (t : Nat) (a b : supportedNumeratorSpace I W t)
    (hab : mapToricNumerator I (WittVector.truncate M) t a =
      mapToricNumerator I (WittVector.truncate M) t b) :
    let out := toricScheduleTerminal I t a (toricScheduleWith I B t a)
    let out' := toricScheduleTerminal I t b (toricScheduleWith I B' t b)
    toricNumeratorClass I out.1 out.2.val - toricNumeratorClass I out'.1 out'.2.val ∈
      powerLattice (toricOpenLattice I) C.p M := by
  have hc (out out' : (r : Nat) × supportedNumeratorSpace I W r)
      (hr : out.1 <= I.N)
      (he : truncateToricTerminal I M out = truncateToricTerminal I M out') :
      toricNumeratorClass I out.1 out.2.val - toricNumeratorClass I out'.1 out'.2.val ∈
        powerLattice (toricOpenLattice I) C.p M := by
    rcases out with ⟨r, g⟩
    rcases out' with ⟨s, g'⟩
    have hrs := congrArg Sigma.fst he
    change r = s at hrs
    subst s
    exact toricNumerator_congr I hcheck hcomp M r hr g g'
      (eq_of_heq (Sigma.mk.inj he).2)
  exact hc _ _ (IsToricSchedule_terminal I B (toricScheduleWith_chain I B t a))
    (toricSchedule_rounding I M B B' hB t a b hab)

private theorem toricCarriedBlockClass_truncate (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (M r : Nat) (hr : r <= I.N)
    (g : supportedNumeratorSpace I W r) :
    toricCarriedBlockClass I
        (⟨r, mapToricNumerator I (WittVector.truncate M) r g⟩ :
          (r : Nat) × supportedNumeratorSpace I (A C M) r) -
      toricNumeratorClass I r g.val ∈ powerLattice (toricOpenLattice I) C.p M :=
  toricNumerator_congr I hcheck hcomp M r hr _ g
    (toricNumeratorRepresentative_spec I M r _)

/-- The low-pole recursion divides only by units 1 through N-1. -/
theorem toricTerminal_divisor_isUnit (r : Nat) (hr : 1 <= r) (hrN : r < I.N) :
    IsUnit (r : W) :=
  Projective.DifferentialForms.witt_natCast_isUnit_of_not_dvd r
    (Nat.not_dvd_of_pos_of_lt hr (hrN.trans ((le_max_right 2 I.N).trans_lt I.characteristic_gt)))

/-- A terminal unit division preserves the error in the open lattice. -/
theorem toricTerminal_division_congr (M r : Nat) (hr : 1 <= r) (hrN : r < I.N)
    (x y : ToricOpenCohomology I)
    (hxy : x - y ∈ powerLattice (toricOpenLattice I) C.p M) :
    (r : K)⁻¹ • x - (r : K)⁻¹ • y ∈ powerLattice (toricOpenLattice I) C.p M := by
  obtain ⟨u, hu⟩ := (toricTerminal_divisor_isUnit I r hr hrN).exists_right_inv
  have he : algebraMap W K u = (r : K)⁻¹ := by
    have h := congrArg (algebraMap W K) hu
    simp only [map_mul, map_natCast, map_one] at h
    have hn : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : r ≠ 0)
    calc
      algebraMap W K u = (r : K)⁻¹ * ((r : K) * algebraMap W K u) := by
        rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
      _ = (r : K)⁻¹ := by rw [h, mul_one]
  rw [← smul_sub, ← he]
  exact (powerLattice (toricOpenLattice I) C.p M).smul_mem u hxy

/-- The natural-number quotient is the exact common multiplier in the field. -/
theorem toricCarriedMultiplier_cast (s : Nat) (hs : I.N <= C.p * s) :
    (((C.p * s - 1).factorial / (I.N - 1).factorial : Nat) : K) =
      (C.p * s - 1).factorial / (I.N - 1).factorial :=
  Nat.cast_div (Nat.factorial_dvd_factorial (by omega))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem toricCarried_weight (s t : Nat) (ht : I.N <= t) (hts : t <= C.p * s) :
    ((C.p * s - 1).factorial / (t - 1).factorial) *
      ((t - 1).factorial / (I.N - 1).factorial) =
        (C.p * s - 1).factorial / (I.N - 1).factorial :=
  Nat.div_mul_div (Nat.factorial_dvd_factorial (by omega))
    (Nat.factorial_dvd_factorial (by omega))

/-- The schedule multiplier clears the source into the actual open lattice. -/
theorem toricReductionMultiplier_mem (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (t : Nat) (ht : I.N <= t)
    (g : supportedNumeratorSpace I W t) :
    (((t - 1).factorial / (I.N - 1).factorial : Nat) : W) •
      toricNumeratorClass I t g.val ∈ toricOpenLattice I := by
  have he := toricReduction_exact I hcheck t ht g
  have hc : (((t - 1).factorial / (I.N - 1).factorial : Nat) : K) =
      (t - 1).factorial / (I.N - 1).factorial :=
    Nat.cast_div (Nat.factorial_dvd_factorial (by omega))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [← hc] at he
  simp only [Nat.cast_smul_eq_nsmul] at he ⊢
  rw [← he, toricOpenLattice_eq_boundedPole I hcheck hcomp]
  apply Submodule.subset_span
  exact ⟨I.N, toricTopNumerator I (toricReduction I t ht g).val, le_rfl,
    (toricTopNumerator_supported I _ _).mpr (toricReduction I t ht g).property, rfl⟩

/-- The pole lattice consists of actual classes with supported integral numerators. -/
def toricSourceLattice (t : Nat) : Submodule W (ToricOpenCohomology I) :=
  LinearMap.range ((toricNumeratorClass I t).comp (supportedNumeratorSpace I W t).subtype)

theorem toricSourceLattice_congr (M t : Nat) (a b : supportedNumeratorSpace I W t)
    (hab : mapToricNumerator I (WittVector.truncate M) t a =
      mapToricNumerator I (WittVector.truncate M) t b) :
    toricNumeratorClass I t a.val - toricNumeratorClass I t b.val ∈
      powerLattice (toricSourceLattice I t) C.p M := by
  obtain ⟨q, hq⟩ := toricNumerator_sub_divisible I M t a b hab
  rw [← map_sub, ← Submodule.coe_sub, hq, Submodule.coe_smul, map_smul]
  exact ⟨toricNumeratorClass I t q.val, ⟨q, rfl⟩, rfl⟩

theorem toricSourceError_carried (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (M s t : Nat)
    (ht : I.N <= t) (hts : t <= C.p * s)
    (x : ToricOpenCohomology I) (hx : x ∈ powerLattice (toricSourceLattice I t) C.p M) :
    (((C.p * s - 1).factorial / (I.N - 1).factorial : Nat) : W) • x ∈
      powerLattice (toricOpenLattice I) C.p M := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  refine ⟨(((C.p * s - 1).factorial / (I.N - 1).factorial : Nat) : W) •
    toricNumeratorClass I t g.val, ?_, by
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, smul_smul, mul_comm]⟩
  rw [← toricCarried_weight I s t ht hts, Nat.cast_mul, mul_smul]
  exact (toricOpenLattice I).smul_mem _ (toricReductionMultiplier_mem I hcheck hcomp t ht g)

/-- Every retained source receives the common multiplier D_s. -/
theorem toricCarried_blocks_exact (hcheck : toricRankCheck I = true)
    {cutoff : Nat} (s : Nat) (pole : Fin cutoff -> Nat)
    (ht : ∀ i, I.N <= pole i) (hs : ∀ i, pole i <= C.p * s)
    (g : (i : Fin cutoff) -> supportedNumeratorSpace I W (pole i)) :
    (∑ i, (((C.p * s - 1).factorial / (pole i - 1).factorial : Nat) : W) •
      toricNumeratorClass I (exactToricReduction I (pole i) (g i)).1
        (exactToricReduction I (pole i) (g i)).2.val) =
      (((C.p * s - 1).factorial / (I.N - 1).factorial : Nat) : W) •
        ∑ i, toricNumeratorClass I (pole i) (g i).val := by
  classical
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := IsToricSchedule_class I hcheck
    (toricScheduleWith_chain I (exactToricMatrices I) (pole i) (g i))
  change toricScheduleMultiplier I (exactToricSchedule I (pole i) (g i)) •
    toricNumeratorClass I (pole i) (g i).val =
      toricNumeratorClass I (exactToricReduction I (pole i) (g i)).1
        (exactToricReduction I (pole i) (g i)).2.val at h
  have hf := toricScheduleMultiplier_factorial I (pole i) (g i)
  rw [exactToricReduction_pole, Nat.min_eq_right (ht i)] at hf
  have hm := Nat.eq_div_of_mul_eq_left (Nat.factorial_ne_zero _) hf
  rw [← h, ← Nat.cast_smul_eq_nsmul W, ← mul_smul, ← Nat.cast_mul, hm,
    toricCarried_weight I s (pole i) (ht i) (hs i)]

theorem finiteToricCarried_source_congr (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) {cutoff : Nat} (M s : Nat)
    (pole : Fin cutoff -> Nat) (ht : ∀ i, I.N <= pole i)
    (hs : ∀ i, pole i <= C.p * s)
    (g : (i : Fin cutoff) -> supportedNumeratorSpace I W (pole i)) :
    toricCarriedClass I (finiteToricCarried I M s pole
      (fun i => mapToricNumerator I (WittVector.truncate M) (pole i) (g i))) -
      (((C.p * s - 1).factorial / (I.N - 1).factorial : Nat) : W) •
        ∑ i, toricNumeratorClass I (pole i) (g i).val ∈
          powerLattice (toricOpenLattice I) C.p M := by
  classical
  let out := finiteToricCarried I M s pole
    (fun i => mapToricNumerator I (WittVector.truncate M) (pole i) (g i))
  have hround (i : Fin cutoff) : toricCarriedBlockClass I (out i) -
        (((C.p * s - 1).factorial / (pole i - 1).factorial : Nat) : W) •
          toricNumeratorClass I (exactToricReduction I (pole i) (g i)).1
            (exactToricReduction I (pole i) (g i)).2.val ∈
              powerLattice (toricOpenLattice I) C.p M := by
    let reduced := exactToricReduction I (pole i) (g i)
    let weight : W := ((C.p * s - 1).factorial / (pole i - 1).factorial : Nat)
    have hr : reduced.1 <= I.N := by
      rw [exactToricReduction_pole]
      exact Nat.min_le_right _ _
    have h := toricCarriedBlockClass_truncate I hcheck hcomp M reduced.1 hr (weight • reduced.2)
    have he := congrArg (toricCarriedBlockClass I)
      (finiteToricCarried_truncate I M s pole g i)
    change toricCarriedBlockClass I (out i) =
      toricCarriedBlockClass I (⟨reduced.1,
        mapToricNumerator I (WittVector.truncate M) reduced.1 (weight • reduced.2)⟩ :
          (r : Nat) × supportedNumeratorSpace I (A C M) r) at he
    rw [← he, Submodule.coe_smul, map_smul] at h
    exact h
  have h := (powerLattice (toricOpenLattice I) C.p M).sum_mem
    (t := Finset.univ) (fun i _ => hround i)
  rw [Finset.sum_sub_distrib, toricCarried_blocks_exact I hcheck s pole ht hs g] at h
  exact h

/-- Source errors are measured on displayed numerator rows before reduction. -/
theorem finiteToricCarried_congr (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (m cutoff M : Nat) (hm : 1 <= m)
    (a : (i : Fin cutoff) -> supportedNumeratorSpace I (A C M) (C.p * (m + i.val)))
    (b : Fin cutoff -> ToricOpenCohomology I)
    (hsource : ∀ i, b i - toricNumeratorClass I (C.p * (m + i.val))
      (toricNumeratorRepresentative I M _ (a i)).val ∈
        powerLattice (toricSourceLattice I (C.p * (m + i.val))) C.p M) :
    toricCarriedClass I (finiteToricCarried I M (m + cutoff - 1)
      (fun i => C.p * (m + i.val)) a) -
      (((C.p * (m + cutoff - 1) - 1).factorial / (I.N - 1).factorial : Nat) : W) •
        ∑ i, b i ∈ powerLattice (toricOpenLattice I) C.p M := by
  classical
  let s := m + cutoff - 1
  let pole := fun i : Fin cutoff => C.p * (m + i.val)
  let g := fun i : Fin cutoff => toricNumeratorRepresentative I M (pole i) (a i)
  have ht (i : Fin cutoff) : I.N <= pole i := by
    change I.N <= C.p * (m + i.val)
    exact ((le_max_right 2 I.N).trans I.characteristic_gt.le).trans
      (Nat.le_mul_of_pos_right C.p (by omega))
  have hs (i : Fin cutoff) : pole i <= C.p * s := by
    apply Nat.mul_le_mul_left
    have hi := i.isLt
    dsimp [s]
    omega
  have hround := finiteToricCarried_source_congr I hcheck hcomp M s pole ht hs g
  have hreps : (fun i => mapToricNumerator I (WittVector.truncate M) (pole i) (g i)) = a :=
    funext (fun i => toricNumeratorRepresentative_spec I M (pole i) (a i))
  rw [hreps] at hround
  have herr : (((C.p * s - 1).factorial / (I.N - 1).factorial : Nat) : W) •
      (∑ i, (b i - toricNumeratorClass I (pole i) (g i).val)) ∈
        powerLattice (toricOpenLattice I) C.p M := by
    rw [Finset.smul_sum]
    apply Submodule.sum_mem
    intro i _
    exact toricSourceError_carried I hcheck hcomp M s (pole i) (ht i) (hs i) _ (hsource i)
  have h := (powerLattice (toricOpenLattice I) C.p M).sub_mem hround herr
  simpa only [Finset.sum_sub_distrib, smul_sub, sub_sub_sub_cancel_right] using h

/-- Any coefficient lifts of the finite terminal rows represent the same carried class. -/
theorem finiteToricCarried_lift_independent (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) {cutoff : Nat} (M s : Nat)
    (pole : Fin cutoff -> Nat)
    (b : (i : Fin cutoff) -> supportedNumeratorSpace I (A C M) (pole i))
    (a a' : (i : Fin cutoff) -> supportedNumeratorSpace I W
      (finiteToricCarried I M s pole b i).1)
    (ha : ∀ i, mapToricNumerator I (WittVector.truncate M) _ (a i) =
      (finiteToricCarried I M s pole b i).2)
    (ha' : ∀ i, mapToricNumerator I (WittVector.truncate M) _ (a' i) =
      (finiteToricCarried I M s pole b i).2) :
    (∑ i, toricNumeratorClass I (finiteToricCarried I M s pole b i).1 (a i).val) -
      (∑ i, toricNumeratorClass I (finiteToricCarried I M s pole b i).1 (a' i).val) ∈
        powerLattice (toricOpenLattice I) C.p M := by
  classical
  rw [← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  exact toricNumerator_congr I hcheck hcomp M _
    (finiteToricCarried_pole I M s pole b i) (a i) (a' i) ((ha i).trans (ha' i).symm)

end Projective.VerifiedAlgorithm
