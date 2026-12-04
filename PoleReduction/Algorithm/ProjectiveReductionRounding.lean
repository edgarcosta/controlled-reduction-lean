import PoleReduction.Algorithm.ProjectiveReductionInterpretation

/-!
# Finite projective reduction in the Griffiths lattice

Evaluate the denominator-cleared blocks in the finite Witt ring. The exact
schedule identity retains each terminal factorial, so truncation errors occur
at bounded poles. Those errors lie in the working power of the Griffiths lattice.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open MvPolynomial Koszul DifferentialForms DifferentialForms.Remark116 FrobeniusColumn
open scoped BigOperators

universe u
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

variable (C : CoefficientInput.{u}) {n d : Nat}

local notation "W" => WittVector C.p C.k

/-- Lift the displayed homogeneous coefficients by zero extension. -/
def homogeneousRepresentative (N : Nat) (q : Int) {M : Nat}
    (b : coefficientSpace (A C M) (Fin (N + 1)) q) :
    coefficientSpace W (Fin (N + 1)) q :=
  homogeneousSynthesis W N q (fun i => representative C
    ((homogeneousCoefficientCoordinates (A C M) N q).symm b i))

theorem homogeneousRepresentative_truncate (N : Nat) (q : Int) {M : Nat}
    (b : coefficientSpace (A C M) (Fin (N + 1)) q) :
    mapHomogeneous (WittVector.truncate M) q (homogeneousRepresentative C N q b) = b := by
  apply Subtype.ext
  change map (WittVector.truncate M) _ = b.val
  dsimp only [homogeneousRepresentative]
  rw [← homogeneousSynthesis_map]
  simp only [representative_spec]
  exact congrArg Subtype.val
    ((homogeneousCoefficientCoordinates (A C M) N q).apply_symm_apply b)

variable (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k))
  (T : Finset (Fin (n + 2))) (hT : T.Nonempty) (hd : 2 ≤ d) (hcard : T.card ≤ d)

/-- Reduce every block and multiply by its denominator-clearing weight in `A C M`. -/
def finiteProjectiveCarried {cutoff : Nat} (M denom : Nat) (pole : Fin cutoff → Nat)
    (b : (i : Fin cutoff) → complementNumeratorSpace (A C M) n d (pole i)) :
    Fin cutoff → (r : Nat) × complementNumeratorSpace (A C M) n d r :=
  fun i =>
    let out := projectiveScheduleTerminal (pole i) (b i)
      (projectiveSchedule C f T hT hd hcard M (pole i) (b i))
    ⟨out.1, (((denom / (pole i - 1).factorial) * (out.1 - 1).factorial : Nat) : A C M) • out.2⟩

theorem finiteProjectiveCarried_pole {cutoff : Nat} (M denom : Nat)
    (pole : Fin cutoff → Nat)
    (b : (i : Fin cutoff) → complementNumeratorSpace (A C M) n d (pole i))
    (i : Fin cutoff) :
    (finiteProjectiveCarried C f T hT hd hcard M denom pole b i).1 ≤ n + 1 :=
  IsProjectiveSchedule_terminal T hT hd hcard _
    (projectiveScheduleWith_chain T hT hd hcard _ (pole i) (b i))

theorem finiteProjectiveCarried_truncate {cutoff : Nat} (M denom : Nat)
    (pole : Fin cutoff → Nat)
    (b : (i : Fin cutoff) → complementNumeratorSpace W n d (pole i)) (i : Fin cutoff) :
    finiteProjectiveCarried C f T hT hd hcard M denom pole
      (fun i => mapHomogeneous (WittVector.truncate M) _ (b i)) i =
        let out := exactProjectiveReduction C f T hT hd hcard (pole i) (b i)
        (⟨out.1, mapHomogeneous (WittVector.truncate M) _
          ((((denom / (pole i - 1).factorial) * (out.1 - 1).factorial : Nat) : W) • out.2)⟩ : (r : Nat) × complementNumeratorSpace (A C M) n d r) := by
  dsimp only [finiteProjectiveCarried]
  rw [exactProjectiveReduction_truncate C f T hT hd hcard]
  congr 1
  apply Subtype.ext
  simp [mapHomogeneous, smul_eq_C_mul]

variable (S : Type u) [CommRing S] [Algebra (WittVector C.p C.k) S] (hf : f.IsHomogeneous d)

local notation "cl" => complementNumeratorClass W S f hf (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd)
local notation "L" => wittGriffithsNumeratorLattice S f hf (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd)
local notation "P" => complementNumeratorPoleSubmodule W S f hf (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd)
local notation "H" => HomologicalComplex.homology (C := ModuleCat S)
  (complementGlobalDeRhamComplex S (map (algebraMap W S) f)
    (hf.map _) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd)) (n + 1)

/-- Interpret finite blocks using the specified zero-extended coefficients. -/
def projectiveCarriedClass {cutoff M : Nat}
    (out : Fin cutoff → (r : Nat) × complementNumeratorSpace (A C M) n d r) : H :=
  ∑ i, cl (out i).1
    (homogeneousRepresentative C (n + 1) _ (out i).2)

theorem projectiveNumerator_congr (hp : n + 1 < C.p) (M r : Nat) (hr : r ≤ n + 1)
    (a b : complementNumeratorSpace W n d r)
    (hab : mapHomogeneous (WittVector.truncate M) _ a =
      mapHomogeneous (WittVector.truncate M) _ b) :
    cl r a - cl r b ∈ powerLattice L C.p M := by
  classical
  let q : Int := (r : Int) * d - (n + 2 : Nat)
  let c := (homogeneousCoefficientCoordinates W (n + 1) q).symm (a - b)
  have hc (i) : (C.p : W) ^ M ∣ c i := by
    apply (truncate_eq_iff_dvd C M _ _).mp
    have h := congrArg (fun x => x.val.coeff
      (homogeneousMonomialIndex (n + 1) q i).val) hab
    simpa only [mapHomogeneous, coeff_map, AddMonoidAlgebra.coeffEquiv] using h
  have he : a - b = homogeneousSynthesis W (n + 1) q c :=
    ((homogeneousCoefficientCoordinates W (n + 1) q).apply_symm_apply (a - b)).symm
  rw [← map_sub, he]
  simp only [homogeneousSynthesis, map_sum, map_smul]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨z, hz⟩ := hc i
  rw [hz, mul_smul]
  refine ⟨z • cl r (homogeneousMonomial W _ _ _), ?_, rfl⟩
  apply Submodule.smul_mem
  rw [show L = P (n + 1) from
    (complementNumeratorPoleSubmodule_eq_wittGriffiths S f hf (by omega) (n + 1) hp.le).symm]
  exact complementNumeratorClass_mem_poleSubmodule W S f hf (by omega) hr _

theorem projectiveCarriedClass_congr (hp : n + 1 < C.p) {cutoff M : Nat}
    (out : Fin cutoff → (r : Nat) × complementNumeratorSpace (A C M) n d r)
    (hout : ∀ i, (out i).1 ≤ n + 1)
    (a : (i : Fin cutoff) → complementNumeratorSpace W n d (out i).1)
    (ha : ∀ i, mapHomogeneous (WittVector.truncate M) _ (a i) = (out i).2) :
    projectiveCarriedClass C f hd S hf out - ∑ i, cl (out i).1 (a i) ∈
      powerLattice L C.p M := by
  classical
  rw [projectiveCarriedClass, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  apply projectiveNumerator_congr C f hd S hf hp M _ (hout i)
  rw [homogeneousRepresentative_truncate, ha]

/-- The finite evaluation represents the carried sum of its integral source lifts. -/
theorem finiteProjectiveCarried_source_congr
    (hcheck : controlledRankCheck C f T d = true)
    (hp : n + 1 < C.p) {cutoff : Nat} (M denom : Nat) (pole : Fin cutoff → Nat)
    (a : (i : Fin cutoff) → complementNumeratorSpace W n d (pole i))
    (hdiv : ∀ i, (pole i - 1).factorial ∣ denom) :
    projectiveCarriedClass C f hd S hf
      (finiteProjectiveCarried C f T hT hd hcard M denom pole
        (fun i => mapHomogeneous (WittVector.truncate M) _ (a i))) -
      (denom : W) • ∑ i, cl (pole i) (a i) ∈ powerLattice L C.p M := by
  classical
  have he := projectiveCarried_blocks_exact C S f hf T hT hd hcard hcheck pole a denom hdiv
  dsimp only at he
  rw [projectiveCarriedClass, ← he, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  rw [finiteProjectiveCarried_truncate]
  dsimp only
  rw [← map_smul]
  apply projectiveNumerator_congr C f hd S hf hp M
    (exactProjectiveReduction C f T hT hd hcard (pole i) (a i)).1
  · rw [exactProjectiveReduction_pole]
    exact Nat.min_le_right _ _
  · exact homogeneousRepresentative_truncate C (n + 1) _ _

include hT hcard in
theorem projectiveFactorial_mem
    (hcheck : controlledRankCheck C f T d = true)
    (hp : n + 1 < C.p) (t : Nat) (a : complementNumeratorSpace W n d t) :
    ((t - 1).factorial : W) • cl t a ∈ L := by
  have he := exactProjectiveReduction_factorial C S f hf T hT hd hcard hcheck t a
  dsimp only at he
  simp only [← Nat.cast_smul_eq_nsmul W] at he
  rw [← he]
  apply Submodule.smul_mem
  apply complementNumerator_hA3 S f hf (by omega) hp
  apply complementNumeratorClass_mem_poleSubmodule
  rw [exactProjectiveReduction_pole]
  exact Nat.min_le_right _ _

include hT hcard in
/-- Factorial clearing transfers source errors before any nonunit division. -/
theorem projectiveSourceError_carried
    (hcheck : controlledRankCheck C f T d = true)
    (hp : n + 1 < C.p) (M denom t : Nat) (hdiv : (t - 1).factorial ∣ denom)
    (x : H) (hx : x ∈ powerLattice (P t) C.p M) :
    (denom : W) • x ∈ powerLattice L C.p M := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨(denom : W) • y, ?_, by simp only [smul_smul, mul_comm]⟩
  rw [complementNumeratorPoleSubmodule_eq_range] at hy
  obtain ⟨a, rfl⟩ := hy
  have he : (denom : W) = (denom / (t - 1).factorial : W) * (t - 1).factorial := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdiv]
  rw [he, mul_smul]
  exact Submodule.smul_mem _ _
    (projectiveFactorial_mem C f T hT hd hcard S hf hcheck hp t a)

/-- Source errors in the pole lattice give a carried congruence in the Griffiths lattice. -/
theorem finiteProjectiveCarried_congr
    (hcheck : controlledRankCheck C f T d = true)
    (hp : n + 1 < C.p) (m cutoff M : Nat)
    (a : (i : Fin cutoff) → complementNumeratorSpace (A C M) n d (C.p * (m + i.val)))
    (b : Fin cutoff → H)
    (hsource : ∀ i, b i - cl (C.p * (m + i.val))
      (homogeneousRepresentative C (n + 1) _ (a i)) ∈
        powerLattice (P (C.p * (m + i.val))) C.p M) :
    projectiveCarriedClass C f hd S hf
      (finiteProjectiveCarried C f T hT hd hcard M
        (C.p * (m + cutoff - 1) - 1).factorial (fun i => C.p * (m + i.val)) a) -
      (((C.p * (m + cutoff - 1) - 1).factorial : Nat) : W) • ∑ i, b i ∈
        powerLattice L C.p M := by
  classical
  let denom := (C.p * (m + cutoff - 1) - 1).factorial
  let source := fun i : Fin cutoff => homogeneousRepresentative C (n + 1) _ (a i)
  have hdiv (i : Fin cutoff) : (C.p * (m + i.val) - 1).factorial ∣ denom := by
    apply Nat.factorial_dvd_factorial
    have hi := i.isLt
    have hmul := Nat.mul_le_mul_left C.p (show m + i.val ≤ m + cutoff - 1 by omega)
    omega
  have hround := finiteProjectiveCarried_source_congr C f T hT hd hcard S hf
    hcheck hp M denom (fun i => C.p * (m + i.val)) source hdiv
  have hreps : (fun i : Fin cutoff => mapHomogeneous (WittVector.truncate M) _ (source i)) =
      a := funext (fun i => homogeneousRepresentative_truncate C (n + 1) _ (a i))
  rw [hreps] at hround
  have herr : (denom : W) • (∑ i, (b i - cl (C.p * (m + i.val)) (source i))) ∈
      powerLattice L C.p M := by
    rw [Finset.smul_sum]
    apply Submodule.sum_mem
    intro i _
    exact projectiveSourceError_carried C f T hT hd hcard S hf hcheck hp M denom _
      (hdiv i) _ (hsource i)
  have h := (powerLattice L C.p M).sub_mem hround herr
  simpa only [Finset.sum_sub_distrib, smul_sub, sub_sub_sub_cancel_right] using h

/-- Any two lifts of the evaluated blocks have the same class modulo `p^M L`. -/
theorem finiteProjectiveCarried_lift_independent (hp : n + 1 < C.p) {cutoff : Nat}
    (M denom : Nat) (pole : Fin cutoff → Nat)
    (b : (i : Fin cutoff) → complementNumeratorSpace (A C M) n d (pole i))
    (a a' : (i : Fin cutoff) → complementNumeratorSpace W n d
      (finiteProjectiveCarried C f T hT hd hcard M denom pole b i).1)
    (ha : ∀ i, mapHomogeneous (WittVector.truncate M) _ (a i) =
      (finiteProjectiveCarried C f T hT hd hcard M denom pole b i).2)
    (ha' : ∀ i, mapHomogeneous (WittVector.truncate M) _ (a' i) =
      (finiteProjectiveCarried C f T hT hd hcard M denom pole b i).2) :
    (∑ i, cl (finiteProjectiveCarried C f T hT hd hcard M denom pole b i).1 (a i)) -
      (∑ i, cl (finiteProjectiveCarried C f T hT hd hcard M denom pole b i).1 (a' i)) ∈
        powerLattice L C.p M := by
  classical
  rw [← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  exact projectiveNumerator_congr C f hd S hf hp M _
    (finiteProjectiveCarried_pole C f T hT hd hcard M denom pole b i)
    (a i) (a' i) ((ha i).trans (ha' i).symm)

end Projective.VerifiedAlgorithm
