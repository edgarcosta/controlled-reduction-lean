import PoleReduction.Algorithm.ProjectiveReductionSchedule
import PoleReduction.Projective.ThesisPublicEndpoints
import PoleReduction.Projective.WittCharacteristicZero

/-!
# Factorials in the computed projective reduction

The controlled relation gives `m [b] = [lower b]` in actual de Rham cohomology.
Following the constructed schedule telescopes these pole factors. In a sum of
outputs, each block retains the factorial of its own terminal pole.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open MvPolynomial Koszul DifferentialForms DifferentialForms.Remark116
open scoped BigOperators

universe u
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

variable (C : CoefficientInput.{u}) (S : Type u) [CommRing S]
  [Algebra (WittVector C.p C.k) S] {n d : Nat}
variable (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k))
  (hf : f.IsHomogeneous d)
  (T : Finset (Fin (n + 2))) (hT : T.Nonempty) (hd : 2 ≤ d) (hcard : T.card ≤ d)
  (hcheck : controlledRankCheck C f T d = true)

local notation "W" => WittVector C.p C.k
local notation "splittings" => computedProjectiveSplittings C (controlledGenerator f T)
  (controlledGeneratorDegree d T) (baseDegree n d + d - T.card : Nat)
local notation "cl" => complementNumeratorClass W S f hf
  (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd)

theorem scheduleMonomialLower_truncate (j m : Nat) (hm : n + 1 ≤ m)
    (e : degreeMonomials (Fin (n + 2))
      (((m + 1 : Nat) : Int) * d - (n + 2 : Nat))) :
    (scheduleMonomialLower T hT hd hcard
      (computedFiniteProjectiveSplittings C (controlledGenerator f T)
        (controlledGeneratorDegree d T) (baseDegree n d + d - T.card : Nat) j) m hm e).val =
      map (WittVector.truncate j)
        (scheduleMonomialLower T hT hd hcard splittings m hm e).val := by
  ext a
  simp only [scheduleMonomialLower, coeff_divMonomial, coeff_map,
    scheduleMonomialOutput_truncate]
  rw [← coeff_map]
  simp only [map_mul, MvPolynomial.map_monomial, map_one]

theorem projectiveLower_truncate (j m : Nat) (hm : n + 1 ≤ m)
    (b : complementNumeratorSpace W n d (m + 1)) :
    projectiveLower T hT hd hcard
      (computedFiniteProjectiveSplittings C (controlledGenerator f T)
        (controlledGeneratorDegree d T) (baseDegree n d + d - T.card : Nat) j) m hm
      (mapHomogeneous (WittVector.truncate j) _ b) =
        mapHomogeneous (WittVector.truncate j) _
          (projectiveLower T hT hd hcard splittings m hm b) := by
  classical
  apply Subtype.ext
  simp only [projectiveLower, Submodule.coe_sum, Submodule.coe_smul, mapHomogeneous,
    coeff_map, map_sum, scheduleMonomialLower_truncate, smul_eq_C_mul, map_mul,
    MvPolynomial.map_C]

include hcheck

theorem scheduleMonomialLower_exact (m : Nat) (hm : n + 1 ≤ m)
    (e : degreeMonomials (Fin (n + 2))
      (((m + 1 : Nat) : Int) * d - (n + 2 : Nat))) :
    cl m (scheduleMonomialLower T hT hd hcard splittings m hm e) =
      m • cl (m + 1) (homogeneousMonomial W _ _ e) := by
  have hexp := scheduleExponents_spec T hT hd hcard m hm e.val
    (by simpa only [weight_one_int] using e.property)
  let g : Numerators W n d T (scheduleReductionExponent (d := d) T e.val) :=
    ⟨(scheduleSeed T hT hd hcard m hm e).val, (scheduleSeed_spec T hT hd hcard m hm e).1⟩
  obtain ⟨b', hval, hclass⟩ := (finiteProjectiveReductionMap_spec C S
    f hf (by omega) T hcheck (scheduleReductionExponent (d := d) T e.val) hexp.2.1
    (exact_degree_balance n d hd T) (scheduleRemainingExponent (d := d) T e.val)
    hexp.2.2.1 m 0 hexp.2.2.2.2 g (homogeneousMonomial W _ _ e)
    (scheduleSeed_spec T hT hd hcard m hm e).2).2.2
  change b'.val * monomial (controlledShift T) 1 =
    monomial (scheduleRemainingExponent (d := d) T e.val) 1 *
      (scheduleMonomialOutput T hT hd hcard splittings m hm e).val at hval
  have hb : scheduleMonomialLower T hT hd hcard splittings m hm e = b' := by
    apply Subtype.ext
    change divMonomial _ (controlledShift T) = b'.val
    rw [← hval, divMonomial_mul_monomial]
  rw [hb]
  exact hclass.symm

theorem projectiveLower_exact (m : Nat) (hm : n + 1 ≤ m)
    (b : complementNumeratorSpace W n d (m + 1)) :
    cl m (projectiveLower T hT hd hcard splittings m hm b) = m • cl (m + 1) b := by
  classical
  have hb : b = ∑ i : Fin (homogeneousMonomials (n + 1)
      (((m + 1 : Nat) : Int) * d - (n + 2 : Nat))).length,
      b.val.coeff (homogeneousMonomialIndex (n + 1)
        (((m + 1 : Nat) : Int) * d - (n + 2 : Nat)) i).val •
          homogeneousMonomial W _ _ (homogeneousMonomialIndex (n + 1)
            (((m + 1 : Nat) : Int) * d - (n + 2 : Nat)) i) :=
    ((homogeneousCoefficientCoordinates W (n + 1)
      (((m + 1 : Nat) : Int) * d - (n + 2 : Nat))).apply_symm_apply b).symm
  simp only [projectiveLower, map_sum, map_smul,
    scheduleMonomialLower_exact C S f hf T hT hd hcard hcheck]
  conv_rhs => rw [hb]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_comm _ (m : Nat)]

omit hcheck in
/-- Follow the constructed schedule over the integral coefficient ring. -/
def exactProjectiveReduction (t : Nat) (b : complementNumeratorSpace W n d t) :
    (m : Nat) × complementNumeratorSpace W n d m :=
  projectiveScheduleTerminal t b (projectiveScheduleWith T hT hd hcard splittings t b)

omit hcheck in
def truncateProjectiveTerminal (j : Nat)
    (out : (m : Nat) × complementNumeratorSpace W n d m) :
    (m : Nat) × complementNumeratorSpace (A C j) n d m :=
  ⟨out.1, mapHomogeneous (WittVector.truncate j) _ out.2⟩

omit hcheck in
/-- The finite and integral schedules have the same terminal numerator modulo `p^j`. -/
theorem exactProjectiveReduction_truncate (j t : Nat)
    (b : complementNumeratorSpace W n d t) :
    projectiveScheduleTerminal t (mapHomogeneous (WittVector.truncate j) _ b)
      (projectiveSchedule C f T hT hd hcard j t
        (mapHomogeneous (WittVector.truncate j) _ b)) =
      let out := exactProjectiveReduction C f T hT hd hcard t b
      ⟨out.1, mapHomogeneous (WittVector.truncate j) _ out.2⟩ := by
  change _ = truncateProjectiveTerminal C j (exactProjectiveReduction C f T hT hd hcard t b)
  dsimp only [projectiveSchedule, exactProjectiveReduction]
  induction t with
  | zero => rfl
  | succ m ih =>
    by_cases hm : n + 1 ≤ m
    · simp only [projectiveScheduleWith, dite_eq_left hm, projectiveScheduleTerminal]
      rw [projectiveLower_truncate]
      exact ih _
    · simp only [projectiveScheduleWith, dite_eq_right hm, projectiveScheduleTerminal]
      rfl

omit hcheck in
theorem projectiveSchedule_terminal_pole {t : Nat} {b : complementNumeratorSpace W n d t}
    {moves : List (ProjectiveTransition W n d)}
    (h : IsProjectiveSchedule T hT hd hcard splittings t b moves) :
    (projectiveScheduleTerminal t b moves).1 = min t (n + 1) := by
  induction h with
  | stop t b ht => exact (Nat.min_eq_left ht).symm
  | step m b hm rest tail ih =>
    change (projectiveScheduleTerminal m _ rest).1 = _
    rw [ih, Nat.min_eq_right hm, Nat.min_eq_right (by omega : n + 1 ≤ m + 1)]

omit hcheck in
theorem exactProjectiveReduction_pole (t : Nat) (b : complementNumeratorSpace W n d t) :
    (exactProjectiveReduction C f T hT hd hcard t b).1 = min t (n + 1) :=
  projectiveSchedule_terminal_pole C f T hT hd hcard
    (projectiveScheduleWith_chain T hT hd hcard splittings t b)

theorem projectiveSchedule_factorial {t : Nat} {b : complementNumeratorSpace W n d t}
    {moves : List (ProjectiveTransition W n d)}
    (h : IsProjectiveSchedule T hT hd hcard splittings t b moves) :
    let out := projectiveScheduleTerminal t b moves
    (out.1 - 1).factorial • cl out.1 out.2 = (t - 1).factorial • cl t b := by
  induction h with
  | stop t b ht => rfl
  | step m b hm rest tail ih =>
    simp only [projectiveScheduleTerminal]
    change (_ - 1).factorial • cl _ _ = (m + 1 - 1).factorial • cl (m + 1) b
    rw [ih, projectiveLower_exact C S f hf T hT hd hcard hcheck, smul_smul]
    congr 1
    simpa only [Nat.add_sub_cancel, mul_comm] using Nat.mul_factorial_pred (by omega : m ≠ 0)

theorem exactProjectiveReduction_factorial (t : Nat)
    (b : complementNumeratorSpace W n d t) :
    let out := exactProjectiveReduction C f T hT hd hcard t b
    (out.1 - 1).factorial • cl out.1 out.2 = (t - 1).factorial • cl t b :=
  projectiveSchedule_factorial C S f hf T hT hd hcard hcheck
    (projectiveScheduleWith_chain T hT hd hcard splittings t b)

theorem projectiveReduction_exact (F : Type u) [Field F] [CharZero F] [Algebra W F]
    (t : Nat) (ht : n + 1 ≤ t) (b : complementNumeratorSpace W n d t) :
    let out := exactProjectiveReduction C f T hT hd hcard t b
    out.1 = n + 1 ∧
      complementNumeratorClass W F f hf (by omega) out.1 out.2 =
        (((t - 1).factorial : F) / (n.factorial : F)) •
          complementNumeratorClass W F f hf (by omega) t b := by
  dsimp only
  have hp : (exactProjectiveReduction C f T hT hd hcard t b).1 = n + 1 := by
    rw [exactProjectiveReduction_pole, Nat.min_eq_right ht]
  refine ⟨hp, ?_⟩
  have h := exactProjectiveReduction_factorial C F f hf T hT hd hcard hcheck t b
  dsimp only at h
  have hfac : ((exactProjectiveReduction C f T hT hd hcard t b).1 - 1).factorial =
      n.factorial := by rw [hp, Nat.add_sub_cancel]
  rw [hfac] at h
  have hn : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h' := congrArg (fun x => (n.factorial : F)⁻¹ • x) h
  simpa only [← Nat.cast_smul_eq_nsmul F, smul_smul, inv_mul_cancel₀ hn, one_smul,
    div_eq_mul_inv, mul_comm] using h'

/-- Each pole block keeps its own terminal factorial in the carried sum. -/
theorem projectiveCarried_blocks_exact {ι : Type*} [Fintype ι]
    (pole : ι → Nat) (b : (i : ι) → complementNumeratorSpace W n d (pole i))
    (A : Nat) (hdiv : ∀ i, (pole i - 1).factorial ∣ A) :
    let out := fun i => exactProjectiveReduction C f T hT hd hcard (pole i) (b i)
    (∑ i, (((A / (pole i - 1).factorial) * ((out i).1 - 1).factorial : Nat) : W) •
      cl (out i).1 (out i).2) = (A : W) • ∑ i, cl (pole i) (b i) := by
  dsimp only
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.cast_smul_eq_nsmul]
  rw [mul_smul, exactProjectiveReduction_factorial C S f hf T hT hd hcard hcheck,
    ← mul_smul, Nat.div_mul_cancel (hdiv i)]

/-- The computed outputs give the factorial-scaled retained sum of Lemma 1.10. -/
theorem projectiveCarried_exact (F : Type u) [Field F] [Algebra W F]
    [IsFractionRing W F] (hnp : n + 1 < C.p)
    (m cutoff : Nat) (hm : 1 ≤ m)
    (b : complementNumeratorSpace W n d m) :
    let source := fun i : Fin cutoff => (DworkLift.lemma110Coeff m cutoff i.val : W) •
      lemma110Numerator f hf m b i.val
    let out := fun i : Fin cutoff =>
      exactProjectiveReduction C f T hT hd hcard (C.p * (m + i.val)) (source i)
    (∑ i : Fin cutoff,
      ((((C.p * (m + cutoff - 1) - 1).factorial /
        (C.p * (m + i.val) - 1).factorial) * n.factorial : Nat) : W) •
        complementNumeratorClass W F f hf (by omega) (out i).1 (out i).2) =
      (((C.p * (m + cutoff - 1) - 1).factorial : Nat) : W) •
        ∑ i ∈ Finset.range cutoff, lemma110Term F f hf (by omega) m cutoff b i := by
  let source := fun i : Fin cutoff => (DworkLift.lemma110Coeff m cutoff i.val : W) •
    lemma110Numerator f hf m b i.val
  let out := fun i : Fin cutoff =>
    exactProjectiveReduction C f T hT hd hcard (C.p * (m + i.val)) (source i)
  have hdiv (i : Fin cutoff) : (C.p * (m + i.val) - 1).factorial ∣
      (C.p * (m + cutoff - 1) - 1).factorial := by
    apply Nat.factorial_dvd_factorial
    have hi := i.isLt
    have hmul := Nat.mul_le_mul_left C.p (show m + i.val ≤ m + cutoff - 1 by omega)
    omega
  have hfac (i : Fin cutoff) : ((out i).1 - 1).factorial = n.factorial := by
    have htop : n + 1 ≤ C.p * (m + i.val) :=
      hnp.le.trans (Nat.le_mul_of_pos_right C.p (by omega))
    change ((exactProjectiveReduction C f T hT hd hcard _ _).1 - 1).factorial = _
    rw [exactProjectiveReduction_pole, Nat.min_eq_right htop, Nat.add_sub_cancel]
  calc
    _ = ∑ i : Fin cutoff,
        ((((C.p * (m + cutoff - 1) - 1).factorial /
          (C.p * (m + i.val) - 1).factorial) * ((out i).1 - 1).factorial : Nat) : W) •
            complementNumeratorClass W F f hf (by omega) (out i).1 (out i).2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hfac]
    _ = (((C.p * (m + cutoff - 1) - 1).factorial : Nat) : W) •
        ∑ i : Fin cutoff, complementNumeratorClass W F f hf (by omega)
          (C.p * (m + i.val)) (source i) :=
      projectiveCarried_blocks_exact C F f hf T hT hd hcard hcheck
        (fun i : Fin cutoff => C.p * (m + i.val)) source
        (C.p * (m + cutoff - 1) - 1).factorial hdiv
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [source, map_smul, lemma110Term]

end Projective.VerifiedAlgorithm
