import PoleReduction.Algorithm.FiniteProjectiveReductionMaps

/-!
# A finite controlled reduction schedule

For equations with `d >= T.card`, ordered searches select the monomial
exponents for the computed matrices. A residue rank check ensures each seed splits.
Each move lowers the pole by one, so the schedule takes `t - (n + 1)` moves.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open MvPolynomial Koszul DifferentialForms DifferentialForms.Remark116
open scoped BigOperators

variable {n d : Nat}

/-- Select the first degree `q` subexponent in the ordered finite list. -/
def firstSubexponent (e : Fin (n + 2) →₀ Nat) (q : Nat) : Fin (n + 2) →₀ Nat :=
  Finsupp.equivFunOnFinite.symm
    (((homogeneousMonomials (n + 1) q).find?
      (fun a => decide (∀ i, a i ≤ e i))).getD 0)

theorem firstSubexponent_spec (e : Fin (n + 2) →₀ Nat) (q : Nat)
    (hq : q ≤ e.degree) :
    firstSubexponent e q ≤ e ∧ (firstSubexponent e q).degree = q := by
  obtain ⟨a, hae, ha⟩ := Finsupp.exists_le_degree_eq e q hq
  have hmem : (fun i => a i) ∈ homogeneousMonomials (n + 1) q := by
    rw [homogeneousMonomials_complete]
    simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype] using
      congrArg (fun x : Nat => (x : Int)) ha
  have hex : ∃ a ∈ homogeneousMonomials (n + 1) q,
      (decide (∀ i, a i ≤ e i) : Bool) = true := ⟨_, hmem, by simpa using (fun i => hae i)⟩
  have hsome := List.find?_isSome.mpr hex
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
  have hle := List.find?_some ha
  have hdeg := List.mem_of_find?_eq_some ha
  rw [homogeneousMonomials_complete] at hdeg
  constructor
  · intro i
    simpa [firstSubexponent, ha] using (of_decide_eq_true hle i)
  · simp only [firstSubexponent, ha, Option.getD_some, Finsupp.degree_eq_sum,
      Finsupp.coe_equivFunOnFinite_symm]
    exact_mod_cast hdeg

def scheduleSeedExponent (_T : Finset (Fin (n + 2))) (e : Fin (n + 2) →₀ Nat) :=
  firstSubexponent e (baseDegree n d)

/-- The degree `d` exponent includes the entire coordinate product of `T`. -/
def scheduleReductionExponent (T : Finset (Fin (n + 2)))
    (e : Fin (n + 2) →₀ Nat) : Fin (n + 2) →₀ Nat :=
  controlledShift T +
    firstSubexponent (e - scheduleSeedExponent (d := d) T e) (d - T.card)

def scheduleRemainingExponent (T : Finset (Fin (n + 2)))
    (e : Fin (n + 2) →₀ Nat) : Fin (n + 2) →₀ Nat :=
  e - scheduleSeedExponent (d := d) T e -
    firstSubexponent (e - scheduleSeedExponent (d := d) T e) (d - T.card)

def ProjectiveExponentConditions (T : Finset (Fin (n + 2)))
    (d m : Nat) (e : Fin (n + 2) →₀ Nat) : Prop :=
    (scheduleSeedExponent (d := d) T e).degree = baseDegree n d ∧
    (scheduleReductionExponent (d := d) T e).degree = d ∧
    (∀ i, i ∈ missing T (scheduleReductionExponent (d := d) T e) →
      scheduleRemainingExponent (d := d) T e i = 0) ∧
    scheduleRemainingExponent (d := d) T e + scheduleReductionExponent (d := d) T e +
      scheduleSeedExponent (d := d) T e = e + controlledShift T ∧
    (scheduleRemainingExponent (d := d) T e).degree + d + baseDegree n d + (n + 2) =
      (m + 1) * d + T.card

theorem scheduleExponents_spec (T : Finset (Fin (n + 2)))
    (hT : T.Nonempty) (hd : 2 ≤ d) (hcard : T.card ≤ d)
    (m : Nat) (hm : n + 1 ≤ m) (e : Fin (n + 2) →₀ Nat)
    (he : (e.degree : Int) = ((m + 1 : Nat) : Int) * d - (n + 2 : Nat)) :
    ProjectiveExponentConditions T d m e := by
  have hpos := Finset.card_pos.mpr hT
  have hdn : d - 1 + 1 = d := by omega
  have heb : baseDegree n d + (d - T.card) ≤ e.degree := by
    dsimp [baseDegree]
    have he' : e.degree + (n + 2) = (m + 1) * d := by omega
    nlinarith [Nat.sub_add_cancel hcard]
  obtain ⟨hwle, hw⟩ := firstSubexponent_spec e (baseDegree n d) (by omega)
  have hsub : (e - firstSubexponent e (baseDegree n d)).degree + baseDegree n d =
      e.degree := by
    rw [← hw, ← map_add]
    simpa only [hw] using congrArg Finsupp.degree (tsub_add_cancel_of_le hwle)
  obtain ⟨hale, ha⟩ := firstSubexponent_spec
    (e - firstSubexponent e (baseDegree n d)) (d - T.card) (by omega)
  have hbal : scheduleRemainingExponent (d := d) T e +
      scheduleReductionExponent (d := d) T e + scheduleSeedExponent (d := d) T e =
        e + controlledShift T := by
    dsimp [scheduleRemainingExponent, scheduleReductionExponent, scheduleSeedExponent]
    calc
      _ = (e - firstSubexponent e (baseDegree n d) -
          firstSubexponent (e - firstSubexponent e (baseDegree n d)) (d - T.card) +
          firstSubexponent (e - firstSubexponent e (baseDegree n d)) (d - T.card)) +
          firstSubexponent e (baseDegree n d) + controlledShift T := by ac_rfl
      _ = _ := by rw [tsub_add_cancel_of_le hale, tsub_add_cancel_of_le hwle]
  have hv : (scheduleReductionExponent (d := d) T e).degree = d := by
    simp only [scheduleReductionExponent, scheduleSeedExponent, map_add,
      controlledShift_degree, ha]
    omega
  refine ⟨hw, hv, ?_, hbal, ?_⟩
  · intro i hi
    have hiz := (Finset.mem_filter.mp hi).2
    have hiT := (Finset.mem_filter.mp hi).1
    simp [scheduleReductionExponent, controlledShift_apply, hiT] at hiz
  · have h := congrArg Finsupp.degree hbal
    simp only [map_add, controlledShift_degree, hv] at h
    rw [show (scheduleSeedExponent (d := d) T e).degree = baseDegree n d from hw] at h
    have he' : e.degree + (n + 2) = (m + 1) * d := by omega
    omega

variable {R : Type*} [CommRing R]

def scheduleSeed (T : Finset (Fin (n + 2))) (hT : T.Nonempty)
    (hd : 2 ≤ d) (hcard : T.card ≤ d) (m : Nat) (hm : n + 1 ≤ m)
    (e : degreeMonomials (Fin (n + 2))
      (((m + 1 : Nat) : Int) * d - (n + 2 : Nat))) :
    coefficientSpace R (Fin (n + 2)) (baseDegree n d : Int) :=
  homogeneousMonomial R _ _ ⟨scheduleSeedExponent (d := d) T e.val, by
    rw [weight_one_int, (scheduleExponents_spec T hT hd hcard m hm e.val
      (by simpa only [weight_one_int] using e.property)).1]⟩

/-- Each selected monomial factorization is admissible for the controlled matrix. -/
theorem scheduleSeed_spec (T : Finset (Fin (n + 2))) (hT : T.Nonempty)
    (hd : 2 ≤ d) (hcard : T.card ≤ d) (m : Nat) (hm : n + 1 ≤ m)
    (e : degreeMonomials (Fin (n + 2))
      (((m + 1 : Nat) : Int) * d - (n + 2 : Nat))) :
    (scheduleSeed (R := R) T hT hd hcard m hm e).val ∈
        domain R n d T (scheduleReductionExponent (d := d) T e.val) ∧
      monomial e.val (1 : R) * monomial (controlledShift T) 1 =
        monomial (scheduleRemainingExponent (d := d) T e.val +
          scheduleReductionExponent (d := d) T e.val) 1 *
            (scheduleSeed (R := R) T hT hd hcard m hm e).val := by
  have hexp := scheduleExponents_spec T hT hd hcard m hm e.val
    (by simpa only [weight_one_int] using e.property)
  constructor
  · refine ⟨(scheduleSeed T hT hd hcard m hm e).property, ?_⟩
    have hmissing : missing T (scheduleReductionExponent (d := d) T e.val) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hz := (Finset.mem_filter.mp hi).2
      have hiT := (Finset.mem_filter.mp hi).1
      simp [scheduleReductionExponent, controlledShift_apply, hiT] at hz
    refine ⟨(scheduleSeed T hT hd hcard m hm e).val, ?_⟩
    simp [hmissing, controlledShift]
  · change monomial e.val (1 : R) * monomial (controlledShift T) 1 =
      monomial (scheduleRemainingExponent (d := d) T e.val +
        scheduleReductionExponent (d := d) T e.val) 1 *
          monomial (scheduleSeedExponent (d := d) T e.val) 1
    simp only [monomial_mul_monomial, mul_one, hexp.2.2.2.1]

def scheduleMonomialOutput (T : Finset (Fin (n + 2))) (hT : T.Nonempty)
    (hd : 2 ≤ d) (hcard : T.card ≤ d)
    (s : PolynomialSplittingMaps R (n + 1) (controlledGeneratorDegree d T)
      ((baseDegree n d + d - T.card : Nat) : Int))
    (m : Nat) (hm : n + 1 ≤ m)
    (e : degreeMonomials (Fin (n + 2))
      (((m + 1 : Nat) : Int) * d - (n + 2 : Nat))) :
    coefficientSpace R (Fin (n + 2)) (baseDegree n d : Int) :=
  homogeneousSynthesis R (n + 1) (baseDegree n d)
    ((controlledCoefficientMatrix T (scheduleReductionExponent (d := d) T e.val)
      (scheduleExponents_spec T hT hd hcard m hm e.val
        (by simpa only [weight_one_int] using e.property)).2.1
      (exact_degree_balance n d hd T) s
      (fun i => (scheduleRemainingExponent (d := d) T e.val i : R))).mulVec
        ((homogeneousCoefficientCoordinates R (n + 1) (baseDegree n d)).symm
          (scheduleSeed T hT hd hcard m hm e)))

/-- Divide the matrix output by the displayed coordinate product. -/
def scheduleMonomialLower (T : Finset (Fin (n + 2))) (hT : T.Nonempty)
    (hd : 2 ≤ d) (hcard : T.card ≤ d)
    (s : PolynomialSplittingMaps R (n + 1) (controlledGeneratorDegree d T)
      ((baseDegree n d + d - T.card : Nat) : Int))
    (m : Nat) (hm : n + 1 ≤ m)
    (e : degreeMonomials (Fin (n + 2))
      (((m + 1 : Nat) : Int) * d - (n + 2 : Nat))) :
    complementNumeratorSpace R n d m :=
  ⟨divMonomial (monomial (scheduleRemainingExponent (d := d) T e.val) 1 *
    (scheduleMonomialOutput T hT hd hcard s m hm e).val) (controlledShift T), by
    have hexp := scheduleExponents_spec T hT hd hcard m hm e.val
      (by simpa only [weight_one_int] using e.property)
    have hh := (recursive_monomial_homogeneous (R := R)
      (scheduleRemainingExponent (d := d) T e.val)).mul
        (scheduleMonomialOutput T hT hd hcard s m hm e).property
    intro b hb
    have he := hh (show (monomial (scheduleRemainingExponent (d := d) T e.val) (1 : R) *
      (scheduleMonomialOutput T hT hd hcard s m hm e).val).coeff
        (controlledShift T + b) ≠ 0 from hb)
    rw [map_add, weight_one_int, controlledShift_degree] at he
    have hbal : ((scheduleRemainingExponent (d := d) T e.val).degree : Int) + d +
        baseDegree n d + (n + 2 : Nat) = ((m + 1 : Nat) : Int) * d + T.card := by
      exact_mod_cast hexp.2.2.2.2
    change Finsupp.weight (1 : Fin (n + 2) → Int) b =
      (m : Int) * d - (n + 2 : Nat)
    push_cast at hbal ⊢
    nlinarith⟩

/-- Sum the ordered monomial results, retaining the complete numerator. -/
def projectiveLower (T : Finset (Fin (n + 2))) (hT : T.Nonempty)
    (hd : 2 ≤ d) (hcard : T.card ≤ d)
    (s : PolynomialSplittingMaps R (n + 1) (controlledGeneratorDegree d T)
      ((baseDegree n d + d - T.card : Nat) : Int))
    (m : Nat) (hm : n + 1 ≤ m) (b : complementNumeratorSpace R n d (m + 1)) :
    complementNumeratorSpace R n d m :=
  ∑ i : Fin (homogeneousMonomials (n + 1)
      (((m + 1 : Nat) : Int) * d - (n + 2 : Nat))).length,
    b.val.coeff (homogeneousMonomialIndex (n + 1)
      (((m + 1 : Nat) : Int) * d - (n + 2 : Nat)) i).val •
        scheduleMonomialLower T hT hd hcard s m hm
          (homogeneousMonomialIndex (n + 1)
            (((m + 1 : Nat) : Int) * d - (n + 2 : Nat)) i)

/-- A transition retains both complete homogeneous numerators. -/
structure ProjectiveTransition (R : Type*) [CommRing R] (n d : Nat) where
  pole : Nat
  source : complementNumeratorSpace R n d (pole + 1)
  target : complementNumeratorSpace R n d pole

/-- Structural recursion on the pole order gives an explicit finite list. -/
def projectiveScheduleWith (T : Finset (Fin (n + 2))) (hT : T.Nonempty)
    (hd : 2 ≤ d) (hcard : T.card ≤ d)
    (s : PolynomialSplittingMaps R (n + 1) (controlledGeneratorDegree d T)
      ((baseDegree n d + d - T.card : Nat) : Int)) :
    (t : Nat) → complementNumeratorSpace R n d t → List (ProjectiveTransition R n d)
  | 0, _ => []
  | m + 1, b => if hm : n + 1 ≤ m then
      let b' := projectiveLower T hT hd hcard s m hm b
      ⟨m, b, b'⟩ :: projectiveScheduleWith T hT hd hcard s m b'
    else []

/-- The final numerator is read by following the complete list of transitions. -/
def projectiveScheduleTerminal (t : Nat) (b : complementNumeratorSpace R n d t) :
    List (ProjectiveTransition R n d) → (m : Nat) × complementNumeratorSpace R n d m
  | [] => ⟨t, b⟩
  | a :: rest => projectiveScheduleTerminal a.pole a.target rest

/-- Adjacent transitions agree on their numerator, and the empty tail is terminal. -/
inductive IsProjectiveSchedule (T : Finset (Fin (n + 2))) (hT : T.Nonempty)
    (hd : 2 ≤ d) (hcard : T.card ≤ d)
    (s : PolynomialSplittingMaps R (n + 1) (controlledGeneratorDegree d T)
      ((baseDegree n d + d - T.card : Nat) : Int)) :
    (t : Nat) → complementNumeratorSpace R n d t → List (ProjectiveTransition R n d) → Prop
  | stop (t) (b) (ht : t ≤ n + 1) : IsProjectiveSchedule T hT hd hcard s t b []
  | step (m) (b) (hm : n + 1 ≤ m) (rest)
      (tail : IsProjectiveSchedule T hT hd hcard s m
        (projectiveLower T hT hd hcard s m hm b) rest) :
      IsProjectiveSchedule T hT hd hcard s (m + 1) b
        (⟨m, b, projectiveLower T hT hd hcard s m hm b⟩ :: rest)

theorem projectiveScheduleWith_chain (T : Finset (Fin (n + 2))) (hT : T.Nonempty)
    (hd : 2 ≤ d) (hcard : T.card ≤ d)
    (s : PolynomialSplittingMaps R (n + 1) (controlledGeneratorDegree d T)
      ((baseDegree n d + d - T.card : Nat) : Int))
    (t : Nat) (b : complementNumeratorSpace R n d t) :
    IsProjectiveSchedule T hT hd hcard s t b (projectiveScheduleWith T hT hd hcard s t b) := by
  induction t with
  | zero => exact .stop 0 b (by omega)
  | succ m ih =>
    simp only [projectiveScheduleWith]
    split_ifs with hm
    · exact .step m b hm _ (ih _)
    · exact .stop (m + 1) b (by omega)

theorem projectiveScheduleWith_length (T : Finset (Fin (n + 2))) (hT : T.Nonempty)
    (hd : 2 ≤ d) (hcard : T.card ≤ d)
    (s : PolynomialSplittingMaps R (n + 1) (controlledGeneratorDegree d T)
      ((baseDegree n d + d - T.card : Nat) : Int))
    (t : Nat) (b : complementNumeratorSpace R n d t) :
    (projectiveScheduleWith T hT hd hcard s t b).length = t - (n + 1) := by
  induction t with
  | zero => simp [projectiveScheduleWith]
  | succ m ih =>
    simp only [projectiveScheduleWith]
    split_ifs with hm
    · simp only [List.length_cons, ih]
      omega
    · simp only [List.length_nil]
      omega

theorem IsProjectiveSchedule_terminal (T : Finset (Fin (n + 2))) (hT : T.Nonempty)
    (hd : 2 ≤ d) (hcard : T.card ≤ d)
    (s : PolynomialSplittingMaps R (n + 1) (controlledGeneratorDegree d T)
      ((baseDegree n d + d - T.card : Nat) : Int))
    {t : Nat} {b : complementNumeratorSpace R n d t} {moves}
    (h : IsProjectiveSchedule T hT hd hcard s t b moves) :
    (projectiveScheduleTerminal t b moves).1 ≤ n + 1 := by
  induction h with
  | stop t b ht => exact ht
  | step m b hm rest tail ih => exact ih

def ProjectiveTransitionAdmissible (T : Finset (Fin (n + 2))) (hT : T.Nonempty)
    (hd : 2 ≤ d) (hcard : T.card ≤ d)
    (s : PolynomialSplittingMaps R (n + 1) (controlledGeneratorDegree d T)
      ((baseDegree n d + d - T.card : Nat) : Int)) (a : ProjectiveTransition R n d) : Prop :=
  a.pole < a.pole + 1 ∧ ∃ hm : n + 1 ≤ a.pole,
    a.target = projectiveLower T hT hd hcard s a.pole hm a.source ∧
      ∀ e : degreeMonomials (Fin (n + 2))
          (((a.pole + 1 : Nat) : Int) * d - (n + 2 : Nat)),
        ProjectiveExponentConditions T d a.pole e.val ∧
          (scheduleSeed (R := R) T hT hd hcard a.pole hm e).val ∈
            domain R n d T (scheduleReductionExponent (d := d) T e.val) ∧
          monomial e.val (1 : R) * monomial (controlledShift T) 1 =
            monomial (scheduleRemainingExponent (d := d) T e.val +
              scheduleReductionExponent (d := d) T e.val) 1 *
                (scheduleSeed (R := R) T hT hd hcard a.pole hm e).val

theorem IsProjectiveSchedule_admissible (T : Finset (Fin (n + 2))) (hT : T.Nonempty)
    (hd : 2 ≤ d) (hcard : T.card ≤ d)
    (s : PolynomialSplittingMaps R (n + 1) (controlledGeneratorDegree d T)
      ((baseDegree n d + d - T.card : Nat) : Int))
    {t : Nat} {b : complementNumeratorSpace R n d t} {moves}
    (h : IsProjectiveSchedule T hT hd hcard s t b moves) :
    ∀ a ∈ moves, ProjectiveTransitionAdmissible T hT hd hcard s a := by
  induction h with
  | stop t b ht => simp
  | step m b hm rest tail ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · refine ⟨by omega, hm, rfl, ?_⟩
      intro e
      exact ⟨scheduleExponents_spec T hT hd hcard m hm e.val
        (by simpa only [weight_one_int] using e.property),
          scheduleSeed_spec T hT hd hcard m hm e⟩
    · exact ih a ha

structure ProjectiveScheduleSpec (T : Finset (Fin (n + 2))) (hT : T.Nonempty)
    (hd : 2 ≤ d) (hcard : T.card ≤ d)
    (s : PolynomialSplittingMaps R (n + 1) (controlledGeneratorDegree d T)
      ((baseDegree n d + d - T.card : Nat) : Int))
    (t : Nat) (b : complementNumeratorSpace R n d t)
    (moves : List (ProjectiveTransition R n d)) : Prop where
  connected : IsProjectiveSchedule T hT hd hcard s t b moves
  length_eq : moves.length = t - (n + 1)
  admissible : ∀ a ∈ moves, ProjectiveTransitionAdmissible T hT hd hcard s a
  terminal_pole : (projectiveScheduleTerminal t b moves).1 ≤ n + 1
  monomial_factorization : ∀ a ∈ moves, ∃ hm : n + 1 ≤ a.pole,
    ∀ e : degreeMonomials (Fin (n + 2))
        (((a.pole + 1 : Nat) : Int) * d - (n + 2 : Nat)),
      (scheduleMonomialLower T hT hd hcard s a.pole hm e).val *
          monomial (controlledShift T) 1 =
        monomial (scheduleRemainingExponent (d := d) T e.val) 1 *
          (scheduleMonomialOutput T hT hd hcard s a.pole hm e).val

variable (C : CoefficientInput)

theorem scheduleMonomialOutput_truncate
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k))
    (T : Finset (Fin (n + 2))) (hT : T.Nonempty) (hd : 2 ≤ d) (hcard : T.card ≤ d)
    (j m : Nat) (hm : n + 1 ≤ m)
    (e : degreeMonomials (Fin (n + 2))
      (((m + 1 : Nat) : Int) * d - (n + 2 : Nat))) :
    (scheduleMonomialOutput T hT hd hcard
      (computedFiniteProjectiveSplittings C (controlledGenerator f T)
        (controlledGeneratorDegree d T) (baseDegree n d + d - T.card : Nat) j) m hm e).val =
      map (WittVector.truncate j)
        (scheduleMonomialOutput T hT hd hcard
          (computedProjectiveSplittings C (controlledGenerator f T)
            (controlledGeneratorDegree d T) (baseDegree n d + d - T.card : Nat)) m hm e).val := by
  have hcoords :
      (homogeneousCoefficientCoordinates (A C j) (n + 1) (baseDegree n d)).symm
          (scheduleSeed T hT hd hcard m hm e) =
        fun i => WittVector.truncate j
          ((homogeneousCoefficientCoordinates (WittVector C.p C.k) (n + 1)
            (baseDegree n d)).symm (scheduleSeed T hT hd hcard m hm e) i) := by
    funext i
    change (monomial (scheduleSeedExponent (d := d) T e.val) (1 : A C j)).coeff _ =
      WittVector.truncate j ((monomial (scheduleSeedExponent (d := d) T e.val)
        (1 : WittVector C.p C.k)).coeff _)
    rw [← coeff_map]
    simp only [MvPolynomial.map_monomial, map_one]
  unfold scheduleMonomialOutput
  rw [hcoords]
  exact finiteProjectiveReductionMap_apply C f T _ _ _ _ j _

/-- The finite output is divisible by the coordinate product before division. -/
theorem scheduleMonomialLower_spec
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k))
    (hf : f.IsHomogeneous d)
    (T : Finset (Fin (n + 2))) (hT : T.Nonempty) (hd : 2 ≤ d) (hcard : T.card ≤ d)
    (hcheck : controlledRankCheck C f T d = true)
    (j m : Nat) (hm : n + 1 ≤ m)
    (e : degreeMonomials (Fin (n + 2))
      (((m + 1 : Nat) : Int) * d - (n + 2 : Nat))) :
    let s := computedFiniteProjectiveSplittings C (controlledGenerator f T)
      (controlledGeneratorDegree d T) (baseDegree n d + d - T.card : Nat) j
    (scheduleMonomialLower T hT hd hcard s m hm e).val * monomial (controlledShift T) 1 =
      monomial (scheduleRemainingExponent (d := d) T e.val) 1 *
        (scheduleMonomialOutput T hT hd hcard s m hm e).val := by
  dsimp only
  have hexp := scheduleExponents_spec T hT hd hcard m hm e.val
    (by simpa only [weight_one_int] using e.property)
  let g : Numerators (WittVector C.p C.k) n d T
      (scheduleReductionExponent (d := d) T e.val) :=
    ⟨(scheduleSeed T hT hd hcard m hm e).val,
      (scheduleSeed_spec T hT hd hcard m hm e).1⟩
  obtain ⟨b', hval, _⟩ := (finiteProjectiveReductionMap_spec C (WittVector C.p C.k)
    f hf (by omega) T hcheck (scheduleReductionExponent (d := d) T e.val) hexp.2.1
    (exact_degree_balance n d hd T) (scheduleRemainingExponent (d := d) T e.val)
    hexp.2.2.1 m j hexp.2.2.2.2 g (homogeneousMonomial (WittVector C.p C.k) _ _ e)
    (scheduleSeed_spec T hT hd hcard m hm e).2).2.2
  change b'.val * monomial (controlledShift T) 1 =
    monomial (scheduleRemainingExponent (d := d) T e.val) 1 *
      (scheduleMonomialOutput T hT hd hcard
        (computedProjectiveSplittings C (controlledGenerator f T)
          (controlledGeneratorDegree d T) (baseDegree n d + d - T.card : Nat)) m hm e).val at hval
  have hfinite : map (WittVector.truncate j) b'.val * monomial (controlledShift T) 1 =
      monomial (scheduleRemainingExponent (d := d) T e.val) 1 *
        (scheduleMonomialOutput T hT hd hcard
          (computedFiniteProjectiveSplittings C (controlledGenerator f T)
            (controlledGeneratorDegree d T) (baseDegree n d + d - T.card : Nat) j) m hm e).val := by
    rw [scheduleMonomialOutput_truncate]
    simpa only [map_mul, MvPolynomial.map_monomial, map_one] using
      congrArg (map (WittVector.truncate j)) hval
  change divMonomial _ (controlledShift T) * monomial (controlledShift T) 1 = _
  rw [← hfinite, divMonomial_mul_monomial]

/-- The finite schedule uses the computed matrices modulo `p^j` at every step. -/
def projectiveSchedule
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k))
    (T : Finset (Fin (n + 2))) (hT : T.Nonempty) (hd : 2 ≤ d) (hcard : T.card ≤ d)
    (j t : Nat) (b : complementNumeratorSpace (A C j) n d t) :
    List (ProjectiveTransition (A C j) n d) :=
  projectiveScheduleWith T hT hd hcard
    (computedFiniteProjectiveSplittings C (controlledGenerator f T)
      (controlledGeneratorDegree d T) (baseDegree n d + d - T.card : Nat) j) t b

/-- Every move is admissible, the pole strictly decreases, and the last pole is bounded. -/
theorem projectiveSchedule_spec
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k))
    (hf : f.IsHomogeneous d)
    (T : Finset (Fin (n + 2))) (hT : T.Nonempty) (hd : 2 ≤ d) (hcard : T.card ≤ d)
    (hcheck : controlledRankCheck C f T d = true)
    (j t : Nat) (b : complementNumeratorSpace (A C j) n d t) :
    f.IsHomogeneous d ∧ IsControlledSmooth (map WittVector.constantCoeff f) T ∧
      (∀ a : coefficientSpace C.k (Fin (n + 2))
          ((baseDegree n d + d - T.card : Nat) : Int),
        a.val ∈ Ideal.span (Set.range fun i => map WittVector.constantCoeff
          (controlledGenerator f T i))) ∧
      ProjectiveScheduleSpec T hT hd hcard
        (computedFiniteProjectiveSplittings C (controlledGenerator f T)
          (controlledGeneratorDegree d T) (baseDegree n d + d - T.card : Nat) j)
        t b (projectiveSchedule C f T hT hd hcard j t b) := by
  refine ⟨hf, controlledRankCheck_smooth C f hf T hcheck, ?_, ?_⟩
  · exact controlledSeed_residue_mem C f hf T hcheck
  · have h := projectiveScheduleWith_chain T hT hd hcard
      (computedFiniteProjectiveSplittings C (controlledGenerator f T)
        (controlledGeneratorDegree d T) (baseDegree n d + d - T.card : Nat) j) t b
    refine ⟨h, projectiveScheduleWith_length T hT hd hcard _ t b,
      IsProjectiveSchedule_admissible T hT hd hcard _ h,
        IsProjectiveSchedule_terminal T hT hd hcard _ h, ?_⟩
    intro a ha
    obtain ⟨_, hm, _⟩ := IsProjectiveSchedule_admissible T hT hd hcard _ h a ha
    exact ⟨hm, fun e => scheduleMonomialLower_spec C f hf T hT hd hcard hcheck
      j a.pole hm e⟩

/-- Enlarge the empty coordinate set so that the last lowering has a seed. -/
def scheduleCoordinates (T : Finset (Fin (n + 2))) : Finset (Fin (n + 2)) :=
  if T = ∅ then {0} else T

theorem scheduleCoordinates_nonempty (T : Finset (Fin (n + 2))) :
    (scheduleCoordinates T).Nonempty := by
  unfold scheduleCoordinates
  split_ifs with h
  · exact Finset.singleton_nonempty _
  · exact Finset.nonempty_iff_ne_empty.mpr h

theorem scheduleCoordinates_card (T : Finset (Fin (n + 2)))
    (hd : 2 ≤ d) (hcard : T.card ≤ d) : (scheduleCoordinates T).card ≤ d := by
  unfold scheduleCoordinates
  split_ifs
  · simpa using (show 1 ≤ d by omega)
  · exact hcard

theorem scheduleCoordinates_smooth {K : Type*} [Field K]
    (f : MvPolynomial (Fin (n + 2)) K) (T : Finset (Fin (n + 2)))
    (hT : IsControlledSmooth f T) : IsControlledSmooth f (scheduleCoordinates T) := by
  have hsub : T ⊆ scheduleCoordinates T := by
    unfold scheduleCoordinates
    split_ifs with h
    · simp [h]
    · exact Finset.Subset.refl _
  have hideal : Ideal.span (Set.range (controlledGenerator f T)) ≤
      Ideal.span (Set.range (controlledGenerator f (scheduleCoordinates T))) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi := Ideal.subset_span (Set.mem_range_self (f :=
      controlledGenerator f (scheduleCoordinates T)) i)
    by_cases hiT : i ∈ T
    · have heq : controlledGenerator f T i = controlledGenerator f (scheduleCoordinates T) i := by
        simp only [controlledGenerator, ite_eq_left hiT, ite_eq_left (hsub hiT)]
      rw [heq]
      exact hi
    · by_cases hiU : i ∈ scheduleCoordinates T
      · have heq : controlledGenerator f T i =
            X i * controlledGenerator f (scheduleCoordinates T) i := by
          simp only [controlledGenerator, ite_eq_right hiT, ite_eq_left hiU]
        rw [heq]
        exact Ideal.mul_mem_left _ (X i) hi
      · have heq : controlledGenerator f T i = controlledGenerator f (scheduleCoordinates T) i := by
          simp only [controlledGenerator, ite_eq_right hiT, ite_eq_right hiU]
        rw [heq]
        exact hi
  intro i
  obtain ⟨e, he⟩ := hT i
  exact ⟨e, hideal he⟩

/-- Reindex the specified lift using the existing `n + 1` ambient dimension. -/
def projectiveScheduleEquation (I : ProjectiveInput C) :
    MvPolynomial (Fin (I.N - 1 + 2)) (WittVector C.p C.k) :=
  rename (Fin.cast (by have h := I.dimension_pos; omega)) (projectiveLift I)

theorem projectiveScheduleEquation_residue (I : ProjectiveInput C) :
    map WittVector.constantCoeff (projectiveScheduleEquation C I) =
      rename (Fin.cast (by have h := I.dimension_pos; omega)) I.equation := by
  simp only [projectiveScheduleEquation, map_rename, projectiveLift_residue]

theorem projectiveScheduleEquation_homogeneous (I : ProjectiveInput C) :
    (projectiveScheduleEquation C I).IsHomogeneous I.d :=
  (projectiveLift_homogeneous I).2.rename_isHomogeneous

/-- A passing check certifies the complete schedule at every precision. -/
theorem projectiveSchedule_total (I : ProjectiveInput C)
    (T : Finset (Fin (I.N - 1 + 2))) (hcard : T.card ≤ I.d)
    (hcheck : controlledRankCheck C (projectiveScheduleEquation C I) (scheduleCoordinates T) I.d = true)
    (j t : Nat) (b : complementNumeratorSpace (A C j) (I.N - 1) I.d t) :
    let U := scheduleCoordinates T
    let hU := scheduleCoordinates_nonempty T
    let hUd := scheduleCoordinates_card T I.degree_ge_two hcard
    let s := computedFiniteProjectiveSplittings C
      (controlledGenerator (projectiveScheduleEquation C I) U)
      (controlledGeneratorDegree I.d U)
      (baseDegree (I.N - 1) I.d + I.d - U.card : Nat) j
    let moves := projectiveSchedule C (projectiveScheduleEquation C I) U hU
      I.degree_ge_two hUd j t b
    IsControlledSmooth (map WittVector.constantCoeff (projectiveScheduleEquation C I)) U ∧
      ProjectiveScheduleSpec U hU I.degree_ge_two hUd s t b moves ∧
      moves.length = t - I.N ∧ (projectiveScheduleTerminal t b moves).1 ≤ I.N := by
  dsimp only
  have h := projectiveSchedule_spec C (projectiveScheduleEquation C I)
    (projectiveScheduleEquation_homogeneous C I) (scheduleCoordinates T)
    (scheduleCoordinates_nonempty T) I.degree_ge_two
    (scheduleCoordinates_card T I.degree_ge_two hcard)
    hcheck j t b
  have hN : I.N - 1 + 1 = I.N := by have h := I.dimension_pos; omega
  exact ⟨h.2.1, h.2.2.2, by simpa only [hN] using h.2.2.2.length_eq,
    by simpa only [hN] using h.2.2.2.terminal_pole⟩

end Projective.VerifiedAlgorithm
