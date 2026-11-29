import PoleReduction.DifferentialForms.CommonResidue.RecordedForms

/-!
# Descent on an adapted cover

Local mixed-denominator reduction is applied to each whole incoming cochain.
Its signed primitive leaves a logarithmic component and a closed next defect.
The final function is logarithmic by terminal regularity.
-/

noncomputable section
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Projective.CommonResidue
open FiniteOrderedCech DecreasingDenominatorRecords
universe u v w
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
  {ι : Type v} [LinearOrder ι]

namespace RecordedForm
variable (C : AdaptedCover.{u, v, w} R K ι) (hC : C.IsAdapted)
  [CharZero K] (hred : C.MixedDenominatorReduction)

include hC hred in
/-- Local reduction retains the incoming denominators in the residue. -/
theorem exists_reduction {σ : NonemptySet ι} {c : R} {m depth q : ℕ}
    (hc : algebraMap R K c ≠ 0) (x : RecordedForm C σ c m depth (q + 1))
    (hx : C.d σ (q + 1) x.value ∈ C.log σ (q + 2)) :
    ∃ gamma : ∀ j : x.Index, Fin (x.current j - 1) → C.Int σ q,
    ∃ hgamma : x.correctionPoleBounds gamma, ∃ z : x.Index → C.Div σ q,
    ∃ hlog : x.value - C.d σ q (x.correction gamma hgamma).value ∈ C.log σ (q + 1),
      C.res σ q ⟨_, hlog⟩ =
        (∑ j, (algebraMap R K (x.records j).denominator)⁻¹ • C.divToK σ q (z j)) ∧
      (C.missesDivisor σ → (x.correction gamma hgamma).value = 0) := by
  by_cases hm : C.missesDivisor σ
  · let gamma : ∀ j : x.Index, Fin (x.current j - 1) → C.Int σ q := fun _ _ => 0
    have hg : x.correctionPoleBounds gamma := fun _ _ => Submodule.zero_mem _
    have hz : (x.correction gamma hg).value = 0 := by
      simp [RecordedForm.value_correction, gamma]
    refine ⟨gamma, hg, fun _ => 0,
      hC.log_of_missesDivisor σ hm _ _, ?_, fun _ => hz⟩
    simp [hC.res_of_missesDivisor σ hm]
  · obtain ⟨gamma, z, hg, hl, hr⟩ := hred σ q
      (fun j => (x.records j).denominator)
      (fun j => (x.records j).denominator_ne_zero (by rw [x.originalScalar_eq]; exact hc))
      x.current x.numerator x.numerator_mem hx
    refine ⟨gamma, hg, z, ?_, ?_⟩
    · rw [RecordedForm.value_correction]
      exact hl
    · constructor
      · refine Eq.trans ?_ hr
        apply congrArg (C.res σ q)
        apply Subtype.ext
        change x.value - C.d σ q (x.correction gamma hg).value = _
        rw [RecordedForm.value_correction]
        rfl
      · exact fun hm' => (hm hm').elim

end RecordedForm

namespace AdaptedCover
variable (C : AdaptedCover.{u, v, w} R K ι) (hC : C.IsAdapted)

/-- Integral residue numerators and their incoming records at one bidegree. -/
structure ResidueWitness (c : R) (m a q : ℕ) (rho : C.GenCochain a (q + 1)) where
  incoming : RecordedCochain C c m a a (q + 1)
  logarithmic : rho ∈ C.genLog a (q + 1)
  numerator : ∀ I, (incoming I).Index → C.Div I.val q
  residue_eq : ∀ I, C.res I.val q ⟨rho I, logarithmic I⟩ =
    ∑ j, (algebraMap R K ((incoming I).records j).denominator)⁻¹ •
      C.divToK I.val q (numerator I j)

/-- Every positive exterior degree retains records of length equal to its Cech degree. -/
def ResidueWitnesses (c : R) (m a q : ℕ) : C.GenTotal a q → Prop :=
  match q with
  | 0 => fun rho => rho ∈ C.genLog a 0
  | q + 1 => fun rho => Nonempty (C.ResidueWitness c m a q rho.1) ∧
      ResidueWitnesses c m (a + 1) q rho.2

/-- Logarithmic membership of every actual component of the finite total diagonal. -/
def TotalLogarithmic (a q : Nat) :
    C.GenTotal a q → Prop :=
  match q with
  | 0 => fun rho => rho ∈ C.genLog a 0
  | q + 1 => fun rho =>
      rho.1 ∈ C.genLog a (q + 1) ∧
        TotalLogarithmic (a + 1) q rho.2

/-- The component of smallest Cech degree on a total diagonal. -/
def genFirst (a q : ℕ) : C.GenTotal a q → C.GenCochain a q :=
  match q with
  | 0 => id
  | _ + 1 => Prod.fst

/-- The local primitive vanishes on an intersection missing the divisor. -/
def HeadUnchanged (a q : ℕ) (x : C.GenCochain a q)
    (rho : C.GenTotal a q) (tau : C.GenPrimitive a q) : Prop :=
  match q with
  | 0 => True
  | q + 1 => ∀ I, C.missesDivisor I.val →
      rho.1 I = x I ∧ C.genFirst a q tau I = 0

@[simp]
theorem genFirst_primitiveCons (a q : ℕ) (x : C.GenCochain a q)
    (y : C.GenPrimitive (a + 1) q) :
    C.genFirst a q (C.genPrimitiveCons a q x y) = x := by
  cases q <;> rfl

/-- The next actual defect when subtracting `T((-1)^a beta)`. -/
def nextDefect (a q : Nat) (beta : C.GenCochain a q) :
    C.GenCochain (a + 1) q :=
  (-1 : K) ^ (a + 1) • C.genDelta a q beta

include hC in
/-- A defect formed by alternating restriction is automatically delta-closed. -/
theorem nextDefect_delta (a q : Nat)
    (beta : C.GenCochain a q) :
    C.genDelta (a + 1) q
      (C.nextDefect a q beta) = 0 := by
  simp [nextDefect, genDelta_sq C hC]

include hC in
/-- The derivative of the next total defect is the signed restriction of the
logarithmic remainder, provided the incoming defect is delta-closed. -/
theorem nextDefect_derivative (a q : Nat)
    (alpha : C.GenCochain a (q + 1))
    (beta : C.GenCochain a q)
    (halpha : C.genDelta a (q + 1) alpha = 0) :
    C.genDerivative (a + 1) q
        (C.nextDefect a q beta) =
      (-1 : K) ^ a • C.genDelta a (q + 1)
        (alpha - C.genDerivative a q beta) := by
  simp [nextDefect, genDerivative_delta C hC, halpha,
    pow_succ]

include hC in
/-- Logarithmicity is proved for the derivative of the complete next defect. -/
theorem nextDefect_derivative_logarithmic (a q : Nat)
    (alpha : C.GenCochain a (q + 1))
    (beta : C.GenCochain a q)
    (halpha : C.genDelta a (q + 1) alpha = 0)
    (hlog : alpha - C.genDerivative a q beta ∈
      C.genLog a (q + 1)) :
    C.genDerivative (a + 1) q
        (C.nextDefect a q beta) ∈
      C.genLog (a + 1) (q + 1) := by
  rw [nextDefect_derivative C hC a q alpha beta halpha]
  exact Submodule.smul_mem _ _
    (genDelta_log C hC a (q + 1) _ hlog)

variable [CharZero K] (hred : C.MixedDenominatorReduction) (hterm : C.TerminalRegularity)

omit [CharZero K] in
private theorem sign_mul_self (a : Nat) : (-1 : K) ^ a * (-1 : K) ^ a = 1 := by
  rw [← pow_add, (Even.add_self a).neg_one_pow]

include hC hred hterm

/-- Actual descending local integrations construct a logarithmic diagonal and
an explicit total primitive. Every residue uses incoming histories whose
length equals the actual Cech degree, and the terminal function is regular. -/
theorem recordedDescent_exists (c : R) (m : Nat)
    (hc : algebraMap R K c ≠ 0) (_hm : 1 ≤ m) (a q : Nat)
    (x : RecordedCochain C c m a a q)
    (hdelta : C.genDelta a q (x.value) = 0)
    (hd : C.genDerivative a q (x.value) ∈
      C.genLog a (q + 1)) :
    ∃ rho : C.GenTotal a q,
      ∃ tau : C.GenPrimitive a q,
        C.TotalLogarithmic a q rho ∧
        C.ResidueWitnesses c m a q rho ∧
        rho = C.genHead a q (x.value) -
          C.genPrimitiveDifferential a q tau ∧
        C.HeadUnchanged a q x.value rho tau := by
  induction q generalizing a with
  | zero =>
      refine ⟨x.value, PUnit.unit, ?_, ?_, ?_, trivial⟩
      · intro I
        exact hterm I.val ((x I).value) (hd I)
      · intro I
        exact hterm I.val ((x I).value) (hd I)
      · change x.value = x.value - (0 : C.GenCochain a 0)
        exact (sub_zero (x.value)).symm
  | succ q ih =>
      have hex (I : Index ι a) :=
        RecordedForm.exists_reduction C hC hred hc (x I) (hd I)
      let gamma (I : Index ι a) := Classical.choose (hex I)
      have hgamma (I : Index ι a) :=
        Classical.choose (Classical.choose_spec (hex I))
      have hw (I : Index ι a) :=
        Classical.choose_spec (Classical.choose_spec (hex I))
      let w (I : Index ι a) := Classical.choose (hw I)
      have hlogWitness (I : Index ι a) := Classical.choose_spec (hw I)
      let hlog (I : Index ι a) := Classical.choose (hlogWitness I)
      have hres (I : Index ι a) := (Classical.choose_spec (hlogWitness I)).1
      have hmiss (I : Index ι a) := (Classical.choose_spec (hlogWitness I)).2
      let beta' : RecordedCochain C c m (a + 1) a q :=
        fun I => (x I).correction (gamma I) (hgamma I)
      let next : RecordedCochain C c m (a + 1) (a + 1) q :=
        (beta'.delta hC).sign (a + 1)
      have hnext : next.value =
          C.nextDefect a q (beta'.value) := by
        simp [next, nextDefect]
      have hnextdelta : C.genDelta (a + 1) q (next.value) = 0 := by
        rw [hnext]
        exact nextDefect_delta C hC a q (beta'.value)
      have hrholog : x.value -
          C.genDerivative a q (beta'.value) ∈
            C.genLog a (q + 1) := by
        intro I
        exact hlog I
      have hnextd : C.genDerivative (a + 1) q
          (next.value) ∈ C.genLog (a + 1) (q + 1) := by
        rw [hnext]
        exact nextDefect_derivative_logarithmic
          C hC a q (x.value) (beta'.value) hdelta hrholog
      obtain ⟨tail, tauTail, htailLog, htailRes, htailEq, _⟩ :=
        ih (a + 1) next hnextdelta hnextd
      let headResidue : C.ResidueWitness c m a q
          (x.value - C.genDerivative a q (beta'.value)) :=
        { incoming := x
          logarithmic := hrholog
          numerator := w
          residue_eq := hres }
      refine ⟨(x.value - C.genDerivative a q
          (beta'.value), tail),
        C.genPrimitiveCons a q ((-1 : K) ^ a • beta'.value) tauTail,
        ⟨hrholog, htailLog⟩, ⟨⟨headResidue⟩, htailRes⟩, ?_, ?_⟩
      · simp only [genHead, genPrimitiveDifferential, genPrimitiveCons,
          CechTotal.primitiveDifferential_cons, CechTotal.head_succ]
        apply Prod.ext
        · change x.value - C.genDerivative a q
              (beta'.value) = x.value - (-1 : K) ^ a •
                C.genDerivative a q
                  ((-1 : K) ^ a • beta'.value)
          rw [map_smul, smul_smul, sign_mul_self, one_smul]
        · change tail = 0 - (C.genHead (a + 1) q
              (C.genDelta a q ((-1 : K) ^ a • beta'.value)) +
            C.genPrimitiveDifferential (a + 1) q tauTail)
          rw [zero_sub, htailEq, hnext]
          simp [nextDefect, pow_succ, sub_eq_add_neg, neg_add_rev, add_comm]
      · intro I hI
        have hb : beta'.value I = 0 := hmiss I hI
        constructor
        · change x.value I - C.d I.val q (beta'.value I) = x.value I
          rw [hb, map_zero, sub_zero]
        · rw [genFirst_primitiveCons]
          change (-1 : K)^a • beta'.value I = 0
          rw [hb, smul_zero]

/-- A closed initial actual cochain acquires a logarithmic total cocycle with
the same class, witnessed by an explicit total boundary and retained residues. -/
theorem recordedDescent_cocycle (c : R) (m : Nat)
    (hc : algebraMap R K c ≠ 0) (hm : 1 ≤ m) (a q : Nat)
    (x : RecordedCochain C c m a a q)
    (hdelta : C.genDelta a q (x.value) = 0)
    (hd : C.genDerivative a q (x.value) = 0) :
    ∃ rho : C.GenTotal a q,
      ∃ tau : C.GenPrimitive a q,
        C.TotalLogarithmic a q rho ∧
        C.ResidueWitnesses c m a q rho ∧
        C.genDifferential a q rho = 0 ∧
        rho = C.genHead a q (x.value) -
          C.genPrimitiveDifferential a q tau ∧
        C.HeadUnchanged a q x.value rho tau := by
  have hdlog : C.genDerivative a q (x.value) ∈
      C.genLog a (q + 1) := by
    rw [hd]
    exact Submodule.zero_mem _
  obtain ⟨rho, tau, hlog, hres, heq, hmiss⟩ := recordedDescent_exists
    C hC hred hterm c m hc hm a q x hdelta hdlog
  refine ⟨rho, tau, hlog, hres, ?_, heq, hmiss⟩
  rw [heq, map_sub, CechTotal.differential_primitive K _ C.restrictGen C.d
    hC.restrictGen_comp hC.d_restrict hC.d_d, sub_zero,
    CechTotal.differential_head, hd, hdelta]
  simp only [smul_zero, map_zero]
  rfl

end AdaptedCover
end Projective.CommonResidue
