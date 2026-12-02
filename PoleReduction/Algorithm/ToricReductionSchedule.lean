import PoleReduction.Algorithm.FiniteToricReductionMaps
import PoleReduction.Algorithm.ComputedToricBasis

/-!
# A terminating Laurent reduction schedule

Each high-pole move uses the first ordered monomial decomposition and the
computed degree-N+1 splitting. The full numerator stays in its Newton window,
and its pole falls by one. At low poles, recursive splitting retains every
remainder and the separate ambient coordinate from degree one.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open Projective.Toric Projective.ToricChart
open scoped BigOperators TensorProduct

variable {C : CoefficientInput} (I : ToricInput C)

local notation "W" => WittVector C.p C.k
local notation "K" => FractionRing W

local instance : CharZero K :=
  Projective.wittFractionField_charZero (p := C.p) (k := C.k) _

local instance : Module W (ToricOpenCohomology I) :=
  Module.compHom _ (algebraMap W K)

local instance : IsScalarTower W K (ToricOpenCohomology I) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- Interpret the finite coordinates as actual Laurent cohomology classes. -/
def toricCoordinateClass : (ComputedToricIndex I -> K) →ₗ[K] ToricOpenCohomology I where
  toFun c := ∑ i, c i • laurentPoleClass K (toricTopEquation I)
    (computedToricNumerator I i) (computedToricPole I i)
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum, smul_smul]

def toricRemainderVector (j : Fin I.N)
    (b : supportedNumeratorSpace I W (j.val + 1)) : ComputedToricIndex I -> K :=
  fun i => algebraMap W K (computedToricSplitCoordinates I j b i)

theorem toricRemainderVector_spec (j : Fin I.N)
    (b : supportedNumeratorSpace I W (j.val + 1)) :
    toricCoordinateClass I (toricRemainderVector I j b) =
      toricNumeratorClass I (j.val + 1) (computedToricRemainder I (j.val + 1) b).val.val := by
  classical
  let c := computedToricSplitCoordinates I j b
  change (∑ i, algebraMap W K (c i) • laurentPoleClass K (toricTopEquation I)
    (computedToricNumerator I i) (computedToricPole I i)) = _
  rw [← Finsupp.sum_fintype c (fun i a => algebraMap W K a •
    laurentPoleClass K (toricTopEquation I) (computedToricNumerator I i)
      (computedToricPole I i)) (by simp)]
  have he : c.sum (fun i a => algebraMap W K a • laurentPoleClass K (toricTopEquation I)
      (computedToricNumerator I i) (computedToricPole I i)) =
      c.sum (fun i a => algebraMap W K a • laurentPoleClass K (toricTopEquation I)
        (computedToricNumerator I i) (j.val + 1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    rw [computedToricSplitCoordinates_pole I j b i hi]
  rw [he]
  simp_rw [← laurentPoleClass_smul]
  change (∑ i ∈ c.support, laurentPoleClass K (toricTopEquation I)
    (c i • computedToricNumerator I i) (j.val + 1)) = _
  rw [← laurentPoleClass_sum]
  change laurentPoleClass K (toricTopEquation I)
    (c.sum (fun i a => a • computedToricNumerator I i)) (j.val + 1) = _
  rw [computedToricSplitCoordinates_sum]
  rfl

/-- Logarithmic differentiation leaves the preceding Newton window unchanged. -/
def toricTerminalDerivative (m : Nat) (b : supportedNumeratorSpace I W (m + 1)) :
    supportedNumeratorSpace I W m :=
  ⟨∑ i, logDeriv i (computedToricDivisionCoefficients I (m + 1) b (some i)).val, by
    apply (supportedNumeratorSpace I W m).sum_mem
    intro i _
    have hs : ∀ {N : Nat} {Delta : Set (Fin N -> Real)}
        {f : AddMonoidAlgebra W (Fin N -> Int)}, 0 < N ->
        SupportedIn Delta m f -> ∀ i, SupportedIn Delta m (logDeriv i f) := by
      intro N Delta f hN hf i
      cases N with
      | zero => omega
      | succ n => exact supportedIn_logarithmicDerivative hf i
    exact hs I.dimension_pos
      (computedToricDivisionCoefficients I (m + 1) b (some i)).property i⟩

/-- Structural recursion retains C_m, the equation part, and the derivative part.
At degree one the equation part contributes to the ambient pole-zero class. -/
def toricTerminalCoordinates : (m : Nat) -> (hm : m <= I.N) ->
    supportedNumeratorSpace I W m -> (ComputedToricIndex I -> K)
  | 0, _, b => Pi.single none (algebraMap W K (b.val.coeff 0))
  | m + 1, hm, b =>
      toricRemainderVector I ⟨m, by omega⟩ b +
        if h : m = 0 then
          Pi.single none (algebraMap W K
            ((computedToricDivisionCoefficients I (m + 1) b none).val.coeff 0))
        else
          toricTerminalCoordinates m (by omega)
              (computedToricDivisionCoefficients I (m + 1) b none) +
            (m : K)⁻¹ • toricTerminalCoordinates m (by omega)
              (toricTerminalDerivative I m b)

theorem toricTerminalCoordinates_spec (m : Nat) (hm : m <= I.N)
    (b : supportedNumeratorSpace I W m) :
    toricCoordinateClass I (toricTerminalCoordinates I m hm b) =
      toricNumeratorClass I m b.val := by
  classical
  induction m with
  | zero =>
      have hz : b.val = b.val.coeff 0 • 1 := by
        have hs : ∀ {N : Nat} {Delta : Set (Fin N -> Real)}
            {f : AddMonoidAlgebra W (Fin N -> Int)}, 0 < N ->
            SupportedIn Delta 0 f -> f = f.coeff 0 • 1 := by
          intro N Delta f hN hf
          cases N with
          | zero => omega
          | succ n => simpa [AddMonoidAlgebra.one_def] using supportedIn_zero_is_constant hf
        exact hs I.dimension_pos b.property
      rw [hz, map_smul, toricNumeratorClass_one]
      simp [toricTerminalCoordinates, toricCoordinateClass,
        computedToricPole, computedToricNumerator]
  | succ m ih =>
      rw [toricTerminalCoordinates, map_add, toricRemainderVector_spec]
      by_cases h : m = 0
      · subst m
        rw [dite_eq_left rfl, toricNumeratorClass_degree_one I b,
          toricComplementClass_tmul, one_smul]
        congr 1
        simp [toricCoordinateClass, computedToricPole, computedToricNumerator]
      · rw [dite_eq_right h, map_add, map_smul, ih, ih,
          toricNumeratorClass_higher_degree I (m + 1) (by omega) b,
          toricComplementClass_tmul, one_smul]
        simp only [Nat.add_sub_cancel, toricTerminalDerivative, add_assoc]

theorem toricTerminalCoordinates_pole (m : Nat) (hm : m <= I.N)
    (b : supportedNumeratorSpace I W m) (i : ComputedToricIndex I)
    (hi : m < computedToricPole I i) : toricTerminalCoordinates I m hm b i = 0 := by
  classical
  induction m with
  | zero =>
      cases i with
      | none => simp [computedToricPole] at hi
      | some i => simp [toricTerminalCoordinates]
  | succ m ih =>
      have hr : toricRemainderVector I ⟨m, by omega⟩ b i = 0 := by
        have hn : i ∉ (computedToricSplitCoordinates I ⟨m, by omega⟩ b).support := by
          intro h
          have he := computedToricSplitCoordinates_pole I ⟨m, by omega⟩ b i h
          change computedToricPole I i = m + 1 at he
          omega
        simp [toricRemainderVector, Finsupp.notMem_support_iff.mp hn]
      have hn : i ≠ none := by
        intro h
        subst i
        simp [computedToricPole] at hi
      simp only [toricTerminalCoordinates, Pi.add_apply, hr, zero_add]
      split_ifs with h
      · exact Pi.single_eq_of_ne hn _
      · simp only [Pi.add_apply, Pi.smul_apply, ih (by omega) _ (by omega),
          smul_eq_mul, mul_zero, add_zero]

theorem toricCoordinateClass_coordinates (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (c : ComputedToricIndex I -> K) :
    (computedToricBasis I hcheck hcomp).basis.repr (toricCoordinateClass I c) =
      Finsupp.equivFunOnFinite.symm c := by
  classical
  have he : toricCoordinateClass I c =
      ∑ i, c i • computedToricCohomologyBasis I hcheck hcomp i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [computedToricCohomologyBasis_represents]
  rw [he]
  change (computedToricCohomologyBasis I hcheck hcomp).repr _ = _
  ext i
  exact congrFun ((computedToricCohomologyBasis I hcheck hcomp).repr_sum_self c) i

/-- Read the first decomposition through explicit option and list defaults. -/
def toricMoveFactors (m : Nat) (u : Fin I.N -> Int) :
    (Fin I.N -> Int) × (Fin I.N -> Int) × List (Fin I.N -> Int) :=
  let d := (normalMonomialDecomposition I (m + 1) u).getD (u, [])
  (d.1, d.2.headD 0, d.2.tail)

theorem toricMoveFactors_spec (m : Nat) (hm : I.N <= m)
    (u : ToricWindow I (m + 1)) :
    let d := toricMoveFactors I m u.val
    d.1 ∈ laurentMonomials I I.N ∧ d.2.1 ∈ laurentMonomials I 1 ∧
      (∀ w ∈ d.2.2, w ∈ laurentMonomials I 1) ∧
      d.1 + (d.2.2.sum + d.2.1) = u.val ∧ I.N + d.2.2.length = m := by
  obtain ⟨a, v, L, he, ha, hv, hL, hsum, hlen, _⟩ :=
    normalMonomialDecomposition_progress I (m + 1) (by omega) u.val
      (List.mem_toFinset.mp u.property)
  simpa [toricMoveFactors, he, add_comm L.sum v] using
    (show a ∈ laurentMonomials I I.N ∧ v ∈ laurentMonomials I 1 ∧
      (∀ w ∈ L, w ∈ laurentMonomials I 1) ∧
      a + (v + L.sum) = u.val ∧ I.N + L.length = m from
      ⟨ha, hv, hL, hsum, by omega⟩)

abbrev ToricReductionMatrices (R : Type) :=
  (m : Nat) -> (w v : Fin I.N -> Int) -> v ∈ laurentMonomials I 1 ->
    Matrix (Fin (laurentMonomials I I.N).length)
      (Fin (laurentMonomials I I.N).length) R

variable {R : Type} [CommRing R]

def toricMoveSeed (R : Type) [CommRing R] (m : Nat) (hm : I.N <= m) (u : ToricWindow I (m + 1)) :
    supportedNumeratorSpace I R I.N :=
  ⟨AddMonoidAlgebra.single (toricMoveFactors I m u.val).1 1, by
    intro a ha
    have he := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
    subst a
    exact (laurentMonomials_complete I _ _).mp (toricMoveFactors_spec I m hm u).1⟩

def toricMoveOutputWith (B : ToricReductionMatrices I R)
    (m : Nat) (hm : I.N <= m) (u : ToricWindow I (m + 1)) :
    supportedNumeratorSpace I R I.N :=
  supportedSynthesis I R I.N
    ((B m (toricMoveFactors I m u.val).2.2.sum
      (toricMoveFactors I m u.val).2.1 (toricMoveFactors_spec I m hm u).2.1).mulVec
        ((supportedCoordinates I R I.N).symm (toricMoveSeed I R m hm u)))

def toricMonomialLowerWith (B : ToricReductionMatrices I R)
    (m : Nat) (hm : I.N <= m) (u : ToricWindow I (m + 1)) :
    supportedNumeratorSpace I R m :=
  ⟨AddMonoidAlgebra.single (toricMoveFactors I m u.val).2.2.sum 1 *
    (toricMoveOutputWith I B m hm u).val, by
    have hd := toricMoveFactors_spec I m hm u
    have hs : SupportedIn (newtonPolytope I.equation)
        (toricMoveFactors I m u.val).2.2.length
        (AddMonoidAlgebra.single (toricMoveFactors I m u.val).2.2.sum (1 : R)) := by
      intro a ha
      have he := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
      subst a
      exact (laurentMonomials_complete I _ _).mp
        (laurentMonomials_sum I _ hd.2.2.1)
    have ht := supportedIn_mul
      (f := AddMonoidAlgebra.single (toricMoveFactors I m u.val).2.2.sum (1 : R))
      (g := (toricMoveOutputWith I B m hm u).val) (convex_convexHull Real _) hs
      (toricMoveOutputWith I B m hm u).property
    apply (mem_supportedNumeratorSpace I R m _).mpr
    simpa only [Nat.add_comm _ I.N, hd.2.2.2.2, newtonPolytope] using ht⟩

/-- Sum all ordered monomial moves, including every coefficient of the input. -/
def toricLowerWith (B : ToricReductionMatrices I R)
    (m : Nat) (hm : I.N <= m) (b : supportedNumeratorSpace I R (m + 1)) :
    supportedNumeratorSpace I R m :=
  ∑ j : Fin (laurentMonomials I (m + 1)).length,
    b.val.coeff (toricWindowIndex I (m + 1) j).val •
      toricMonomialLowerWith I B m hm (toricWindowIndex I (m + 1) j)

abbrev exactToricMatrices : ToricReductionMatrices I W := exactToricReductionMap I

abbrev toricMoveOutput := toricMoveOutputWith I (exactToricMatrices I)
abbrev toricMonomialLower := toricMonomialLowerWith I (exactToricMatrices I)
abbrev toricLower := toricLowerWith I (exactToricMatrices I)

private theorem laurentReductionClass_dimension {N : Nat} (hN : 0 < N)
    (f g : AddMonoidAlgebra W (Fin N -> Int)) (m : Nat) (w : Fin N -> Int) :
    laurentReductionClass hN f m w (CHK.laurentCoefficientMap W K g.coeff) =
      laurentPoleClass K ((Nat.sub_add_cancel hN).symm ▸ f)
        (laurentDimensionEquiv W (Nat.sub_add_cancel hN).symm
          (AddMonoidAlgebra.single w 1 * g)) m := by
  cases N with
  | zero => omega
  | succ n => exact laurentReductionClass_integral f g m w

/-- Each selected matrix has the actual denominator-cleared Laurent class relation. -/
theorem toricMonomialLower_spec (hcheck : toricRankCheck I = true)
    (m : Nat) (hm : I.N <= m) (u : ToricWindow I (m + 1)) :
    m • toricNumeratorClass I (m + 1) (AddMonoidAlgebra.single u.val 1) =
      toricNumeratorClass I m (toricMonomialLower I m hm u).val := by
  let d := toricMoveFactors I m u.val
  have hd := toricMoveFactors_spec I m hm u
  have hlen : I.N + d.2.2.length = m := hd.2.2.2.2
  let g : ToricWindow I I.N -> W := fun a => (toricMoveSeed I W m hm u).val.coeff a.val
  let raw := CHK.numerator ((I.N + d.2.2.length : Nat) : W) d.2.2.sum d.2.1
    (normalMonomialDecomposition_fits I hd.2.1)
    (exactToricSplittingComponent I none) (fun a => exactToricSplittingComponent I (some a)) g
  have he : (I.N + d.2.2.length) •
      laurentReductionClass I.dimension_pos (toricLift I) (I.N + d.2.2.length + 1)
        (d.2.2.sum + d.2.1) (CHK.laurentCoefficientMap W K (CHK.laurent g)) =
      laurentReductionClass I.dimension_pos (toricLift I) (I.N + d.2.2.length) d.2.2.sum
        (CHK.laurentCoefficientMap W K raw) :=
    (finiteToricReductionMap_spec I hcheck d.2.1 hd.2.1
      d.2.2 hd.2.2.1 0 g).2.2.2.2.2.2.1
  have hseed : CHK.laurent g = (toricMoveSeed I W m hm u).val.coeff := by
    apply Finsupp.ext
    intro a
    by_cases ha : a ∈ ToricWindow I I.N
    · change CHK.laurent g (⟨a, ha⟩ : ToricWindow I I.N).val = _
      rw [CHK.laurent_at]
    · have hz : (toricMoveSeed I W m hm u).val.coeff a = 0 := by
        by_contra hn
        exact ha (List.mem_toFinset.mpr ((laurentMonomials_complete I _ _).mpr
          ((toricMoveSeed I W m hm u).property (Finsupp.mem_support_iff.mpr hn))))
      have ha' : a ∉ laurentMonomials I I.N := by simpa [ToricWindow] using ha
      simp [CHK.laurent, ha', hz]
  have hout : (toricMoveOutput I m hm u).val = AddMonoidAlgebra.ofCoeff raw := by
    dsimp only [raw]
    simp only [hlen]
    exact exactToricReductionMap_numerator I m d.2.2.sum d.2.1 hd.2.1 g
  have hout' : (toricMoveOutput I m hm u).val.coeff = raw :=
    congrArg AddMonoidAlgebra.coeff hout
  rw [hseed, ← hout', hlen] at he
  simp_rw [laurentReductionClass_dimension] at he
  have hs : AddMonoidAlgebra.single (d.2.2.sum + d.2.1) 1 *
      (toricMoveSeed I W m hm u).val = AddMonoidAlgebra.single u.val (1 : W) := by
    change AddMonoidAlgebra.single (d.2.2.sum + d.2.1) 1 *
      AddMonoidAlgebra.single d.1 1 = _
    rw [AddMonoidAlgebra.single_mul_single, one_mul, add_comm _ d.1, hd.2.2.2.1]
  rw [hs] at he
  exact he

/-- Finite linearity gives the class relation for the complete numerator. -/
theorem toricLower_spec (hcheck : toricRankCheck I = true)
    (m : Nat) (hm : I.N <= m) (b : supportedNumeratorSpace I W (m + 1)) :
    m • toricNumeratorClass I (m + 1) b.val =
      toricNumeratorClass I m (toricLower I m hm b).val := by
  have hs : b.val = ∑ j : Fin (laurentMonomials I (m + 1)).length,
      b.val.coeff (toricWindowIndex I (m + 1) j).val •
        AddMonoidAlgebra.single (toricWindowIndex I (m + 1) j).val 1 := by
    have he : (supportedSynthesis I W (m + 1)
        ((supportedCoordinates I W (m + 1)).symm b)).val = b.val :=
      congrArg Subtype.val ((supportedCoordinates I W (m + 1)).apply_symm_apply b)
    simpa only [supportedSynthesis, supportedCoordinates_symm_apply,
      toricWindowIndex_val, AddMonoidAlgebra.smul_single,
      smul_eq_mul, mul_one] using he.symm
  conv_lhs => rw [hs]
  simp only [map_sum, map_smul, Finset.smul_sum, toricLower, toricLowerWith,
    Submodule.coe_sum, Submodule.coe_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_comm, toricMonomialLower_spec I hcheck]

structure ToricTransition (R : Type) [CommRing R] where
  pole : Nat
  source : supportedNumeratorSpace I R (pole + 1)
  target : supportedNumeratorSpace I R pole

/-- Recursion on the pole constructs a finite sequence of full numerator moves. -/
def toricScheduleWith (B : ToricReductionMatrices I R) :
    (t : Nat) -> supportedNumeratorSpace I R t -> List (ToricTransition I R)
  | 0, _ => []
  | m + 1, b => if hm : I.N <= m then
      let b' := toricLowerWith I B m hm b
      ⟨m, b, b'⟩ :: toricScheduleWith B m b'
    else []

def toricScheduleTerminal (t : Nat) (b : supportedNumeratorSpace I R t) :
    List (ToricTransition I R) -> (m : Nat) × supportedNumeratorSpace I R m
  | [] => ⟨t, b⟩
  | a :: rest => toricScheduleTerminal a.pole a.target rest

/-- The path records adjacency of full numerators and its terminal pole bound. -/
inductive IsToricSchedule (B : ToricReductionMatrices I R) :
    (t : Nat) -> supportedNumeratorSpace I R t -> List (ToricTransition I R) -> Prop
  | stop (t) (b) (ht : t <= I.N) : IsToricSchedule B t b []
  | step (m) (b) (hm : I.N <= m) (rest)
      (tail : IsToricSchedule B m (toricLowerWith I B m hm b) rest) :
      IsToricSchedule B (m + 1) b (⟨m, b, toricLowerWith I B m hm b⟩ :: rest)

theorem toricScheduleWith_chain (B : ToricReductionMatrices I R)
    (t : Nat) (b : supportedNumeratorSpace I R t) :
    IsToricSchedule I B t b (toricScheduleWith I B t b) := by
  induction t with
  | zero => exact .stop 0 b (Nat.zero_le _)
  | succ m ih =>
      simp only [toricScheduleWith]
      split_ifs with hm
      · exact .step m b hm _ (ih _)
      · exact .stop (m + 1) b (by omega)

theorem toricScheduleWith_length (B : ToricReductionMatrices I R)
    (t : Nat) (b : supportedNumeratorSpace I R t) :
    (toricScheduleWith I B t b).length = t - I.N := by
  induction t with
  | zero => simp [toricScheduleWith]
  | succ m ih =>
      simp only [toricScheduleWith]
      split_ifs with hm
      · simp only [List.length_cons, ih]; omega
      · simp only [List.length_nil]; omega

theorem IsToricSchedule_terminal (B : ToricReductionMatrices I R)
    {t : Nat} {b : supportedNumeratorSpace I R t} {moves}
    (h : IsToricSchedule I B t b moves) :
    (toricScheduleTerminal I t b moves).1 <= I.N := by
  induction h with
  | stop t b ht => exact ht
  | step m b hm rest tail ih => exact ih

def ToricTransitionAdmissible (B : ToricReductionMatrices I R) (a : ToricTransition I R) : Prop :=
  a.pole < a.pole + 1 ∧ a.pole - I.N < a.pole + 1 - I.N ∧
    ∃ hm : I.N <= a.pole,
      a.target = toricLowerWith I B a.pole hm a.source ∧
      ∀ u : ToricWindow I (a.pole + 1),
        let d := toricMoveFactors I a.pole u.val
        d.1 ∈ laurentMonomials I I.N ∧ d.2.1 ∈ laurentMonomials I 1 ∧
          (∀ w ∈ d.2.2, w ∈ laurentMonomials I 1) ∧
          d.1 + (d.2.2.sum + d.2.1) = u.val ∧ I.N + d.2.2.length = a.pole ∧
          (∀ w ∈ ToricWindow I I.N, w + d.2.1 ∈ ToricWindow I (I.N + 1)) ∧
          (∀ w ∈ ToricWindow I I.N,
            w + d.2.2.sum ∈ laurentMonomials I a.pole ∧
              w + (d.2.2.sum + d.2.1) ∈ laurentMonomials I (a.pole + 1))

theorem IsToricSchedule_admissible (B : ToricReductionMatrices I R)
    {t : Nat} {b : supportedNumeratorSpace I R t} {moves}
    (h : IsToricSchedule I B t b moves) :
    ∀ a ∈ moves, ToricTransitionAdmissible I B a := by
  induction h with
  | stop t b ht => simp
  | step m b hm rest tail ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · refine ⟨by omega, by change m - I.N < m + 1 - I.N; omega, hm, rfl, ?_⟩
        intro u
        have hd := toricMoveFactors_spec I m hm u
        refine ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2,
          normalMonomialDecomposition_fits I hd.2.1, ?_⟩
        simpa only [hd.2.2.2.2] using
          toricReductionTranslated I _ hd.2.1 _ hd.2.2.1
      · exact ih a ha

def mapToricNumerator {S : Type} [CommRing S] (phi : R →+* S)
    (m : Nat) (b : supportedNumeratorSpace I R m) : supportedNumeratorSpace I S m :=
  ⟨AddMonoidAlgebra.mapRingHom _ phi b.val, by
    apply (mem_supportedNumeratorSpace I S m _).mpr
    intro u hu
    have hb := (mem_supportedNumeratorSpace I R m b.val).mp b.property
    apply hb u
    apply Finsupp.mem_support_iff.mpr
    intro hz
    have hne : (AddMonoidAlgebra.mapRingHom _ phi b.val).coeff u ≠ 0 :=
      Finsupp.mem_support_iff.mp hu
    exact hne (by rw [AddMonoidAlgebra.coeff_mapRingHom, hz, map_zero])⟩

theorem mapToricNumerator_synthesis {S : Type} [CommRing S] (phi : R →+* S)
    (m : Nat) (c : Fin (laurentMonomials I m).length -> R) :
    mapToricNumerator I phi m (supportedSynthesis I R m c) =
      supportedSynthesis I S m (fun j => phi (c j)) := by
  apply Subtype.ext
  simp [mapToricNumerator, supportedSynthesis]

theorem toricMoveOutputWith_map {S : Type} [CommRing S] (phi : R →+* S)
    (B : ToricReductionMatrices I R) (m : Nat) (hm : I.N <= m)
    (u : ToricWindow I (m + 1)) :
    mapToricNumerator I phi I.N (toricMoveOutputWith I B m hm u) =
      toricMoveOutputWith I (fun k w v hv => (B k w v hv).map phi) m hm u := by
  classical
  unfold toricMoveOutputWith
  rw [mapToricNumerator_synthesis]
  congr 1
  have hs : (fun j => phi ((supportedCoordinates I R I.N).symm
      (toricMoveSeed I R m hm u) j)) =
      (supportedCoordinates I S I.N).symm (toricMoveSeed I S m hm u) := by
    funext j
    by_cases h : (toricMoveFactors I m u.val).1 = (laurentMonomials I I.N).get j
    · simp [supportedCoordinates_symm_apply, toricMoveSeed, h]
    · simp [supportedCoordinates_symm_apply, toricMoveSeed, Finsupp.single_apply]
  rw [← hs]
  funext j
  exact RingHom.map_mulVec phi _ _ j

theorem toricLowerWith_map {S : Type} [CommRing S] (phi : R →+* S)
    (B : ToricReductionMatrices I R) (m : Nat) (hm : I.N <= m)
    (b : supportedNumeratorSpace I R (m + 1)) :
    mapToricNumerator I phi m (toricLowerWith I B m hm b) =
      toricLowerWith I (fun k w v hv => (B k w v hv).map phi) m hm
        (mapToricNumerator I phi (m + 1) b) := by
  apply Subtype.ext
  have ho (u : ToricWindow I (m + 1)) := congrArg Subtype.val
    (toricMoveOutputWith_map I phi B m hm u)
  change ∀ u : ToricWindow I (m + 1),
    AddMonoidAlgebra.mapRingHom _ phi (toricMoveOutputWith I B m hm u).val =
      (toricMoveOutputWith I (fun k w v hv => (B k w v hv).map phi) m hm u).val at ho
  simp only [mapToricNumerator, toricLowerWith, Submodule.coe_sum,
    Submodule.coe_smul, map_sum, AddMonoidAlgebra.coeff_mapRingHom]
  apply Finset.sum_congr rfl
  intro j _
  change AddMonoidAlgebra.mapRingHom _ phi (_ • (_ * _)) = _ • (_ * _)
  have hmul := congrArg (fun x => x.coeff)
    (show AddMonoidAlgebra.mapRingHom _ phi
      (AddMonoidAlgebra.single (toricMoveFactors I m
        (toricWindowIndex I (m + 1) j).val).2.2.sum 1 *
          (toricMoveOutputWith I B m hm (toricWindowIndex I (m + 1) j)).val) =
        AddMonoidAlgebra.single (toricMoveFactors I m
          (toricWindowIndex I (m + 1) j).val).2.2.sum 1 *
            (toricMoveOutputWith I (fun k w v hv => (B k w v hv).map phi)
              m hm (toricWindowIndex I (m + 1) j)).val by
      rw [map_mul, AddMonoidAlgebra.mapRingHom_single, map_one, ho])
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro u
  change phi (_ * _) = _ * _
  rw [map_mul]
  congr 1
  exact congrArg (fun f : (Fin I.N -> Int) →₀ S => f u) hmul

/-- The schedule over W/p^M uses only the truncated computed matrices. -/
def toricSchedule (M t : Nat) (b : supportedNumeratorSpace I (A C M) t) :
    List (ToricTransition I (A C M)) :=
  toricScheduleWith I (fun m w v hv => finiteToricReductionMap I m w v hv M) t b

def exactToricSchedule (t : Nat) (b : supportedNumeratorSpace I W t) :
    List (ToricTransition I W) := toricScheduleWith I (exactToricMatrices I) t b

def truncateToricTerminal (M : Nat) (out : (m : Nat) × supportedNumeratorSpace I W m) :
    (m : Nat) × supportedNumeratorSpace I (A C M) m :=
  ⟨out.1, mapToricNumerator I (WittVector.truncate M) out.1 out.2⟩

/-- Truncating the exact run gives the terminal numerator of the finite run. -/
theorem toricSchedule_truncate (M t : Nat) (b : supportedNumeratorSpace I W t) :
    toricScheduleTerminal I t (mapToricNumerator I (WittVector.truncate M) t b)
      (toricSchedule I M t (mapToricNumerator I (WittVector.truncate M) t b)) =
      let out := toricScheduleTerminal I t b (exactToricSchedule I t b)
      ⟨out.1, mapToricNumerator I (WittVector.truncate M) out.1 out.2⟩ := by
  change _ = truncateToricTerminal I M (toricScheduleTerminal I t b (exactToricSchedule I t b))
  unfold toricSchedule exactToricSchedule
  have hB : (fun m w v hv => finiteToricReductionMap I m w v hv M) =
      (fun m w v hv => (exactToricMatrices I m w v hv).map (WittVector.truncate M)) := by
    funext m w v hv
    exact finiteToricReductionMap_truncate I m w v hv M
  rw [hB]
  induction t with
  | zero => rfl
  | succ m ih =>
      by_cases hm : I.N <= m
      · simp only [toricScheduleWith, dite_eq_left hm, toricScheduleTerminal]
        rw [← toricLowerWith_map]
        exact ih _
      · simp only [toricScheduleWith, dite_eq_right hm, toricScheduleTerminal]
        rfl

def toricScheduleMultiplier : List (ToricTransition I W) -> Nat
  | [] => 1
  | a :: rest => a.pole * toricScheduleMultiplier rest

theorem IsToricSchedule_class (hcheck : toricRankCheck I = true)
    {t : Nat} {b : supportedNumeratorSpace I W t} {moves}
    (h : IsToricSchedule I (exactToricMatrices I) t b moves) :
    toricScheduleMultiplier I moves • toricNumeratorClass I t b.val =
      let out := toricScheduleTerminal I t b moves
      toricNumeratorClass I out.1 out.2.val := by
  induction h with
  | stop t b ht =>
      simp only [toricScheduleMultiplier, one_nsmul, toricScheduleTerminal]
  | step m b hm rest tail ih =>
      simp only [toricScheduleMultiplier, toricScheduleTerminal]
      rw [mul_nsmul, toricLower_spec I hcheck m hm b]
      exact ih

def toricNumeratorRepresentative (M t : Nat) (b : supportedNumeratorSpace I (A C M) t) :
    supportedNumeratorSpace I W t :=
  supportedSynthesis I W t (fun j => representative C
    ((supportedCoordinates I (A C M) t).symm b j))

theorem toricNumeratorRepresentative_spec (M t : Nat)
    (b : supportedNumeratorSpace I (A C M) t) :
    mapToricNumerator I (WittVector.truncate M) t (toricNumeratorRepresentative I M t b) = b := by
  unfold toricNumeratorRepresentative
  rw [mapToricNumerator_synthesis]
  simp only [representative_spec]
  exact (supportedCoordinates I (A C M) t).apply_symm_apply b

structure ToricScheduleSpec (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (M t : Nat)
    (b : supportedNumeratorSpace I (A C M) t)
    (moves : List (ToricTransition I (A C M))) : Prop where
  connected : IsToricSchedule I (fun m w v hv => finiteToricReductionMap I m w v hv M) t b moves
  length_eq : moves.length = t - I.N
  admissible : ∀ a ∈ moves,
    ToricTransitionAdmissible I (fun m w v hv => finiteToricReductionMap I m w v hv M) a
  terminal_pole : (toricScheduleTerminal I t b moves).1 <= I.N
  splitting : ∀ h : ToricWindow I (I.N + 1) -> A C M,
    let f := AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M) (toricLift I)
    AddMonoidAlgebra.ofCoeff (CHK.laurent h) =
      AddMonoidAlgebra.ofCoeff (CHK.laurent (finiteToricSplittingComponent I M none h)) * f +
        ∑ i, AddMonoidAlgebra.ofCoeff
          (CHK.laurent (finiteToricSplittingComponent I M (some i) h)) * logDeriv i f
  terminal_lift :
    let g := toricNumeratorRepresentative I M t b
    toricScheduleTerminal I t b moves =
      truncateToricTerminal I M (toricScheduleTerminal I t g (exactToricSchedule I t g))
  terminal_coordinates :
    let g := toricNumeratorRepresentative I M t b
    let run := exactToricSchedule I t g
    let out := toricScheduleTerminal I t g run
    let ht := IsToricSchedule_terminal I (exactToricMatrices I)
      (toricScheduleWith_chain I (exactToricMatrices I) t g)
    (computedToricBasis I hcheck hcomp).basis.repr
        (toricScheduleMultiplier I run • toricNumeratorClass I t g.val) =
      Finsupp.equivFunOnFinite.symm (toricTerminalCoordinates I out.1 ht out.2)
  coordinate_poles :
    let g := toricNumeratorRepresentative I M t b
    let out := toricScheduleTerminal I t g (exactToricSchedule I t g)
    let ht := IsToricSchedule_terminal I (exactToricMatrices I)
      (toricScheduleWith_chain I (exactToricMatrices I) t g)
    ∀ i, out.1 < computedToricPole I i -> toricTerminalCoordinates I out.1 ht out.2 i = 0

/-- Every finite matrix is admissible, every move decreases the pole and t-N,
and the terminal coordinates represent the actual class in the computed basis. -/
theorem toricSchedule_spec (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (M t : Nat)
    (b : supportedNumeratorSpace I (A C M) t) :
    ToricScheduleSpec I hcheck hcomp M t b (toricSchedule I M t b) := by
  let B : ToricReductionMatrices I (A C M) :=
    fun m w v hv => finiteToricReductionMap I m w v hv M
  have h := toricScheduleWith_chain I B t b
  refine ⟨h, toricScheduleWith_length I B t b, IsToricSchedule_admissible I B h,
    IsToricSchedule_terminal I B h, finiteToricSplittingComponent_spec I hcheck M, ?_, ?_, ?_⟩
  · have he := toricSchedule_truncate I M t (toricNumeratorRepresentative I M t b)
    rw [toricNumeratorRepresentative_spec] at he
    exact he
  · let g := toricNumeratorRepresentative I M t b
    let out := toricScheduleTerminal I t g (exactToricSchedule I t g)
    have ht : out.1 <= I.N := IsToricSchedule_terminal I _
      (toricScheduleWith_chain I (exactToricMatrices I) t g)
    have he : toricScheduleMultiplier I (exactToricSchedule I t g) •
        toricNumeratorClass I t g.val = toricNumeratorClass I out.1 out.2.val :=
      IsToricSchedule_class I hcheck (toricScheduleWith_chain I (exactToricMatrices I) t g)
    have hc := toricTerminalCoordinates_spec I out.1 ht out.2
    calc
      _ = (computedToricBasis I hcheck hcomp).basis.repr
          (toricNumeratorClass I out.1 out.2.val) := congrArg _ he
      _ = _ := (congrArg (computedToricBasis I hcheck hcomp).basis.repr hc.symm).trans
        (toricCoordinateClass_coordinates I hcheck hcomp _)
  · exact toricTerminalCoordinates_pole I _ _ _

end Projective.VerifiedAlgorithm
