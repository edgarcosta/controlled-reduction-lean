import PoleReduction.DifferentialForms.CommonResidue.AdaptedCover
import PoleReduction.DifferentialForms.DecreasingDenominatorRecords
import PoleReduction.DifferentialForms.CommonResidue.CechTotal

/-!
# Integral numerators with decreasing denominator records

Signs, restrictions, and finite sums preserve each record. A local primitive
appends its positive integration weight, which is strictly smaller than the
previous pole bound.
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

/-- Actual finite integral summands with a common original scalar and an
exact number of successive local integration weights. -/
structure RecordedForm (C : AdaptedCover R K ι)
    (σ : NonemptySet ι) (c : R) (m depth q : ℕ) where
  Index : Type
  finiteIndex : Fintype Index
  current : Index → ℕ
  records : ∀ j, Record R m (current j)
  originalScalar_eq : ∀ j, (records j).originalScalar = c
  length_eq : ∀ j, (records j).path.weights.length = depth
  numerator : Index → C.Int σ q
  numerator_mem : ∀ j, numerator j ∈ C.pole σ q (current j)

attribute [instance] RecordedForm.finiteIndex

namespace RecordedForm

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
  {ι : Type v} [LinearOrder ι] {C : AdaptedCover.{u, v, w} R K ι}
  {σ τ : NonemptySet ι} {c : R} {m depth q : ℕ}

/-- The form represented by the actual integral numerator witnesses. -/
def value (x : RecordedForm C σ c m depth q) :
    C.Gen σ q :=
  ∑ j, (algebraMap R K (x.records j).denominator)⁻¹ • C.toGen σ q (x.numerator j)

/-- An integral initial form has an empty denominator history. -/
def initial (c : R) (m : Nat)
    (eta : C.Int σ q)
    (heta : eta ∈ C.pole σ q m) :
    RecordedForm C σ c m 0 q where
  Index := PUnit
  finiteIndex := inferInstance
  current := fun _ => m
  records := fun _ => Record.initial R m c
  originalScalar_eq := fun _ => rfl
  length_eq := fun _ => rfl
  numerator := fun _ => eta
  numerator_mem := fun _ => heta

@[simp]
theorem value_initial (c : R) (m : Nat)
    (eta : C.Int σ q)
    (heta : eta ∈ C.pole σ q m) :
    (initial c m eta heta).value =
      (algebraMap R K c)⁻¹ • C.toGen σ q eta := by
  simp [value, initial]

/-- Negation is placed in the integral numerator, leaving every denominator unchanged. -/
def neg (x : RecordedForm C σ c m depth q) :
    RecordedForm C σ c m depth q where
  Index := x.Index
  finiteIndex := x.finiteIndex
  current := x.current
  records := x.records
  originalScalar_eq := x.originalScalar_eq
  length_eq := x.length_eq
  numerator := fun j => -x.numerator j
  numerator_mem := fun j => Submodule.neg_mem _ (x.numerator_mem j)

@[simp]
theorem value_neg (x : RecordedForm C σ c m depth q) :
    x.neg.value = -x.value := by
  simp [value, neg,
    smul_neg, Finset.sum_neg_distrib]

/-- An alternating face sign acts only on the actual integral numerators. -/
def sign (x : RecordedForm C σ c m depth q) (a : Nat) :
    RecordedForm C σ c m depth q where
  Index := x.Index
  finiteIndex := x.finiteIndex
  current := x.current
  records := x.records
  originalScalar_eq := x.originalScalar_eq
  length_eq := x.length_eq
  numerator := fun j => if Even a then x.numerator j else -x.numerator j
  numerator_mem := fun j => by
    split_ifs
    · exact x.numerator_mem j
    · exact Submodule.neg_mem _ (x.numerator_mem j)

@[simp]
theorem value_sign (x : RecordedForm C σ c m depth q) (a : Nat) :
    (x.sign a).value = (-1 : K) ^ a • x.value := by
  by_cases h : Even a
  · simp [value, sign, h, h.neg_one_pow]
  · have ho : Odd a := (Nat.not_even_iff_odd).mp h
    simp [value, sign, h, ho.neg_one_pow,
      smul_neg, Finset.sum_neg_distrib]

/-- A face sign retains the same denominator record, literally. -/
@[simp]
theorem sign_records (x : RecordedForm C σ c m depth q)
    (a : Nat) (j : x.Index) : (x.sign a).records j = x.records j := rfl

/-- Actual restriction preserves each own pole bound and the complete record. -/
def restrict (hC : C.IsAdapted) (x : RecordedForm C σ c m depth q)
    (hIJ : σ.val ⊆ τ.val) : RecordedForm C τ c m depth q where
  Index := x.Index
  finiteIndex := x.finiteIndex
  current := x.current
  records := x.records
  originalScalar_eq := x.originalScalar_eq
  length_eq := x.length_eq
  numerator := fun j => C.restrictInt hIJ q (x.numerator j)
  numerator_mem := fun j => hC.restrict_pole hIJ q (x.current j) _ (x.numerator_mem j)

/-- Restriction retains the same denominator record, literally. -/
@[simp]
theorem restrict_records (hC : C.IsAdapted) (x : RecordedForm C σ c m depth q)
    (hIJ : σ.val ⊆ τ.val) (j : x.Index) :
    (x.restrict hC hIJ).records j = x.records j := rfl

@[simp]
theorem value_restrict (hC : C.IsAdapted) (x : RecordedForm C σ c m depth q) (hIJ : σ.val ⊆ τ.val) :
    (x.restrict hC hIJ).value =
      C.restrictGen hIJ q x.value := by
  simp [value, restrict, hC.toGen_restrict]

/-- Finite addition keeps the individual integral summands and their individual records. -/
def smallSum {E : Type} [Fintype E]
    (x : E → RecordedForm C σ c m depth q) :
    RecordedForm C σ c m depth q where
  Index := (e : E) × (x e).Index
  finiteIndex := inferInstance
  current := fun j => (x j.1).current j.2
  records := fun j => (x j.1).records j.2
  originalScalar_eq := fun j => (x j.1).originalScalar_eq j.2
  length_eq := fun j => (x j.1).length_eq j.2
  numerator := fun j => (x j.1).numerator j.2
  numerator_mem := fun j => (x j.1).numerator_mem j.2

@[simp]
theorem value_smallSum {E : Type} [Fintype E] (x : E → RecordedForm C σ c m depth q) :
    (smallSum x).value = ∑ e, (x e).value := by
  change (∑ j : (e : E) × (x e).Index,
      (algebraMap R K ((x j.1).records j.2).denominator)⁻¹ •
        C.toGen σ q
            ((x j.1).numerator j.2)) = _
  rw [Fintype.sum_sigma]
  rfl

/-- Finite families are indexed by natural numbers before taking their sum. -/
def sum {E : Type*} [Fintype E] (x : E → RecordedForm C σ c m depth q) :
    RecordedForm C σ c m depth q :=
  smallSum (fun e : Fin (Fintype.card E) => x ((Fintype.equivFin E).symm e))

@[simp]
theorem value_sum {E : Type*} [Fintype E] (x : E → RecordedForm C σ c m depth q) :
    (sum x).value = ∑ e, (x e).value := by
  rw [sum, value_smallSum]
  exact Equiv.sum_comp (Fintype.equivFin E).symm (fun e => (x e).value)

/-- The integral pole bounds required for the actual correction numerators. -/
def correctionPoleBounds (x : RecordedForm C σ c m depth (q + 1))
    (gamma : ∀ j : x.Index, Fin (x.current j - 1) →
      C.Int σ q) : Prop :=
  ∀ j i, gamma j i ∈
    C.pole σ q (i.val + 1)

/-- Native correction indices extend the actual integral numerator witnesses. -/
def correction (x : RecordedForm C σ c m depth (q + 1))
    (gamma : ∀ j : x.Index, Fin (x.current j - 1) →
      C.Int σ q)
    (hgamma : correctionPoleBounds x gamma) :
    RecordedForm C σ c m (depth + 1) q where
  Index := NextIndex x.current
  finiteIndex := inferInstance
  current := fun e => e.2.val + 1
  records := fun e => (x.records e.1).extend e.2
  originalScalar_eq := fun e => (x.originalScalar_eq e.1)
  length_eq := fun e => by
    simp only [Record.path_extend, Path.length_extend, x.length_eq]
  numerator := fun e => gamma e.1 e.2
  numerator_mem := fun e => hgamma e.1 e.2

/-- The finite witness is exactly the actual mixed correction used by local reduction. -/
theorem value_correction
    (x : RecordedForm C σ c m depth (q + 1))
    (gamma : ∀ j : x.Index, Fin (x.current j - 1) →
      C.Int σ q)
    (hgamma : correctionPoleBounds x gamma)
    :
    (correction x gamma hgamma).value =
      ∑ j, ∑ k : Fin (x.current j - 1),
        (algebraMap R K (x.records j).denominator * ((k.val + 1 : ℕ) : K))⁻¹ •
          C.toGen σ q (gamma j k) := by
  simp only [value, correction, Record.denominator_extend, map_mul, map_natCast]
  exact Fintype.sum_sigma _

end RecordedForm

namespace AdaptedCover
variable (C : AdaptedCover.{u, v, w} R K ι)

abbrev GenCochain (a q : ℕ) := CechTotal.Cochain (fun q σ => C.Gen σ q) a q
abbrev GenTotal (a q : ℕ) := CechTotal.Total (fun q σ => C.Gen σ q) a q
abbrev GenPrimitive (a q : ℕ) := CechTotal.Primitive (fun q σ => C.Gen σ q) a q
abbrev genDelta := CechTotal.delta K (fun q σ => C.Gen σ q) C.restrictGen
abbrev genDerivative := CechTotal.derivative K (fun q σ => C.Gen σ q) C.d
abbrev genHead := CechTotal.head K (fun q σ => C.Gen σ q)
abbrev genDifferential := CechTotal.differential K (fun q σ => C.Gen σ q) C.restrictGen C.d
abbrev genPrimitiveDifferential :=
  CechTotal.primitiveDifferential K (fun q σ => C.Gen σ q) C.restrictGen C.d
abbrev genPrimitiveCons := CechTotal.primitiveCons (fun q σ => C.Gen σ q)

/-- Logarithmic cochains, including functions in exterior degree zero. -/
def genLog (a q : ℕ) : Submodule K (C.GenCochain a q) where
  carrier := {x | ∀ I, x I ∈ C.log I.val q}
  zero_mem' := fun I => (C.log I.val q).zero_mem
  add_mem' := fun hx hy I => (C.log I.val q).add_mem (hx I) (hy I)
  smul_mem' := fun c _ hx I => (C.log I.val q).smul_mem c (hx I)

theorem genDelta_log (hC : C.IsAdapted) (a q : ℕ) (x : C.GenCochain a q)
    (hx : x ∈ C.genLog a q) : C.genDelta a q x ∈ C.genLog (a + 1) q := by
  intro I
  apply (C.log I.val q).sum_mem
  intro i _
  apply (C.log I.val q).smul_mem
  exact hC.restrict_log (I.face_subset i) q _ (hx (I.face i))

theorem genDelta_sq (hC : C.IsAdapted) (a q : ℕ) (x : C.GenCochain a q) :
    C.genDelta (a + 1) q (C.genDelta a q x) = 0 :=
  CechTotal.delta_sq K _ C.restrictGen hC.restrictGen_comp a q x

theorem genDerivative_delta (hC : C.IsAdapted) (a q : ℕ) (x : C.GenCochain a q) :
    C.genDerivative (a + 1) q (C.genDelta a q x) =
      C.genDelta a (q + 1) (C.genDerivative a q x) :=
  CechTotal.derivative_delta K _ C.restrictGen C.d hC.d_restrict a q x

end AdaptedCover

/-- Recorded integral summands on every intersection of one Cech degree. -/
abbrev RecordedCochain (C : AdaptedCover.{u, v, w} R K ι) (c : R) (m depth a q : ℕ) :=
  (I : Index ι a) → RecordedForm C I.val c m depth q

namespace RecordedCochain
variable {C : AdaptedCover.{u, v, w} R K ι} {c : R} {m depth a q : ℕ}

def value (x : RecordedCochain C c m depth a q) : C.GenCochain a q :=
  fun I => (x I).value

def sign (x : RecordedCochain C c m depth a q) (r : ℕ) :
    RecordedCochain C c m depth a q := fun I => (x I).sign r

@[simp]
theorem value_sign (x : RecordedCochain C c m depth a q) (r : ℕ) :
    (x.sign r).value = (-1 : K)^r • x.value := by
  funext I
  exact RecordedForm.value_sign (x I) r

def delta (hC : C.IsAdapted) (x : RecordedCochain C c m depth a q) :
    RecordedCochain C c m depth (a + 1) q := fun I =>
  RecordedForm.sum fun i : I.val.val =>
    ((x (I.face i)).restrict hC (I.face_subset i)).sign
      (I.val.val.filter (fun j => j < i.val)).card

@[simp]
theorem value_delta (hC : C.IsAdapted) (x : RecordedCochain C c m depth a q) :
    (x.delta hC).value = C.genDelta a q x.value := by
  funext I
  simp only [value, delta, RecordedForm.value_sum, RecordedForm.value_sign,
    RecordedForm.value_restrict, AdaptedCover.genDelta, CechTotal.delta,
    FiniteOrderedCech.delta_apply, FiniteOrderedCech.sign]

end RecordedCochain

end Projective.CommonResidue
