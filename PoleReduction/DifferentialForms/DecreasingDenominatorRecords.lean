import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.CharZero.Defs

/-!
# Strict denominator histories for successive local corrections

A path is constructed by appending a positive weight strictly below its
current ordinary pole bound. Its initial bound is the original pole bound.
The current bound becomes the new weight. These records do not assert that
geometric corrections exist; an actual local reduction supplies their
integral numerator forms. A finite input family has a finite family of
possible next records, indexed by the original summand and its native
`Fin (current - 1)` correction index.
-/

namespace Projective.DecreasingDenominatorRecords

/-- A denominator history built by strictly decreasing positive local weights. -/
inductive Path (source : ℕ) : ℕ → Type
  | initial : Path source source
  | step {current : ℕ} (previous : Path source current)
      (weight : ℕ) (positive : 0 < weight) (below : weight < current) : Path source weight

namespace Path

/-- Weights are recorded in the order in which local reductions introduced them. -/
def weights {source current : ℕ} : Path source current → List ℕ
  | .initial => []
  | .step previous weight _ _ => previous.weights ++ [weight]

@[simp]
theorem weights_initial (source : ℕ) : (initial (source := source)).weights = [] := rfl

@[simp]
theorem weights_step {source current : ℕ} (r : Path source current)
    (k : ℕ) (hk : 0 < k) (hlt : k < current) :
    (r.step k hk hlt).weights = r.weights ++ [k] := rfl

/-- Every local step keeps its current pole bound below the original bound. -/
theorem current_le_source {source current : ℕ} (r : Path source current) :
    current ≤ source := by
  induction r with
  | initial => exact le_rfl
  | step previous weight positive below ih => exact (Nat.le_of_lt below).trans ih

/-- The current bound is no greater than any weight already recorded. -/
theorem current_le_weight {source current : ℕ} (r : Path source current) :
    ∀ k ∈ r.weights, current ≤ k := by
  induction r with
  | initial => simp
  | step previous weight positive below ih =>
    intro k hk
    rw [weights_step, List.mem_append, List.mem_singleton] at hk
    rcases hk with hk | rfl
    · exact (Nat.le_of_lt below).trans (ih k hk)
    · exact le_rfl

/-- Every recorded index is positive. -/
theorem weight_pos {source current : ℕ} (r : Path source current) :
    ∀ k ∈ r.weights, 0 < k := by
  induction r with
  | initial => simp
  | step previous weight positive below ih =>
    intro k hk
    rw [weights_step, List.mem_append, List.mem_singleton] at hk
    rcases hk with hk | rfl
    · exact ih k hk
    · exact positive

/-- Every recorded index is strictly below the original input pole bound. -/
theorem weight_lt_source {source current : ℕ} (r : Path source current) :
    ∀ k ∈ r.weights, k < source := by
  induction r with
  | initial => simp
  | step previous weight positive below ih =>
    intro k hk
    rw [weights_step, List.mem_append, List.mem_singleton] at hk
    rcases hk with hk | rfl
    · exact ih k hk
    · exact below.trans_le previous.current_le_source

/-- Strict decrease is a consequence of the path constructors. -/
theorem weights_pairwise {source current : ℕ} (r : Path source current) :
    r.weights.Pairwise (fun a b => b < a) := by
  induction r with
  | initial => simp
  | step previous weight positive below ih =>
    rw [weights_step, List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst b
    exact below.trans_le (previous.current_le_weight a ha)

/-- In particular, a path never repeats a denominator weight. -/
theorem weights_nodup {source current : ℕ} (r : Path source current) :
    r.weights.Nodup :=
  r.weights_pairwise.imp (fun h => ne_of_gt h)

/-- A positive initial pole bound remains positive throughout a path. -/
theorem current_pos {source current : ℕ} (r : Path source current)
    (hsource : 0 < source) : 0 < current := by
  cases r with
  | initial => exact hsource
  | step previous weight positive below => exact positive

/-- Every product of recorded weights is positive, including the empty product. -/
theorem product_pos {source current : ℕ} (r : Path source current) :
    0 < r.weights.prod := by
  induction r with
  | initial => simp
  | step previous weight positive below ih =>
    simpa using Nat.mul_pos ih positive

/-- The native local correction index appends exactly one strictly smaller weight. -/
def extend {source current : ℕ} (r : Path source current) (i : Fin (current - 1)) :
    Path source (i.val + 1) :=
  r.step (i.val + 1) (by omega) (by have := i.isLt; omega)

@[simp]
theorem weights_extend {source current : ℕ} (r : Path source current)
    (i : Fin (current - 1)) : (r.extend i).weights = r.weights ++ [i.val + 1] := rfl

@[simp]
theorem length_extend {source current : ℕ} (r : Path source current)
    (i : Fin (current - 1)) : (r.extend i).weights.length = r.weights.length + 1 := by
  simp

/-- An extension has a positive own pole bound strictly below the previous own bound. -/
theorem extend_bounds {source current : ℕ} (r : Path source current)
    (i : Fin (current - 1)) :
    1 ≤ i.val + 1 ∧ i.val + 1 < current ∧ i.val + 1 < source := by
  have hi : i.val + 1 < current := by have := i.isLt; omega
  exact ⟨by omega, hi, hi.trans_le r.current_le_source⟩

end Path

/-- A retained original scalar and its actual strict-weight history. -/
structure Record (R : Type*) (source current : ℕ) where
  originalScalar : R
  path : Path source current

namespace Record

/-- An initial integral term has no integer factors in its denominator. -/
def initial (R : Type*) (source : ℕ) (c : R) : Record R source source :=
  ⟨c, .initial⟩

/-- Append the next local weight while retaining the original scalar. -/
def extend {R : Type*} {source current : ℕ} (r : Record R source current)
    (i : Fin (current - 1)) : Record R source (i.val + 1) :=
  ⟨r.originalScalar, r.path.extend i⟩

@[simp]
theorem originalScalar_extend {R : Type*} {source current : ℕ}
    (r : Record R source current) (i : Fin (current - 1)) :
    (r.extend i).originalScalar = r.originalScalar := rfl

@[simp]
theorem path_extend {R : Type*} {source current : ℕ}
    (r : Record R source current) (i : Fin (current - 1)) :
    (r.extend i).path = r.path.extend i := rfl

/-- The literal denominator is the original scalar times the product of its weights. -/
def denominator {R : Type*} [CommRing R] {source current : ℕ}
    (r : Record R source current) : R :=
  r.originalScalar * (r.path.weights.prod : R)

@[simp]
theorem denominator_initial (R : Type*) [CommRing R] (source : ℕ) (c : R) :
    (initial R source c).denominator = c := by
  simp [denominator, initial]

/-- One local correction multiplies the retained denominator by exactly its new weight. -/
theorem denominator_extend {R : Type*} [CommRing R] {source current : ℕ}
    (r : Record R source current) (i : Fin (current - 1)) :
    (r.extend i).denominator = r.denominator * ((i.val + 1 : ℕ) : R) := by
  simp [denominator, mul_assoc]

/-- Scalar extension retains the original scalar and the entire integer product. -/
theorem map_denominator {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {source current : ℕ} (r : Record R source current) :
    algebraMap R K r.denominator =
      algebraMap R K r.originalScalar * (r.path.weights.prod : K) := by
  simp only [denominator, map_mul, map_natCast]

/-- Nonzero incoming scalars stay valid after every finite strict denominator path. -/
theorem denominator_ne_zero {R K : Type*} [CommRing R] [Field K] [CharZero K]
    [Algebra R K] {source current : ℕ} (r : Record R source current)
    (hc : algebraMap R K r.originalScalar ≠ 0) :
    algebraMap R K r.denominator ≠ 0 := by
  rw [map_denominator]
  exact mul_ne_zero hc (Nat.cast_ne_zero.mpr (Nat.ne_of_gt r.path.product_pos))

/-- The next field denominator is the exact old product followed by one new integer. -/
theorem map_denominator_extend {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {source current : ℕ} (r : Record R source current) (i : Fin (current - 1)) :
    algebraMap R K (r.extend i).denominator =
      algebraMap R K r.originalScalar * (r.path.weights.prod : K) *
        ((i.val + 1 : ℕ) : K) := by
  rw [denominator_extend, map_mul, map_denominator, map_natCast]

end Record

/-- Every next term retains its original finite summand index and its new native weight. -/
abbrev NextIndex {J : Type*} (current : J → ℕ) := (j : J) × Fin (current j - 1)

/-- A finite mixed input family produces a finite family of next denominator records. -/
instance {J : Type*} [Fintype J] (current : J → ℕ) : Fintype (NextIndex current) :=
  inferInstanceAs (Fintype ((j : J) × Fin (current j - 1)))

/-- The next family retains the source pole, original scalar, and prior history of each term. -/
def extendFamily {R J : Type*} {source current : J → ℕ}
    (records : ∀ j, Record R (source j) (current j)) (e : NextIndex current) :
    Record R (source e.1) (e.2.val + 1) :=
  (records e.1).extend e.2

/-- Native local indexing appends one weight without introducing any other scalar factor. -/
theorem extendFamily_denominator {R J : Type*} [CommRing R]
    {source current : J → ℕ} (records : ∀ j, Record R (source j) (current j))
    (e : NextIndex current) :
    (extendFamily records e).denominator =
      (records e.1).denominator * ((e.2.val + 1 : ℕ) : R) :=
  Record.denominator_extend _ _

end Projective.DecreasingDenominatorRecords
