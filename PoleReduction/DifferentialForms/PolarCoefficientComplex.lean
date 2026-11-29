import PoleReduction.DifferentialForms.WeightedCoefficientHomotopy
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Finite polar coefficient differential

At ordinary pole order `m`, the tangential coefficients have logarithmic
weights `1,...,m` and the normal coefficients have weights `0,...,m-1`.
Increasing the pole bound appends zero to both arrays. The differential
increases the bound by one and retains the integer normal weight. This
file is a finite algebraic model; its comparison with actual localized
principal parts is a separate theorem.
-/

noncomputable section

namespace Projective.PolarCoefficientComplex

variable (R : Type*) [CommRing R]

section Arrays

variable (M : Type*) [AddCommGroup M] [Module R M]

/-- Inclusion of a finite Laurent coefficient array into the next pole stage. -/
def extend (m : ℕ) : (Fin m → M) →ₗ[R] (Fin (m + 1) → M) where
  toFun a := Fin.snoc a 0
  map_add' a b := by
    funext i
    cases i using Fin.lastCases <;> simp
  map_smul' c a := by
    funext i
    cases i using Fin.lastCases <;> simp

@[simp]
theorem extend_castSucc (m : ℕ) (a : Fin m → M) (i : Fin m) :
    extend R M m a i.castSucc = a i := by
  simp [extend]

@[simp]
theorem extend_last (m : ℕ) (a : Fin m → M) :
    extend R M m a (Fin.last m) = 0 := by
  simp [extend]

/-- The normal contribution of tangential weight `i+1`, with zero residue. -/
def normalWeight (m : ℕ) : (Fin m → M) →ₗ[R] (Fin (m + 1) → M) where
  toFun a := Fin.cons 0 (fun i => -((i.val + 1) • a i))
  map_add' a b := by
    funext i
    cases i using Fin.cases <;> simp [add_comm]
  map_smul' c a := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      change -((i.val + 1) • (c • a i)) = c • (-((i.val + 1) • a i))
      rw [smul_neg]
      exact congrArg Neg.neg (smul_comm (i.val + 1) c (a i))

@[simp]
theorem normalWeight_zero (m : ℕ) (a : Fin m → M) :
    normalWeight R M m a 0 = 0 := by
  simp [normalWeight]

@[simp]
theorem normalWeight_succ (m : ℕ) (a : Fin m → M) (i : Fin m) :
    normalWeight R M m a i.succ = -((i.val + 1) • a i) := by
  simp [normalWeight]

/-- The weight operator respects increasing the pole bound. -/
theorem normalWeight_extend (m : ℕ) (a : Fin m → M) :
    normalWeight R M (m + 1) (extend R M m a) =
      extend R M (m + 1) (normalWeight R M m a) := by
  change (Fin.cons (0 : M)
    (fun i : Fin (m + 1) => -((i.val + 1) • extend R M m a i)) : Fin (m + 2) → M) =
      Fin.snoc (Fin.cons (0 : M) (fun i : Fin m => -((i.val + 1) • a i))) 0
  rw [← Fin.cons_snoc_eq_snoc_cons]
  congr 1
  funext i
  cases i using Fin.lastCases <;> simp

/-- Reversing an increasing-order numerator inclusion appends zero to Laurent weights. -/
theorem reverse_cons (m : ℕ) (a : Fin m → M) :
    (fun i : Fin (m + 1) => (Fin.cons (0 : M) a : Fin (m + 1) → M) i.rev) =
      extend R M m (fun i => a i.rev) := by
  funext i
  change (Fin.cons (0 : M) a : Fin (m + 1) → M) i.rev =
    (Fin.snoc (fun j => a j.rev) 0 : Fin (m + 1) → M) i
  exact Fin.cons_rev 0 a i

/-- Reversing `(T*partial_T-m)` gives the negative positive-weight operator. -/
theorem reverse_weightedNumerator (m : ℕ) (a : Fin m → M) :
    (fun i : Fin (m + 1) =>
      (Fin.snoc (fun j : Fin m => -((m - j.val) • a j)) 0 : Fin (m + 1) → M) i.rev) =
        normalWeight R M m (fun i => a i.rev) := by
  funext i
  rw [Fin.snoc_rev]
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [Fin.cons_succ, Function.comp_apply, normalWeight_succ]
    have h : m - i.rev.val = i.val + 1 := by
      simp only [Fin.val_rev]
      omega
    rw [h]

variable {M} {N : Type*} [AddCommGroup N] [Module R N]

/-- Apply a coefficient-linear map without changing the finite support. -/
def coefficientMap (L : M →ₗ[R] N) (m : ℕ) : (Fin m → M) →ₗ[R] (Fin m → N) :=
  LinearMap.pi (fun i => L.comp (LinearMap.proj i))

@[simp]
theorem coefficientMap_apply (L : M →ₗ[R] N) (m : ℕ) (a : Fin m → M) (i : Fin m) :
    coefficientMap R L m a i = L (a i) := rfl

/-- Coefficient maps commute with zero extension. -/
theorem coefficientMap_extend (L : M →ₗ[R] N) (m : ℕ) (a : Fin m → M) :
    coefficientMap R L (m + 1) (extend R M m a) =
      extend R N m (coefficientMap R L m a) := by
  funext i
  cases i using Fin.lastCases <;> simp

/-- Coefficient maps commute with the integer normal-weight operator. -/
theorem coefficientMap_normalWeight (L : M →ₗ[R] N) (m : ℕ) (a : Fin m → M) :
    coefficientMap R L (m + 1) (normalWeight R M m a) =
      normalWeight R N m (coefficientMap R L m a) := by
  funext i
  cases i using Fin.cases <;> simp

end Arrays

variable (G : ℕ → Type*) [∀ q, AddCommGroup (G q)] [∀ q, Module R (G q)]
variable (d : ∀ q, G q →ₗ[R] G (q + 1))

/-- The tangential differential appends a zero coefficient at the new pole bound. -/
def tangential (m q : ℕ) : (Fin m → G q) →ₗ[R] (Fin (m + 1) → G (q + 1)) :=
  (extend R (G (q + 1)) m).comp (coefficientMap R (d q) m)

@[simp]
theorem tangential_apply (m q : ℕ) (a : Fin m → G q) :
    tangential R G d m q a = Fin.snoc (fun i => d q (a i)) 0 := rfl

/-- Degree-zero polar coefficients have no normal source component. -/
def degreeZero (m : ℕ) : (Fin m → G 0) →ₗ[R]
    (Fin (m + 1) → G 1) × (Fin (m + 1) → G 0) :=
  (tangential R G d m 0).prod (normalWeight R (G 0) m)

/-- The positive-degree polar differential with normal-first sign. -/
def positive (m q : ℕ) : ((Fin m → G (q + 1)) × (Fin m → G q)) →ₗ[R]
    (Fin (m + 1) → G (q + 2)) × (Fin (m + 1) → G (q + 1)) :=
  ((tangential R G d m (q + 1)).comp (LinearMap.fst R _ _)).prod
    (((normalWeight R (G (q + 1)) m).comp (LinearMap.fst R _ _)) -
      (tangential R G d m q).comp (LinearMap.snd R _ _))

@[simp]
theorem degreeZero_apply (m : ℕ) (a : Fin m → G 0) :
    degreeZero R G d m a =
      (tangential R G d m 0 a, normalWeight R (G 0) m a) := rfl

@[simp]
theorem positive_apply (m q : ℕ) (a : Fin m → G (q + 1)) (b : Fin m → G q) :
    positive R G d m q (a, b) =
      (tangential R G d m (q + 1) a,
        normalWeight R (G (q + 1)) m a - tangential R G d m q b) := rfl

/-- Reversing the degree-zero numerator formula gives the finite polar differential. -/
theorem degreeZero_reverseNumerator (m : ℕ) (a : Fin m → G 0) :
    ((fun i : Fin (m + 1) =>
        (Fin.cons (0 : G 1) (fun j => d 0 (a j)) : Fin (m + 1) → G 1) i.rev),
      (fun i : Fin (m + 1) =>
        (Fin.snoc (fun j : Fin m => -((m - j.val) • a j)) 0 : Fin (m + 1) → G 0) i.rev)) =
      degreeZero R G d m (fun i => a i.rev) := by
  rw [reverse_cons R (G 1), reverse_weightedNumerator R (G 0), degreeZero_apply]
  rfl

/-- The increasing-order numerator differential and Laurent weight formula agree after reversal. -/
theorem positive_reverseNumerator (m q : ℕ) (a : Fin m → G (q + 1)) (b : Fin m → G q) :
    ((fun i : Fin (m + 1) =>
        (Fin.cons (0 : G (q + 2)) (fun j => d (q + 1) (a j)) : Fin (m + 1) → G (q + 2)) i.rev),
      (fun i : Fin (m + 1) =>
        (Fin.snoc (fun j : Fin m => -((m - j.val) • a j)) 0 : Fin (m + 1) → G (q + 1)) i.rev -
        (Fin.cons (0 : G (q + 1)) (fun j => d q (b j)) : Fin (m + 1) → G (q + 1)) i.rev)) =
      positive R G d m q ((fun i => a i.rev), (fun i => b i.rev)) := by
  apply Prod.ext
  · exact reverse_cons R (G (q + 2)) m (fun j => d (q + 1) (a j))
  · change
      (fun i : Fin (m + 1) =>
        (Fin.snoc (fun j : Fin m => -((m - j.val) • a j)) 0 : Fin (m + 1) → G (q + 1)) i.rev) -
      (fun i : Fin (m + 1) =>
        (Fin.cons (0 : G (q + 1)) (fun j => d q (b j)) : Fin (m + 1) → G (q + 1)) i.rev) = _
    rw [reverse_weightedNumerator R (G (q + 1)), reverse_cons R (G (q + 1))]
    rfl

/-- Increase the ordinary pole bound for positive-degree polar coefficients. -/
def includePositive (m q : ℕ) : ((Fin m → G (q + 1)) × (Fin m → G q)) →ₗ[R]
    (Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q) :=
  (extend R (G (q + 1)) m).prodMap (extend R (G q) m)

@[simp]
theorem includePositive_apply (m q : ℕ) (a : Fin m → G (q + 1)) (b : Fin m → G q) :
    includePositive R G m q (a, b) =
      (extend R (G (q + 1)) m a, extend R (G q) m b) := rfl

/-- The tangential differential respects the pole inclusions. -/
theorem tangential_extend (m q : ℕ) (a : Fin m → G q) :
    tangential R G d (m + 1) q (extend R (G q) m a) =
      extend R (G (q + 1)) (m + 1) (tangential R G d m q a) := by
  change extend R (G (q + 1)) (m + 1)
      (coefficientMap R (d q) (m + 1) (extend R (G q) m a)) = _
  rw [coefficientMap_extend]
  rfl

/-- The weight and coefficient derivatives commute with the shifted bounds. -/
theorem tangential_normalWeight (m q : ℕ) (a : Fin m → G q) :
    tangential R G d (m + 1) q (normalWeight R (G q) m a) =
      normalWeight R (G (q + 1)) (m + 1) (tangential R G d m q a) := by
  change extend R (G (q + 1)) (m + 1)
      (coefficientMap R (d q) (m + 1) (normalWeight R (G q) m a)) = _
  rw [coefficientMap_normalWeight]
  exact (normalWeight_extend R (G (q + 1)) m (coefficientMap R (d q) m a)).symm

variable (hd : ∀ q (x : G q), d (q + 1) (d q x) = 0)

include hd in
theorem tangential_sq (m q : ℕ) (a : Fin m → G q) :
    tangential R G d (m + 1) (q + 1) (tangential R G d m q a) = 0 := by
  change extend R (G (q + 2)) (m + 1)
      (coefficientMap R (d (q + 1)) (m + 1)
        (extend R (G (q + 1)) m (coefficientMap R (d q) m a))) = 0
  rw [coefficientMap_extend]
  have h : coefficientMap R (d (q + 1)) m (coefficientMap R (d q) m a) = 0 := by
    funext i
    exact hd q (a i)
  rw [h, map_zero, map_zero]

include hd in
/-- Square zero at the degree-zero boundary, including every finite pole bound. -/
theorem positive_degreeZero (m : ℕ) (a : Fin m → G 0) :
    positive R G d (m + 1) 0 (degreeZero R G d m a) = 0 := by
  apply Prod.ext
  · exact tangential_sq R G d hd m 0 a
  · change normalWeight R (G 1) (m + 1) (tangential R G d m 0 a) -
      tangential R G d (m + 1) 0 (normalWeight R (G 0) m a) = 0
    rw [tangential_normalWeight, sub_self]

include hd in
/-- Square zero in positive degree for the finite polar coefficient model. -/
theorem positive_sq (m q : ℕ) (x : (Fin m → G (q + 1)) × (Fin m → G q)) :
    positive R G d (m + 1) (q + 1) (positive R G d m q x) = 0 := by
  rcases x with ⟨a, b⟩
  apply Prod.ext
  · exact tangential_sq R G d hd m (q + 1) a
  · change normalWeight R (G (q + 2)) (m + 1) (tangential R G d m (q + 1) a) -
      tangential R G d (m + 1) (q + 1)
        (normalWeight R (G (q + 1)) m a - tangential R G d m q b) = 0
    rw [map_sub, tangential_normalWeight, tangential_sq R G d hd, sub_zero, sub_self]

/-- Degree-zero differentiation commutes with increasing the pole bound. -/
theorem degreeZero_extend (m : ℕ) (a : Fin m → G 0) :
    degreeZero R G d (m + 1) (extend R (G 0) m a) =
      includePositive R G (m + 1) 0 (degreeZero R G d m a) := by
  apply Prod.ext
  · exact tangential_extend R G d m 0 a
  · exact normalWeight_extend R (G 0) m a

/-- Positive-degree differentiation commutes with the pole-stage maps. -/
theorem positive_includePositive (m q : ℕ)
    (x : (Fin m → G (q + 1)) × (Fin m → G q)) :
    positive R G d (m + 1) q (includePositive R G m q x) =
      includePositive R G (m + 1) (q + 1) (positive R G d m q x) := by
  rcases x with ⟨a, b⟩
  apply Prod.ext
  · exact tangential_extend R G d m (q + 1) a
  · change normalWeight R (G (q + 1)) (m + 1) (extend R (G (q + 1)) m a) -
      tangential R G d (m + 1) q (extend R (G q) m b) =
      extend R (G (q + 1)) (m + 1)
        (normalWeight R (G (q + 1)) m a - tangential R G d m q b)
    rw [normalWeight_extend, tangential_extend, map_sub]

/-- Weight zero is the normal residue coefficient. -/
def residue (m q : ℕ) :
    ((Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q)) →ₗ[R] G q :=
  (LinearMap.proj 0).comp (LinearMap.snd R _ _)

@[simp]
theorem residue_apply (m q : ℕ)
    (x : (Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q)) :
    residue R G m q x = x.2 0 := rfl

/-- The residue differential carries the negative coefficient sign. -/
theorem residue_positive (m q : ℕ)
    (x : (Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q)) :
    residue R G (m + 1) (q + 1) (positive R G d (m + 1) q x) =
      -d q (residue R G m q x) := by
  rcases x with ⟨a, b⟩
  change normalWeight R (G (q + 1)) (m + 1) a 0 -
      (Fin.snoc (fun i => d q (b i)) 0 : Fin (m + 2) → G (q + 1)) 0 = -d q (b 0)
  simp

/-- A differentiated polar function has zero normal residue. -/
theorem residue_degreeZero (m : ℕ) (a : Fin m → G 0) :
    residue R G m 0 (degreeZero R G d m a) = 0 := normalWeight_zero R (G 0) m a

/-- Pole inclusion preserves the residue. -/
theorem residue_includePositive (m q : ℕ)
    (x : (Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q)) :
    residue R G (m + 1) q (includePositive R G (m + 1) q x) =
      residue R G m q x := by
  change (Fin.snoc x.2 0 : Fin (m + 2) → G q) 0 = x.2 0
  simp

/-- The pair at positive weight `i+1`; the absent top normal term is zero. -/
def weightComponent (m q : ℕ) (i : Fin m) :
    ((Fin m → G (q + 1)) × (Fin m → G q)) →ₗ[R] G (q + 1) × G q :=
  ((LinearMap.proj i).comp (LinearMap.fst R _ _)).prod
    (((LinearMap.proj i.succ).comp (extend R (G q) m)).comp (LinearMap.snd R _ _))

@[simp]
theorem weightComponent_apply (m q : ℕ) (i : Fin m)
    (x : (Fin m → G (q + 1)) × (Fin m → G q)) :
    weightComponent R G m q i x = (x.1 i, extend R (G q) m x.2 i.succ) := rfl

/-- Each old positive weight is preserved by the pole inclusion. -/
theorem weightComponent_includePositive (m q : ℕ) (i : Fin m)
    (x : (Fin m → G (q + 1)) × (Fin m → G q)) :
    weightComponent R G (m + 1) q i.castSucc (includePositive R G m q x) =
      weightComponent R G m q i x := by
  rcases x with ⟨a, b⟩
  simp only [includePositive_apply, weightComponent_apply, extend_castSucc,
    Fin.succ_castSucc]

/-- Pole inclusion adds no new highest positive weight. -/
theorem weightComponent_last_includePositive (m q : ℕ)
    (x : (Fin m → G (q + 1)) × (Fin m → G q)) :
    weightComponent R G (m + 1) q (Fin.last m) (includePositive R G m q x) = 0 := by
  rcases x with ⟨a, b⟩
  simp only [includePositive_apply, weightComponent_apply, extend_last, Fin.succ_last]
  rfl

/-- The finite differential restricts to the integral normal-first weight matrix. -/
theorem weightComponent_positive (m q : ℕ) (i : Fin m)
    (x : (Fin m → G (q + 1)) × (Fin m → G q)) :
    weightComponent R G (m + 1) (q + 1) i.castSucc (positive R G d m q x) =
      WeightedCoefficientHomotopy.positive R G d ((i.val + 1 : ℕ) : R) q
        (weightComponent R G m q i x) := by
  rcases x with ⟨a, b⟩
  apply Prod.ext
  · change (Fin.snoc (fun j => d (q + 1) (a j)) 0 : Fin (m + 1) → G (q + 2))
      i.castSucc = d (q + 1) (a i)
    simp
  · change extend R (G (q + 1)) (m + 1)
      (normalWeight R (G (q + 1)) m a - tangential R G d m q b) i.castSucc.succ =
        -((i.val + 1 : ℕ) : R) • a i - d q (extend R (G q) m b i.succ)
    rw [Fin.succ_castSucc, extend_castSucc]
    change normalWeight R (G (q + 1)) m a i.succ - tangential R G d m q b i.succ = _
    rw [normalWeight_succ]
    have h := congrFun (coefficientMap_extend R (d q) m b) i.succ
    change d q (extend R (G q) m b i.succ) = tangential R G d m q b i.succ at h
    rw [← h, neg_smul, Nat.cast_smul_eq_nsmul]

/-- The degree-zero weight formula uses the same finite support convention. -/
theorem weightComponent_degreeZero (m : ℕ) (i : Fin m) (a : Fin m → G 0) :
    weightComponent R G (m + 1) 0 i.castSucc (degreeZero R G d m a) =
      WeightedCoefficientHomotopy.degreeZero R G d ((i.val + 1 : ℕ) : R) (a i) := by
  apply Prod.ext
  · change (Fin.snoc (fun j => d 0 (a j)) 0 : Fin (m + 1) → G 1) i.castSucc = d 0 (a i)
    simp
  · change extend R (G 0) (m + 1) (normalWeight R (G 0) m a) i.castSucc.succ =
      -((i.val + 1 : ℕ) : R) • a i
    rw [Fin.succ_castSucc, extend_castSucc, normalWeight_succ, neg_smul,
      Nat.cast_smul_eq_nsmul]

/-- Differentiation creates no highest tangential weight at its new bound. -/
theorem weightComponent_last_positive (m q : ℕ)
    (x : (Fin m → G (q + 1)) × (Fin m → G q)) :
    weightComponent R G (m + 1) (q + 1) (Fin.last m) (positive R G d m q x) = 0 := by
  rcases x with ⟨a, b⟩
  simp only [positive_apply, weightComponent_apply, tangential_apply, Fin.snoc_last,
    Fin.succ_last, extend_last]
  rfl

theorem weightComponent_last_degreeZero (m : ℕ) (a : Fin m → G 0) :
    weightComponent R G (m + 1) 0 (Fin.last m) (degreeZero R G d m a) = 0 := by
  simp only [degreeZero_apply, weightComponent_apply, tangential_apply, Fin.snoc_last,
    Fin.succ_last, extend_last]
  rfl

/-- The residue and the positive weights detect every finite polar coefficient. -/
theorem ext_weights (m q : ℕ)
    (x y : (Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q))
    (hr : residue R G m q x = residue R G m q y)
    (hw : ∀ i, weightComponent R G (m + 1) q i x = weightComponent R G (m + 1) q i y) :
    x = y := by
  apply Prod.ext
  · funext i
    exact congrArg Prod.fst (hw i)
  · funext i
    cases i using Fin.cases with
    | zero => exact hr
    | succ i =>
      have h := congrArg Prod.snd (hw i.castSucc)
      simpa only [weightComponent_apply, Fin.succ_castSucc, extend_castSucc] using h

/-- Closedness is exactly closed residue plus closed positive-weight pairs. -/
theorem positive_eq_zero_iff (m q : ℕ)
    (x : (Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q)) :
    positive R G d (m + 1) q x = 0 ↔
      d q (residue R G m q x) = 0 ∧
      ∀ i, WeightedCoefficientHomotopy.positive R G d ((i.val + 1 : ℕ) : R) q
        (weightComponent R G (m + 1) q i x) = 0 := by
  constructor
  · intro hx
    constructor
    · have h := congrArg (residue R G (m + 1) (q + 1)) hx
      simpa only [residue_positive, map_zero, neg_eq_zero] using h
    · intro i
      have h := congrArg (weightComponent R G (m + 2) (q + 1) i.castSucc) hx
      simpa only [weightComponent_positive, map_zero] using h
  · rintro ⟨hr, hw⟩
    apply ext_weights R G (m + 1) (q + 1)
    · rw [residue_positive, hr, neg_zero, map_zero]
    · intro i
      cases i using Fin.lastCases with
      | last => rw [weightComponent_last_positive, map_zero]
      | cast i => rw [weightComponent_positive, hw, map_zero]

end Projective.PolarCoefficientComplex
