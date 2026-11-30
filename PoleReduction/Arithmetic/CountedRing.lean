import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace Projective.OperationCount

structure Counted (α : Type*) where
  value : α
  cost : ℕ

def ret {α : Type*} (x : α) : Counted α := ⟨x, 0⟩

def bind {α β : Type*} (x : Counted α) (f : α → Counted β) : Counted β :=
  let y := f x.value
  ⟨y.value, x.cost + y.cost⟩

variable {R : Type*} [CommRing R]

def add (x y : R) : Counted R := ⟨x + y, 1⟩
def mul (x y : R) : Counted R := ⟨x * y, 1⟩
def sub (x y : R) : Counted R := ⟨x - y, 1⟩

def tabulate {α : Type*} : {k : ℕ} → (Fin k → Counted α) → Counted (Fin k → α)
  | 0, _ => ret Fin.elim0
  | k + 1, f => bind (f 0) fun x =>
      bind (tabulate (fun i : Fin k => f i.succ)) fun xs => ret (Fin.cons x xs)

def dot : {k : ℕ} → (Fin k → R) → (Fin k → R) → Counted R
  | 0, _, _ => ret 0
  | k + 1, x, y => bind (mul (x 0) (y 0)) fun a =>
      bind (dot (fun i : Fin k => x i.succ) (fun i => y i.succ)) fun b => add a b

def matVec {r c : ℕ} (A : Matrix (Fin r) (Fin c) R) (v : Fin c → R) :
    Counted (Fin r → R) := tabulate fun i => dot (A i) v

def horner : {t : ℕ} → (Fin t → R) → R → Counted R
  | 0, _, _ => ret 0
  | t + 1, c, x => bind (horner (fun i : Fin t => c i.succ) x) fun y =>
      bind (mul x y) fun z => add (c 0) z

def polynomialMatrix {s t : ℕ} (C : Fin t → Matrix (Fin s) (Fin s) R) (x : R) :
    Matrix (Fin s) (Fin s) R := fun i j => ∑ k, C k i j * x ^ k.val

def evalMatrix {s t : ℕ} (C : Fin t → Matrix (Fin s) (Fin s) R) (x : R) :
    Counted (Matrix (Fin s) (Fin s) R) :=
  tabulate fun i => tabulate fun j => horner (fun k => C k i j) x

def polynomialStep {s t : ℕ} (C : Fin t → Matrix (Fin s) (Fin s) R)
    (x : R) (v : Fin s → R) : Counted (Fin s → R) :=
  bind (evalMatrix C x) fun A => matVec A v

def affineStep {s : ℕ} (A B : Matrix (Fin s) (Fin s) R)
    (x : R) (v : Fin s → R) : Counted (Fin s → R) :=
  bind (tabulate fun i => tabulate fun j =>
    bind (mul x (B i j)) fun y => add (A i j) y) fun M => matVec M v

theorem tabulate_value {α : Type*} {k : ℕ} (f : Fin k → Counted α) :
    (tabulate f).value = fun i => (f i).value := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    simp only [tabulate, bind, ret, ih]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem tabulate_cost {α : Type*} {k : ℕ} (f : Fin k → Counted α) :
    (tabulate f).cost = ∑ i, (f i).cost := by
  induction k with
  | zero => simp [tabulate, ret]
  | succ k ih => simp [tabulate, bind, ret, ih, Fin.sum_univ_succ]

theorem dot_value {k : ℕ} (x y : Fin k → R) :
    (dot x y).value = ∑ i, x i * y i := by
  induction k with
  | zero => simp [dot, ret]
  | succ k ih => simp [dot, bind, mul, add, ih, Fin.sum_univ_succ]

theorem dot_cost {k : ℕ} (x y : Fin k → R) :
    (dot x y).cost = 2 * k := by
  induction k with
  | zero => simp [dot, ret]
  | succ k ih =>
    simp [dot, bind, mul, add, ih]
    omega

theorem matVec_value {r c : ℕ} (A : Matrix (Fin r) (Fin c) R) (v : Fin c → R) :
    (matVec A v).value = A.mulVec v := by
  rw [matVec, tabulate_value]
  funext i
  exact dot_value (A i) v

theorem matVec_cost {r c : ℕ} (A : Matrix (Fin r) (Fin c) R) (v : Fin c → R) :
    (matVec A v).cost = 2 * r * c := by
  simp [matVec, tabulate_cost, dot_cost]
  ring

theorem matVec_linearMap {s : ℕ} {V : Type*} [AddCommGroup V] [Module R V]
    (b : Module.Basis (Fin s) R V) (f : V →ₗ[R] V) (v : V) :
    (matVec (LinearMap.toMatrix b b f) (fun i => b.repr v i)).value =
      fun i => b.repr (f v) i := by
  simpa only [matVec_value] using LinearMap.toMatrix_mulVec_repr b b f v

theorem horner_value {t : ℕ} (c : Fin t → R) (x : R) :
    (horner c x).value = ∑ i, c i * x ^ i.val := by
  induction t with
  | zero => simp [horner, ret]
  | succ t ih =>
    simp only [horner, bind, mul, add, ih, Fin.sum_univ_succ,
      Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

theorem horner_cost {t : ℕ} (c : Fin t → R) (x : R) :
    (horner c x).cost = 2 * t := by
  induction t with
  | zero => simp [horner, ret]
  | succ t ih =>
    simp [horner, bind, mul, add, ih]
    omega

theorem polynomialStep_value {s t : ℕ} (C : Fin t → Matrix (Fin s) (Fin s) R)
    (x : R) (v : Fin s → R) :
    (polynomialStep C x v).value = (polynomialMatrix C x).mulVec v := by
  change (matVec (evalMatrix C x).value v).value = _
  rw [matVec_value]
  congr 1
  simp only [evalMatrix, tabulate_value, horner_value]
  rfl

theorem polynomialStep_cost {s t : ℕ} (C : Fin t → Matrix (Fin s) (Fin s) R)
    (x : R) (v : Fin s → R) :
    (polynomialStep C x v).cost = 2 * (t + 1) * s ^ 2 := by
  simp [polynomialStep, bind, evalMatrix, tabulate_cost, horner_cost, matVec_cost]
  ring

theorem affineStep_value {s : ℕ} (A B : Matrix (Fin s) (Fin s) R)
    (x : R) (v : Fin s → R) :
    (affineStep A B x v).value = (A + x • B).mulVec v := by
  let M : Counted (Matrix (Fin s) (Fin s) R) := tabulate fun i => tabulate fun j =>
    bind (mul x (B i j)) fun y => add (A i j) y
  change (matVec M.value v).value = _
  rw [matVec_value]
  congr 1
  dsimp only [M]
  simp only [tabulate_value, bind, mul, add]
  rfl

theorem affineStep_cost {s : ℕ} (A B : Matrix (Fin s) (Fin s) R)
    (x : R) (v : Fin s → R) :
    (affineStep A B x v).cost = 4 * s ^ 2 := by
  let M : Counted (Matrix (Fin s) (Fin s) R) := tabulate fun i => tabulate fun j =>
    bind (mul x (B i j)) fun y => add (A i j) y
  change M.cost + (matVec M.value v).cost = _
  rw [matVec_cost]
  dsimp only [M]
  simp only [tabulate_cost, bind, mul, add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

end Projective.OperationCount
