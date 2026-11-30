import PoleReduction.DifferentialForms.ControlledReductionCost
import PoleReduction.DifferentialForms.RecursiveReductionCost
import PoleReduction.DifferentialForms.GradedMonomialBasis
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic

noncomputable section
open scoped BigOperators

namespace Projective.OperationCount
open Projective.Koszul Projective.DifferentialForms

variable {R : Type*} [CommRing R]

def run {s : ℕ} (step : ℕ → (Fin s → R) → Counted (Fin s → R))
    (v : Fin s → R) : ℕ → Counted (Fin s → R)
  | 0 => ret v
  | k + 1 => bind (run step v k) (step k)

def mathematicalRun {V : Type*} (step : ℕ → V → V) (v : V) : ℕ → V
  | 0 => v
  | k + 1 => step k (mathematicalRun step v k)

theorem run_value {s : ℕ} (step : ℕ → (Fin s → R) → Counted (Fin s → R))
    (v : Fin s → R) (k : ℕ) :
    (run step v k).value = mathematicalRun (fun j w => (step j w).value) v k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [run, bind, mathematicalRun, ih]

theorem run_linearMap {s : ℕ} {V : Type*} [AddCommGroup V] [Module R V]
    (b : Module.Basis (Fin s) R V)
    (step : ℕ → (Fin s → R) → Counted (Fin s → R)) (f : ℕ → V →ₗ[R] V)
    (hstep : ∀ j v, (step j (fun i => b.repr v i)).value = fun i => b.repr (f j v) i)
    (v : V) (k : ℕ) :
    (run step (fun i => b.repr v i) k).value =
      fun i => b.repr (mathematicalRun (fun j => f j) v k) i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run, bind, mathematicalRun, ih]
    exact hstep k _

theorem run_cost {s c : ℕ} (step : ℕ → (Fin s → R) → Counted (Fin s → R))
    (hcost : ∀ j v, (step j v).cost = c) (v : Fin s → R) (k : ℕ) :
    (run step v k).cost = k * c := by
  induction k with
  | zero => simp [run, ret]
  | succ k ih => simp [run, bind, ih, hcost, Nat.succ_mul]

theorem run_polynomial_cost {s t : ℕ}
    (C : ℕ → Fin t → Matrix (Fin s) (Fin s) R) (x : ℕ → R)
    (v : Fin s → R) (k : ℕ) :
    (run (fun j => polynomialStep (C j) (x j)) v k).cost =
      k * (2 * (t + 1) * s ^ 2) := by
  exact run_cost _ (fun j w => polynomialStep_cost (C j) (x j) w) v k

theorem run_affine_cost {s : ℕ}
    (A B : ℕ → Matrix (Fin s) (Fin s) R) (x : ℕ → R) (v : Fin s → R) (k : ℕ) :
    (run (fun j => affineStep (A j) (B j) (x j)) v k).cost = k * (4 * s ^ 2) := by
  exact run_cost _ (fun j w => affineStep_cost (A j) (B j) (x j) w) v k

theorem run_factorial_class {s : ℕ} {H : Type*} [AddCommMonoid H]
    (step : ℕ → (Fin s → R) → Counted (Fin s → R))
    (cl : ℕ → (Fin s → R) → H) (top k : ℕ) (hk : k < top)
    (hstep : ∀ j, j < k → ∀ v,
      (top - j - 1) • cl j v = cl (j + 1) (step j v).value)
    (v : Fin s → R) :
    (top - k - 1).factorial • cl k (run step v k).value =
      (top - 1).factorial • cl 0 v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < top := by omega
    have hi := ih hk' (fun j hj => hstep j (by omega))
    change (top - (k + 1) - 1).factorial •
      cl (k + 1) (step k (run step v k).value).value = _
    rw [← hstep k (by omega), ← mul_nsmul]
    have hs : top - k - 1 = (top - (k + 1) - 1) + 1 := by omega
    rw [hs, ← Nat.factorial_succ, ← hs]
    exact hi

abbrev ExpansionTerm (n d N : ℕ) :=
  (j : Fin N) × degreeMonomials (Fin (n + 2)) ((d * j.val : ℕ) : ℤ)

instance expansionTermFintype (n d N : ℕ) : Fintype (ExpansionTerm n d N) :=
  Fintype.ofFinite _

def poleSteps (n p m j : ℕ) : ℕ := p * (m + j) - (n + 1)

theorem poleSteps_exact {n p m j : ℕ} (hp : n + 1 < p) (hm : 1 ≤ m) :
    poleSteps n p m j + (n + 1) = p * (m + j) := by
  unfold poleSteps
  apply Nat.sub_add_cancel
  have : p ≤ p * (m + j) := by nlinarith
  omega

theorem poleSteps_le {n p m N j : ℕ} (hm : m ≤ n + 1) (hN : 1 ≤ N) (hj : j < N) :
    poleSteps n p m j ≤ p * (n + 1) * N := by
  unfold poleSteps
  apply (Nat.sub_le _ _).trans
  have : m + j ≤ (n + 1) * N := by nlinarith
  nlinarith

theorem expansionTerm_card_le (n d N : ℕ) (hd : 0 < d) :
    Fintype.card (ExpansionTerm n d N) ≤ (d * N + 1) ^ (n + 2) := by
  classical
  have hdegree (e : ExpansionTerm n d N) : e.2.val.degree = d * e.1.val := by
    have h := e.2.property
    rw [weight_one_int] at h
    exact_mod_cast h
  let emb (e : ExpansionTerm n d N) : Fin (n + 2) → Fin (d * N + 1) :=
    fun i => ⟨e.2.val i, by
      have hi := Finsupp.le_degree i e.2.val
      rw [hdegree] at hi
      have hj := e.1.isLt
      have : d * e.1.val ≤ d * N := Nat.mul_le_mul_left d (by omega)
      omega⟩
  have hinj : Function.Injective emb := by
    intro a b hab
    have hv : a.2.val = b.2.val :=
      Finsupp.ext fun i => congrArg Fin.val (congrFun hab i)
    have hj : a.1 = b.1 := by
      apply Fin.ext
      have hh : d * a.1.val = d * b.1.val :=
        (hdegree a).symm.trans ((congrArg Finsupp.degree hv).trans (hdegree b))
      exact Nat.eq_of_mul_eq_mul_left hd hh
    cases a with
    | mk ja ua =>
      cases b with
      | mk jb ub =>
        dsimp only at hj hv
        subst jb
        congr 1
        exact Subtype.ext hv
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective emb hinj

theorem expansionTerm_card_polynomial (n d N : ℕ) (hd : 0 < d) (hN : 1 ≤ N) :
    Fintype.card (ExpansionTerm n d N) ≤
      2 ^ (n + 2) * d ^ (n + 2) * N ^ (n + 2) := by
  calc
    _ ≤ (d * N + 1) ^ (n + 2) := expansionTerm_card_le n d N hd
    _ ≤ (2 * d * N) ^ (n + 2) := by
      gcongr
      nlinarith
    _ = _ := by rw [mul_pow, mul_pow]

def tabulateType {α β : Type*} [Fintype α] (f : α → Counted β) : Counted (α → β) :=
  bind (tabulate fun i => f ((Fintype.equivFin α).symm i)) fun v =>
    ret (fun a => v (Fintype.equivFin α a))

theorem tabulateType_value {α β : Type*} [Fintype α] (f : α → Counted β) :
    (tabulateType f).value = fun i => (f i).value := by
  simp [tabulateType, bind, ret, tabulate_value]

theorem tabulateType_cost {α β : Type*} [Fintype α] (f : α → Counted β) :
    (tabulateType f).cost = ∑ i, (f i).cost := by
  simp only [tabulateType, bind, ret, Nat.add_zero, tabulate_cost]
  exact (Fintype.equivFin α).symm.sum_comp (fun i => (f i).cost)

def reductionBatch {n d N s : ℕ} (p m : ℕ)
    (step : ExpansionTerm n d N → ℕ → (Fin s → R) → Counted (Fin s → R))
    (v : ExpansionTerm n d N → Fin s → R) : Counted (ExpansionTerm n d N → Fin s → R) :=
  tabulateType fun e => run (step e) (v e) (poleSteps n p m e.1.val)

theorem reductionBatch_value {n d N s : ℕ} (p m : ℕ)
    (step : ExpansionTerm n d N → ℕ → (Fin s → R) → Counted (Fin s → R))
    (v : ExpansionTerm n d N → Fin s → R) (e : ExpansionTerm n d N) :
    (reductionBatch p m step v).value e =
      mathematicalRun (fun j w => (step e j w).value) (v e) (poleSteps n p m e.1.val) :=
  by
    simp only [reductionBatch, tabulateType_value, run_value]

theorem reductionBatch_cost {n d N s c : ℕ} (p m : ℕ)
    (step : ExpansionTerm n d N → ℕ → (Fin s → R) → Counted (Fin s → R))
    (hcost : ∀ e j v, (step e j v).cost = c)
    (v : ExpansionTerm n d N → Fin s → R) :
    (reductionBatch p m step v).cost =
      (∑ e : ExpansionTerm n d N, poleSteps n p m e.1.val) * c := by
  simp only [reductionBatch, tabulateType_cost, run_cost _ (hcost _)]
  exact (Finset.sum_mul _ _ _).symm

theorem reductionBatch_bound {n d N s c p m : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (hm : m ≤ n + 1)
    (step : ExpansionTerm n d N → ℕ → (Fin s → R) → Counted (Fin s → R))
    (hcost : ∀ e j v, (step e j v).cost = c)
    (v : ExpansionTerm n d N → Fin s → R) :
    (reductionBatch p m step v).cost ≤
      2 ^ (n + 2) * (n + 1) * p * N ^ (n + 3) * d ^ (n + 2) * c := by
  rw [reductionBatch_cost p m step hcost v]
  have hsum : (∑ e : ExpansionTerm n d N, poleSteps n p m e.1.val) ≤
      Fintype.card (ExpansionTerm n d N) * (p * (n + 1) * N) := by
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      Finset.sum_le_sum (fun (e : ExpansionTerm n d N) (_ : e ∈ Finset.univ) =>
        poleSteps_le (p := p) hm hN e.1.isLt)
  calc
    _ ≤ (2 ^ (n + 2) * d ^ (n + 2) * N ^ (n + 2)) *
        (p * (n + 1) * N) * c :=
      Nat.mul_le_mul_right c (hsum.trans
        (Nat.mul_le_mul_right _ (expansionTerm_card_polynomial n d N hd hN)))
    _ = _ := by rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]; ring

theorem nondegenerate_reduction_phase_bound {n d N p m : ℕ}
    (hd : 0 < d) (hN : 1 ≤ N) (hm : m ≤ n + 1)
    (C : ExpansionTerm n d N → ℕ → Fin (n + 3) →
      Matrix (Fin (d ^ (n + 1))) (Fin (d ^ (n + 1))) R)
    (x : ExpansionTerm n d N → ℕ → R)
    (v : ExpansionTerm n d N → Fin (d ^ (n + 1)) → R) :
    (reductionBatch p m (fun e j => polynomialStep (C e j) (x e j)) v).cost ≤
      2 ^ (n + 3) * (n + 1) * (n + 4) * p * N ^ (n + 3) * d ^ (3 * n + 4) :=
  by
    have h := reductionBatch_bound (p := p) hd hN hm
      (fun e j => polynomialStep (C e j) (x e j))
      (fun e j v => polynomialStep_cost (C e j) (x e j) v) v
    apply h.trans_eq
    rw [show 3 * n + 4 = (n + 2) + (n + 1) * 2 by omega]
    simp only [pow_add, pow_mul]
    ring

theorem controlled_reduction_phase_bound {n d N p m : ℕ}
    (hd : 0 < d) (hN : 1 ≤ N) (hm : m ≤ n + 1)
    (A B : ExpansionTerm n d N → ℕ →
      Matrix (Fin (((n + 1) * d).choose (n + 1))) (Fin (((n + 1) * d).choose (n + 1))) R)
    (x : ExpansionTerm n d N → ℕ → R)
    (v : ExpansionTerm n d N → Fin (((n + 1) * d).choose (n + 1)) → R) :
    (reductionBatch p m (fun e j => affineStep (A e j) (B e j) (x e j)) v).cost ≤
      2 ^ (n + 4) * (n + 1) * p * N ^ (n + 3) * d ^ (n + 2) *
        (((n + 1) * d).choose (n + 1)) ^ 2 := by
  have h := reductionBatch_bound (p := p) hd hN hm
    (fun e j => affineStep (A e j) (B e j) (x e j))
    (fun e j v => affineStep_cost (A e j) (B e j) (x e j) v) v
  apply h.trans_eq
  rw [show n + 4 = (n + 2) + 2 by omega, pow_add]
  ring

theorem nondegenerate_batch_model {n d r N p m : ℕ}
    (hd : 0 < d) (hN : 1 ≤ N) (hm : m ≤ n + 1)
    {f : MvPolynomial (Fin (n + 2)) R} (spl : RecursiveSplittings f d r)
    (b : Module.Basis (Fin (d ^ (n + 1))) R
      ((i : Fin (n + 2)) → RecursiveComplement spl i.val))
    (shift : ExpansionTerm n d N → ℕ → Fin (n + 2) →₀ ℕ)
    (hshift : ∀ e j, (shift e j).degree = d)
    (c w : ExpansionTerm n d N → ℕ → Fin (n + 2) → R)
    (x : ExpansionTerm n d N → ℕ → R) :
    ∃ C : ExpansionTerm n d N → ℕ → Fin (n + 3) →
      Matrix (Fin (d ^ (n + 1))) (Fin (d ^ (n + 1))) R,
      ∀ init : ExpansionTerm n d N → ((i : Fin (n + 2)) → RecursiveComplement spl i.val),
        (∀ e, (reductionBatch p m (fun e j => polynomialStep (C e j) (x e j))
            (fun e i => b.repr (init e) i)).value e =
          fun i => b.repr
            (mathematicalRun (fun j => recursiveReduction spl (shift e j) (hshift e j)
              (fun z => c e j z + x e j * w e j z) (n + 1))
              (init e) (poleSteps n p m e.1.val)) i) ∧
        (reductionBatch p m (fun e j => polynomialStep (C e j) (x e j))
          (fun e i => b.repr (init e) i)).cost ≤
            2 ^ (n + 3) * (n + 1) * (n + 4) * p * N ^ (n + 3) * d ^ (3 * n + 4) :=
  by
    classical
    choose C hC using fun e j =>
      recursive_line_coefficients spl (shift e j) (hshift e j) (n + 1)
        (d ^ (n + 1)) b (c e j) (w e j)
    refine ⟨C, fun init => ⟨?_, ?_⟩⟩
    · intro e
      simp only [reductionBatch, tabulateType_value]
      refine run_linearMap b (fun j => polynomialStep (C e j) (x e j))
        (fun j => recursiveReduction spl (shift e j) (hshift e j)
          (fun z => c e j z + x e j * w e j z) (n + 1)) ?_ (init e) _
      intro j g
      rw [polynomialStep_value, hC]
      exact LinearMap.toMatrix_mulVec_repr b b _ g
    · exact nondegenerate_reduction_phase_bound hd hN hm C x _

end Projective.OperationCount
