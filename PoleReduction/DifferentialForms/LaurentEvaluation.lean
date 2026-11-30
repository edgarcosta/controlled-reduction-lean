import PoleReduction.DifferentialForms.ControlledRow
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Evaluation of the stored Laurent coefficients at actual invertible coordinates -/

noncomputable section
open scoped BigOperators

namespace CHK

variable {ι : Type*} [Fintype ι]
variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- A signed monomial is a unit when all its coordinates are units. -/
def monomialUnit (x : ι → Aˣ) (v : ι → ℤ) : Aˣ := ∏ i, x i ^ v i

/-- The value of a signed monomial in the actual coefficient algebra. -/
def monomial (x : ι → Aˣ) (v : ι → ℤ) : A := monomialUnit A x v

@[simp] theorem monomial_zero (x : ι → Aˣ) : monomial A x 0 = 1 := by
  simp [monomial, monomialUnit]

@[simp] theorem monomial_add (x : ι → Aˣ) (v w : ι → ℤ) :
    monomial A x (v + w) = monomial A x v * monomial A x w := by
  simp [monomial, monomialUnit, zpow_add, Finset.prod_mul_distrib]

theorem monomial_eq_prod (x : ι → Aˣ) (v : ι → ℤ) :
    monomial A x v = ∏ i, ((x i ^ v i : Aˣ) : A) :=
  map_prod (Units.coeHom A) _ _

theorem monomial_isUnit (x : ι → Aˣ) (v : ι → ℤ) : IsUnit (monomial A x v) :=
  (monomialUnit A x v).isUnit

@[simp] theorem monomial_single [DecidableEq ι] (x : ι → Aˣ) (i : ι) (z : ℤ) :
    monomial A x (Pi.single i z) = ((x i ^ z : Aˣ) : A) := by
  classical
  simp [monomial_eq_prod, Pi.single_apply, apply_ite]

/-- The multiplicative map that evaluates lattice exponents. -/
def monomialHom (x : ι → Aˣ) : Multiplicative (ι → ℤ) →* A where
  toFun v := monomial A x v.toAdd
  map_one' := monomial_zero A x
  map_mul' v w := monomial_add A x v.toAdd w.toAdd

/-- Evaluation of the actual Laurent group algebra. -/
def evalAlgHom (x : ι → Aˣ) : AddMonoidAlgebra R (ι → ℤ) →ₐ[R] A :=
  AddMonoidAlgebra.lift R A (ι → ℤ) (monomialHom A x)

/-- Evaluation on the finite coefficient arrays used by the stored CHK row. -/
def eval (x : ι → Aˣ) : ((ι → ℤ) →₀ R) →ₗ[R] A :=
  Finsupp.linearCombination R (monomial A x)

theorem eval_apply (x : ι → Aˣ) (g : (ι → ℤ) →₀ R) :
    eval R A x g = g.sum (fun v c => c • monomial A x v) := rfl

theorem eval_eq_evalAlgHom (x : ι → Aˣ) (g : (ι → ℤ) →₀ R) :
    eval R A x g = evalAlgHom R A x (AddMonoidAlgebra.ofCoeff g) := by
  rw [eval_apply, evalAlgHom, AddMonoidAlgebra.lift_apply]
  rfl

@[simp] theorem eval_single (x : ι → Aˣ) (v : ι → ℤ) (c : R) :
    eval R A x (Finsupp.single v c) = c • monomial A x v :=
  Finsupp.linearCombination_single _ _ _

/-- Evaluation respects the actual convolution product of Laurent polynomials. -/
theorem eval_mul (x : ι → Aˣ) (g h : (ι → ℤ) →₀ R) :
    eval R A x ((AddMonoidAlgebra.ofCoeff g * AddMonoidAlgebra.ofCoeff h).coeff) =
      eval R A x g * eval R A x h := by
  simp only [eval_eq_evalAlgHom, AddMonoidAlgebra.ofCoeff_coeff, map_mul]

theorem eval_laurent (x : ι → Aˣ) {s : Finset (ι → ℤ)} (g : s → R) :
    eval R A x (laurent g) = ∑ v : s, g v • monomial A x v := by
  classical
  rw [eval, laurent, Finsupp.linearCombination_onFinset]
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro v _
  simp only [v.property, dite_true]

/-- Support containment makes the stored shift exactly multiplication by its Laurent monomial. -/
theorem laurent_shiftInto (s t : Finset (ι → ℤ)) (ν : ι → ℤ)
    (fits : ∀ v ∈ s, v + ν ∈ t) (g : s → R) :
    AddMonoidAlgebra.ofCoeff (laurent (shiftInto s t ν fits g)) =
      AddMonoidAlgebra.single ν (1 : R) * AddMonoidAlgebra.ofCoeff (laurent g) := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  ext u
  simp only [AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  have hu : -ν + u = u - ν := by rw [sub_eq_add_neg, add_comm]
  rw [hu]
  by_cases hs : u - ν ∈ s
  · have ht : u ∈ t := by simpa using fits (u - ν) hs
    simp [laurent, shiftInto, hs, ht]
  · simp [laurent, shiftInto, hs]

theorem eval_shiftInto (x : ι → Aˣ) (s t : Finset (ι → ℤ)) (ν : ι → ℤ)
    (fits : ∀ v ∈ s, v + ν ∈ t) (g : s → R) :
    eval R A x (laurent (shiftInto s t ν fits g)) =
      monomial A x ν * eval R A x (laurent g) := by
  rw [eval_eq_evalAlgHom, laurent_shiftInto, map_mul]
  have hs : evalAlgHom R A x (AddMonoidAlgebra.single ν 1) = monomial A x ν := by
    simp [evalAlgHom, monomialHom]
  rw [hs, ← eval_eq_evalAlgHom]

/-- Evaluation of a signed monomial commutes with maps of its actual coordinate algebra. -/
theorem map_monomial {B : Type*} [CommRing B] (φ : A →+* B) (x : ι → Aˣ) (v : ι → ℤ) :
    φ (monomial A x v) = monomial B (fun i => Units.map φ.toMonoidHom (x i)) v := by
  rw [monomial_eq_prod, map_prod, monomial_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg Units.val (map_zpow (Units.map φ.toMonoidHom) (x i) (v i))

end CHK
