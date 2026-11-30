import PoleReduction.DifferentialForms.GeneralFormMaps
import PoleReduction.DifferentialForms.ClosedExactForms

/-!
# Actual logarithmic differentials of units

These one-forms use the original Kaehler differential and exterior power.
Their product and naturality identities will identify the projective
hyperplane transition cocycle with an explicit boundary on the complement.
-/

noncomputable section
set_option maxSynthPendingDepth 8

open KaehlerDifferential

namespace Projective.DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

universe u v
variable (R : Type u) (A B : Type v) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

/-- The actual one-form `u^-1 du` associated with a unit. -/
def unitLogarithmicForm (u : Aˣ) : Forms R A 1 :=
  ((u⁻¹ : Aˣ) : A) • (exteriorPower.oneEquiv A Ω[A⁄R]).symm (D R A (u : A))

/-- Products of units give sums of logarithmic one-forms. -/
theorem unitLogarithmicForm_mul (u v : Aˣ) :
    unitLogarithmicForm R A (u * v) =
      unitLogarithmicForm R A u + unitLogarithmicForm R A v := by
  apply (exteriorPower.oneEquiv A Ω[A⁄R]).injective
  simp only [unitLogarithmicForm, map_smul, map_add, LinearEquiv.apply_symm_apply,
    Units.val_mul, mul_inv_rev, Derivation.leibniz, smul_add, smul_smul]
  have h1 : (↑v⁻¹ : A) * ↑u⁻¹ * ↑u = ↑v⁻¹ := by
    rw [mul_assoc, Units.inv_mul, mul_one]
  have h2 : (↑v⁻¹ : A) * ↑u⁻¹ * ↑v = ↑u⁻¹ := by
    rw [mul_right_comm, Units.inv_mul, one_mul]
  rw [h1, h2, add_comm]

@[simp]
theorem unitLogarithmicForm_one : unitLogarithmicForm R A 1 = 0 := by
  simp [unitLogarithmicForm]

/-- Inverting a unit negates its actual logarithmic differential. -/
theorem unitLogarithmicForm_inv (u : Aˣ) :
    unitLogarithmicForm R A u⁻¹ = -unitLogarithmicForm R A u := by
  have h := unitLogarithmicForm_mul R A u u⁻¹
  rw [mul_inv_cancel, unitLogarithmicForm_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Natural powers retain their literal integral multiplicity. -/
theorem unitLogarithmicForm_pow (u : Aˣ) (d : Nat) :
    unitLogarithmicForm R A (u ^ d) = d • unitLogarithmicForm R A u := by
  induction d with
  | zero => simp [unitLogarithmicForm]
  | succ d ih => rw [pow_succ, unitLogarithmicForm_mul, ih, succ_nsmul]

/-- Pullback of actual forms commutes with the logarithmic differential. -/
theorem formMapOfHom_unitLogarithmicForm (h : A →ₐ[R] B) (u : Aˣ) :
    formMapOfHom R A B h 1 (unitLogarithmicForm R A u) =
      unitLogarithmicForm R B (Units.map h.toMonoidHom u) := by
  simp only [unitLogarithmicForm, exteriorPower.oneEquiv_symm_apply,
    formMapOfHom_smul, formMapOfHom_exact_wedge, Units.coe_map]
  rfl

/-- Restriction along an actual algebra inclusion preserves logarithmic unit forms. -/
theorem formMap_unitLogarithmicForm [Algebra A B] [IsScalarTower R A B] (u : Aˣ) :
    formMap R A B 1 (unitLogarithmicForm R A u) =
      unitLogarithmicForm R B (Units.map (algebraMap A B).toMonoidHom u) := by
  simp only [unitLogarithmicForm, exteriorPower.oneEquiv_symm_apply,
    formMap_smul, formMap_ιMulti, KaehlerDifferential.map_D, Units.coe_map]
  rfl

section Differential

variable {sigma : Type*} [Fintype sigma] [LinearOrder sigma]
  [Algebra (MvPolynomial sigma R) A] [IsScalarTower R (MvPolynomial sigma R) A]
  (g : MvPolynomial sigma R) [IsLocalization.Away g A]

/-- Every actual logarithmic one-form of a unit is closed. -/
theorem exteriorDerivative_unitLogarithmicForm (u : Aˣ) :
    exteriorDerivative R A g 1 (unitLogarithmicForm R A u) = 0 := by
  rw [unitLogarithmicForm, exteriorPower.oneEquiv_symm_apply,
    exteriorDerivative_smul, exteriorDerivative_exact_wedge, smul_zero, add_zero]
  have hinv : D R A (↑u⁻¹ : A) = -(↑u⁻¹ : A) ^ 2 • D R A (u : A) :=
    (D R A).leibniz_of_mul_eq_one (show (↑u⁻¹ : A) * ↑u = 1 from u.inv_val)
  rw [hinv]
  simp only [map_smul, LinearMap.smul_apply,
    wedgeLeft_ιMulti]
  have hz : exteriorPower.ιMulti A 2
      (Fin.cons (D R A (u : A)) (fun _ : Fin 1 => D R A (u : A))) = 0 := by
    refine (exteriorPower.ιMulti A 2).map_eq_zero_of_eq _ (i := 0) (j := 1) ?_ (by decide)
    rfl
  rw [hz, smul_zero]

/-- Wedging an actual logarithmic unit differential anticommutes with exterior differentiation. -/
theorem exteriorDerivative_wedge_unitLogarithmic (q : Nat) (u : Aˣ) (w : Forms R A q) :
    exteriorDerivative R A g (q + 1)
        (wedgeLeft R A q (((u⁻¹ : Aˣ) : A) • D R A (u : A)) w) =
      -(wedgeLeft R A (q + 1) (((u⁻¹ : Aˣ) : A) • D R A (u : A))
        (exteriorDerivative R A g q w)) := by
  simp only [map_smul, LinearMap.smul_apply]
  rw [exteriorDerivative_smul, exteriorDerivative_wedge_D]
  have hinv : D R A (↑u⁻¹ : A) = -(↑u⁻¹ : A) ^ 2 • D R A (u : A) :=
    (D R A).leibniz_of_mul_eq_one (show (↑u⁻¹ : A) * ↑u = 1 from u.inv_val)
  rw [hinv]
  simp only [map_smul, LinearMap.smul_apply, wedgeLeft_self, smul_zero,
    zero_add, smul_neg]

/-- Every wedge of actual logarithmic unit differentials is closed integrally. -/
theorem exteriorDerivative_unitLogarithmic_wedge (q : Nat) (v : Fin q → Aˣ) :
    exteriorDerivative R A g q
      (exteriorPower.ιMulti A q (fun i => (↑(v i)⁻¹ : A) • D R A (v i : A))) = 0 := by
  induction q with
  | zero =>
      convert exteriorDerivative_exact_wedge R A g 0 (fun i => Fin.elim0 i) using 1
      congr 2
  | succ q ih =>
      have he : (fun i : Fin (q + 1) => (↑(v i)⁻¹ : A) • D R A (v i : A)) =
          Fin.cons ((↑(v 0)⁻¹ : A) • D R A (v 0 : A))
            (fun i => (↑(v i.succ)⁻¹ : A) • D R A (v i.succ : A)) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      rw [he, ← wedgeLeft_ιMulti]
      rw [exteriorDerivative_wedge_unitLogarithmic, ih, map_zero, neg_zero]

end Differential
end Projective.DifferentialForms
