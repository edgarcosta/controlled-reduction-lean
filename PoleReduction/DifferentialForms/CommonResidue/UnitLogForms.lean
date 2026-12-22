/-
Copyright (c) 2026 Edgar Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edgar Costa
-/
import PoleReduction.DifferentialForms.CommonResidue.LogDeRham
import PoleReduction.DifferentialForms.CommonResidue.LogFormMaps
import PoleReduction.DifferentialForms.KaehlerFormMaps

/-! # Maps from logarithmic forms to ordinary forms

Logarithmic forms map to ordinary forms when the boundary equations become units.
The maps commute with exterior differentiation and extend by base change.
-/

noncomputable section
open scoped BigOperators TensorProduct
open KaehlerDifferential
open Projective Projective.CommonResidue Projective.DifferentialForms
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 400000

section
variable (R S A U : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing U]
  [Algebra R S] [Algebra R A] [Algebra R U] [Algebra S U] [Algebra A U]
  [IsScalarTower R S U] [IsScalarTower R A U]
  {I : Type*} (y : I → A) (z : I → Uˣ)
  (hz : ∀ i, algebraMap A U (y i) = (z i : U))

attribute [local instance 100] Projective.DifferentialForms.formsScalarModule
  Projective.DifferentialForms.formsScalarTower Projective.DifferentialForms.formsTower

def unitLogMap : LogCotangent R A y →ₗ[A] Ω[U⁄S] :=
  LogCotangent.liftLinear (KaehlerDifferential.map R S A U)
    (fun i => (↑((z i)⁻¹) : U) • D S U (z i : U)) (by
      intro i
      rw [KaehlerDifferential.map_D, hz i, ← algebraMap_smul U, hz i, smul_smul,
        Units.mul_inv, one_smul])

def unitLogFormsMap (q : ℕ) :
    letI : Module R (Forms S U q) := formsScalarModule S U R q
    LogForms R A y q →ₗ[R] Forms S U q := by
  let W : Ω[U⁄S] [⋀^Fin q]→ₗ[A] Forms S U q :=
    { toMultilinearMap := (exteriorPower.ιMulti U q).toMultilinearMap.restrictScalars A
      map_eq_zero_of_eq' := (exteriorPower.ιMulti U q).map_eq_zero_of_eq }
  letI moduleR : Module R (Forms S U q) := formsScalarModule S U R q
  letI : SMul R (Forms S U q) := moduleR.toSMul
  letI : IsScalarTower R A (Forms S U q) := by
    apply IsScalarTower.of_algebraMap_smul
    intro r w
    change (algebraMap A U (algebraMap R A r)) • w = (algebraMap R U r) • w
    rw [← IsScalarTower.algebraMap_apply R A U]
  exact (exteriorPower.alternatingMapLinearEquiv
    (W.compLinearMap (unitLogMap R S A U y z hz))).restrictScalars R

@[simp] theorem unitLogMap_d (a : A) :
    unitLogMap R S A U y z hz (LogCotangent.d R A y a) =
      D S U (algebraMap A U a) := by
  simp [unitLogMap]

@[simp] theorem unitLogMap_dlog (i : I) :
    unitLogMap R S A U y z hz (LogCotangent.dlog R A y i) =
      (↑((z i)⁻¹) : U) • D S U (z i : U) := by
  simp [unitLogMap]

@[simp] theorem unitLogFormsMap_iota (q : ℕ) (v : Fin q → LogCotangent R A y) :
    unitLogFormsMap R S A U y z hz q (exteriorPower.ιMulti A q v) =
      exteriorPower.ιMulti U q (fun i => unitLogMap R S A U y z hz (v i)) := by
  simp only [unitLogFormsMap, LinearMap.restrictScalars_apply,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem unitLogFormsMap_smul (q : ℕ) (a : A) (w : LogForms R A y q) :
    unitLogFormsMap R S A U y z hz q (a • w) =
      algebraMap A U a • unitLogFormsMap R S A U y z hz q w := by
  change exteriorPower.alternatingMapLinearEquiv _ (a • w) = _
  rw [map_smul]
  rfl
end

section Closed
variable (S U : Type*) [CommRing S] [CommRing U] [Algebra S U]
  {τ : Type*} [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial τ S) U] [IsScalarTower S (MvPolynomial τ S) U]
  (f : MvPolynomial τ S) [IsLocalization.Away f U]

 def ClosedOneForm (v : Ω[U⁄S]) : Prop :=
  ∀ q (w : Forms S U q),
    exteriorDerivative S U f (q + 1) (wedgeLeft S U q v w) =
      -(wedgeLeft S U (q + 1) v (exteriorDerivative S U f q w))

 theorem D_unit_inv (v : Uˣ) :
    D S U (↑v⁻¹ : U) = -(((↑v⁻¹ : U) * (↑v⁻¹ : U)) • D S U (v : U)) := by
  have hp : (v : U) • D S U (↑v⁻¹ : U) +
      (↑v⁻¹ : U) • D S U (v : U) = 0 := by
    rw [← Derivation.leibniz, Units.mul_inv, Derivation.map_one_eq_zero]
  have hd := eq_neg_of_add_eq_zero_left hp
  have hi := congrArg (fun x : Ω[U⁄S] => (↑v⁻¹ : U) • x) hd
  simpa only [smul_neg, smul_smul, Units.inv_mul, one_smul] using hi

 theorem closedOneForm_D (a : U) : ClosedOneForm S U f (D S U a) :=
  fun q w => exteriorDerivative_wedge_D S U f q a w

 theorem closedOneForm_unit (v : Uˣ) :
    ClosedOneForm S U f ((↑v⁻¹ : U) • D S U (v : U)) := by
  intro q w
  have hd := exteriorDerivative_wedge_D S U f q (v : U) w
  have hw (r : ℕ) (a : U) (v : Ω[U⁄S]) (w : Forms S U r) :
      wedgeLeft S U r (a • v) w = a • wedgeLeft S U r v w := by
    exact congrArg (fun T => T w) ((wedgeLeft S U r).map_smul a v)
  rw [hw, hw, exteriorDerivative_smul, D_unit_inv, hd]
  simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
    wedgeLeft_self, smul_zero, neg_zero, zero_add, smul_neg]

 theorem exteriorDerivative_iotaMulti_closed (q : ℕ) (v : Fin q → Ω[U⁄S])
    (hv : ∀ i, ClosedOneForm S U f (v i)) :
    exteriorDerivative S U f q (exteriorPower.ιMulti U q v) = 0 := by
  induction q with
  | zero =>
      rw [show v = (fun i : Fin 0 => D S U (Fin.elim0 i)) from Subsingleton.elim _ _]
      exact exteriorDerivative_exact_wedge S U f 0 Fin.elim0
  | succ q ih =>
      rw [← Fin.cons_self_tail v, ← wedgeLeft_ιMulti, hv 0,
        ih (Fin.tail v) (fun i => hv i.succ), map_zero, neg_zero]

 theorem exteriorDerivative_smul_iotaMulti_closed (q : ℕ) (a : U)
    (v : Fin q → Ω[U⁄S]) (hv : ∀ i, ClosedOneForm S U f (v i)) :
    exteriorDerivative S U f q (a • exteriorPower.ιMulti U q v) =
      exteriorPower.ιMulti U (q + 1) (Fin.cons (D S U a) v) := by
  rw [exteriorDerivative_smul, exteriorDerivative_iotaMulti_closed S U f q v hv,
    smul_zero, add_zero, wedgeLeft_ιMulti]
end Closed

section Differential
variable (R S A U : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing U]
  [Algebra R S] [Algebra R A] [Algebra R U] [Algebra S U] [Algebra A U]
  [IsScalarTower R S U] [IsScalarTower R A U]
  {I : Type*} [Finite I] (y : I → A) (z : I → Uˣ)
  (hz : ∀ i, algebraMap A U (y i) = (z i : U))
  {σ τ : Type*} [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  [Algebra (MvPolynomial τ S) U] [IsScalarTower S (MvPolynomial τ S) U]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (g : MvPolynomial τ S) [IsLocalization.Away g U]
  (e : I ↪ σ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) A (MvPolynomial.X (e i)))

attribute [local instance 100] Projective.DifferentialForms.formsScalarModule
  Projective.DifferentialForms.formsScalarTower Projective.DifferentialForms.formsTower

 theorem unitLogFormsMap_weighted (q : ℕ) (a : A) (v : Fin q → Sum A I) :
    unitLogFormsMap R S A U y z hz q (weightedLogWedge R A y q a v) =
      algebraMap A U a • exteriorPower.ιMulti U q
        (fun i => unitLogMap R S A U y z hz (logDifferentialGenerator R A y (v i))) := by
  rw [weightedLogWedge, unitLogFormsMap_smul, unitLogFormsMap_iota]
  rfl

 theorem unitLogFormsMap_differential (q : ℕ) (w : LogForms R A y q) :
    unitLogFormsMap R S A U y z hz (q + 1) (logExteriorDerivative R A y f e hy q w) =
      exteriorDerivative S U g q (unitLogFormsMap R S A U y z hz q w) := by
  induction w using logForms_induction R A y q with
  | hz => simp only [map_zero]
  | ha w v hw hv => simp only [map_add, hw, hv]
  | hv a v =>
      let t : Fin q → Ω[U⁄S] := fun j =>
        unitLogMap R S A U y z hz (logDifferentialGenerator R A y (v j))
      have ht : ∀ j, ClosedOneForm S U g (t j) := by
        intro j
        dsimp only [t]
        cases hv : v j with
        | inl b =>
            simp only [logDifferentialGenerator, unitLogMap_d]
            exact closedOneForm_D S U g (algebraMap A U b)
        | inr i =>
            simp only [logDifferentialGenerator, unitLogMap_dlog]
            exact closedOneForm_unit S U g (z i)
      rw [logExteriorDerivative_generator, unitLogFormsMap_weighted,
        unitLogFormsMap_weighted, map_one, one_smul]
      rw [exteriorDerivative_smul_iotaMulti_closed S U g q (algebraMap A U a) t ht]
      congr 1
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero, logDifferentialGenerator, unitLogMap_d]
      · rfl

local instance unitFormsTower (q : ℕ) :
    @IsScalarTower R S (Forms S U q) _
      (formsScalarModule S U S q).toSMul (formsScalarModule S U R q).toSMul := by
  apply IsScalarTower.of_algebraMap_smul
  intro r w
  change (algebraMap S U (algebraMap R S r)) • w = (algebraMap R U r) • w
  rw [← IsScalarTower.algebraMap_apply R S U]

-- The map type and liftBaseChange must use the same scalar actions for simp to match.
def unitLogGenericMap (q : ℕ) :
    letI : Module S (Forms S U q) := formsScalarModule S U S q
    S ⊗[R] LogForms R A y q →ₗ[S] Forms S U q :=
  @LinearMap.liftBaseChange R _ (Forms S U q) S _ _ _ _ _ _
    (formsScalarModule S U R q) (formsScalarModule S U S q)
    (unitFormsTower R S U q) (unitLogFormsMap R S A U y z hz q)

 theorem unitLogGenericMap_differential (q : ℕ) (w : S ⊗[R] LogForms R A y q) :
    unitLogGenericMap R S A U y z hz (q + 1)
      ((logExteriorDerivative R A y f e hy q).baseChange S w) =
      exteriorDerivative S U g q (unitLogGenericMap R S A U y z hz q w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add w v hw hv => simp only [map_add, hw, hv]
  | tmul a w =>
      rw [LinearMap.baseChange_tmul]
      change a • unitLogFormsMap R S A U y z hz (q + 1)
        (logExteriorDerivative R A y f e hy q w) =
          exteriorDerivative S U g q (a • unitLogFormsMap R S A U y z hz q w)
      rw [unitLogFormsMap_differential R S A U y z hz f g e hy, map_smul]
end Differential

def topExteriorIndex (N : ℕ) : Set.powersetCard (Fin N) N :=
  Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin N)).toOrderEmbedding)

theorem topExterior_basis {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {N : ℕ} (b : Module.Basis (Fin N) A M) :
    b.exteriorPower N (topExteriorIndex N) = exteriorPower.ιMulti A N b := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  simp only [topExteriorIndex, Equiv.symm_apply_apply]
  rfl

section
variable (R K P U : Type*) [CommRing R] [CommRing K] [CommRing P] [CommRing U]
  [Algebra R K] [Algebra R P] [Algebra R U] [Algebra K U] [Algebra P U]
  [IsScalarTower R K U] [IsScalarTower R P U]
  {I : Type*} (y : I → P) (z : I → Uˣ)
  (hz : ∀ i, algebraMap P U (y i) = (z i : U))
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

theorem unitLogFormsMap_top_basis {N : ℕ}
    (b : Module.Basis (Fin N) P (LogCotangent R P y)) (v : Fin N → Ω[U⁄K])
    (hb : ∀ i, unitLogMap R K P U y z hz (b i) = v i) :
    unitLogFormsMap R K P U y z hz N (b.exteriorPower N (topExteriorIndex N)) =
      exteriorPower.ιMulti U N v := by
  rw [topExterior_basis, unitLogFormsMap_iota]
  congr 1
  funext i
  exact hb i
end
end

noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open scoped TensorProduct
open KaehlerDifferential
open Projective Projective.CommonResidue Projective.DifferentialForms

section
variable (R K P A U : Type*) [CommRing R] [CommRing K] [CommRing P] [CommRing A] [CommRing U]
  [Algebra R K] [Algebra R P] [Algebra R A] [Algebra R U] [Algebra K U]
  [Algebra P A] [Algebra P U] [Algebra A U]
  [IsScalarTower R P A] [IsScalarTower R P U] [IsScalarTower R A U]
  [IsScalarTower P A U] [IsScalarTower R K U]
  {I : Type*} [Finite I] (y : I → P) (z : I → Uˣ)
  (hz : ∀ i, algebraMap P U (y i) = (z i : U))
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

theorem unitLogFormsMap_logFormMap (q : ℕ) (w : LogForms R P y q) :
    unitLogFormsMap R K A U (fun i => algebraMap P A (y i)) z
        (fun i => (IsScalarTower.algebraMap_apply P A U (y i)).symm.trans (hz i)) q
        (logFormMap R P y A q w) = unitLogFormsMap R K P U y z hz q w := by
  induction w using logForms_induction R P y q with
  | hz => simp only [map_zero]
  | ha w v hw hv => simp only [map_add, hw, hv]
  | hv a v =>
      rw [logFormMap_weightedLogWedge, unitLogFormsMap_weighted, unitLogFormsMap_weighted,
        ← IsScalarTower.algebraMap_apply P A U]
      congr 1
      congr 1
      funext j
      cases hv : v j with
      | inl b =>
          simp only [Sum.map_inl, logDifferentialGenerator, unitLogMap_d,
            ← IsScalarTower.algebraMap_apply P A U]
      | inr i =>
          simp only [Sum.map_inr, logDifferentialGenerator, unitLogMap_dlog, id_eq]
end
end

noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open KaehlerDifferential
open Projective Projective.CommonResidue Projective.DifferentialForms

section
variable (R K P U : Type*) [CommRing R] [CommRing K] [CommRing P] [CommRing U]
  [Algebra R K] [Algebra R P] [Algebra R U] [Algebra K U] [Algebra P U]
  [IsScalarTower R K U] [IsScalarTower R P U]
  {I : Type*} (y : I → P) (z : I → Uˣ)
  (hz : ∀ i, algebraMap P U (y i) = (z i : U))

def unitLogSemilinear : LogCotangent R P y →ₛₗ[algebraMap P U] Ω[U⁄K] where
  toFun := unitLogMap R K P U y z hz
  map_add' := (unitLogMap R K P U y z hz).map_add
  map_smul' a w := by
    simpa only [algebraMap_smul] using (unitLogMap R K P U y z hz).map_smul a w

@[simp] theorem unitLogSemilinear_d (a : P) :
    unitLogSemilinear R K P U y z hz (LogCotangent.d R P y a) =
      D K U (algebraMap P U a) := by
  exact unitLogMap_d R K P U y z hz a
end
end

noncomputable section
set_option maxHeartbeats 400000
open scoped TensorProduct
open Projective Projective.CommonResidue Projective.DifferentialForms

section
variable (R K A U : Type*) [CommRing R] [CommRing K] [CommRing A] [CommRing U]
  [Algebra R K] [Algebra R A] [Algebra R U] [Algebra K U] [Algebra A U]
  [IsScalarTower R K U] [IsScalarTower R A U]
  {I : Type*} (y : I → A) (z : I → Uˣ)
  (hz : ∀ i, algebraMap A U (y i) = (z i : U))
attribute [local instance 2000] formsScalarModule formsScalarTower formsTower

theorem unitLogGenericMap_one (q : ℕ) (w : LogForms R A y q) :
    unitLogGenericMap R K A U y z hz q (1 ⊗ₜ[R] w) = unitLogFormsMap R K A U y z hz q w := by
  simp only [unitLogGenericMap, LinearMap.liftBaseChange_one_tmul]
end
end
