import PoleReduction.DifferentialForms.PolynomialCoefficientExterior
import PoleReduction.DifferentialForms.PolynomialCotangentJets

/-!
# Finite and completed coefficient-form exterior coordinates

Polynomial-linearity of the actual exterior splitting gives compatible
finite coordinates and a splitting of the completed original exterior
modules. Both maps retain every ideal-power filtration stage. Degree zero
is treated separately as the original polynomial scalar module.

This file proves module decompositions, their inverse formulas, and their
compatibility with truncation. It makes no assertion about the exterior
differential in the split coordinates.
-/

noncomputable section

open scoped TensorProduct Pointwise
open KaehlerDifferential Polynomial

namespace Projective.PolynomialCoefficientExterior

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]

local notation "I" => PolynomialCotangent.parameterIdeal B

/-- Original exterior forms of the relative polynomial algebra. -/
abbrev PolynomialForms (q : ℕ) := ⋀[B[X]]^q Ω[B[X]⁄R]

/-- Finite normal jets of the original polynomial exterior forms. -/
abbrev FormJet (q m : ℕ) := PolynomialCotangent.Jet B (PolynomialForms R B q) m

/-- Finite normal jets of polynomial coefficient forms. -/
abbrev CoefficientJet (q m : ℕ) := PolynomialCotangent.Jet B (CoefficientForms R B q) m

/-- Tangential projection in positive degree. -/
def tangentialProjection (q : ℕ) :
    PolynomialForms R B (q + 1) →ₗ[B[X]] CoefficientForms R B (q + 1) :=
  (LinearMap.fst _ _ _).comp (equiv R B q).toLinearMap

/-- Normal-first coefficient projection in positive degree. -/
def normalProjection (q : ℕ) :
    PolynomialForms R B (q + 1) →ₗ[B[X]] CoefficientForms R B q :=
  (LinearMap.snd _ _ _).comp (equiv R B q).toLinearMap

/-- Finite tangential and normal coordinates, over the finite polynomial ring. -/
def jetToCoordinates (q m : ℕ) :
    FormJet R B (q + 1) m →ₗ[B[X] ⧸ I ^ m]
      CoefficientJet R B (q + 1) m × CoefficientJet R B q m :=
  ((tangentialProjection R B q).reduceModIdeal (I ^ m)).prod
    ((normalProjection R B q).reduceModIdeal (I ^ m))

/-- Reassembly of finite coefficient-form coordinates. -/
def jetFromCoordinates (q m : ℕ) :
    CoefficientJet R B (q + 1) m × CoefficientJet R B q m →ₗ[B[X] ⧸ I ^ m]
      FormJet R B (q + 1) m :=
  ((tangentialInclusion R B (q + 1)).reduceModIdeal (I ^ m)).coprod
    ((normalInclusion R B q).reduceModIdeal (I ^ m))

@[simp]
theorem jetToCoordinates_mk (q m : ℕ) (w : PolynomialForms R B (q + 1)) :
    jetToCoordinates R B q m (Submodule.Quotient.mk w) =
      (Submodule.Quotient.mk (equiv R B q w).1,
        Submodule.Quotient.mk (equiv R B q w).2) := rfl

@[simp]
theorem jetFromCoordinates_mk (q m : ℕ)
    (a : CoefficientForms R B (q + 1)) (b : CoefficientForms R B q) :
    jetFromCoordinates R B q m (Submodule.Quotient.mk a, Submodule.Quotient.mk b) =
      Submodule.Quotient.mk ((equiv R B q).symm (a, b)) := by
  change (Submodule.Quotient.mk (tangentialInclusion R B (q + 1) a) :
    FormJet R B (q + 1) m) + Submodule.Quotient.mk (normalInclusion R B q b) = _
  rw [← Submodule.Quotient.mk_add, equiv_symm_apply]

theorem jetFromCoordinates_toCoordinates (q m : ℕ) (x : FormJet R B (q + 1) m) :
    jetFromCoordinates R B q m (jetToCoordinates R B q m x) = x := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [jetToCoordinates_mk, jetFromCoordinates_mk]
  simp only [Prod.mk.eta, LinearEquiv.symm_apply_apply]

theorem jetToCoordinates_fromCoordinates (q m : ℕ)
    (x : CoefficientJet R B (q + 1) m × CoefficientJet R B q m) :
    jetToCoordinates R B q m (jetFromCoordinates R B q m x) = x := by
  rcases x with ⟨x, y⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [jetFromCoordinates_mk, jetToCoordinates_mk, LinearEquiv.apply_symm_apply]

/-- The positive-degree finite splitting of actual polynomial form jets. -/
def jetEquiv (q m : ℕ) :
    FormJet R B (q + 1) m ≃ₗ[B[X] ⧸ I ^ m]
      CoefficientJet R B (q + 1) m × CoefficientJet R B q m where
  __ := jetToCoordinates R B q m
  invFun := jetFromCoordinates R B q m
  left_inv := jetFromCoordinates_toCoordinates R B q m
  right_inv := jetToCoordinates_fromCoordinates R B q m

@[simp]
theorem jetEquiv_mk (q m : ℕ) (w : PolynomialForms R B (q + 1)) :
    jetEquiv R B q m (Submodule.Quotient.mk w) =
      (Submodule.Quotient.mk (equiv R B q w).1,
        Submodule.Quotient.mk (equiv R B q w).2) := rfl

@[simp]
theorem jetEquiv_symm_mk (q m : ℕ)
    (a : CoefficientForms R B (q + 1)) (b : CoefficientForms R B q) :
    (jetEquiv R B q m).symm (Submodule.Quotient.mk a, Submodule.Quotient.mk b) =
      Submodule.Quotient.mk
        (tangentialInclusion R B (q + 1) a + normalInclusion R B q b) := by
  change jetFromCoordinates R B q m
    (Submodule.Quotient.mk a, Submodule.Quotient.mk b) = _
  rw [jetFromCoordinates_mk, equiv_symm_apply]

/-- Finite coordinates of a polynomial-weighted coefficient exact wedge. -/
theorem jetEquiv_mk_weighted_coefficient_exact_wedge (q m : ℕ) (p : B[X])
    (b : Fin (q + 1) → B) :
    jetEquiv R B q m (Submodule.Quotient.mk
      (p • exteriorPower.ιMulti B[X] (q + 1) (fun i => D R B[X] (C (b i))))) =
      (Submodule.Quotient.mk
        (p ⊗ₜ[B] exteriorPower.ιMulti B (q + 1) (fun i => D R B (b i))), 0) := by
  rw [jetEquiv_mk, equiv_weighted_coefficient_exact_wedge]
  rfl

/-- Finite coordinates of a polynomial-weighted normal-first exact wedge. -/
theorem jetEquiv_mk_weighted_normal_exact_wedge (q m : ℕ) (p : B[X]) (b : Fin q → B) :
    jetEquiv R B q m (Submodule.Quotient.mk
      (p • exteriorPower.ιMulti B[X] (q + 1)
        (Fin.cons (D R B[X] X) (fun i => D R B[X] (C (b i)))))) =
      (0, Submodule.Quotient.mk
        (p ⊗ₜ[B] exteriorPower.ιMulti B q (fun i => D R B (b i)))) := by
  rw [jetEquiv_mk, equiv_weighted_normal_exact_wedge]
  rfl

/-- Every further truncation retains the same two coefficient coordinates. -/
theorem jetEquiv_compatible (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (x : FormJet R B (q + 1) n) :
    (AdicCompletion.transitionMap I (CoefficientForms R B (q + 1)) h
        (jetEquiv R B q n x).1,
      AdicCompletion.transitionMap I (CoefficientForms R B q) h
        (jetEquiv R B q n x).2) =
      jetEquiv R B q m
        (AdicCompletion.transitionMap I (PolynomialForms R B (q + 1)) h x) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- Completed original polynomial exterior forms. -/
abbrev CompletedForms (q : ℕ) := AdicCompletion I (PolynomialForms R B q)

/-- Completed polynomial coefficient forms. -/
abbrev CompletedCoefficientForms (q : ℕ) := AdicCompletion I (CoefficientForms R B q)

/-- Completed tangential and normal-first coordinates. -/
def completedToCoordinates (q : ℕ) :
    CompletedForms R B (q + 1) →ₗ[PolynomialCotangent.CompletedPolynomial B]
      CompletedCoefficientForms R B (q + 1) × CompletedCoefficientForms R B q :=
  (AdicCompletion.map I (tangentialProjection R B q)).prod
    (AdicCompletion.map I (normalProjection R B q))

/-- Reassembly on completions of the original coefficient and form modules. -/
def completedFromCoordinates (q : ℕ) :
    CompletedCoefficientForms R B (q + 1) × CompletedCoefficientForms R B q
      →ₗ[PolynomialCotangent.CompletedPolynomial B] CompletedForms R B (q + 1) :=
  (AdicCompletion.map I (tangentialInclusion R B (q + 1))).coprod
    (AdicCompletion.map I (normalInclusion R B q))

theorem completedToCoordinates_eval (q m : ℕ) (x : CompletedForms R B (q + 1)) :
    (AdicCompletion.eval I (CoefficientForms R B (q + 1)) m
        (completedToCoordinates R B q x).1,
      AdicCompletion.eval I (CoefficientForms R B q) m
        (completedToCoordinates R B q x).2) =
      jetEquiv R B q m
        (AdicCompletion.eval I (PolynomialForms R B (q + 1)) m x) := rfl

theorem completedFromCoordinates_eval (q m : ℕ)
    (y : CompletedCoefficientForms R B (q + 1) × CompletedCoefficientForms R B q) :
    AdicCompletion.eval I (PolynomialForms R B (q + 1)) m
        (completedFromCoordinates R B q y) =
      (jetEquiv R B q m).symm
        (AdicCompletion.eval I (CoefficientForms R B (q + 1)) m y.1,
          AdicCompletion.eval I (CoefficientForms R B q) m y.2) := rfl

theorem completedFromCoordinates_toCoordinates (q : ℕ)
    (x : CompletedForms R B (q + 1)) :
    completedFromCoordinates R B q (completedToCoordinates R B q x) = x := by
  apply AdicCompletion.ext
  intro m
  change AdicCompletion.eval I (PolynomialForms R B (q + 1)) m
    (completedFromCoordinates R B q (completedToCoordinates R B q x)) = _
  rw [completedFromCoordinates_eval, completedToCoordinates_eval,
    LinearEquiv.symm_apply_apply]
  rfl

theorem completedToCoordinates_fromCoordinates (q : ℕ)
    (y : CompletedCoefficientForms R B (q + 1) × CompletedCoefficientForms R B q) :
    completedToCoordinates R B q (completedFromCoordinates R B q y) = y := by
  have h (m : ℕ) :
      (AdicCompletion.eval I (CoefficientForms R B (q + 1)) m
          (completedToCoordinates R B q (completedFromCoordinates R B q y)).1,
        AdicCompletion.eval I (CoefficientForms R B q) m
          (completedToCoordinates R B q (completedFromCoordinates R B q y)).2) =
        (AdicCompletion.eval I (CoefficientForms R B (q + 1)) m y.1,
          AdicCompletion.eval I (CoefficientForms R B q) m y.2) := by
    rw [completedToCoordinates_eval, completedFromCoordinates_eval,
      LinearEquiv.apply_symm_apply]
  apply Prod.ext
  · apply AdicCompletion.ext
    intro m
    exact congrArg Prod.fst (h m)
  · apply AdicCompletion.ext
    intro m
    exact congrArg Prod.snd (h m)

/-- Actual completion preserves the coefficient-form exterior splitting,
linearly over the completed polynomial ring. -/
def completedEquiv (q : ℕ) :
    CompletedForms R B (q + 1) ≃ₗ[PolynomialCotangent.CompletedPolynomial B]
      CompletedCoefficientForms R B (q + 1) × CompletedCoefficientForms R B q where
  __ := completedToCoordinates R B q
  invFun := completedFromCoordinates R B q
  left_inv := completedFromCoordinates_toCoordinates R B q
  right_inv := completedToCoordinates_fromCoordinates R B q

theorem completedEquiv_eval (q m : ℕ) (x : CompletedForms R B (q + 1)) :
    (AdicCompletion.eval I (CoefficientForms R B (q + 1)) m (completedEquiv R B q x).1,
      AdicCompletion.eval I (CoefficientForms R B q) m (completedEquiv R B q x).2) =
      jetEquiv R B q m
        (AdicCompletion.eval I (PolynomialForms R B (q + 1)) m x) :=
  completedToCoordinates_eval R B q m x

theorem completedEquiv_symm_eval (q m : ℕ)
    (y : CompletedCoefficientForms R B (q + 1) × CompletedCoefficientForms R B q) :
    AdicCompletion.eval I (PolynomialForms R B (q + 1)) m ((completedEquiv R B q).symm y) =
      (jetEquiv R B q m).symm
        (AdicCompletion.eval I (CoefficientForms R B (q + 1)) m y.1,
          AdicCompletion.eval I (CoefficientForms R B q) m y.2) :=
  completedFromCoordinates_eval R B q m y

/-- Completed coordinates agree with the given polynomial coordinates. -/
@[simp]
theorem completedEquiv_of (q : ℕ) (w : PolynomialForms R B (q + 1)) :
    completedEquiv R B q (AdicCompletion.of I (PolynomialForms R B (q + 1)) w) =
      (AdicCompletion.of I (CoefficientForms R B (q + 1)) (equiv R B q w).1,
        AdicCompletion.of I (CoefficientForms R B q) (equiv R B q w).2) := rfl

/-- Completed reconstruction agrees with the original normal-first reconstruction. -/
@[simp]
theorem completedEquiv_symm_of (q : ℕ)
    (a : CoefficientForms R B (q + 1)) (b : CoefficientForms R B q) :
    (completedEquiv R B q).symm
      (AdicCompletion.of I (CoefficientForms R B (q + 1)) a,
        AdicCompletion.of I (CoefficientForms R B q) b) =
      AdicCompletion.of I (PolynomialForms R B (q + 1))
        (tangentialInclusion R B (q + 1) a + normalInclusion R B q b) := by
  change AdicCompletion.of I (PolynomialForms R B (q + 1))
    (tangentialInclusion R B (q + 1) a) +
      AdicCompletion.of I (PolynomialForms R B (q + 1)) (normalInclusion R B q b) = _
  rw [map_add]

/-- Completed coordinates of a polynomial-weighted coefficient exact wedge. -/
theorem completedEquiv_of_weighted_coefficient_exact_wedge (q : ℕ) (p : B[X])
    (b : Fin (q + 1) → B) :
    completedEquiv R B q (AdicCompletion.of I (PolynomialForms R B (q + 1))
      (p • exteriorPower.ιMulti B[X] (q + 1) (fun i => D R B[X] (C (b i))))) =
      (AdicCompletion.of I (CoefficientForms R B (q + 1))
        (p ⊗ₜ[B] exteriorPower.ιMulti B (q + 1) (fun i => D R B (b i))), 0) := by
  rw [completedEquiv_of, equiv_weighted_coefficient_exact_wedge]
  simp only [map_zero]

/-- Completed coordinates of a polynomial-weighted normal-first exact wedge. -/
theorem completedEquiv_of_weighted_normal_exact_wedge (q : ℕ) (p : B[X]) (b : Fin q → B) :
    completedEquiv R B q (AdicCompletion.of I (PolynomialForms R B (q + 1))
      (p • exteriorPower.ιMulti B[X] (q + 1)
        (Fin.cons (D R B[X] X) (fun i => D R B[X] (C (b i)))))) =
      (0, AdicCompletion.of I (CoefficientForms R B q)
        (p ⊗ₜ[B] exteriorPower.ιMulti B q (fun i => D R B (b i)))) := by
  rw [completedEquiv_of, equiv_weighted_normal_exact_wedge]
  simp only [map_zero]

private theorem linearEquiv_mem_idealPower_iff
    {S M N : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (J : Ideal S) (e : M ≃ₗ[S] N) (m : ℕ) (x : M) :
    e x ∈ J ^ m • (⊤ : Submodule S N) ↔ x ∈ J ^ m • (⊤ : Submodule S M) := by
  have hmap : (J ^ m • (⊤ : Submodule S M)).map e.toLinearMap =
      J ^ m • (⊤ : Submodule S N) := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
  rw [← hmap, Submodule.mem_map_equiv, e.symm_apply_apply]

/-- Finite coordinates preserve and reflect every further original ideal-power stage. -/
theorem jetEquiv_mem_idealPower_iff (q m k : ℕ) (x : FormJet R B (q + 1) m) :
    jetEquiv R B q m x ∈ I ^ k •
        (⊤ : Submodule B[X] (CoefficientJet R B (q + 1) m × CoefficientJet R B q m)) ↔
      x ∈ I ^ k • (⊤ : Submodule B[X] (FormJet R B (q + 1) m)) :=
  linearEquiv_mem_idealPower_iff I ((jetEquiv R B q m).restrictScalars B[X]) k x

/-- Completed coordinates preserve and reflect every original ideal-power stage. -/
theorem completedEquiv_mem_idealPower_iff (q m : ℕ) (x : CompletedForms R B (q + 1)) :
    completedEquiv R B q x ∈ I ^ m •
        (⊤ : Submodule B[X]
          (CompletedCoefficientForms R B (q + 1) × CompletedCoefficientForms R B q)) ↔
      x ∈ I ^ m • (⊤ : Submodule B[X] (CompletedForms R B (q + 1))) :=
  linearEquiv_mem_idealPower_iff I ((completedEquiv R B q).restrictScalars B[X]) m x

private def reduceEquiv {S M N : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (J : Ideal S) (e : M ≃ₗ[S] N) :
    (M ⧸ (J • (⊤ : Submodule S M))) ≃ₗ[S ⧸ J]
      N ⧸ (J • (⊤ : Submodule S N)) where
  __ := e.toLinearMap.reduceModIdeal J
  invFun := e.symm.toLinearMap.reduceModIdeal J
  left_inv x := by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (e.symm (e w)) = _
    rw [LinearEquiv.symm_apply_apply]
  right_inv x := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (e (e.symm y)) = _
    rw [LinearEquiv.apply_symm_apply]

/-- Degree-zero finite form jets are the finite polynomial scalar module. -/
def jetDegreeZeroEquiv (m : ℕ) :
    FormJet R B 0 m ≃ₗ[B[X] ⧸ I ^ m] PolynomialCotangent.NormalJet B m :=
  reduceEquiv (I ^ m) (degreeZeroEquiv R B)

@[simp]
theorem jetDegreeZeroEquiv_mk (m : ℕ) (w : PolynomialForms R B 0) :
    jetDegreeZeroEquiv R B m (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (degreeZeroEquiv R B w) := rfl

@[simp]
theorem jetDegreeZeroEquiv_mk_ιMulti (m : ℕ) (v : Fin 0 → Ω[B[X]⁄R]) :
    jetDegreeZeroEquiv R B m (Submodule.Quotient.mk (exteriorPower.ιMulti B[X] 0 v)) =
      Submodule.Quotient.mk (1 : B[X]) := by
  rw [jetDegreeZeroEquiv_mk, degreeZeroEquiv_ιMulti]

/-- The scalar target in degree zero can be displayed as the actual ring quotient. -/
def jetDegreeZeroRingEquiv (m : ℕ) :
    FormJet R B 0 m ≃ₗ[B[X]] B[X] ⧸ I ^ m :=
  ((jetDegreeZeroEquiv R B m).restrictScalars B[X]).trans
    (PolynomialCotangent.scalarJetEquiv B m)

theorem jetDegreeZeroEquiv_compatible {m n : ℕ} (h : m ≤ n) (x : FormJet R B 0 n) :
    AdicCompletion.transitionMap I B[X] h (jetDegreeZeroEquiv R B n x) =
      jetDegreeZeroEquiv R B m
        (AdicCompletion.transitionMap I (PolynomialForms R B 0) h x) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- Degree zero on actual completions is the completed polynomial scalar module. -/
def completedDegreeZeroEquiv :
    CompletedForms R B 0 ≃ₗ[PolynomialCotangent.CompletedPolynomial B]
      PolynomialCotangent.CompletedPolynomial B :=
  AdicCompletion.congr I (degreeZeroEquiv R B)

theorem completedDegreeZeroEquiv_eval (m : ℕ) (x : CompletedForms R B 0) :
    AdicCompletion.eval I B[X] m (completedDegreeZeroEquiv R B x) =
      jetDegreeZeroEquiv R B m
        (AdicCompletion.eval I (PolynomialForms R B 0) m x) := rfl

@[simp]
theorem completedDegreeZeroEquiv_of (w : PolynomialForms R B 0) :
    completedDegreeZeroEquiv R B (AdicCompletion.of I (PolynomialForms R B 0) w) =
      AdicCompletion.of I B[X] (degreeZeroEquiv R B w) := rfl

@[simp]
theorem completedDegreeZeroEquiv_of_ιMulti (v : Fin 0 → Ω[B[X]⁄R]) :
    completedDegreeZeroEquiv R B
        (AdicCompletion.of I (PolynomialForms R B 0) (exteriorPower.ιMulti B[X] 0 v)) =
      AdicCompletion.of I B[X] 1 := by
  rw [completedDegreeZeroEquiv_of, degreeZeroEquiv_ιMulti]

/-- The degree-zero completed equivalence also preserves and reflects every stage. -/
theorem completedDegreeZeroEquiv_mem_idealPower_iff (m : ℕ) (x : CompletedForms R B 0) :
    completedDegreeZeroEquiv R B x ∈ I ^ m •
        (⊤ : Submodule B[X] (PolynomialCotangent.CompletedPolynomial B)) ↔
      x ∈ I ^ m • (⊤ : Submodule B[X] (CompletedForms R B 0)) :=
  linearEquiv_mem_idealPower_iff I ((completedDegreeZeroEquiv R B).restrictScalars B[X]) m x

end Projective.PolynomialCoefficientExterior
