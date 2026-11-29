import PoleReduction.DifferentialForms.PolynomialCotangentSplitting
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Finite and completed polynomial cotangent coordinates

The polynomial cotangent splitting preserves every power of the normal
variable.  It therefore gives compatible finite coordinates and coordinates
on the adic completion of the original relative cotangent module.  These
are not ordinary cotangent modules of the truncated polynomial rings.
-/

noncomputable section

open scoped TensorProduct Pointwise
open KaehlerDifferential Polynomial

namespace Projective.PolynomialCotangent

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]

/-- The ideal defining the normal polynomial direction. -/
def parameterIdeal : Ideal B[X] := Ideal.span {X}

theorem parameterIdeal_pow (m : ℕ) :
    (parameterIdeal B) ^ m = Ideal.span {(X ^ m : B[X])} :=
  Ideal.span_singleton_pow X m

/-- Ideal-power jets are exactly quotients by multiples of the corresponding
power of the original normal variable. -/
theorem idealPower_smul_top_eq (M : Type*) [AddCommGroup M] [Module B[X] M] (m : ℕ) :
    (parameterIdeal B) ^ m • (⊤ : Submodule B[X] M) = (X ^ m : B[X]) • ⊤ := by
  rw [parameterIdeal_pow, Submodule.ideal_span_singleton_smul]

/-- Original polynomial-module jets in the normal direction. -/
abbrev Jet (M : Type*) [AddCommGroup M] [Module B[X] M] (m : ℕ) :=
  M ⧸ ((parameterIdeal B) ^ m • (⊤ : Submodule B[X] M))

/-- Finite jets of the original relative polynomial cotangent module. -/
abbrev CotangentJet (m : ℕ) := Jet B Ω[B[X]⁄R] m

/-- Finite jets of the base-changed coefficient differential module. -/
abbrev CoefficientJet (m : ℕ) := Jet B (CoefficientForms R B) m

/-- The normal coefficient module at finite order. -/
abbrev NormalJet (m : ℕ) := Jet B B[X] m

/-- Comparison with the original-module quotient by `X^m` used in finite
normal-coordinate constructions. -/
def powerJetEquiv (M : Type*) [AddCommGroup M] [Module B[X] M] (m : ℕ) :
    (M ⧸ ((X ^ m : B[X]) • (⊤ : Submodule B[X] M))) ≃ₗ[B[X]] Jet B M m :=
  Submodule.quotEquivOfEq _ _ (idealPower_smul_top_eq B M m).symm

@[simp]
theorem powerJetEquiv_mk (M : Type*) [AddCommGroup M] [Module B[X] M] (m : ℕ) (w : M) :
    powerJetEquiv B M m (Submodule.Quotient.mk w) = Submodule.Quotient.mk w := rfl

/-- The finite normal coefficient module is the usual polynomial ring quotient. -/
def scalarJetEquiv (m : ℕ) : NormalJet B m ≃ₗ[B[X]] B[X] ⧸ (parameterIdeal B) ^ m :=
  Submodule.quotEquivOfEq _ _ (by rw [Ideal.smul_eq_mul, Ideal.mul_top])

@[simp]
theorem scalarJetEquiv_mk (m : ℕ) (p : B[X]) :
    scalarJetEquiv B m (Submodule.Quotient.mk p) = Ideal.Quotient.mk _ p := rfl

/-- Finite tangential and normal coordinates over the finite coefficient ring. -/
def jetToCoordinates (m : ℕ) :
    CotangentJet R B m →ₗ[B[X] ⧸ (parameterIdeal B) ^ m]
      CoefficientJet R B m × NormalJet B m :=
  ((coefficientDerivation R B).liftKaehlerDifferential.reduceModIdeal
    ((parameterIdeal B) ^ m)).prod
    ((normalDerivation R B).liftKaehlerDifferential.reduceModIdeal
      ((parameterIdeal B) ^ m))

/-- Reassembly of the two finite coordinates. -/
def jetFromCoordinates (m : ℕ) :
    CoefficientJet R B m × NormalJet B m →ₗ[B[X] ⧸ (parameterIdeal B) ^ m]
      CotangentJet R B m :=
  ((mapBaseChange R B B[X]).reduceModIdeal ((parameterIdeal B) ^ m)).coprod
    ((LinearMap.toSpanSingleton B[X] Ω[B[X]⁄R] (D R B[X] X)).reduceModIdeal
      ((parameterIdeal B) ^ m))

@[simp]
theorem jetToCoordinates_mk (m : ℕ) (w : Ω[B[X]⁄R]) :
    jetToCoordinates R B m (Submodule.Quotient.mk w) =
      (Submodule.Quotient.mk (equiv R B w).1, Submodule.Quotient.mk (equiv R B w).2) := rfl

@[simp]
theorem jetFromCoordinates_mk (m : ℕ) (w : CoefficientForms R B) (p : B[X]) :
    jetFromCoordinates R B m (Submodule.Quotient.mk w, Submodule.Quotient.mk p) =
      Submodule.Quotient.mk ((equiv R B).symm (w, p)) := by
  change (Submodule.Quotient.mk (mapBaseChange R B B[X] w) : CotangentJet R B m) +
    Submodule.Quotient.mk (p • D R B[X] X) = _
  rw [← Submodule.Quotient.mk_add]
  rfl

theorem jetFromCoordinates_toCoordinates (m : ℕ) (x : CotangentJet R B m) :
    jetFromCoordinates R B m (jetToCoordinates R B m x) = x := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [jetToCoordinates_mk, jetFromCoordinates_mk]
  simp only [Prod.mk.eta, LinearEquiv.symm_apply_apply]

theorem jetToCoordinates_fromCoordinates (m : ℕ)
    (x : CoefficientJet R B m × NormalJet B m) :
    jetToCoordinates R B m (jetFromCoordinates R B m x) = x := by
  rcases x with ⟨x, y⟩
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [jetFromCoordinates_mk, jetToCoordinates_mk, LinearEquiv.apply_symm_apply]

/-- The actual finite cotangent splitting, linear over the finite polynomial ring. -/
def jetEquiv (m : ℕ) :
    CotangentJet R B m ≃ₗ[B[X] ⧸ (parameterIdeal B) ^ m]
      CoefficientJet R B m × NormalJet B m where
  __ := jetToCoordinates R B m
  invFun := jetFromCoordinates R B m
  left_inv := jetFromCoordinates_toCoordinates R B m
  right_inv := jetToCoordinates_fromCoordinates R B m

@[simp]
theorem jetEquiv_mk (m : ℕ) (w : Ω[B[X]⁄R]) :
    jetEquiv R B m (Submodule.Quotient.mk w) =
      (Submodule.Quotient.mk (equiv R B w).1, Submodule.Quotient.mk (equiv R B w).2) := rfl

@[simp]
theorem jetEquiv_mk_D_C (m : ℕ) (b : B) :
    jetEquiv R B m (Submodule.Quotient.mk (D R B[X] (C b))) =
      (Submodule.Quotient.mk ((1 : B[X]) ⊗ₜ[B] D R B b), 0) := by
  rw [jetEquiv_mk, equiv_D_C]
  rfl

@[simp]
theorem jetEquiv_mk_D_X (m : ℕ) :
    jetEquiv R B m (Submodule.Quotient.mk (D R B[X] X)) =
      (0, Submodule.Quotient.mk (1 : B[X])) := by
  rw [jetEquiv_mk, equiv_D_X]
  rfl

@[simp]
theorem jetEquiv_symm_mk (m : ℕ) (w : CoefficientForms R B) (p : B[X]) :
    (jetEquiv R B m).symm (Submodule.Quotient.mk w, Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (mapBaseChange R B B[X] w + p • D R B[X] X) :=
  jetFromCoordinates_mk R B m w p

/-- The finite splitting with the normal factor displayed as a ring quotient. -/
def jetEquivRingNormal (m : ℕ) :
    CotangentJet R B m ≃ₗ[B[X]]
      CoefficientJet R B m × (B[X] ⧸ (parameterIdeal B) ^ m) :=
  ((jetEquiv R B m).restrictScalars B[X]).trans
    ((LinearEquiv.refl B[X] (CoefficientJet R B m)).prodCongr (scalarJetEquiv B m))

@[simp]
theorem jetEquivRingNormal_mk (m : ℕ) (w : Ω[B[X]⁄R]) :
    jetEquivRingNormal R B m (Submodule.Quotient.mk w) =
      (Submodule.Quotient.mk (equiv R B w).1, Ideal.Quotient.mk _ (equiv R B w).2) := rfl

/-- All finite coordinate changes commute with lowering the jet order. -/
theorem jetEquiv_compatible {m n : ℕ} (h : m ≤ n) (x : CotangentJet R B n) :
    (AdicCompletion.transitionMap (parameterIdeal B) (CoefficientForms R B) h
        (jetEquiv R B n x).1,
      AdicCompletion.transitionMap (parameterIdeal B) B[X] h (jetEquiv R B n x).2) =
      jetEquiv R B m (AdicCompletion.transitionMap (parameterIdeal B) Ω[B[X]⁄R] h x) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- The completed original relative cotangent module. -/
abbrev CompletedCotangent := AdicCompletion (parameterIdeal B) Ω[B[X]⁄R]

/-- Completed tangential coefficient forms. -/
abbrev CompletedCoefficientForms := AdicCompletion (parameterIdeal B) (CoefficientForms R B)

/-- Completed normal polynomial coefficients. -/
abbrev CompletedPolynomial := AdicCompletion (parameterIdeal B) B[X]

/-- Continuous completed tangential and normal coordinates. -/
def completedToCoordinates : CompletedCotangent R B →ₗ[CompletedPolynomial B]
    CompletedCoefficientForms R B × CompletedPolynomial B :=
  (AdicCompletion.map (parameterIdeal B) (coefficientDerivation R B).liftKaehlerDifferential).prod
    (AdicCompletion.map (parameterIdeal B) (normalDerivation R B).liftKaehlerDifferential)

/-- Reassembly on the completions of the original modules. -/
def completedFromCoordinates :
    CompletedCoefficientForms R B × CompletedPolynomial B →ₗ[CompletedPolynomial B]
      CompletedCotangent R B :=
  (AdicCompletion.map (parameterIdeal B) (mapBaseChange R B B[X])).coprod
    (AdicCompletion.map (parameterIdeal B)
      (LinearMap.toSpanSingleton B[X] Ω[B[X]⁄R] (D R B[X] X)))

/-- Evaluation of the completed coordinates gives the specified finite coordinates. -/
theorem completedToCoordinates_eval (m : ℕ) (x : CompletedCotangent R B) :
    (AdicCompletion.eval (parameterIdeal B) (CoefficientForms R B) m
        (completedToCoordinates R B x).1,
      AdicCompletion.eval (parameterIdeal B) B[X] m (completedToCoordinates R B x).2) =
      jetEquiv R B m (AdicCompletion.eval (parameterIdeal B) Ω[B[X]⁄R] m x) := rfl

theorem completedFromCoordinates_eval (m : ℕ)
    (y : CompletedCoefficientForms R B × CompletedPolynomial B) :
    AdicCompletion.eval (parameterIdeal B) Ω[B[X]⁄R] m (completedFromCoordinates R B y) =
      (jetEquiv R B m).symm
        (AdicCompletion.eval (parameterIdeal B) (CoefficientForms R B) m y.1,
          AdicCompletion.eval (parameterIdeal B) B[X] m y.2) := rfl

theorem completedFromCoordinates_toCoordinates (x : CompletedCotangent R B) :
    completedFromCoordinates R B (completedToCoordinates R B x) = x := by
  apply AdicCompletion.ext
  intro m
  change AdicCompletion.eval (parameterIdeal B) Ω[B[X]⁄R] m
    (completedFromCoordinates R B (completedToCoordinates R B x)) = _
  rw [completedFromCoordinates_eval, completedToCoordinates_eval,
    LinearEquiv.symm_apply_apply]
  rfl

theorem completedToCoordinates_fromCoordinates
    (y : CompletedCoefficientForms R B × CompletedPolynomial B) :
    completedToCoordinates R B (completedFromCoordinates R B y) = y := by
  have h (m : ℕ) :
      (AdicCompletion.eval (parameterIdeal B) (CoefficientForms R B) m
          (completedToCoordinates R B (completedFromCoordinates R B y)).1,
        AdicCompletion.eval (parameterIdeal B) B[X] m
          (completedToCoordinates R B (completedFromCoordinates R B y)).2) =
        (AdicCompletion.eval (parameterIdeal B) (CoefficientForms R B) m y.1,
          AdicCompletion.eval (parameterIdeal B) B[X] m y.2) := by
    rw [completedToCoordinates_eval, completedFromCoordinates_eval,
      LinearEquiv.apply_symm_apply]
  apply Prod.ext
  · apply AdicCompletion.ext
    intro m
    exact congrArg Prod.fst (h m)
  · apply AdicCompletion.ext
    intro m
    exact congrArg Prod.snd (h m)

/-- The polynomial cotangent splitting extends to the actual adic completions,
linearly over the completed polynomial ring. -/
def completedEquiv : CompletedCotangent R B ≃ₗ[CompletedPolynomial B]
    CompletedCoefficientForms R B × CompletedPolynomial B where
  __ := completedToCoordinates R B
  invFun := completedFromCoordinates R B
  left_inv := completedFromCoordinates_toCoordinates R B
  right_inv := completedToCoordinates_fromCoordinates R B

theorem completedEquiv_eval (m : ℕ) (x : CompletedCotangent R B) :
    (AdicCompletion.eval (parameterIdeal B) (CoefficientForms R B) m (completedEquiv R B x).1,
      AdicCompletion.eval (parameterIdeal B) B[X] m (completedEquiv R B x).2) =
      jetEquiv R B m (AdicCompletion.eval (parameterIdeal B) Ω[B[X]⁄R] m x) :=
  completedToCoordinates_eval R B m x

theorem completedEquiv_symm_eval (m : ℕ)
    (y : CompletedCoefficientForms R B × CompletedPolynomial B) :
    AdicCompletion.eval (parameterIdeal B) Ω[B[X]⁄R] m ((completedEquiv R B).symm y) =
      (jetEquiv R B m).symm
        (AdicCompletion.eval (parameterIdeal B) (CoefficientForms R B) m y.1,
          AdicCompletion.eval (parameterIdeal B) B[X] m y.2) :=
  completedFromCoordinates_eval R B m y

/-- The completed splitting agrees with the original polynomial splitting. -/
@[simp]
theorem completedEquiv_of (w : Ω[B[X]⁄R]) :
    completedEquiv R B (AdicCompletion.of (parameterIdeal B) Ω[B[X]⁄R] w) =
      (AdicCompletion.of (parameterIdeal B) (CoefficientForms R B) (equiv R B w).1,
        AdicCompletion.of (parameterIdeal B) B[X] (equiv R B w).2) := rfl

/-- Completed reconstruction agrees with reconstruction on original forms. -/
@[simp]
theorem completedEquiv_symm_of (w : CoefficientForms R B) (p : B[X]) :
    (completedEquiv R B).symm
      (AdicCompletion.of (parameterIdeal B) (CoefficientForms R B) w,
        AdicCompletion.of (parameterIdeal B) B[X] p) =
      AdicCompletion.of (parameterIdeal B) Ω[B[X]⁄R]
        (mapBaseChange R B B[X] w + p • D R B[X] X) := by
  change AdicCompletion.of (parameterIdeal B) Ω[B[X]⁄R] (mapBaseChange R B B[X] w) +
    AdicCompletion.of (parameterIdeal B) Ω[B[X]⁄R] (p • D R B[X] X) = _
  rw [map_add]

/-- Completed coordinates of a coefficient differential. -/
@[simp]
theorem completedEquiv_of_D_C (b : B) :
    completedEquiv R B (AdicCompletion.of (parameterIdeal B) Ω[B[X]⁄R] (D R B[X] (C b))) =
      (AdicCompletion.of (parameterIdeal B) (CoefficientForms R B)
        ((1 : B[X]) ⊗ₜ[B] D R B b), 0) := by
  rw [completedEquiv_of, equiv_D_C]
  simp only [map_zero]

/-- Completed coordinates of the original normal differential. -/
@[simp]
theorem completedEquiv_of_D_X :
    completedEquiv R B (AdicCompletion.of (parameterIdeal B) Ω[B[X]⁄R] (D R B[X] X)) =
      (0, AdicCompletion.of (parameterIdeal B) B[X] 1) := by
  rw [completedEquiv_of, equiv_D_X]
  simp only [map_zero]

/-- The completed equivalence preserves and reflects every original
normal-ideal-power stage.  Linearity over the original polynomial ring
already suffices, so no finite-generation assumption is needed. -/
theorem completedEquiv_mem_idealPower_iff (m : ℕ) (x : CompletedCotangent R B) :
    completedEquiv R B x ∈ (parameterIdeal B) ^ m •
        (⊤ : Submodule B[X] (CompletedCoefficientForms R B × CompletedPolynomial B)) ↔
      x ∈ (parameterIdeal B) ^ m • (⊤ : Submodule B[X] (CompletedCotangent R B)) := by
  let e := (completedEquiv R B).restrictScalars B[X]
  have hmap : ((parameterIdeal B) ^ m •
      (⊤ : Submodule B[X] (CompletedCotangent R B))).map e.toLinearMap =
      (parameterIdeal B) ^ m •
        (⊤ : Submodule B[X] (CompletedCoefficientForms R B × CompletedPolynomial B)) := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
  change e x ∈ _ ↔ _
  rw [← hmap, Submodule.mem_map_equiv, e.symm_apply_apply]

end Projective.PolynomialCotangent
