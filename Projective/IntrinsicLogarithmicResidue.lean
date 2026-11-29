import PoleReduction.DifferentialForms.NormalJetDivisorEvaluation

/-!
# Intrinsic residue of actual geometric logarithmic principal parts

On the independently defined geometric logarithmic submodule, the selected
normal residue equals actual restriction of the logarithmic numerator to the
divisor. The resulting map is an equivalence and is uniquely characterized
by that generator formula. Thus any construction with the same actual
generator formula gives the same residue, regardless of auxiliary coordinates.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

namespace Projective.IntrinsicLogarithmicResidue

open DifferentialForms LogarithmicPrincipalParts

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
attribute [local instance 2100] NormalJetExterior.formIntermediateTower

universe uR uP
variable (R : Type uR) (P A : Type uP) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  (t : P) [IsLocalization.Away t A]

/-- An actual logarithmic numerator, with its geometric logarithmic membership. -/
def logarithmicGenerator (q : ℕ) :
    Forms R P q →ₗ[P] logarithmicPrincipalParts R P A t (q + 1) :=
  (logarithmicMap R P A t q).codRestrict _ (fun w => ⟨w, rfl⟩)

@[simp]
theorem logarithmicGenerator_coe (q : ℕ) (w : Forms R P q) :
    (logarithmicGenerator R P A t q w : LocalizedPrincipalParts R P A (q + 1)) =
      logarithmicMap R P A t q w := rfl

/-- Actual logarithmic numerators exhaust the geometric logarithmic submodule. -/
theorem logarithmicGenerator_surjective (q : ℕ) :
    Function.Surjective (logarithmicGenerator R P A t q) := by
  intro x
  obtain ⟨w, hw⟩ := x.property
  exact ⟨w, Subtype.ext hw⟩

/-- Equality on actual logarithmic generators determines a relative-linear map. -/
theorem logarithmicGenerator_ext (q : ℕ) {M : Type*} [AddCommGroup M] [Module R M]
    (F G : logarithmicPrincipalParts R P A t (q + 1) →ₗ[R] M)
    (h : ∀ w, F (logarithmicGenerator R P A t q w) =
      G (logarithmicGenerator R P A t q w)) : F = G := by
  apply LinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ := logarithmicGenerator_surjective R P A t q x
  exact h w

/-- The actual inclusion of logarithmic principal parts into the first pole stage. -/
def logarithmicToPoleOne (q : ℕ) :
    logarithmicPrincipalParts R P A t (q + 1) →ₗ[P]
      polePrincipalParts R P A t (q + 1) 1 :=
  Submodule.inclusion (logarithmicPrincipalParts_le_poleOne R P A t q)

@[simp]
theorem logarithmicToPoleOne_generator (q : ℕ) (w : Forms R P q) :
    logarithmicToPoleOne R P A t q (logarithmicGenerator R P A t q w) =
      logarithmicStageMap R P A t q 0 w := rfl

variable [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))
  (hinj : ∀ q, Function.Injective (formMapAlgebraLinear R P A q))

local notation "B" => P ⧸ Ideal.span (Singleton.singleton t)

/-- The normal residue restricted to the actual geometric logarithmic submodule. -/
def residue (q : ℕ) : logarithmicPrincipalParts R P A t (q + 1) →ₗ[R] Forms R B q :=
  (NormalPolarPrincipalPartCoordinates.residueCandidate R P t ht A q 0 (hinj (q + 1))).comp
    ((logarithmicToPoleOne R P A t q).restrictScalars R)

/-- The residue of an actual logarithmic generator is actual divisor restriction. -/
theorem residue_generator (q : ℕ) (w : Forms R P q) :
    residue R P A t ht hinj q (logarithmicGenerator R P A t q w) =
      formMap R P B q w := by
  change NormalPolarPrincipalPartCoordinates.residueCandidate R P t ht A q 0 (hinj (q + 1))
    (logarithmicStageMap R P A t q 0 w) = _
  rw [logarithmicStageMap_eq_residueSection_one R P A t ht hinj q w,
    PrincipalPartPolarCalculus.residue_residueSection R P A t ht hinj q 0,
    NormalJetDivisorEvaluation.coefficientAtDivisor_eq_formMap R P t ht q w]

/-- The geometric logarithmic residue is onto actual divisor forms. -/
theorem residue_surjective (q : ℕ) : Function.Surjective (residue R P A t ht hinj q) := by
  intro b
  obtain ⟨w, hw⟩ := coefficientAtDivisor_surjective R P t ht q b
  refine ⟨logarithmicGenerator R P A t q w, ?_⟩
  rw [residue_generator, ← NormalJetDivisorEvaluation.coefficientAtDivisor_eq_formMap]
  exact hw

/-- A geometric logarithmic principal part is determined by its actual residue. -/
theorem residue_injective (q : ℕ) : Function.Injective (residue R P A t ht hinj q) := by
  intro x y hxy
  let X := logarithmicToPoleOne R P A t q x
  let Y := logarithmicToPoleOne R P A t q y
  have hx : X = PrincipalPartPolarCalculus.logarithmicPart R P A t ht hinj q 0 X :=
    (mem_logarithmic_iff_eq_logarithmicPart R P A t ht hinj q 0 X).mp x.property
  have hy : Y = PrincipalPartPolarCalculus.logarithmicPart R P A t ht hinj q 0 Y :=
    (mem_logarithmic_iff_eq_logarithmicPart R P A t ht hinj q 0 Y).mp y.property
  have hXY : X = Y := by
    exact hx.trans ((congrArg (PrincipalPartPolarCalculus.residueSection
      R P A t ht hinj q 0) hxy).trans hy.symm)
  exact Subtype.ext (congrArg
    (fun z : polePrincipalParts R P A t (q + 1) 1 =>
      (z : LocalizedPrincipalParts R P A (q + 1))) hXY)

/-- The intrinsic residue is an equivalence with actual divisor forms in every degree. -/
def residueEquiv (q : ℕ) :
    logarithmicPrincipalParts R P A t (q + 1) ≃ₗ[R] Forms R B q :=
  LinearEquiv.ofBijective (residue R P A t ht hinj q)
    ⟨residue_injective R P A t ht hinj q, residue_surjective R P A t ht hinj q⟩

@[simp]
theorem residueEquiv_apply (q : ℕ)
    (x : logarithmicPrincipalParts R P A t (q + 1)) :
    residueEquiv R P A t ht hinj q x = residue R P A t ht hinj q x := rfl

/-- The equivalence has the intrinsic logarithmic generator formula. -/
theorem residueEquiv_generator (q : ℕ) (w : Forms R P q) :
    residueEquiv R P A t ht hinj q (logarithmicGenerator R P A t q w) =
      formMap R P B q w := residue_generator R P A t ht hinj q w

/-- The actual generator formula uniquely characterizes the residue map. -/
theorem residue_unique (q : ℕ)
    (F : logarithmicPrincipalParts R P A t (q + 1) →ₗ[R] Forms R B q)
    (hF : ∀ w, F (logarithmicGenerator R P A t q w) = formMap R P B q w) :
    F = residue R P A t ht hinj q := by
  apply logarithmicGenerator_ext R P A t q
  intro w
  rw [hF, residue_generator]

/-- Residue is linear over the original ambient algebra through its divisor quotient. -/
theorem residue_smul (q : ℕ) (a : P)
    (x : logarithmicPrincipalParts R P A t (q + 1)) :
    residue R P A t ht hinj q (a • x) =
      a • residue R P A t ht hinj q x := by
  obtain ⟨w, rfl⟩ := logarithmicGenerator_surjective R P A t q x
  rw [← map_smul, residue_generator, formMap_smul, residue_generator]
  rfl

/-- The same intrinsic residue bundled over the original ambient algebra. -/
def residueAlgebraLinear (q : ℕ) :
    logarithmicPrincipalParts R P A t (q + 1) →ₗ[P] Forms R B q where
  toFun := residue R P A t ht hinj q
  map_add' := (residue R P A t ht hinj q).map_add
  map_smul' := residue_smul R P A t ht hinj q

/-- Ambient-algebra linearity retains the quotient action on actual divisor forms. -/
def residueAlgebraEquiv (q : ℕ) :
    logarithmicPrincipalParts R P A t (q + 1) ≃ₗ[P] Forms R B q :=
  LinearEquiv.ofBijective (residueAlgebraLinear R P A t ht hinj q)
    ⟨residue_injective R P A t ht hinj q, residue_surjective R P A t ht hinj q⟩

include ht hinj in
/-- Vanishing of a logarithmic generator is exactly vanishing of its divisor restriction. -/
theorem logarithmicGenerator_eq_zero_iff (q : ℕ) (w : Forms R P q) :
    logarithmicGenerator R P A t q w = 0 ↔ formMap R P B q w = 0 := by
  rw [← (residueEquiv R P A t ht hinj q).map_eq_zero_iff, residueEquiv_generator]

end Projective.IntrinsicLogarithmicResidue
