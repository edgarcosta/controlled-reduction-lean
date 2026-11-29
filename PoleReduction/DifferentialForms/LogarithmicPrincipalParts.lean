import PoleReduction.DifferentialForms.PrincipalPartLogProjection
import PoleReduction.DifferentialForms.NormalPoleNumeratorDifferential
import PoleReduction.DifferentialForms.PolynomialParameterActions
import PoleReduction.DifferentialForms.PrincipalPartDifferential

/-!
# Geometric logarithmic principal parts

The logarithmic submodule is defined in actual localized forms modulo regular
forms, using the image of `(dt/t) wedge w` for regular `w`. In degree zero it
is zero. Under the existing regularity and normal-coordinate hypotheses its
image in each positive pole stage is precisely the pure normal weight-zero
summand. This identifies the selected logarithmic projection with the
geometrically defined image; no comparison between charts is asserted here.
-/

noncomputable section
-- Actual finite quotients retain the coefficient and original-algebra module towers.
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

open scoped Pointwise
open KaehlerDifferential

namespace Projective.LogarithmicPrincipalParts

open DifferentialForms
open NormalPrincipalPartCoordinates

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
attribute [local instance 2100] NormalJetExterior.formIntermediateTower

universe u v
variable (R : Type u) (P A : Type v) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  (t : P) [IsLocalization.Away t A]

/-- The principal part of the actual form `(dt/t) wedge w`. -/
def logarithmicMap (q : ℕ) : Forms R P q →ₗ[P] LocalizedPrincipalParts R P A (q + 1) :=
  (polePrincipalPartMap R P A t (q + 1) 1).comp (wedgeLeft R P q (D R P t))

@[simp]
theorem logarithmicMap_apply (q : ℕ) (w : Forms R P q) :
    logarithmicMap R P A t q w =
      polePrincipalPartMap R P A t (q + 1) 1 (wedgeLeft R P q (D R P t) w) := rfl

/-- Geometric logarithmic forms modulo regular forms, including degree zero. -/
def logarithmicPrincipalParts : (q : ℕ) → Submodule P (LocalizedPrincipalParts R P A q)
  | 0 => ⊥
  | q + 1 => LinearMap.range (logarithmicMap R P A t q)

@[simp]
theorem logarithmicPrincipalParts_zero : logarithmicPrincipalParts R P A t 0 = ⊥ := rfl

/-- Positive-degree logarithmic membership is represented by a regular wedge numerator. -/
theorem mem_logarithmicPrincipalParts_iff (q : ℕ)
    (x : LocalizedPrincipalParts R P A (q + 1)) :
    x ∈ logarithmicPrincipalParts R P A t (q + 1) ↔
      ∃ w : Forms R P q, logarithmicMap R P A t q w = x := Iff.rfl

/-- Geometric logarithmic principal parts have ordinary pole at most one. -/
theorem logarithmicPrincipalParts_le_poleOne (q : ℕ) :
    logarithmicPrincipalParts R P A t (q + 1) ≤ polePrincipalParts R P A t (q + 1) 1 := by
  rintro x ⟨w, rfl⟩
  exact ⟨wedgeLeft R P q (D R P t) w, rfl⟩

/-- A geometric logarithmic form represented in any positive ordinary pole stage. -/
def logarithmicStageMap (q m : ℕ) :
    Forms R P q →ₗ[P] polePrincipalParts R P A t (q + 1) (m + 1) :=
  (logarithmicMap R P A t q).codRestrict _ (fun w =>
    polePrincipalParts_mono R P A t (q + 1) (Nat.succ_le_succ (Nat.zero_le m))
      (logarithmicPrincipalParts_le_poleOne R P A t q ⟨w, rfl⟩))

@[simp]
theorem logarithmicStageMap_coe (q m : ℕ) (w : Forms R P q) :
    (logarithmicStageMap R P A t q m w : LocalizedPrincipalParts R P A (q + 1)) =
      logarithmicMap R P A t q w := rfl

/-- Increasing the pole bound preserves the actual logarithmic form. -/
theorem logarithmicStageMap_inclusion (q m : ℕ) (w : Forms R P q) :
    polePrincipalPartsInclusion R P A t (q + 1) (Nat.le_succ (m + 1))
        (logarithmicStageMap R P A t q m w) =
      logarithmicStageMap R P A t q (m + 1) w := by
  apply Subtype.ext
  rfl

section NormalCoordinates

variable [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))

local notation "B" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "G" => fun q : ℕ => (Forms R B q : Type _)

/-- The tangential coefficient of a regular form at normal order zero. -/
def coefficientAtDivisor : (q : ℕ) → Forms R P q →ₗ[R] Forms R B q
  | 0 => ((LinearMap.proj 0).comp
      (finiteZeroNumeratorCoordinates R P t ht 1).toLinearMap).comp
        ((poleNumeratorMultiples R P t 0 1).mkQ.restrictScalars R)
  | q + 1 => (((LinearMap.proj 0).comp (LinearMap.fst R _ _)).comp
      (finiteNumeratorCoordinates R P t ht q 1).toLinearMap).comp
        ((poleNumeratorMultiples R P t (q + 1) 1).mkQ.restrictScalars R)

/-- Every divisor coefficient has a regular representative in these finite coordinates. -/
theorem coefficientAtDivisor_surjective (q : ℕ) :
    Function.Surjective (coefficientAtDivisor R P t ht q) := by
  intro b
  cases q with
  | zero =>
    obtain ⟨w, hw⟩ := (poleNumeratorMultiples R P t 0 1).mkQ_surjective
      ((finiteZeroNumeratorCoordinates R P t ht 1).symm (fun _ => b))
    refine ⟨w, ?_⟩
    change finiteZeroNumeratorCoordinates R P t ht 1
      ((poleNumeratorMultiples R P t 0 1).mkQ w) 0 = b
    rw [hw, LinearEquiv.apply_symm_apply]
  | succ q =>
    obtain ⟨w, hw⟩ := (poleNumeratorMultiples R P t (q + 1) 1).mkQ_surjective
      ((finiteNumeratorCoordinates R P t ht q 1).symm ((fun _ => b), 0))
    refine ⟨w, ?_⟩
    change (finiteNumeratorCoordinates R P t ht q 1
      ((poleNumeratorMultiples R P t (q + 1) 1).mkQ w)).1 0 = b
    rw [hw, LinearEquiv.apply_symm_apply]

omit [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})] in
/-- The adic and polynomial quotient conventions give the same actual `dT` wedge. -/
theorem polynomialParameterWedge_eq (q m : ℕ)
    (x : PolynomialCoefficientExterior.FormJet R B q m) :
    NormalJetExterior.parameterWedgeAdic R (Polynomial B) Polynomial.X q m x =
      PolynomialParameterActions.parameterWedgeFormJet R B q m x := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

set_option maxHeartbeats 1000000 in
-- The exterior comparison passes through the original scalar and ideal-power quotients.
/-- Finite numerator coordinates retain left wedge by the original parameter differential. -/
theorem finiteNumeratorCoordinates_wedge (q m : ℕ) (w : Forms R P (q + 1)) :
    finiteNumeratorCoordinates R P t ht (q + 1) m
      ((poleNumeratorMultiples R P t (q + 2) m).mkQ
        (wedgeLeft R P (q + 1) (D R P t) w)) =
      (0, (finiteNumeratorCoordinates R P t ht q m
        ((poleNumeratorMultiples R P t (q + 1) m).mkQ w)).1) := by
  change PolynomialFormSequences.finiteEquiv R B (q + 1) m
      (NormalJetExterior.adicNormalExteriorEquiv R P t ht (q + 2) m
        (Submodule.Quotient.mk (wedgeLeft R P (q + 1) (D R P t) w))) = _
  rw [← NormalJetExterior.parameterWedgeAdic_mk R P t (q + 1) m,
    NormalJetExterior.adicNormalExteriorEquiv_parameterWedge R P t ht (q + 1) m]
  erw [polynomialParameterWedge_eq R P t (q + 1) m,
    PolynomialParameterActions.finiteEquiv_parameterWedgeFormJet]
  rfl

set_option maxHeartbeats 1000000 in
-- The degree-zero boundary uses the same adjacent finite quotient comparison.
/-- The wedge formula from regular functions to one-forms has the same pure normal part. -/
theorem finiteNumeratorCoordinates_wedge_zero (m : ℕ) (w : Forms R P 0) :
    finiteNumeratorCoordinates R P t ht 0 m
      ((poleNumeratorMultiples R P t 1 m).mkQ (wedgeLeft R P 0 (D R P t) w)) =
      (0, finiteZeroNumeratorCoordinates R P t ht m
        ((poleNumeratorMultiples R P t 0 m).mkQ w)) := by
  change PolynomialFormSequences.finiteEquiv R B 0 m
      (NormalJetExterior.adicNormalExteriorEquiv R P t ht 1 m
        (Submodule.Quotient.mk (wedgeLeft R P 0 (D R P t) w))) = _
  rw [← NormalJetExterior.parameterWedgeAdic_mk R P t 0 m,
    NormalJetExterior.adicNormalExteriorEquiv_parameterWedge R P t ht 0 m]
  erw [polynomialParameterWedge_eq R P t 0 m,
    PolynomialParameterActions.finiteEquiv_parameterWedgeFormJet_zero]
  rfl

variable (hinj : ∀ q, Function.Injective (formMapAlgebraLinear R P A q))

local notation "coord" => NormalPolarPrincipalPartCoordinates.finitePrincipalPartCoordinates
  R P t ht A

/-- At pole one, the actual logarithmic numerator has precisely the pure `b_0` coordinate. -/
theorem logarithmicStageMap_coordinates_one (q : ℕ) (w : Forms R P q) :
    coord q 1 (hinj (q + 1)) (logarithmicStageMap R P A t q 0 w) =
      FinitePolarLogReduction.residueSection R G 0 q (coefficientAtDivisor R P t ht q w) := by
  have h : logarithmicStageMap R P A t q 0 w =
      poleNumeratorJetEquivPrincipalParts R P A t (q + 1) 1 (hinj (q + 1))
        ((poleNumeratorMultiples R P t (q + 1) 1).mkQ
          (wedgeLeft R P q (D R P t) w)) := by
    apply Subtype.ext
    rfl
  rw [h, NormalPolarPrincipalPartCoordinates.finitePrincipalPartCoordinates_apply,
    finitePrincipalPartCoordinates_numerator]
  cases q with
  | zero =>
    rw [finiteNumeratorCoordinates_wedge_zero]
    apply Prod.ext
    · rfl
    · funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
  | succ q =>
    rw [finiteNumeratorCoordinates_wedge]
    apply Prod.ext
    · rfl
    · funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl

/-- Every actual logarithmic form equals the selected pure residue section at pole one. -/
theorem logarithmicStageMap_eq_residueSection_one (q : ℕ) (w : Forms R P q) :
    logarithmicStageMap R P A t q 0 w =
      PrincipalPartPolarCalculus.residueSection R P A t ht hinj q 0
        (coefficientAtDivisor R P t ht q w) := by
  apply (coord q 1 (hinj (q + 1))).injective
  rw [logarithmicStageMap_coordinates_one, PrincipalPartPolarCalculus.residueSection_coordinates]

/-- The same geometric logarithmic form is pure residue at every positive pole bound. -/
theorem logarithmicStageMap_eq_residueSection (q m : ℕ) (w : Forms R P q) :
    logarithmicStageMap R P A t q m w =
      PrincipalPartPolarCalculus.residueSection R P A t ht hinj q m
        (coefficientAtDivisor R P t ht q w) := by
  induction m with
  | zero => exact logarithmicStageMap_eq_residueSection_one R P A t ht hinj q w
  | succ m ih =>
    rw [← logarithmicStageMap_inclusion, ih,
      PrincipalPartPolarCalculus.residueSection_inclusion]

/-- The geometric logarithmic image is exactly the image of the selected residue section. -/
theorem mem_logarithmic_iff_mem_range_residueSection (q m : ℕ)
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    (x : LocalizedPrincipalParts R P A (q + 1)) ∈
        logarithmicPrincipalParts R P A t (q + 1) ↔
      x ∈ LinearMap.range (PrincipalPartPolarCalculus.residueSection R P A t ht hinj q m) := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨coefficientAtDivisor R P t ht q w, ?_⟩
    rw [← logarithmicStageMap_eq_residueSection]
    exact Subtype.ext hw
  · rintro ⟨b, rfl⟩
    obtain ⟨w, rfl⟩ := coefficientAtDivisor_surjective R P t ht q b
    rw [← logarithmicStageMap_eq_residueSection]
    exact ⟨w, rfl⟩

/-- The selected projection fixes exactly the actual geometric logarithmic principal parts. -/
theorem mem_logarithmic_iff_eq_logarithmicPart (q m : ℕ)
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    (x : LocalizedPrincipalParts R P A (q + 1)) ∈
        logarithmicPrincipalParts R P A t (q + 1) ↔
      x = PrincipalPartPolarCalculus.logarithmicPart R P A t ht hinj q m x := by
  rw [mem_logarithmic_iff_mem_range_residueSection R P A t ht hinj q m x,
    PrincipalPartPolarCalculus.mem_range_residueSection_iff]

/-- Selected finite coordinates recognize actual logarithmic forms as pure normal weight zero. -/
theorem mem_logarithmic_iff_coordinates (q m : ℕ)
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    (x : LocalizedPrincipalParts R P A (q + 1)) ∈
        logarithmicPrincipalParts R P A t (q + 1) ↔
      coord q (m + 1) (hinj (q + 1)) x =
        FinitePolarLogReduction.logarithmicPart R G m q
          (coord q (m + 1) (hinj (q + 1)) x) := by
  rw [mem_logarithmic_iff_eq_logarithmicPart R P A t ht hinj q m x]
  constructor
  · intro hx
    calc
      _ = coord q (m + 1) (hinj (q + 1))
          (PrincipalPartPolarCalculus.logarithmicPart R P A t ht hinj q m x) := congrArg _ hx
      _ = _ := PrincipalPartPolarCalculus.logarithmicPart_coordinates R P A t ht hinj q m x
  · intro hx
    apply (coord q (m + 1) (hinj (q + 1))).injective
    rw [PrincipalPartPolarCalculus.logarithmicPart_coordinates]
    exact hx

/-- Equivalently, every positive Laurent-weight pair vanishes for a geometric log form. -/
theorem mem_logarithmic_iff_weights (q m : ℕ)
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    (x : LocalizedPrincipalParts R P A (q + 1)) ∈
        logarithmicPrincipalParts R P A t (q + 1) ↔
      ∀ i, PolarCoefficientComplex.weightComponent R G (m + 1) q i
        (coord q (m + 1) (hinj (q + 1)) x) = 0 := by
  rw [mem_logarithmic_iff_coordinates R P A t ht hinj q m x]
  exact FinitePolarLogReduction.eq_logarithmicPart_iff R G m q
    (coord q (m + 1) (hinj (q + 1)) x)

end NormalCoordinates

section Differential

open CategoryTheory

variable {σ τ : Type*} [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ R) A] [IsScalarTower R (MvPolynomial τ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ R) [IsLocalization.Away g A]

/-- Actual logarithmic differentiation has the negative coefficient sign,
before any choice of normal coordinates. -/
theorem differential_logarithmicMap (q : ℕ) (w : Forms R P q) :
    principalPartDifferential R P A f g (q + 1) (logarithmicMap R P A t q w) =
      -logarithmicMap R P A t (q + 1) (exteriorDerivative R P f q w) := by
  rw [logarithmicMap_apply, principalPartDifferential_polePrincipalPartMap,
    poleNumeratorDifferential_apply, exteriorDerivative_wedge_D, wedgeLeft_self,
    smul_zero, sub_zero, smul_neg, map_neg, logarithmicMap_apply]
  have h := polePrincipalPartMap_raise_le R P A t (q + 2) (show 1 ≤ 2 by decide)
    (wedgeLeft R P (q + 1) (D R P t) (exteriorDerivative R P f q w))
  simpa only [Nat.reduceSub, pow_one] using congrArg Neg.neg h

/-- The actual logarithmic image is stable under exterior differentiation in every degree. -/
theorem differential_mem_logarithmicPrincipalParts (q : ℕ)
    (x : LocalizedPrincipalParts R P A q)
    (hx : x ∈ logarithmicPrincipalParts R P A t q) :
    principalPartDifferential R P A f g q x ∈ logarithmicPrincipalParts R P A t (q + 1) := by
  cases q with
  | zero =>
    have hx0 : x = 0 := hx
    rw [hx0, map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨w, rfl⟩ := hx
    rw [differential_logarithmicMap]
    exact ⟨-exteriorDerivative R P f q w, map_neg _ _⟩

/-- The differential restricted to the geometrically defined logarithmic principal parts. -/
def logarithmicDifferential (q : ℕ) :
    logarithmicPrincipalParts R P A t q →ₗ[R] logarithmicPrincipalParts R P A t (q + 1) :=
  ((principalPartDifferential R P A f g q).comp
    ((logarithmicPrincipalParts R P A t q).subtype.restrictScalars R)).codRestrict
      ((logarithmicPrincipalParts R P A t (q + 1)).restrictScalars R)
      (fun w => differential_mem_logarithmicPrincipalParts R P A t f g q w w.property)

@[simp]
theorem logarithmicDifferential_coe (q : ℕ) (x : logarithmicPrincipalParts R P A t q) :
    (logarithmicDifferential R P A t f g q x : LocalizedPrincipalParts R P A (q + 1)) =
      principalPartDifferential R P A f g q x := rfl

/-- The geometric logarithmic differential squares to zero on its actual submodules. -/
theorem logarithmicDifferential_sq (q : ℕ) (x : logarithmicPrincipalParts R P A t q) :
    logarithmicDifferential R P A t f g (q + 1)
      (logarithmicDifferential R P A t f g q x) = 0 := by
  apply Subtype.ext
  exact principalPartDifferential_sq R P A f g q x

/-- The actual geometric logarithmic principal-part cochain complex. -/
def logarithmicComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of R (logarithmicPrincipalParts R P A t q))
    (fun q => ModuleCat.ofHom (logarithmicDifferential R P A t f g q))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact logarithmicDifferential_sq R P A t f g q)

theorem logarithmicComplex_d (q : ℕ) :
    (logarithmicComplex R P A t f g).d q (q + 1) =
      ModuleCat.ofHom (logarithmicDifferential R P A t f g q) := by
  simp only [logarithmicComplex, CochainComplex.of_d]

/-- Geometric logarithmic principal parts form a subcomplex of actual principal parts. -/
def logarithmicComplexInclusion :
    logarithmicComplex R P A t f g ⟶ principalPartDeRhamComplex R P A f g :=
  CochainComplex.ofHom
    (fun q => ModuleCat.ofHom ((logarithmicPrincipalParts R P A t q).subtype.restrictScalars R))
    (fun q => by
      rw [logarithmicComplex_d, principalPartDeRhamComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl)

end Differential

end Projective.LogarithmicPrincipalParts
