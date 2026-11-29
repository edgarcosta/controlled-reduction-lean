import PoleReduction.DifferentialForms.LogarithmicPrincipalParts

/-!
# Actual localized forms with geometric logarithmic poles

The logarithmic form module is the preimage of geometric logarithmic principal
parts under the actual quotient by regular forms. Its positive-degree elements
are precisely a regular form plus an actual `(dt/t) wedge w` with regular `w`.
This definition uses neither normal coordinates nor injectivity of restriction.
-/

noncomputable section
set_option maxSynthPendingDepth 8

open CategoryTheory KaehlerDifferential

namespace Projective.LogarithmicLocalizedForms

open DifferentialForms LogarithmicPrincipalParts

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] numeratorCoefficientTower principalPartsIntermediateTower

universe u v
variable (R : Type u) (P A : Type v) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  (t : P) [IsLocalization.Away t A]

/-- Actual localized forms whose principal part is geometric logarithmic. -/
def logarithmicForms (q : ℕ) : Submodule P (Forms R A q) :=
  (logarithmicPrincipalParts R P A t q).comap (regularLocalizedForms R P A q).mkQ

/-- Membership is tested by the actual quotient by regular forms. -/
theorem mem_logarithmicForms_iff (q : ℕ) (w : Forms R A q) :
    w ∈ logarithmicForms R P A t q ↔
      (regularLocalizedForms R P A q).mkQ w ∈ logarithmicPrincipalParts R P A t q :=
  Iff.rfl

/-- In degree zero, logarithmic forms are precisely regular functions. -/
theorem logarithmicForms_zero :
    logarithmicForms R P A t 0 = regularLocalizedForms R P A 0 := by
  ext w
  change (regularLocalizedForms R P A 0).mkQ w = 0 ↔ _
  exact Submodule.Quotient.mk_eq_zero _

/-- Regular forms belong to the geometric logarithmic module in every degree. -/
theorem regularLocalizedForms_le_logarithmicForms (q : ℕ) :
    regularLocalizedForms R P A q ≤ logarithmicForms R P A t q := by
  intro w hw
  change (regularLocalizedForms R P A q).mkQ w ∈ logarithmicPrincipalParts R P A t q
  have hw0 : (regularLocalizedForms R P A q).mkQ w = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hw
  rw [hw0]
  exact Submodule.zero_mem _

/-- The actual localized form obtained by wedging a regular form with `dt/t`. -/
def logarithmicFormMap (q : ℕ) : Forms R P q →ₗ[P] Forms R A (q + 1) :=
  (localizedPoleFormAlgebraLinear R P A t (q + 1) 1).comp
    (wedgeLeft R P q (D R P t))

@[simp]
theorem logarithmicFormMap_apply (q : ℕ) (w : Forms R P q) :
    logarithmicFormMap R P A t q w =
      localizedPoleFormMap R P A t (q + 1) 1 (wedgeLeft R P q (D R P t) w) := rfl

/-- The regular wedge numerator is the literal actual localized `dt/t` wedge. -/
theorem logarithmicFormMap_actual_wedge (q : ℕ) (w : Forms R P q) :
    logarithmicFormMap R P A t q w =
      IsLocalization.Away.invSelf (S := A) t •
        wedgeLeft R A q (D R A (algebraMap P A t)) (formMap R P A q w) := by
  change IsLocalization.Away.invSelf (S := A) t ^ 1 •
      formMap R P A (q + 1) (wedgeLeft R P q (D R P t) w) = _
  rw [pow_one, formMap_wedgeLeft, KaehlerDifferential.map_D]

/-- The actual logarithmic generator has the original geometric principal part. -/
@[simp]
theorem mkQ_logarithmicFormMap (q : ℕ) (w : Forms R P q) :
    (regularLocalizedForms R P A (q + 1)).mkQ (logarithmicFormMap R P A t q w) =
      logarithmicMap R P A t q w := rfl

/-- Positive-degree logarithmic forms are a regular form plus a regular logarithmic generator. -/
theorem mem_logarithmicForms_iff_regular_add (q : ℕ) (w : Forms R A (q + 1)) :
    w ∈ logarithmicForms R P A t (q + 1) ↔
      ∃ u : Forms R P (q + 1), ∃ v : Forms R P q,
        w = formMapAlgebraLinear R P A (q + 1) u + logarithmicFormMap R P A t q v := by
  constructor
  · intro hw
    obtain ⟨v, hv⟩ := (mem_logarithmicForms_iff R P A t (q + 1) w).mp hw
    have hregular : w - logarithmicFormMap R P A t q v ∈
        regularLocalizedForms R P A (q + 1) := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (regularLocalizedForms R P A (q + 1)).mkQ
        (w - logarithmicFormMap R P A t q v) = 0
      rw [map_sub, mkQ_logarithmicFormMap, ← hv, sub_self]
    obtain ⟨u, hu⟩ := hregular
    refine ⟨u, v, ?_⟩
    rw [hu, sub_add_cancel]
  · rintro ⟨u, v, rfl⟩
    change (regularLocalizedForms R P A (q + 1)).mkQ
      (formMapAlgebraLinear R P A (q + 1) u + logarithmicFormMap R P A t q v) ∈
        logarithmicPrincipalParts R P A t (q + 1)
    have hu : (regularLocalizedForms R P A (q + 1)).mkQ
        (formMapAlgebraLinear R P A (q + 1) u) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, rfl⟩
    rw [map_add, hu, zero_add, mkQ_logarithmicFormMap]
    exact ⟨v, rfl⟩

/-- Membership has a representative as a regular form plus the actual `dt/t` wedge. -/
theorem mem_logarithmicForms_iff_regular_add_wedge (q : ℕ) (w : Forms R A (q + 1)) :
    w ∈ logarithmicForms R P A t (q + 1) ↔
      ∃ u : Forms R P (q + 1), ∃ v : Forms R P q,
        w = formMap R P A (q + 1) u + IsLocalization.Away.invSelf (S := A) t •
          wedgeLeft R A q (D R A (algebraMap P A t)) (formMap R P A q v) := by
  simpa only [formMapAlgebraLinear_apply, logarithmicFormMap_actual_wedge] using
    mem_logarithmicForms_iff_regular_add R P A t q w

variable {σ τ : Type*} [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ R) A] [IsScalarTower R (MvPolynomial τ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ R) [IsLocalization.Away g A]

/-- Actual differentiation of a logarithmic generator retains the normal-first minus sign. -/
theorem exteriorDerivative_logarithmicFormMap (q : ℕ) (w : Forms R P q) :
    exteriorDerivative R A g (q + 1) (logarithmicFormMap R P A t q w) =
      -logarithmicFormMap R P A t (q + 1) (exteriorDerivative R P f q w) := by
  rw [logarithmicFormMap_apply, exteriorDerivative_localizedPoleFormMap R P A f g t,
    poleNumeratorDifferential_apply, exteriorDerivative_wedge_D, wedgeLeft_self,
    smul_zero, sub_zero, smul_neg, map_neg, logarithmicFormMap_apply]
  exact congrArg Neg.neg (localizedPoleFormMap_raise R P A t (q + 2) 1
    (wedgeLeft R P (q + 1) (D R P t) (exteriorDerivative R P f q w)))

include f in
omit [Fintype σ] in
/-- The actual exterior derivative preserves geometrically defined logarithmic forms. -/
theorem exteriorDerivative_mem_logarithmicForms [Finite σ] (q : ℕ) (w : Forms R A q)
    (hw : w ∈ logarithmicForms R P A t q) :
    exteriorDerivative R A g q w ∈ logarithmicForms R P A t (q + 1) := by
  let := Fintype.ofFinite σ
  change (regularLocalizedForms R P A (q + 1)).mkQ
    (exteriorDerivative R A g q w) ∈ logarithmicPrincipalParts R P A t (q + 1)
  rw [← principalPartDifferential_mk R P A f g q w]
  exact differential_mem_logarithmicPrincipalParts R P A t f g q
    ((regularLocalizedForms R P A q).mkQ w) hw

/-- The derivative restricted to actual localized logarithmic forms. -/
def logarithmicDifferential (q : ℕ) :
    logarithmicForms R P A t q →ₗ[R] logarithmicForms R P A t (q + 1) :=
  ((exteriorDerivative R A g q).comp
    ((logarithmicForms R P A t q).subtype.restrictScalars R)).codRestrict
      ((logarithmicForms R P A t (q + 1)).restrictScalars R)
      (fun w => exteriorDerivative_mem_logarithmicForms R P A t f g q w w.property)

@[simp]
theorem logarithmicDifferential_coe (q : ℕ) (w : logarithmicForms R P A t q) :
    (logarithmicDifferential R P A t f g q w : Forms R A (q + 1)) =
      exteriorDerivative R A g q w := rfl

/-- The restricted actual derivative squares to zero, including the function boundary. -/
theorem logarithmicDifferential_sq (q : ℕ) (w : logarithmicForms R P A t q) :
    logarithmicDifferential R P A t f g (q + 1)
      (logarithmicDifferential R P A t f g q w) = 0 := by
  apply Subtype.ext
  exact exteriorDerivative_sq R A g q w

/-- Actual logarithmic forms form a de Rham subcomplex before taking principal parts. -/
def logarithmicDeRhamComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of R (logarithmicForms R P A t q))
    (fun q => ModuleCat.ofHom (logarithmicDifferential R P A t f g q))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact logarithmicDifferential_sq R P A t f g q)

theorem logarithmicDeRhamComplex_d (q : ℕ) :
    (logarithmicDeRhamComplex R P A t f g).d q (q + 1) =
      ModuleCat.ofHom (logarithmicDifferential R P A t f g q) := by
  simp only [logarithmicDeRhamComplex, CochainComplex.of_d]

/-- The geometric logarithmic form complex includes into the actual localized de Rham complex. -/
def logarithmicDeRhamInclusion :
    logarithmicDeRhamComplex R P A t f g ⟶ localizedDeRhamComplex R A g :=
  CochainComplex.ofHom
    (fun q => ModuleCat.ofHom ((logarithmicForms R P A t q).subtype.restrictScalars R))
    (fun q => by
      rw [logarithmicDeRhamComplex_d, localizedDeRhamComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      rfl)

end Projective.LogarithmicLocalizedForms
