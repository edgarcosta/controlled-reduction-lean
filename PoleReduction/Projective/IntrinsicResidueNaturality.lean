import PoleReduction.Projective.IntrinsicLogarithmicResidue

/-!
# Actual quotient-map naturality of logarithmic residue

A commuting square of ambient and complement algebra maps induces maps on
the actual quotient by regular forms, its geometric logarithmic submodule,
and the actual divisor quotient algebras. The intrinsic residue commutes
with these maps. No compatibility between chosen normal splittings is
assumed, and no coefficient is inverted.
-/

noncomputable section
set_option maxSynthPendingDepth 8

namespace Projective.IntrinsicResidueNaturality

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms
open IntrinsicLogarithmicResidue

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
attribute [local instance 2100] NormalJetExterior.formIntermediateTower

universe uR uP
variable (R : Type uR) (P A Q C : Type uP)
  [CommRing R] [CommRing P] [CommRing A] [CommRing Q] [CommRing C]
  [Algebra R P] [Algebra R A] [Algebra R Q] [Algebra R C]
  [Algebra P A] [Algebra Q C] [IsScalarTower R P A] [IsScalarTower R Q C]
  (hP : P →ₐ[R] Q) (hA : A →ₐ[R] C)
  (hcomm : ∀ p : P, hA (algebraMap P A p) = algebraMap Q C (hP p))

/-- Actual form restriction descends through the original regular-form images. -/
def principalPartRestriction (q : ℕ) :
    LocalizedPrincipalParts R P A q →ₗ[R] LocalizedPrincipalParts R Q C q := by
  let J := regularLocalizedForms R P A q
  let K := regularLocalizedForms R Q C q
  let F : (Forms R A q ⧸ J.restrictScalars R) →ₗ[R]
      Forms R C q ⧸ K.restrictScalars R :=
    (J.restrictScalars R).mapQ (K.restrictScalars R) (formMapOfHom R A C hA q)
      (fun w hw => LocalizedFormRestriction.formMapOfHom_mem_regularLocalizedForms
        R P A Q C hP hA hcomm q w hw)
  exact (Submodule.Quotient.restrictScalarsEquiv R K).toLinearMap.comp
    (F.comp (Submodule.Quotient.restrictScalarsEquiv R J).symm.toLinearMap)

@[simp]
theorem principalPartRestriction_mk (q : ℕ) (w : Forms R A q) :
    principalPartRestriction R P A Q C hP hA hcomm q
        ((regularLocalizedForms R P A q).mkQ w) =
      (regularLocalizedForms R Q C q).mkQ (formMapOfHom R A C hA q w) := rfl

variable (t : P) [IsLocalization.Away t A] [IsLocalization.Away (hP t) C]

/-- Restriction of the actual logarithmic generator uses the restricted regular numerator. -/
theorem principalPartRestriction_logarithmicMap (q : ℕ) (w : Forms R P q) :
    principalPartRestriction R P A Q C hP hA hcomm (q + 1)
        (logarithmicMap R P A t q w) =
      logarithmicMap R Q C (hP t) q (formMapOfHom R P Q hP q w) := by
  rw [← mkQ_logarithmicFormMap, principalPartRestriction_mk,
    LocalizedFormRestriction.formMapOfHom_logarithmicFormMap R P A Q C hP hA hcomm t q w,
    mkQ_logarithmicFormMap]

/-- The actual quotient restriction preserves geometric logarithmic principal parts. -/
def logarithmicRestriction (q : ℕ) :
    logarithmicPrincipalParts R P A t (q + 1) →ₗ[R]
      logarithmicPrincipalParts R Q C (hP t) (q + 1) where
  toFun x := ⟨principalPartRestriction R P A Q C hP hA hcomm (q + 1) x, by
    obtain ⟨w, hw⟩ := x.property
    rw [← hw, principalPartRestriction_logarithmicMap]
    exact ⟨formMapOfHom R P Q hP q w, rfl⟩⟩
  map_add' x y := Subtype.ext
    ((principalPartRestriction R P A Q C hP hA hcomm (q + 1)).map_add x y)
  map_smul' a x := Subtype.ext
    ((principalPartRestriction R P A Q C hP hA hcomm (q + 1)).map_smul a x)

@[simp]
theorem logarithmicRestriction_coe (q : ℕ)
    (x : logarithmicPrincipalParts R P A t (q + 1)) :
    (logarithmicRestriction R P A Q C hP hA hcomm t q x :
        LocalizedPrincipalParts R Q C (q + 1)) =
      principalPartRestriction R P A Q C hP hA hcomm (q + 1) x := rfl

/-- The actual logarithmic restriction retains the same regular generator. -/
theorem logarithmicRestriction_generator (q : ℕ) (w : Forms R P q) :
    logarithmicRestriction R P A Q C hP hA hcomm t q
        (logarithmicGenerator R P A t q w) =
      logarithmicGenerator R Q C (hP t) q (formMapOfHom R P Q hP q w) := by
  apply Subtype.ext
  exact principalPartRestriction_logarithmicMap R P A Q C hP hA hcomm t q w

omit [IsLocalization.Away t A] [IsLocalization.Away (hP t) C] in
/-- The actual divisor quotient map induced by the original ambient algebra map. -/
def divisorRestriction : (P ⧸ Ideal.span {t}) →ₐ[R] Q ⧸ Ideal.span {hP t} :=
  Ideal.quotientMapₐ _ hP (by
    apply Ideal.span_le.mpr
    intro p hp
    change hP p ∈ Ideal.span {hP t}
    rw [Set.mem_singleton_iff.mp hp]
    exact Ideal.subset_span (Set.mem_singleton (hP t)))

@[simp]
theorem divisorRestriction_mk (p : P) :
    divisorRestriction R P Q hP t (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (hP p) := rfl

/-- Restriction of actual divisor forms is the quotient of the ambient form restriction. -/
theorem divisorRestriction_formMap (q : ℕ) (w : Forms R P q) :
    formMapOfHom R (P ⧸ Ideal.span {t}) (Q ⧸ Ideal.span {hP t})
        (divisorRestriction R P Q hP t) q (formMap R P (P ⧸ Ideal.span {t}) q w) =
      formMap R Q (Q ⧸ Ideal.span {hP t}) q (formMapOfHom R P Q hP q w) :=
  LocalizedFormRestriction.formMapOfHom_regular R P (P ⧸ Ideal.span {t})
    Q (Q ⧸ Ideal.span {hP t}) hP (divisorRestriction R P Q hP t) (fun _ => rfl) q w

variable [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  [Algebra.FormallySmooth R (Q ⧸ Ideal.span {hP t})]
  (ht : Function.Injective (t * ·)) (htQ : Function.Injective (hP t * ·))
  (hinjP : ∀ q, Function.Injective (formMapAlgebraLinear R P A q))
  (hinjQ : ∀ q, Function.Injective (formMapAlgebraLinear R Q C q))

/-- Intrinsic logarithmic residue commutes with the actual algebra and quotient restrictions. -/
theorem residue_restriction (q : ℕ) (x : logarithmicPrincipalParts R P A t (q + 1)) :
    residue R Q C (hP t) htQ hinjQ q
        (logarithmicRestriction R P A Q C hP hA hcomm t q x) =
      formMapOfHom R (P ⧸ Ideal.span {t}) (Q ⧸ Ideal.span {hP t})
        (divisorRestriction R P Q hP t) q (residue R P A t ht hinjP q x) := by
  obtain ⟨w, rfl⟩ := logarithmicGenerator_surjective R P A t q x
  rw [logarithmicRestriction_generator, residue_generator, residue_generator,
    divisorRestriction_formMap]

end Projective.IntrinsicResidueNaturality
