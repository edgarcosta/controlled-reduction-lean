import PoleReduction.DifferentialForms.JetExteriorDerivative
import PoleReduction.DifferentialForms.CompletedJetDerivation
import PoleReduction.DifferentialForms.LocalizedDeRhamComplex

/-!
# The actual completed exterior de Rham complex

Complete the original exterior-power modules, rather than replacing them by
the differentials of a fixed truncated ring. The genuine exterior derivative
extends by its successive-order quotient maps. Its one-order loss and square
zero identity give an actual cochain complex, and the original de Rham complex
maps to this completion. The regular polynomial specialization completes before
the chosen parameter is inverted.
-/

noncomputable section
set_option maxSynthPendingDepth 8
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

attribute [local instance 2100] jetFormsScalarTower

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]

/-- The parameter-adic completion of the original form module. -/
abbrev CompletedForms (t : A) (q : Nat) :=
  AdicCompletion (Ideal.span {t}) (Forms R A q)

/-- The exterior derivative on standard consecutive adic quotients. -/
def finiteAdicExteriorDerivative (t : A) (q m : Nat) :
    (Forms R A q ⧸ ((Ideal.span {t}) ^ (m + 1) • (⊤ : Submodule A (Forms R A q)))) →ₗ[R]
      Forms R A (q + 1) ⧸
        ((Ideal.span {t}) ^ m • (⊤ : Submodule A (Forms R A (q + 1)))) :=
  (JetDifferentials.jetAdicQuotientEquiv R A (Forms R A (q + 1)) t m).toLinearMap.comp
    ((jetExteriorDerivative R A f t q m).comp
      (JetDifferentials.jetAdicQuotientEquiv R A (Forms R A q) t (m + 1)).symm.toLinearMap)

@[simp]
theorem finiteAdicExteriorDerivative_mk (t : A) (q m : Nat) (w : Forms R A q) :
    finiteAdicExteriorDerivative R A f t q m
      (((Ideal.span {t}) ^ (m + 1) • (⊤ : Submodule A (Forms R A q))).mkQ w) =
      ((Ideal.span {t}) ^ m • (⊤ : Submodule A (Forms R A (q + 1)))).mkQ
        (exteriorDerivative R A f q w) := rfl

/-- Further truncation commutes with exterior differentiation. -/
theorem finiteAdicExteriorDerivative_compatible (t : A) (q : Nat)
    {m n : Nat} (h : m ≤ n) :
    ((AdicCompletion.transitionMap (Ideal.span {t})
      (Forms R A (q + 1)) h).restrictScalars R).comp
        (finiteAdicExteriorDerivative R A f t q n) =
      (finiteAdicExteriorDerivative R A f t q m).comp
        ((AdicCompletion.transitionMap (Ideal.span {t}) (Forms R A q)
          (Nat.add_le_add_right h 1)).restrictScalars R) := by
  apply LinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ :=
    ((Ideal.span {t}) ^ (n + 1) • (⊤ : Submodule A (Forms R A q))).mkQ_surjective x
  rfl

/-- Consecutive finite maps have zero composite with a two-order source shift. -/
theorem finiteAdicExteriorDerivative_sq (t : A) (q m : Nat)
    (w : Forms R A q ⧸
      ((Ideal.span {t}) ^ (m + 2) • (⊤ : Submodule A (Forms R A q)))) :
    finiteAdicExteriorDerivative R A f t (q + 1) m
      (finiteAdicExteriorDerivative R A f t q (m + 1) w) = 0 := by
  obtain ⟨v, rfl⟩ :=
    ((Ideal.span {t}) ^ (m + 2) • (⊤ : Submodule A (Forms R A q))).mkQ_surjective w
  rw [finiteAdicExteriorDerivative_mk, finiteAdicExteriorDerivative_mk,
    exteriorDerivative_sq, map_zero]

/-- Continuous extension of the actual exterior derivative. -/
def completedExteriorDerivative (t : A) (q : Nat) :
    CompletedForms R A t q →ₗ[R] CompletedForms R A t (q + 1) :=
  AdicMaps.completedMapOfFinite R A (Ideal.span {t}) (Forms R A q) (Forms R A (q + 1)) 1
    (finiteAdicExteriorDerivative R A f t q)
    (finiteAdicExteriorDerivative_compatible R A f t q)

@[simp]
theorem completedExteriorDerivative_eval (t : A) (q m : Nat)
    (w : CompletedForms R A t q) :
    AdicCompletion.eval (Ideal.span {t}) (Forms R A (q + 1)) m
      (completedExteriorDerivative R A f t q w) =
      finiteAdicExteriorDerivative R A f t q m
        (AdicCompletion.eval (Ideal.span {t}) (Forms R A q) (m + 1) w) := rfl

/-- The completed derivative agrees with the original derivative on original forms. -/
@[simp]
theorem completedExteriorDerivative_of (t : A) (q : Nat) (w : Forms R A q) :
    completedExteriorDerivative R A f t q
      (AdicCompletion.of (Ideal.span {t}) (Forms R A q) w) =
      AdicCompletion.of (Ideal.span {t}) (Forms R A (q + 1))
        (exteriorDerivative R A f q w) := by
  apply AdicCompletion.ext
  intro m
  rfl

/-- The original one-order estimate is retained on completed modules. -/
theorem completedExteriorDerivative_maps_idealPower (t : A) (q m : Nat)
    (w : CompletedForms R A t q)
    (hw : w ∈ (Ideal.span {t}) ^ (m + 1) •
      (⊤ : Submodule A (CompletedForms R A t q))) :
    completedExteriorDerivative R A f t q w ∈ (Ideal.span {t}) ^ m •
      (⊤ : Submodule A (CompletedForms R A t (q + 1))) := by
  rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton t),
    LinearMap.mem_ker] at hw ⊢
  rw [completedExteriorDerivative_eval, hw, map_zero]

/-- The completed exterior derivative squares to zero. -/
theorem completedExteriorDerivative_sq (t : A) (q : Nat) (w : CompletedForms R A t q) :
    completedExteriorDerivative R A f t (q + 1)
      (completedExteriorDerivative R A f t q w) = 0 := by
  apply AdicCompletion.ext
  intro m
  exact finiteAdicExteriorDerivative_sq R A f t q m
    (AdicCompletion.eval (Ideal.span {t}) (Forms R A q) (m + 2) w)

/-- The cochain complex of completed original exterior forms. -/
def completedDeRhamComplex (t : A) : CochainComplex (ModuleCat R) Nat :=
  CochainComplex.of (fun q => ModuleCat.of R (CompletedForms R A t q))
    (fun q => ModuleCat.ofHom (completedExteriorDerivative R A f t q))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      exact completedExteriorDerivative_sq R A f t q w)

theorem completedDeRhamComplex_d (t : A) (q : Nat) :
    (completedDeRhamComplex R A f t).d q (q + 1) =
      ModuleCat.ofHom (completedExteriorDerivative R A f t q) := by
  simp only [completedDeRhamComplex, CochainComplex.of_d]

/-- Completion is an actual map of de Rham cochain complexes. -/
def deRhamCompletionMap (t : A) :
    localizedDeRhamComplex R A f ⟶ completedDeRhamComplex R A f t :=
  CochainComplex.ofHom
    (fun q => ModuleCat.ofHom
      ((AdicCompletion.of (Ideal.span {t}) (Forms R A q)).restrictScalars R))
    (fun q => by
      rw [localizedDeRhamComplex_d, completedDeRhamComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      exact completedExteriorDerivative_of R A f t q w)

/-- Completion on regular polynomial forms, without inverting the parameter. -/
def polynomialCompletedDeRhamComplex (t : MvPolynomial σ R) :
    CochainComplex (ModuleCat R) Nat := by
  letI : IsLocalization.Away (1 : MvPolynomial σ R) (MvPolynomial σ R) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id
  exact completedDeRhamComplex R (MvPolynomial σ R) (1 : MvPolynomial σ R) t

end Projective.DifferentialForms
