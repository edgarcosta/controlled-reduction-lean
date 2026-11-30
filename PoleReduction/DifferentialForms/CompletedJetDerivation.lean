import PoleReduction.DifferentialForms.JetDifferentials
import PoleReduction.DifferentialForms.CompletedJetMaps

/-! # The continuous differential on principal-adic completions

A derivation loses at most one order in the parameter-adic filtration.
Its genuine successive-order jet maps therefore assemble into an `R`-linear
map between the actual adic completions. The `m`th output coordinate uses
only the `(m+1)`st input coordinate. The construction does not differentiate
inside a fixed truncated ring and does not invert any integer.
-/

noncomputable section

namespace Projective.JetDifferentials

variable (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- The existing base-linear multiples are the restriction of the actual
principal-ideal-power submodule. -/
theorem multiples_eq_idealPower (t : A) (m : ℕ) :
    multiples R A M t m =
      (((Ideal.span {t}) ^ m • (⊤ : Submodule A M)).restrictScalars R) := by
  ext w
  rw [Submodule.restrictScalars_mem, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists,
    mem_multiples]
  simp only [Submodule.mem_top, true_and]

/-- The successive-order jet module is the standard finite adic quotient. -/
def jetAdicQuotientEquiv (t : A) (m : ℕ) :
    Jet R A M t m ≃ₗ[R] M ⧸ ((Ideal.span {t}) ^ m • (⊤ : Submodule A M)) :=
  (Submodule.quotEquivOfEq _ _ (multiples_eq_idealPower R A M t m)).trans
    (Submodule.Quotient.restrictScalarsEquiv R _)

@[simp]
theorem jetAdicQuotientEquiv_mk (t : A) (m : ℕ) (w : M) :
    jetAdicQuotientEquiv R A M t m ((multiples R A M t m).mkQ w) =
      ((Ideal.span {t}) ^ m • (⊤ : Submodule A M)).mkQ w := rfl

@[simp]
theorem jetAdicQuotientEquiv_symm_mk (t : A) (m : ℕ) (w : M) :
    (jetAdicQuotientEquiv R A M t m).symm
      (((Ideal.span {t}) ^ m • (⊤ : Submodule A M)).mkQ w) =
      (multiples R A M t m).mkQ w := rfl

variable {R A M}

/-- The actual derivation between consecutive standard adic quotients. -/
def finiteAdicDerivation (d : Derivation R A M) (t : A) (m : ℕ) :
    (A ⧸ ((Ideal.span {t}) ^ (m + 1) • (⊤ : Submodule A A))) →ₗ[R]
      M ⧸ ((Ideal.span {t}) ^ m • (⊤ : Submodule A M)) :=
  (jetAdicQuotientEquiv R A M t m).toLinearMap.comp
    ((derivation d t m).comp (jetAdicQuotientEquiv R A A t (m + 1)).symm.toLinearMap)

@[simp]
theorem finiteAdicDerivation_mk (d : Derivation R A M) (t : A) (m : ℕ) (a : A) :
    finiteAdicDerivation d t m
      (((Ideal.span {t}) ^ (m + 1) • (⊤ : Submodule A A)).mkQ a) =
      ((Ideal.span {t}) ^ m • (⊤ : Submodule A M)).mkQ (d a) := rfl

/-- Standard adic truncation commutes with the derivative, retaining its one-order loss. -/
theorem finiteAdicDerivation_compatible (d : Derivation R A M) (t : A)
    {m n : ℕ} (h : m ≤ n) :
    ((AdicCompletion.transitionMap (Ideal.span {t}) M h).restrictScalars R).comp
        (finiteAdicDerivation d t n) =
      (finiteAdicDerivation d t m).comp
        ((AdicCompletion.transitionMap (Ideal.span {t}) A
          (Nat.add_le_add_right h 1)).restrictScalars R) := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ :=
    ((Ideal.span {t}) ^ (n + 1) • (⊤ : Submodule A A)).mkQ_surjective x
  rfl

/-- The actual extension of a derivation to the adic completions. -/
def completedDerivation (d : Derivation R A M) (t : A) :
    AdicCompletion (Ideal.span {t}) A →ₗ[R] AdicCompletion (Ideal.span {t}) M :=
  AdicMaps.completedMapOfFinite R A (Ideal.span {t}) A M 1
    (finiteAdicDerivation d t) (finiteAdicDerivation_compatible d t)

/-- Every output coordinate uses precisely the next input coordinate. -/
@[simp]
theorem completedDerivation_eval (d : Derivation R A M) (t : A) (m : ℕ)
    (x : AdicCompletion (Ideal.span {t}) A) :
    AdicCompletion.eval (Ideal.span {t}) M m (completedDerivation d t x) =
      finiteAdicDerivation d t m
        (AdicCompletion.eval (Ideal.span {t}) A (m + 1) x) := rfl

/-- On original elements the completed map is the original derivation. -/
@[simp]
theorem completedDerivation_of (d : Derivation R A M) (t a : A) :
    completedDerivation d t (AdicCompletion.of (Ideal.span {t}) A a) =
      AdicCompletion.of (Ideal.span {t}) M (d a) := by
  apply AdicCompletion.ext
  intro m
  rfl

/-- The completed differential preserves the same one-order continuity estimate. -/
theorem completedDerivation_maps_idealPower (d : Derivation R A M) (t : A) (m : ℕ)
    (x : AdicCompletion (Ideal.span {t}) A)
    (hx : x ∈ (Ideal.span {t}) ^ (m + 1) •
      (⊤ : Submodule A (AdicCompletion (Ideal.span {t}) A))) :
    completedDerivation d t x ∈ (Ideal.span {t}) ^ m •
      (⊤ : Submodule A (AdicCompletion (Ideal.span {t}) M)) := by
  rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton t),
    LinearMap.mem_ker] at hx ⊢
  rw [completedDerivation_eval, hx, map_zero]

/-- The continuous universal differential, valued in the completion of the
original relative differential module. -/
abbrev completedKaehlerDerivative (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (t : A) := completedDerivation (KaehlerDifferential.D R A) t

@[simp]
theorem completedKaehlerDerivative_of (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (t a : A) :
    completedKaehlerDerivative R A t (AdicCompletion.of (Ideal.span {t}) A a) =
      AdicCompletion.of (Ideal.span {t}) (KaehlerDifferential R A)
        (KaehlerDifferential.D R A a) := completedDerivation_of _ _ _

end Projective.JetDifferentials
