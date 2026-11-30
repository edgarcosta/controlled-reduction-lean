import PoleReduction.DifferentialForms.NormalJetExterior
import PoleReduction.DifferentialForms.CompletedJetEquiv

/-!
# Completed normal coordinates in every exterior degree

Compatible finite coordinates identify the completions of the original
relative exterior-form modules. The comparisons retain every finite order.
No ordinary algebraic differential module of a completed ring is substituted
for the completion of the original forms.
-/

noncomputable section
set_option maxSynthPendingDepth 8

namespace Projective.NormalJetExterior

open scoped Pointwise
open DifferentialForms FiniteJetExterior

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] formCoefficientTower

universe u v
variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

/-- Scalar form jets are the standard finite principal-adic module quotients. -/
def formAdicQuotientEquiv (t : A) (q m : ℕ) :
    RegularJet R A t q m ≃ₗ[R]
      Forms R A q ⧸ ((Ideal.span {t}) ^ m • (⊤ : Submodule A (Forms R A q))) :=
  (Submodule.quotEquivOfEq _ _ (by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul])).restrictScalars R

@[simp]
theorem formAdicQuotientEquiv_mk (t : A) (q m : ℕ) (w : Forms R A q) :
    formAdicQuotientEquiv R A t q m (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk w := rfl

@[simp]
theorem formAdicQuotientEquiv_symm_mk (t : A) (q m : ℕ) (w : Forms R A q) :
    (formAdicQuotientEquiv R A t q m).symm (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk w := rfl

/-- The standard finite quotient comparison commutes with every truncation. -/
theorem formAdicQuotientEquiv_truncate (t : A) (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (x : RegularJet R A t q n) :
    AdicCompletion.transitionMap (Ideal.span {t}) (Forms R A q) h
        (formAdicQuotientEquiv R A t q n x) =
      formAdicQuotientEquiv R A t q m (truncate R A t q h x) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem formAdicQuotientEquiv_symm_truncate (t : A) (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (x : Forms R A q ⧸ ((Ideal.span {t}) ^ n • (⊤ : Submodule A (Forms R A q)))) :
    (formAdicQuotientEquiv R A t q m).symm
        (AdicCompletion.transitionMap (Ideal.span {t}) (Forms R A q) h x) =
      truncate R A t q h ((formAdicQuotientEquiv R A t q n).symm x) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

variable (t : A) [Algebra.FormallySmooth R (A ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))

/-- All finite exterior normal coordinates in the standard adic convention. -/
def adicNormalExteriorEquiv (q m : ℕ) :
    (Forms R A q ⧸ ((Ideal.span {t}) ^ m • (⊤ : Submodule A (Forms R A q)))) ≃ₗ[R]
    (Forms R (Polynomial (A ⧸ Ideal.span {t})) q ⧸
      ((Ideal.span {(Polynomial.X : Polynomial (A ⧸ Ideal.span {t}))}) ^ m •
        (⊤ : Submodule (Polynomial (A ⧸ Ideal.span {t}))
          (Forms R (Polynomial (A ⧸ Ideal.span {t})) q)))) :=
  (formAdicQuotientEquiv R A t q m).symm.trans
    ((normalExteriorEquiv R A t ht q m).trans
      (formAdicQuotientEquiv R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X q m))

/-- Normal exterior coordinates preserve all finite adic transition maps. -/
theorem adicNormalExteriorEquiv_truncate (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (x : Forms R A q ⧸ ((Ideal.span {t}) ^ n • (⊤ : Submodule A (Forms R A q)))) :
    AdicCompletion.transitionMap
        (Ideal.span {(Polynomial.X : Polynomial (A ⧸ Ideal.span {t}))})
        (Forms R (Polynomial (A ⧸ Ideal.span {t})) q) h
        (adicNormalExteriorEquiv R A t ht q n x) =
      adicNormalExteriorEquiv R A t ht q m
        (AdicCompletion.transitionMap (Ideal.span {t}) (Forms R A q) h x) := by
  simp only [adicNormalExteriorEquiv, LinearEquiv.trans_apply,
    formAdicQuotientEquiv_truncate, formAdicQuotientEquiv_symm_truncate,
    normalExteriorEquiv_truncate_apply]

/-- Actual normal coordinates on completed original forms in every degree. -/
def completedNormalExteriorEquiv (q : ℕ) :
    AdicCompletion (Ideal.span {t}) (Forms R A q) ≃ₗ[R]
      AdicCompletion (Ideal.span {(Polynomial.X : Polynomial (A ⧸ Ideal.span {t}))})
        (Forms R (Polynomial (A ⧸ Ideal.span {t})) q) :=
  AdicMaps.completedEquivOfFinite R A (Polynomial (A ⧸ Ideal.span {t}))
    (Ideal.span {t}) (Ideal.span {(Polynomial.X : Polynomial (A ⧸ Ideal.span {t}))})
    (Forms R A q) (Forms R (Polynomial (A ⧸ Ideal.span {t})) q)
    (adicNormalExteriorEquiv R A t ht q) (adicNormalExteriorEquiv_truncate R A t ht q)

@[simp]
theorem completedNormalExteriorEquiv_eval (q m : ℕ)
    (x : AdicCompletion (Ideal.span {t}) (Forms R A q)) :
    AdicCompletion.eval (Ideal.span {(Polynomial.X : Polynomial (A ⧸ Ideal.span {t}))})
        (Forms R (Polynomial (A ⧸ Ideal.span {t})) q) m
        (completedNormalExteriorEquiv R A t ht q x) =
      adicNormalExteriorEquiv R A t ht q m
        (AdicCompletion.eval (Ideal.span {t}) (Forms R A q) m x) := rfl

/-- Every completed order is preserved and reflected. -/
theorem completedNormalExteriorEquiv_mem_idealPower_iff (q m : ℕ)
    (x : AdicCompletion (Ideal.span {t}) (Forms R A q)) :
    completedNormalExteriorEquiv R A t ht q x ∈
        (Ideal.span {(Polynomial.X : Polynomial (A ⧸ Ideal.span {t}))}) ^ m •
          (⊤ : Submodule (Polynomial (A ⧸ Ideal.span {t}))
            (AdicCompletion (Ideal.span {(Polynomial.X : Polynomial (A ⧸ Ideal.span {t}))})
              (Forms R (Polynomial (A ⧸ Ideal.span {t})) q))) ↔
      x ∈ (Ideal.span {t}) ^ m •
        (⊤ : Submodule A (AdicCompletion (Ideal.span {t}) (Forms R A q))) :=
  AdicMaps.completedEquivOfFinite_mem_idealPower_iff
    (adicNormalExteriorEquiv R A t ht q) (adicNormalExteriorEquiv_truncate R A t ht q)
    (Submodule.fg_span_singleton t) (Submodule.fg_span_singleton Polynomial.X) m x

end Projective.NormalJetExterior
