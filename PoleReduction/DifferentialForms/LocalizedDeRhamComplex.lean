import PoleReduction.DifferentialForms.ClosedExactForms
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The localized de Rham complex and its top cohomology

The complex uses actual Kaehler exterior powers over the localized polynomial
algebra. Its top cohomology is identified with the exact-wedge quotient used by
the integral chart-reduction theorems.
-/

noncomputable section
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]

/-- The algebraic de Rham cochain complex of the localized polynomial algebra. -/
def localizedDeRhamComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of R (Forms R A q))
    (fun q => ModuleCat.ofHom (exteriorDerivative R A f q))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      exact exteriorDerivative_sq R A f q w)

theorem localizedDeRhamComplex_d (q : ℕ) :
    (localizedDeRhamComplex R A f).d q (q + 1) =
      ModuleCat.ofHom (exteriorDerivative R A f q) := by
  simp only [localizedDeRhamComplex, CochainComplex.of_d]

include f in
omit [LinearOrder σ] in
theorem forms_subsingleton_above (q : ℕ) (hq : Fintype.card σ < q) :
    Subsingleton (Forms R A q) :=
  exteriorPower.subsingleton_of_span_eq_top_of_card_lt
    (localizedCoordinateBasis R A f) (localizedCoordinateBasis R A f).span_eq q
    (by simpa only [Nat.card_eq_fintype_card] using hq)

theorem exteriorDerivative_eq_zero_of_card_le (q : ℕ) (hq : Fintype.card σ ≤ q) :
    exteriorDerivative R A f q = 0 := by
  have := forms_subsingleton_above R A f (q + 1) (by omega)
  apply LinearMap.ext
  intro w
  exact Subsingleton.elim _ _

/-- Top-degree cohomology of the actual complex is the earlier exact-wedge quotient. -/
def topDeRhamIso (q : ℕ) (hq : Fintype.card σ ≤ q + 1) :
    (localizedDeRhamComplex R A f).homology (q + 1) ≅
      ModuleCat.of R (ExactQuotient R A q) := by
  let C := localizedDeRhamComplex R A f
  let S := C.sc' q (q + 1) (q + 2)
  have hg : S.g = 0 := by
    change C.d (q + 1) (q + 1 + 1) = 0
    rw [localizedDeRhamComplex_d, exteriorDerivative_eq_zero_of_card_le R A f _ hq]
    rfl
  have hr : LinearMap.range S.f.hom = exactDifferentialSpan R A q := by
    change LinearMap.range (C.d q (q + 1)).hom = _
    rw [localizedDeRhamComplex_d]
    exact range_exteriorDerivative R A f q
  exact C.homologyIsoSc' q (q + 1) (q + 2) (by simp) (by simp) ≪≫
    S.asIsoHomologyι hg ≪≫ S.moduleCatOpcyclesIso ≪≫
    (Submodule.quotEquivOfEq _ _ hr).toModuleIso

/-- The top de Rham class of a form under the proved quotient comparison. -/
def topDeRhamClass (q : ℕ) (hq : Fintype.card σ ≤ q + 1) :
    Forms R A (q + 1) →ₗ[R] (localizedDeRhamComplex R A f).homology (q + 1) :=
  (topDeRhamIso R A f q hq).symm.toLinearEquiv.toLinearMap.comp
    (exactDifferentialSpan R A q).mkQ

theorem topDeRhamClass_eq_iff (q : ℕ) (hq : Fintype.card σ ≤ q + 1)
    (w z : Forms R A (q + 1)) :
    topDeRhamClass R A f q hq w = topDeRhamClass R A f q hq z ↔
      w - z ∈ exactDifferentialSpan R A q :=
  (topDeRhamIso R A f q hq).symm.toLinearEquiv.injective.eq_iff.trans
    (Submodule.Quotient.eq _)

end Projective.DifferentialForms
