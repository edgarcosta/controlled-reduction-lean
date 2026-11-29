import PoleReduction.DifferentialForms.CoefficientExteriorDerivative

/-!
# The de Rham cochain complex of the divisor coefficient algebra

The objects are the actual exterior powers of the relative Kaehler module of
`A/(t)`.  The differential was constructed from normal jets and characterized
on weighted exact wedges in `CoefficientExteriorDerivative`.
-/

noncomputable section
-- The differential retains nested coefficient and scalar-quotient module structures.
set_option maxRecDepth 2048

namespace Projective.CoefficientDeRham

open CategoryTheory DifferentialForms

universe u v

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]
  {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (t : A) [Algebra.FormallySmooth R (A ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))

/-- The de Rham complex of the actual smooth divisor coefficient algebra. -/
def complex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of R (Forms R (A ⧸ Ideal.span {t}) q))
    (fun q => ModuleCat.ofHom (differential R A f t ht q))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      exact differential_sq R A f t ht q w)

theorem complex_d (q : ℕ) :
    (complex R A f t ht).d q (q + 1) =
      ModuleCat.ofHom (differential R A f t ht q) := by
  simp only [complex, CochainComplex.of_d]

end Projective.CoefficientDeRham
