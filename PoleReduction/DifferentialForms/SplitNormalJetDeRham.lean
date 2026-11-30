import PoleReduction.DifferentialForms.CoefficientExteriorDerivative
import PoleReduction.DifferentialForms.CompletedNormalDeRham
import PoleReduction.DifferentialForms.PolynomialCoefficientExteriorJets
import PoleReduction.DifferentialForms.PolynomialModuleJetDifferential
import PoleReduction.DifferentialForms.PolynomialSplitRepresentatives
import PoleReduction.DifferentialForms.PolynomialSplitDifferential
import PoleReduction.DifferentialForms.PolynomialFormSequences

/-!
# The actual shifted normal differential in split coefficient coordinates

The polynomial coefficient differential is extended coefficientwise as an
`R`-linear map. On the actual original polynomial exterior jets the normal-
first splitting identifies the differential with
`(alpha, beta) |-> (d_B alpha, partial_X alpha - d_B beta)`.

The identification is proved on actual weighted exact-wedge representatives
and extended by spanning. It is not a definition of the differential by
transport. Source order `m+1`, target order `m`, and exterior degree zero are
retained throughout.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- The original-form quotients normalize through several coefficient scalar towers.
set_option maxRecDepth 2048

open scoped TensorProduct Pointwise
open KaehlerDifferential Polynomial

namespace Projective.SplitNormalJetDeRham

open DifferentialForms PolynomialCoefficientExterior PolynomialModuleDifferential

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower

universe u v
variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]
  {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (t : A) [Algebra.FormallySmooth R (A ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))

local notation "B" => A ⧸ Ideal.span (Singleton.singleton t)
local notation "P" => Polynomial B

/-- Extend the actual coefficient exterior differential coefficientwise.
Only linearity over the original base `R` is used. -/
def polynomialCoefficientDifferential (q : ℕ) :
    CoefficientForms R B q →ₗ[R] CoefficientForms R B (q + 1) :=
  tensorCoefficientMap R B (Forms R B q) (Forms R B (q + 1))
    (CoefficientDeRham.differential R A f t ht q)

/-- Formal differentiation of the polynomial variable on coefficient forms. -/
def polynomialNormalDerivative (q : ℕ) :
    CoefficientForms R B q →ₗ[R] CoefficientForms R B q :=
  (tensorNormalDerivative B (Forms R B q)).restrictScalars R

@[simp]
theorem polynomialCoefficientDifferential_X_pow_tmul (q n : ℕ) (u : Forms R B q) :
    polynomialCoefficientDifferential R A f t ht q ((X ^ n : P) ⊗ₜ[B] u) =
      (X ^ n : P) ⊗ₜ[B] CoefficientDeRham.differential R A f t ht q u :=
  tensorCoefficientMap_X_pow_tmul R B (Forms R B q) (Forms R B (q + 1))
    (CoefficientDeRham.differential R A f t ht q) n u

omit [Algebra.FormallySmooth R (A ⧸ Ideal.span {t})] in
@[simp]
theorem polynomialNormalDerivative_X_pow_tmul (q n : ℕ) (u : Forms R B q) :
    polynomialNormalDerivative R A t q ((X ^ n : P) ⊗ₜ[B] u) =
      n • ((X ^ (n - 1) : P) ⊗ₜ[B] u) :=
  tensorNormalDerivative_X_pow_tmul B (Forms R B q) n u

/-- The shifted finite coefficient exterior differential. -/
def finiteCoefficientDifferential (q m : ℕ) :
    CoefficientJet R B q (m + 1) →ₗ[R] CoefficientJet R B (q + 1) m :=
  tensorJetCoefficientMap R B (Forms R B q) (Forms R B (q + 1))
    (CoefficientDeRham.differential R A f t ht q) m

/-- The shifted finite normal derivative. -/
def finiteNormalDerivative (q m : ℕ) :
    CoefficientJet R B q (m + 1) →ₗ[R] CoefficientJet R B q m :=
  tensorJetNormalDerivative R B (Forms R B q) m

@[simp]
theorem finiteCoefficientDifferential_mk (q m : ℕ) (a : CoefficientForms R B q) :
    finiteCoefficientDifferential R A f t ht q m (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (polynomialCoefficientDifferential R A f t ht q a) :=
  tensorJetCoefficientMap_mk R B (Forms R B q) (Forms R B (q + 1))
    (CoefficientDeRham.differential R A f t ht q) m a

omit [Algebra.FormallySmooth R (A ⧸ Ideal.span {t})] in
@[simp]
theorem finiteNormalDerivative_mk (q m : ℕ) (a : CoefficientForms R B q) :
    finiteNormalDerivative R A t q m (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (polynomialNormalDerivative R A t q a) :=
  tensorJetNormalDerivative_mk R B (Forms R B q) m a

/-- On every original tangential form, the actual normal differential is the
coefficient differential plus the normal-first polynomial derivative. -/
theorem finiteAdicDifferential_tangential (q m : ℕ) (a : CoefficientForms R B q) :
    NormalJetDeRham.finiteAdicDifferential R A f t ht q m
        (Submodule.Quotient.mk (tangentialInclusion R B q a)) =
      Submodule.Quotient.mk
        (tangentialInclusion R B (q + 1)
          (polynomialCoefficientDifferential R A f t ht q a) +
        normalInclusion R B q (polynomialNormalDerivative R A t q a)) := by
  exact PolynomialSplitDifferential.tangential R B q m
    (CoefficientDeRham.differential R A f t ht q)
    (CoefficientDeRham.differential_weighted_exact_wedge R A f t ht q)
    (NormalJetDeRham.finiteAdicDifferential R A f t ht q m)
    (NormalJetDeRham.finiteAdicDifferential_weighted_exact_wedge R A f t ht q m) a

/-- The normal-first summand contributes minus its coefficient differential. -/
theorem finiteAdicDifferential_normal (q m : ℕ) (b : CoefficientForms R B q) :
    NormalJetDeRham.finiteAdicDifferential R A f t ht (q + 1) m
        (Submodule.Quotient.mk (normalInclusion R B q b)) =
      Submodule.Quotient.mk
        (-normalInclusion R B (q + 1)
          (polynomialCoefficientDifferential R A f t ht q b)) := by
  exact PolynomialSplitDifferential.normal R B q m
    (CoefficientDeRham.differential R A f t ht q)
    (CoefficientDeRham.differential_weighted_exact_wedge R A f t ht q)
    (NormalJetDeRham.finiteAdicDifferential R A f t ht (q + 1) m)
    (NormalJetDeRham.finiteAdicDifferential_weighted_exact_wedge R A f t ht (q + 1) m) b

/-- The actual shifted differential on an arbitrary pair of finite coefficient
coordinates, in normal-first order. -/
theorem finiteAdicDifferential_split_pair (q m : ℕ)
    (a : CoefficientJet R B (q + 1) (m + 1)) (b : CoefficientJet R B q (m + 1)) :
    jetEquiv R B (q + 1) m
        (NormalJetDeRham.finiteAdicDifferential R A f t ht (q + 1) m
          ((jetEquiv R B q (m + 1)).symm (a, b))) =
      (finiteCoefficientDifferential R A f t ht (q + 1) m a,
        finiteNormalDerivative R A t (q + 1) m a -
          finiteCoefficientDifferential R A f t ht q m b) := by
  exact PolynomialSplitDifferential.split_pair R B q m
    (CoefficientDeRham.differential R A f t ht q)
    (CoefficientDeRham.differential_weighted_exact_wedge R A f t ht q)
    (CoefficientDeRham.differential R A f t ht (q + 1))
    (CoefficientDeRham.differential_weighted_exact_wedge R A f t ht (q + 1))
    (NormalJetDeRham.finiteAdicDifferential R A f t ht (q + 1) m)
    (NormalJetDeRham.finiteAdicDifferential_weighted_exact_wedge R A f t ht (q + 1) m) a b

/-- Positive-degree split coordinates of the existing intrinsic finite normal
differential: `(alpha,beta) |-> (d_B alpha, partial_X alpha - d_B beta)`. -/
theorem finiteAdicDifferential_split (q m : ℕ) (x : FormJet R B (q + 1) (m + 1)) :
    jetEquiv R B (q + 1) m
        (NormalJetDeRham.finiteAdicDifferential R A f t ht (q + 1) m x) =
      (finiteCoefficientDifferential R A f t ht (q + 1) m
          (jetEquiv R B q (m + 1) x).1,
        finiteNormalDerivative R A t (q + 1) m (jetEquiv R B q (m + 1) x).1 -
          finiteCoefficientDifferential R A f t ht q m
            (jetEquiv R B q (m + 1) x).2) := by
  simpa only [Prod.mk.eta, LinearEquiv.symm_apply_apply] using
    finiteAdicDifferential_split_pair R A f t ht q m
      (jetEquiv R B q (m + 1) x).1 (jetEquiv R B q (m + 1) x).2

/-- The separate degree-zero map has both its coefficient differential and
normal derivative, with no preceding normal summand. -/
theorem finiteAdicDifferential_zero_split_pair (m : ℕ) (a : CoefficientJet R B 0 (m + 1)) :
    jetEquiv R B 0 m
        (NormalJetDeRham.finiteAdicDifferential R A f t ht 0 m
          ((PolynomialFormSequences.finiteZeroToCoefficients R B (m + 1)).symm a)) =
      (finiteCoefficientDifferential R A f t ht 0 m a,
        finiteNormalDerivative R A t 0 m a) := by
  exact PolynomialSplitDifferential.zero_split_pair R B m
    (CoefficientDeRham.differential R A f t ht 0)
    (CoefficientDeRham.differential_weighted_exact_wedge R A f t ht 0)
    (NormalJetDeRham.finiteAdicDifferential R A f t ht 0 m)
    (NormalJetDeRham.finiteAdicDifferential_weighted_exact_wedge R A f t ht 0 m) a

/-- Degree-zero split coordinates of the actual finite normal differential. -/
theorem finiteAdicDifferential_zero_split (m : ℕ) (x : FormJet R B 0 (m + 1)) :
    jetEquiv R B 0 m
        (NormalJetDeRham.finiteAdicDifferential R A f t ht 0 m x) =
      (finiteCoefficientDifferential R A f t ht 0 m
          (PolynomialFormSequences.finiteZeroToCoefficients R B (m + 1) x),
        finiteNormalDerivative R A t 0 m
          (PolynomialFormSequences.finiteZeroToCoefficients R B (m + 1) x)) := by
  simpa only [LinearEquiv.symm_apply_apply] using
    finiteAdicDifferential_zero_split_pair R A f t ht m
      (PolynomialFormSequences.finiteZeroToCoefficients R B (m + 1) x)

end Projective.SplitNormalJetDeRham
