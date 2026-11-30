import PoleReduction.DifferentialForms.NormalJetParameterActions
import PoleReduction.DifferentialForms.NormalPrincipalPartCoordinates
import PoleReduction.DifferentialForms.PoleNumeratorDifferential
import PoleReduction.DifferentialForms.CompletedNormalDeRham

/-!
# The actual pole-numerator differential in normal coordinates

The corrected numerator operator is transported from the original regular
forms and then identified with the intrinsic polynomial normal differential.
Its formula is `X * d(w) - m * dX wedge w`. A higher representative computes
the formula, but the result depends only on the numerator modulo `X^m`.
No coefficient extension or inversion of an integer is used.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- Actual form quotients retain their original scalar towers through normal coordinates.
set_option maxRecDepth 2048

namespace Projective.NormalJetExterior

open scoped Pointwise
open DifferentialForms FiniteJetExterior

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] formCoefficientTower formIntermediateTower

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- Left wedge by the parameter differential in the standard adic quotient convention. -/
def parameterWedgeAdic (t : A) (q m : ℕ) :
    (Forms R A q ⧸ ((Ideal.span {t}) ^ m • (⊤ : Submodule A (Forms R A q)))) →ₗ[R]
      Forms R A (q + 1) ⧸
        ((Ideal.span {t}) ^ m • (⊤ : Submodule A (Forms R A (q + 1)))) :=
  (formAdicQuotientEquiv R A t (q + 1) m).toLinearMap.comp
    ((parameterWedgeJet R A t q m).comp
      (formAdicQuotientEquiv R A t q m).symm.toLinearMap)

@[simp]
theorem parameterWedgeAdic_mk (t : A) (q m : ℕ) (w : Forms R A q) :
    parameterWedgeAdic R A t q m (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (wedgeLeft R A q (KaehlerDifferential.D R A t) w) := rfl

variable (t : A) [Algebra.FormallySmooth R (A ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))

/-- Actual adic coordinates retain left wedge by the normal parameter differential. -/
theorem adicNormalExteriorEquiv_parameterWedge (q m : ℕ)
    (x : Forms R A q ⧸ ((Ideal.span {t}) ^ m • (⊤ : Submodule A (Forms R A q)))) :
    adicNormalExteriorEquiv R A t ht (q + 1) m (parameterWedgeAdic R A t q m x) =
      parameterWedgeAdic R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X q m
        (adicNormalExteriorEquiv R A t ht q m x) := by
  simp only [adicNormalExteriorEquiv, parameterWedgeAdic, LinearEquiv.trans_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    normalExteriorEquiv_parameterWedge]

end Projective.NormalJetExterior

namespace Projective.NormalPoleNumerator

open scoped Pointwise
open DifferentialForms NormalJetExterior NormalPrincipalPartCoordinates
open PolynomialCoefficientExterior

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] formCoefficientTower formIntermediateTower

universe u v
variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]
  {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (t : A) [Algebra.FormallySmooth R (A ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))

local notation "B" => A ⧸ Ideal.span (Singleton.singleton t)
local notation "P" => Polynomial B
local notation "J" => PolynomialCotangent.parameterIdeal B

/-- The actual corrected numerator differential in the selected finite normal coordinates. -/
def differential (q m : ℕ) : FormJet R B q m →ₗ[R] FormJet R B (q + 1) (m + 1) :=
  (numeratorNormalEquiv R A t ht (q + 1) (m + 1)).toLinearMap.comp
    ((poleNumeratorJetDifferential R A f t q m).comp
      (numeratorNormalEquiv R A t ht q m).symm.toLinearMap)

/-- The normal-coordinate map retains the original quotient-rule differential. -/
theorem differential_coordinate (q m : ℕ) (x : PoleNumeratorJet R A t q m) :
    differential R A f t ht q m (numeratorNormalEquiv R A t ht q m x) =
      numeratorNormalEquiv R A t ht (q + 1) (m + 1)
        (poleNumeratorJetDifferential R A f t q m x) := by
  simp only [differential, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

/-- Consecutive corrected normal numerator maps square to zero. -/
theorem differential_sq (q m : ℕ) (x : FormJet R B q m) :
    differential R A f t ht (q + 1) (m + 1)
      (differential R A f t ht q m x) = 0 := by
  simp only [differential, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, poleNumeratorJetDifferential_sq, map_zero]

set_option maxHeartbeats 1000000 in
-- The proof compares the original derivative at one higher module order.
/-- The quotient-rule correction is intrinsic in the finite normal coordinates. -/
theorem differential_original_representative (q m : ℕ) (w : Forms R A q) :
    differential R A f t ht q m
        (adicNormalExteriorEquiv R A t ht q m (Submodule.Quotient.mk w)) =
      (Polynomial.X : P) • NormalJetDeRham.finiteAdicDifferential R A f t ht q (m + 1)
        (adicNormalExteriorEquiv R A t ht q (m + 2) (Submodule.Quotient.mk w)) -
      m • parameterWedgeAdic R P Polynomial.X q (m + 1)
        (adicNormalExteriorEquiv R A t ht q (m + 1) (Submodule.Quotient.mk w)) := by
  let E := adicNormalExteriorEquiv R A t ht (q + 1) (m + 1)
  let Q := ((Ideal.span {t}) ^ (m + 1) • (⊤ : Submodule A (Forms R A (q + 1)))).mkQ
  let F : Forms R A (q + 1) →ₗ[R] FormJet R B (q + 1) (m + 1) :=
    E.toLinearMap.comp (Q.restrictScalars R)
  have hd := NormalJetDeRham.finiteAdicDifferential_coordinate R A f t ht q (m + 1)
    (Submodule.Quotient.mk w)
  change NormalJetDeRham.finiteAdicDifferential R A f t ht q (m + 1)
      (adicNormalExteriorEquiv R A t ht q (m + 2) (Submodule.Quotient.mk w)) =
    F (exteriorDerivative R A f q w) at hd
  have hw := adicNormalExteriorEquiv_parameterWedge R A t ht q (m + 1)
    (Submodule.Quotient.mk w)
  change F (wedgeLeft R A q (KaehlerDifferential.D R A t) w) =
    parameterWedgeAdic R P Polynomial.X q (m + 1)
      (adicNormalExteriorEquiv R A t ht q (m + 1) (Submodule.Quotient.mk w)) at hw
  have hs : F (t • exteriorDerivative R A f q w) =
      (Polynomial.X : P) • F (exteriorDerivative R A f q w) :=
    (congrArg E (Q.map_smul t (exteriorDerivative R A f q w))).trans
      (adicNormalExteriorEquiv_parameter_smul R A t ht (q + 1) (m + 1)
        (Q (exteriorDerivative R A f q w)))
  have hc : differential R A f t ht q m
      (adicNormalExteriorEquiv R A t ht q m (Submodule.Quotient.mk w)) =
    F (t • exteriorDerivative R A f q w -
      m • wedgeLeft R A q (KaehlerDifferential.D R A t) w) :=
    differential_coordinate R A f t ht q m ((poleNumeratorMultiples R A t q m).mkQ w)
  rw [F.map_sub, map_nsmul] at hc
  exact hc.trans (congrArg₂ (· - ·)
    (hs.trans (congrArg (fun x => (Polynomial.X : P) • x) hd.symm))
    (congrArg (fun x => m • x) hw))

set_option maxHeartbeats 1000000 in
-- A representative of the actual higher jet computes the lower pole numerator map.
/-- Any two extra normal orders compute the pole differential on the lower numerator jet. -/
theorem differential_higher_jet (q m : ℕ) (x : FormJet R B q (m + 2)) :
    differential R A f t ht q m
        (AdicCompletion.transitionMap J (PolynomialForms R B q) (by omega : m ≤ m + 2) x) =
      (Polynomial.X : P) • NormalJetDeRham.finiteAdicDifferential R A f t ht q (m + 1) x -
      m • parameterWedgeAdic R P Polynomial.X q (m + 1)
        (AdicCompletion.transitionMap J (PolynomialForms R B q)
          (Nat.le_succ (m + 1)) x) := by
  let E := adicNormalExteriorEquiv R A t ht q (m + 2)
  let I := (Ideal.span {t}) ^ (m + 2) • (⊤ : Submodule A (Forms R A q))
  obtain ⟨w, hw⟩ := I.mkQ_surjective (E.symm x)
  have he : E (I.mkQ w) = x :=
    (congrArg E hw).trans (E.apply_symm_apply x)
  have hl := adicNormalExteriorEquiv_truncate R A t ht q
    (by omega : m ≤ m + 2) (Submodule.Quotient.mk w)
  have hh := adicNormalExteriorEquiv_truncate R A t ht q
    (Nat.le_succ (m + 1)) (Submodule.Quotient.mk w)
  have hlow : AdicCompletion.transitionMap J (PolynomialForms R B q)
      (by omega : m ≤ m + 2) x =
      adicNormalExteriorEquiv R A t ht q m (Submodule.Quotient.mk w) :=
    (congrArg (AdicCompletion.transitionMap J (PolynomialForms R B q)
      (by omega : m ≤ m + 2)) he.symm).trans hl
  have hhigh : adicNormalExteriorEquiv R A t ht q (m + 1) (Submodule.Quotient.mk w) =
      AdicCompletion.transitionMap J (PolynomialForms R B q) (Nat.le_succ (m + 1)) x :=
    hh.symm.trans (congrArg (AdicCompletion.transitionMap J (PolynomialForms R B q)
      (Nat.le_succ (m + 1))) he)
  exact (congrArg (differential R A f t ht q m) hlow).trans
    ((differential_original_representative R A f t ht q m w).trans
      (congrArg₂ (· - ·)
        (congrArg (fun y => (Polynomial.X : P) •
          NormalJetDeRham.finiteAdicDifferential R A f t ht q (m + 1) y) he)
        (congrArg (fun y => m • parameterWedgeAdic R P Polynomial.X q (m + 1) y) hhigh)))

/-- The standard polynomial representative formula for the actual corrected map.
The left side uses only the class modulo `X^m`. -/
theorem differential_polynomial_representative (q m : ℕ) (w : PolynomialForms R B q) :
    differential R A f t ht q m (Submodule.Quotient.mk w) =
      (Polynomial.X : P) • NormalJetDeRham.finiteAdicDifferential R A f t ht q (m + 1)
        (Submodule.Quotient.mk w) -
      m • Submodule.Quotient.mk
        (wedgeLeft R P q (KaehlerDifferential.D R P Polynomial.X) w) :=
  differential_higher_jet R A f t ht q m (Submodule.Quotient.mk w)

end Projective.NormalPoleNumerator
