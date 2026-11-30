import PoleReduction.Projective.FormsScalarExtension
import PoleReduction.Projective.CoefficientDeRham
import PoleReduction.DifferentialForms.PoleNumeratorDifferential

/-!
# Actual differentials and parameter wedges under scalar extension

Relative form pullback preserves the original normal wedge and commutes with
the actual localized exterior differential. The canonical all-degree tensor
equivalence retains these identities. All differentials are extended over
the coefficient ring, not over the function algebra.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 8

open scoped TensorProduct
open KaehlerDifferential

namespace Projective.DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] formsScalarExtensionCoefficientTower

variable (R S P P_S : Type*) [CommRing R] [CommRing S] [CommRing P] [CommRing P_S]
  [Algebra R S] [Algebra R P] [Algebra R P_S] [Algebra S P_S] [Algebra P P_S]
  [IsScalarTower R P P_S] [IsScalarTower R S P_S] [SMulCommClass S P P_S]

/-- Relative base change preserves actual left wedge multiplication. -/
theorem relativeFormMap_wedgeLeft (q : ℕ) (v : KaehlerDifferential R P)
    (w : Forms R P q) :
    relativeFormMap R S P P_S (q + 1) (wedgeLeft R P q v w) =
      wedgeLeft S P_S q (KaehlerDifferential.map R S P P_S v)
        (relativeFormMap R S P P_S q w) := by
  have h : ((relativeFormMap R S P P_S (q + 1)).toAddMonoidHom.comp
      (wedgeLeft R P q v).toAddMonoidHom) =
      ((wedgeLeft S P_S q (KaehlerDifferential.map R S P P_S v)).toAddMonoidHom.comp
        (relativeFormMap R S P P_S q).toAddMonoidHom) := by
    apply forms_addMonoidHom_ext R P q
    intro a z
    change relativeFormMap R S P P_S (q + 1)
      (wedgeLeft R P q v (a • exteriorPower.ιMulti P q (fun i => D R P (z i)))) =
      wedgeLeft S P_S q (KaehlerDifferential.map R S P P_S v)
        (relativeFormMap R S P P_S q
          (a • exteriorPower.ιMulti P q (fun i => D R P (z i))))
    rw [map_smul, relativeFormMap_smul, wedgeLeft_ιMulti, relativeFormMap_ιMulti,
      relativeFormMap_smul, relativeFormMap_ιMulti, map_smul, wedgeLeft_ιMulti]
    congr 2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  exact DFunLike.congr_fun h w

/-- In particular, the original normal differential becomes the target normal differential. -/
theorem relativeFormMap_wedge_D (q : ℕ) (t : P) (w : Forms R P q) :
    relativeFormMap R S P P_S (q + 1) (wedgeLeft R P q (D R P t) w) =
      wedgeLeft S P_S q (D S P_S (algebraMap P P_S t))
        (relativeFormMap R S P P_S q w) := by
  rw [relativeFormMap_wedgeLeft, KaehlerDifferential.map_D]

/-- In degree zero relative form pullback is the original algebra map. -/
theorem relativeFormMap_degreeZero (a : P) :
    relativeFormMap R S P P_S 0
        ((exteriorPower.zeroEquiv P (KaehlerDifferential R P)).symm a) =
      (exteriorPower.zeroEquiv P_S (KaehlerDifferential S P_S)).symm
        (algebraMap P P_S a) := by
  rw [exteriorPower.zeroEquiv_symm_apply, relativeFormMap_smul, relativeFormMap_ιMulti,
    exteriorPower.zeroEquiv_symm_apply]
  congr 2
  funext i
  exact Fin.elim0 i

/-- In degree one relative form pullback is the actual Kahler differential map. -/
theorem relativeFormMap_degreeOne (v : KaehlerDifferential R P) :
    relativeFormMap R S P P_S 1
        ((exteriorPower.oneEquiv P (KaehlerDifferential R P)).symm v) =
      (exteriorPower.oneEquiv P_S (KaehlerDifferential S P_S)).symm
        (KaehlerDifferential.map R S P P_S v) := by
  rw [exteriorPower.oneEquiv_symm_apply, relativeFormMap_ιMulti,
    exteriorPower.oneEquiv_symm_apply]

section Tensor

variable [Algebra.IsPushout R S P P_S]

/-- The degree-zero equivalence retains the actual scalar-valued form. -/
theorem formsBaseChangeEquiv_degreeZero (s : S) (a : P) :
    formsBaseChangeEquiv R S P P_S 0
        (s ⊗ₜ[R] (exteriorPower.zeroEquiv P (KaehlerDifferential R P)).symm a) =
      s • (exteriorPower.zeroEquiv P_S (KaehlerDifferential S P_S)).symm
        (algebraMap P P_S a) := by
  rw [formsBaseChangeEquiv_tmul, relativeFormMap_degreeZero]

/-- The degree-one equivalence retains the actual cotangent base-change map. -/
theorem formsBaseChangeEquiv_degreeOne (s : S) (v : KaehlerDifferential R P) :
    formsBaseChangeEquiv R S P P_S 1
        (s ⊗ₜ[R] (exteriorPower.oneEquiv P (KaehlerDifferential R P)).symm v) =
      s • (exteriorPower.oneEquiv P_S (KaehlerDifferential S P_S)).symm
        (KaehlerDifferential.map R S P P_S v) := by
  rw [formsBaseChangeEquiv_tmul, relativeFormMap_degreeOne]

/-- Parameter multiplication is retained by the canonical form equivalence. -/
theorem formsBaseChangeEquiv_tmul_smul (q : ℕ) (s : S) (a : P) (w : Forms R P q) :
    formsBaseChangeEquiv R S P P_S q (s ⊗ₜ[R] (a • w)) =
      s • (algebraMap P P_S a • relativeFormMap R S P P_S q w) := by
  rw [formsBaseChangeEquiv_tmul, relativeFormMap_smul]

/-- The canonical tensor equivalence retains the actual normal wedge formula. -/
theorem formsBaseChangeEquiv_tmul_wedge_D (q : ℕ) (s : S) (t : P)
    (w : Forms R P q) :
    formsBaseChangeEquiv R S P P_S (q + 1)
        (s ⊗ₜ[R] wedgeLeft R P q (D R P t) w) =
      s • wedgeLeft S P_S q (D S P_S (algebraMap P P_S t))
        (relativeFormMap R S P P_S q w) := by
  rw [formsBaseChangeEquiv_tmul, relativeFormMap_wedge_D]

/-- An already proved actual relative differential comparison extends to every tensor. -/
theorem formsBaseChangeEquiv_differential (q : ℕ)
    (dP : Forms R P q →ₗ[R] Forms R P (q + 1))
    (dS : Forms S P_S q →ₗ[S] Forms S P_S (q + 1))
    (hd : ∀ w, relativeFormMap R S P P_S (q + 1) (dP w) =
      dS (relativeFormMap R S P P_S q w))
    (x : S ⊗[R] Forms R P q) :
    formsBaseChangeEquiv R S P P_S (q + 1) (dP.baseChange S x) =
      dS (formsBaseChangeEquiv R S P P_S q x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s w =>
    rw [LinearMap.baseChange_tmul, formsBaseChangeEquiv_tmul,
      formsBaseChangeEquiv_tmul, map_smul, hd]
  | add x y hx hy => simp only [map_add, hx, hy]

end Tensor

section Localized

variable {σ τ : Type*} [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ S) P_S] [IsScalarTower S (MvPolynomial τ S) P_S]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ S) [IsLocalization.Away g P_S]

/-- Actual localized exterior differentiation commutes with extension of the base ring. -/
theorem relativeFormMap_exteriorDerivative (q : ℕ) (w : Forms R P q) :
    relativeFormMap R S P P_S (q + 1) (exteriorDerivative R P f q w) =
      exteriorDerivative S P_S g q (relativeFormMap R S P P_S q w) := by
  apply relativeFormMap_derivative_natural R P S P_S q
    (exteriorDerivative R P f q) (exteriorDerivative S P_S g q)
  · intro a z
    rw [exteriorDerivative_smul_exact_wedge]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  · intro a z
    rw [exteriorDerivative_smul_exact_wedge]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- The original quotient-rule numerator commutes with relative base change. -/
theorem relativeFormMap_poleNumeratorDifferential (t : P) (q m : ℕ)
    (w : Forms R P q) :
    relativeFormMap R S P P_S (q + 1) (poleNumeratorDifferential R P f t q m w) =
      poleNumeratorDifferential S P_S g (algebraMap P P_S t) q m
        (relativeFormMap R S P P_S q w) := by
  rw [poleNumeratorDifferential_apply, map_sub, relativeFormMap_smul, map_nsmul,
    relativeFormMap_exteriorDerivative R S P P_S f g q w, relativeFormMap_wedge_D,
    poleNumeratorDifferential_apply]

variable [Algebra.IsPushout R S P P_S]

/-- The canonical all-degree equivalence intertwines the actual localized differentials. -/
theorem formsBaseChangeEquiv_exteriorDerivative (q : ℕ) (x : S ⊗[R] Forms R P q) :
    formsBaseChangeEquiv R S P P_S (q + 1)
        ((exteriorDerivative R P f q).baseChange S x) =
      exteriorDerivative S P_S g q (formsBaseChangeEquiv R S P P_S q x) :=
  formsBaseChangeEquiv_differential R S P P_S q
    (exteriorDerivative R P f q) (exteriorDerivative S P_S g q)
    (relativeFormMap_exteriorDerivative R S P P_S f g q) x

/-- Scalar extension retains every pole numerator operator, including pole zero. -/
theorem formsBaseChangeEquiv_poleNumeratorDifferential (t : P) (q m : ℕ)
    (x : S ⊗[R] Forms R P q) :
    formsBaseChangeEquiv R S P P_S (q + 1)
        ((poleNumeratorDifferential R P f t q m).baseChange S x) =
      poleNumeratorDifferential S P_S g (algebraMap P P_S t) q m
        (formsBaseChangeEquiv R S P P_S q x) :=
  formsBaseChangeEquiv_differential R S P P_S q
    (poleNumeratorDifferential R P f t q m)
    (poleNumeratorDifferential S P_S g (algebraMap P P_S t) q m)
    (relativeFormMap_poleNumeratorDifferential R S P P_S f g t q m) x

end Localized

section Coefficients

variable {σ τ : Type*} [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ S) P_S] [IsScalarTower S (MvPolynomial τ S) P_S]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ S) [IsLocalization.Away g P_S]
  (t : P) (u : P_S)
  [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  [Algebra.FormallySmooth S (P_S ⧸ Ideal.span {u})]
  (ht : Function.Injective (t * ·)) (hu : Function.Injective (u * ·))
  [Algebra (P ⧸ Ideal.span {t}) (P_S ⧸ Ideal.span {u})]
  [IsScalarTower R (P ⧸ Ideal.span {t}) (P_S ⧸ Ideal.span {u})]
  [SMulCommClass S (P ⧸ Ideal.span {t}) (P_S ⧸ Ideal.span {u})]

omit [Algebra P P_S] [IsScalarTower R P P_S] [SMulCommClass S P P_S] in
/-- The actual divisor coefficient differential commutes with relative base change. -/
theorem relativeFormMap_coefficientDifferential (q : ℕ)
    (w : Forms R (P ⧸ Ideal.span {t}) q) :
    relativeFormMap R S (P ⧸ Ideal.span {t}) (P_S ⧸ Ideal.span {u}) (q + 1)
        (CoefficientDeRham.differential R P f t ht q w) =
      CoefficientDeRham.differential S P_S g u hu q
        (relativeFormMap R S (P ⧸ Ideal.span {t}) (P_S ⧸ Ideal.span {u}) q w) := by
  apply relativeFormMap_derivative_natural R (P ⧸ Ideal.span {t}) S
    (P_S ⧸ Ideal.span {u}) q
    (CoefficientDeRham.differential R P f t ht q)
    (CoefficientDeRham.differential S P_S g u hu q)
  · intro a z
    rw [CoefficientDeRham.differential_weighted_exact_wedge]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  · intro a z
    rw [CoefficientDeRham.differential_weighted_exact_wedge]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

variable [Algebra.IsPushout R S (P ⧸ Ideal.span {t}) (P_S ⧸ Ideal.span {u})]

omit [Algebra P P_S] [IsScalarTower R P P_S] [SMulCommClass S P P_S] in
/-- The canonical coefficient-form equivalence intertwines the actual divisor differentials. -/
theorem formsBaseChangeEquiv_coefficientDifferential (q : ℕ)
    (x : S ⊗[R] Forms R (P ⧸ Ideal.span {t}) q) :
    formsBaseChangeEquiv R S (P ⧸ Ideal.span {t}) (P_S ⧸ Ideal.span {u}) (q + 1)
        ((CoefficientDeRham.differential R P f t ht q).baseChange S x) =
      CoefficientDeRham.differential S P_S g u hu q
        (formsBaseChangeEquiv R S (P ⧸ Ideal.span {t}) (P_S ⧸ Ideal.span {u}) q x) :=
  formsBaseChangeEquiv_differential R S (P ⧸ Ideal.span {t}) (P_S ⧸ Ideal.span {u}) q
    (CoefficientDeRham.differential R P f t ht q)
    (CoefficientDeRham.differential S P_S g u hu q)
    (relativeFormMap_coefficientDifferential R S P P_S f g t u ht hu q) x

end Coefficients

end Projective.DifferentialForms
