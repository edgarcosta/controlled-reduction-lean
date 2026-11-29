import PoleReduction.DifferentialForms.CommonResidue.LogForms
import PoleReduction.DifferentialForms.CommonResidue.LogBasis
import PoleReduction.DifferentialForms.ClosedExactForms

/-! # Exterior differentiation in logarithmic coordinates

On a localized polynomial chart the coordinate logarithmic one-forms
are closed. Differentiating the coefficients in their exterior basis
therefore defines the exterior derivative on logarithmic forms.
-/

noncomputable section

open KaehlerDifferential
open scoped BigOperators

namespace Projective.CommonResidue

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {I : Type*} (y : I → A)

/-- Left exterior multiplication by a logarithmic one-form. -/
def logWedgeLeft (q : ℕ) :
    LogCotangent R A y →ₗ[A] LogForms R A y q →ₗ[A] LogForms R A y (q + 1) :=
  exteriorPower.alternatingMapLinearEquiv.toLinearMap.comp
    (exteriorPower.ιMulti A (q + 1)).curryLeft

@[simp] theorem logWedgeLeft_ιMulti (q : ℕ) (v : LogCotangent R A y)
    (w : Fin q → LogCotangent R A y) :
    logWedgeLeft R A y q v (exteriorPower.ιMulti A q w) =
      exteriorPower.ιMulti A (q + 1) (Fin.cons v w) := by
  simp [logWedgeLeft, AlternatingMap.curryLeft_apply_apply, Matrix.vecCons]

variable {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (e : I ↪ σ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) A (MvPolynomial.X (e i)))

/-- The coordinate basis with boundary differentials replaced by logarithmic symbols. -/
def logCoordinateBasis : Module.Basis σ A (LogCotangent R A y) :=
  logBasis y (DifferentialForms.localizedCoordinateBasis R A f) e
    (fun j => algebraMap (MvPolynomial σ R) A (MvPolynomial.X j))
    (DifferentialForms.localizedCoordinateBasis_apply R A f) hy

omit [Fintype σ] [LinearOrder σ] in
@[simp] theorem logCoordinateBasis_boundary (i : I) :
    logCoordinateBasis R A y f e hy (e i) = LogCotangent.dlog R A y i := by
  simp [logCoordinateBasis]

/-- Differentiate the coefficients in the exterior basis of logarithmic coordinates. -/
def logExteriorDerivative (q : ℕ) : LogForms R A y q →ₗ[R] LogForms R A y (q + 1) :=
  ∑ s, (((logWedgeLeft R A y q).flip
    ((logCoordinateBasis R A y f e hy).exteriorPower q s)).restrictScalars R).comp
      ((LogCotangent.d R A y).toLinearMap.comp
        (LinearMap.restrictScalars R
          (((logCoordinateBasis R A y f e hy).exteriorPower q).coord s)))

/-- A multiple of one exterior basis vector has only its coefficient differentiated. -/
theorem logExteriorDerivative_smul_basis (q : ℕ) (a : A) (s : Set.powersetCard σ q) :
    logExteriorDerivative R A y f e hy q
        (a • (logCoordinateBasis R A y f e hy).exteriorPower q s) =
      logWedgeLeft R A y q (LogCotangent.d R A y a)
        ((logCoordinateBasis R A y f e hy).exteriorPower q s) := by
  classical
  simp only [logExteriorDerivative, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply,
    LinearMap.flip_apply, Module.Basis.coord_apply, map_smul,
    Module.Basis.repr_self, smul_eq_mul,
    Finsupp.single_apply]
  simp only [apply_ite, mul_one, mul_zero, map_zero]
  rw [Finset.sum_eq_single s]
  · simp only [ite_true]
    rfl
  · intro j _ hjs
    rw [ite_eq_right (Ne.symm hjs)]
    rfl
  · simp

/-- Only the scalar coefficient of a coordinate wedge is differentiated. -/
theorem logExteriorDerivative_smul_coordinateWedge
    (q : ℕ) (a : A) (v : Fin q → σ) :
    logExteriorDerivative R A y f e hy q
        (a • exteriorPower.ιMulti A q (logCoordinateBasis R A y f e hy ∘ v)) =
      logWedgeLeft R A y q (LogCotangent.d R A y a)
        (exteriorPower.ιMulti A q (logCoordinateBasis R A y f e hy ∘ v)) := by
  classical
  by_cases hv : Function.Injective v
  · have hc : (Finset.image v Finset.univ).card = q :=
      (Finset.card_image_of_injective Finset.univ hv).trans (Finset.card_fin q)
    let s : Set.powersetCard σ q := ⟨Finset.image v Finset.univ, hc⟩
    let p : Equiv.Perm (Fin q) :=
      (Finset.orderIsoOfFin (Finset.image v Finset.univ) hc).toEquiv.trans
        ((Set.equivOfEq Fintype.coe_image_univ).trans (Equiv.ofInjective v hv).symm)
    have hs : exteriorPower.ιMulti A q ((logCoordinateBasis R A y f e hy ∘ v) ∘ p) =
        (logCoordinateBasis R A y f e hy).exteriorPower q s := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, Function.comp_assoc]
      congr 1
      ext i
      simp [p, s, Equiv.apply_ofInjective_symm]
      rfl
    have h := (exteriorPower.ιMulti A q).map_congr_perm
      (logCoordinateBasis R A y f e hy ∘ v) p
    rw [hs] at h
    rw [h, smul_comm a (Equiv.Perm.sign p), map_zsmul_unit,
      logExteriorDerivative_smul_basis, map_zsmul_unit]
  · have hz : exteriorPower.ιMulti A q (logCoordinateBasis R A y f e hy ∘ v) = 0 :=
      AlternatingMap.map_eq_zero_of_not_injective _ _
        (fun h => hv (Function.Injective.of_comp h))
    simp [hz]

/-- Wedges of logarithmic boundary symbols are closed, including the empty wedge. -/
theorem logExteriorDerivative_dlog_wedge (q : ℕ) (v : Fin q → I) :
    logExteriorDerivative R A y f e hy q
      (exteriorPower.ιMulti A q (fun j => LogCotangent.dlog R A y (v j))) = 0 := by
  have h := logExteriorDerivative_smul_coordinateWedge R A y f e hy q 1 (e ∘ v)
  simpa only [one_smul, Function.comp_def, logCoordinateBasis_boundary,
    Derivation.map_one_eq_zero, map_zero, LinearMap.zero_apply] using h

/-- In particular, every logarithmic boundary one-form is closed. -/
theorem logExteriorDerivative_dlog (i : I) :
    logExteriorDerivative R A y f e hy 1
      ((exteriorPower.oneEquiv A (LogCotangent R A y)).symm
        (LogCotangent.dlog R A y i)) = 0 := by
  rw [exteriorPower.oneEquiv_symm_apply]
  exact logExteriorDerivative_dlog_wedge R A y f e hy 1 (fun _ => i)

/-- Differentiating a coefficient of a boundary wedge adds its ordinary differential. -/
theorem logExteriorDerivative_smul_dlog_wedge (q : ℕ) (a : A) (v : Fin q → I) :
    logExteriorDerivative R A y f e hy q
        (a • exteriorPower.ιMulti A q (fun j => LogCotangent.dlog R A y (v j))) =
      exteriorPower.ιMulti A (q + 1)
        (Fin.cons (LogCotangent.d R A y a) (fun j => LogCotangent.dlog R A y (v j))) := by
  have h := logExteriorDerivative_smul_coordinateWedge R A y f e hy q a (e ∘ v)
  simpa only [Function.comp_def, logCoordinateBasis_boundary, logWedgeLeft_ιMulti] using h

end Projective.CommonResidue
