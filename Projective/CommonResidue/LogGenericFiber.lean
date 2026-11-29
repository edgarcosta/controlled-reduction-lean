import PoleReduction.DifferentialForms.CommonResidue.LogDeRhamNaturality

/-! # The tensor module and actual generic-fiber logarithmic forms

The logarithmic base-change equivalence and the pushout comparison identify
coefficient extension over the base with logarithmic forms on the fiber.
-/

noncomputable section
open scoped TensorProduct

namespace Projective.CommonResidue

variable (R K A AK : Type*) [CommRing R] [CommRing K] [CommRing A] [CommRing AK]
  [Algebra R K] [Algebra R A] [Algebra R AK] [Algebra K AK] [Algebra A AK]
  [IsScalarTower R A AK] [IsScalarTower R K AK] [Algebra.IsPushout R K A AK]
  {I : Type*} (y : I → A)

/-- Coefficient extension of integral logarithmic forms is the actual fiber module. -/
def logGenericFiberEquiv (q : ℕ) : K ⊗[R] LogForms R A y q ≃ₗ[K]
    LogForms K AK (fun i => algebraMap A AK (y i)) q :=
  (Algebra.IsPushout.cancelBaseChange R K A AK (LogForms R A y q)).symm.trans
    ((logBaseChangeEquiv R K A AK y q).restrictScalars K)

/-- Pure tensors agree with the logarithmic relative form map. -/
@[simp] theorem logGenericFiberEquiv_tmul (q : ℕ) (a : K) (w : LogForms R A y q) :
    logGenericFiberEquiv R K A AK y q (a ⊗ₜ[R] w) = a • logRelativeFormMap R K A AK y q w := by
  change logBaseChangeEquiv R K A AK y q
    ((Algebra.IsPushout.cancelBaseChange R K A AK (LogForms R A y q)).symm (a ⊗ₜ[R] w)) = _
  rw [Algebra.IsPushout.cancelBaseChange_symm_tmul, logBaseChangeEquiv_scalar_tmul]

variable {σ τ : Type*} [Finite I] [Fintype σ] [LinearOrder σ]
  [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  [Algebra (MvPolynomial τ K) AK] [IsScalarTower K (MvPolynomial τ K) AK]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (g : MvPolynomial τ K) [IsLocalization.Away g AK]
  (e : I ↪ σ) (eK : I ↪ τ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) A (MvPolynomial.X (e i)))
  (hyK : ∀ i, algebraMap A AK (y i) =
    algebraMap (MvPolynomial τ K) AK (MvPolynomial.X (eK i)))

/-- The actual fiber differential is the extension of the integral differential. -/
theorem logGenericFiberEquiv_d (q : ℕ) (x : K ⊗[R] LogForms R A y q) :
    logGenericFiberEquiv R K A AK y (q + 1)
        ((logExteriorDerivative R A y f e hy q).baseChange K x) =
      logExteriorDerivative K AK (fun i => algebraMap A AK (y i)) g eK hyK q
        (logGenericFiberEquiv R K A AK y q x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a w =>
    rw [LinearMap.baseChange_tmul, logGenericFiberEquiv_tmul, logGenericFiberEquiv_tmul,
      map_smul, logRelativeFormMap_exteriorDerivative R K A AK y f g e eK hy hyK]
  | add x z hx hz => simp only [map_add, hx, hz]

end Projective.CommonResidue
