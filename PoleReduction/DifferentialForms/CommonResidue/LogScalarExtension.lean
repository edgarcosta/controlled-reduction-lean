import PoleReduction.DifferentialForms.CommonResidue.LogarithmicResidue
import PoleReduction.DifferentialForms.FinitePolarScalarExtension
import PoleReduction.DifferentialForms.TensorImageBaseChange

/-! # Scalar extension of logarithmic principal parts

The finite coordinates extend the chosen integral splitting. Flatness
identifies each tensor product of a stage with its image in the ambient
module; quotients commute with scalar extension without flatness.
-/

noncomputable section
open scoped TensorProduct
set_option maxRecDepth 2048
set_option maxSynthPendingDepth 8

namespace Projective.CommonResidue

namespace LogScalarExtension

variable (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] [Module.Flat R K]
  {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- Flat scalar extension preserves the kernel of a linear map. -/
theorem ker_baseChange (f : M →ₗ[R] N) :
    (f.baseChange K).ker = f.ker.baseChange K := by
  have h := Module.Flat.lTensor_exact K f.exact_subtype_ker_map
  ext x
  exact h x

end LogScalarExtension

variable (R K P A : Type*) [CommRing R] [CommRing K] [CommRing P] [CommRing A]
  [Algebra R K] [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P)

/-- The scalar extension of localized integral logarithmic forms. -/
abbrev EK (q : ℕ) := K ⊗[R] LogForms R A (fun i => algebraMap P A (y i)) q

/-- The principal-part quotient map after scalar extension. -/
def classK (q : ℕ) : EK R K P A y q →ₗ[K] K ⊗[R] Q R P A y q :=
  ((classOf R P A y q).restrictScalars R).baseChange K

/-- The integral-to-generic map on localized forms. -/
def toK (q : ℕ) : LogForms R A (fun i => algebraMap P A (y i)) q →ₗ[R]
    EK R K P A y q := TensorProduct.mk R K _ 1

variable (t : P) [IsLocalization.Away t A]

/-- Divisor forms after extension of the coefficient ring. -/
abbrev H (q : ℕ) := K ⊗[R] LogForms R (P ⧸ Ideal.span {t})
  (fun i => algebraMap P (P ⧸ Ideal.span {t}) (y i)) q

/-- The integral-to-generic map on divisor forms. -/
def divToK (q : ℕ) : LogForms R (P ⧸ Ideal.span {t})
    (fun i => algebraMap P (P ⧸ Ideal.span {t}) (y i)) q →ₗ[R] H R K P y t q :=
  TensorProduct.mk R K _ 1

/-- The scalar-extended ordinary pole stage. -/
def poleK (q s : ℕ) : Submodule K (EK R K P A y q) :=
  ((pole R P A y t q s).restrictScalars R).baseChange K

/-- The scalar-extended geometric logarithmic stage. -/
def LK (q : ℕ) : Submodule K (EK R K P A y q) :=
  ((L R P A y t q).restrictScalars R).baseChange K

/-- The tensor product of a finite principal-part stage. -/
abbrev PPK (q s : ℕ) := K ⊗[R] PP R P A y t q s

/-- Inclusion of a scalar-extended finite stage in the extended quotient. -/
def ppKMap (q s : ℕ) : PPK R K P A y t q s →ₗ[K] K ⊗[R] Q R P A y q :=
  ((PP R P A y t q s).subtype.restrictScalars R).baseChange K

variable [Module.Flat R K]

/-- Flatness keeps the inclusion of every finite principal-part stage injective. -/
theorem ppKMap_injective (q s : ℕ) : Function.Injective (ppKMap R K P A y t q s) :=
  Module.Flat.lTensor_preserves_injective_linearMap
    ((PP R P A y t q s).subtype.restrictScalars R) Subtype.val_injective

/-- The extended quotient is the quotient by extended regular forms. -/
def quotientKEquiv (q : ℕ) :
    (K ⊗[R] Q R P A y q) ≃ₗ[K]
      EK R K P A y q ⧸ ((LinearMap.range (reg R P A y q)).restrictScalars R).baseChange K :=
  TensorProduct.AlgebraTensorModule.tensorQuotientEquiv K P K
    (LinearMap.range (reg R P A y q))

/-- The class of a logarithmic form belongs to the geometric generator image. -/
def logClass (q : ℕ) : L R P A y t (q + 1) →ₗ[R]
    LinearMap.range (logGenerator R P A y t q) :=
  (((classOf R P A y (q + 1)).restrictScalars R).comp
    ((L R P A y t (q + 1)).subtype.restrictScalars R)).codRestrict
      ((LinearMap.range (logGenerator R P A y t q)).restrictScalars R)
      (fun x => (mem_L_iff R P A y t q x).mp x.property)

variable [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))
  {σ : Type*} [LinearOrder σ] [Algebra (MvPolynomial σ R) P]
  [IsScalarTower R (MvPolynomial σ R) P]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (e : I ↪ σ) (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) P (MvPolynomial.X (e i)))

local notation "G" => fun q => (LogForms R (P ⧸ Ideal.span (Singleton.singleton t))
  (fun i => algebraMap P (P ⧸ Ideal.span (Singleton.singleton t)) (y i)) q : Type _)

/-- Tensor coefficients in both arrays, retaining their order and pole bound. -/
def coefficientTensorMap (q s : ℕ) (a : K)
    (x : (Fin s → G (q + 1)) × (Fin s → G q)) :
    (Fin s → H R K P y t (q + 1)) × (Fin s → H R K P y t q) :=
  ((fun i => a ⊗ₜ[R] x.1 i), fun i => a ⊗ₜ[R] x.2 i)

/-- Positive-degree coordinates use the original integral splitting. -/
def coordK (q s : ℕ) : PPK R K P A y t (q + 1) s ≃ₗ[K]
    (Fin s → H R K P y t (q + 1)) × (Fin s → H R K P y t q) :=
  ((coord R P y hyS t ht A f e hy q s).baseChange R K _ _).trans
    (FinitePolarScalarExtension.positiveEquiv R K G q s)

omit [Module.Flat R K] in
/-- Pure tensors retain each original Laurent coefficient. -/
@[simp] theorem coordK_tmul (q s : ℕ) (a : K) (x : PP R P A y t (q + 1) s) :
    coordK R K P A y t hyS ht f e hy q s (a ⊗ₜ[R] x) =
      coefficientTensorMap R K P y t q s a (coord R P y hyS t ht A f e hy q s x) := by
  simp only [coordK, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    FinitePolarScalarExtension.positiveEquiv_tmul, coefficientTensorMap]

/-- Degree-zero coordinates extend the same integral finite array. -/
def coordZeroK (s : ℕ) : PPK R K P A y t 0 s ≃ₗ[K] (Fin s → H R K P y t 0) :=
  ((coordZero R P y hyS t ht A f e hy s).baseChange R K _ _).trans
    (FinitePolarScalarExtension.arrayEquiv R K (G 0) s)

/-- Residue on actual logarithmic forms, before scalar extension. -/
def resL (q : ℕ) : L R P A y t (q + 1) →ₗ[R] G q :=
  (residueEquiv R P A y t hyS ht f e hy q).toLinearMap.comp (logClass R P A y t q)

/-- Residue on the scalar-extended geometric logarithmic stage. -/
def resK (q : ℕ) : LK R K P A y t (q + 1) →ₗ[K] H R K P y t q :=
  ((resL R P A y t hyS ht f e hy q).baseChange K).comp
    (Submodule.toBaseChange.toLinearEquiv K
      ((L R P A y t (q + 1)).restrictScalars R)).symm.toLinearMap

end Projective.CommonResidue
