import PoleReduction.DifferentialForms.CommonResidue.IntrinsicResidueCoordinates
import PoleReduction.DifferentialForms.CommonResidue.LogScalarExtension

/-! Flat scalar extension retains the integral principal-part coordinates and residue. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Pointwise TensorProduct BigOperators

namespace Projective.CommonResidue.Intrinsic
variable (R K P A : Type*) [CommRing R] [CommRing K] [CommRing P] [CommRing A]
  [Algebra R K] [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P)
variable (t : P) [IsLocalization.Away t A] [Module.Flat R K]
variable [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))
local notation "G" => fun q => (LogForms R (P ⧸ Ideal.span (Singleton.singleton t))
  (fun i => algebraMap P (P ⧸ Ideal.span (Singleton.singleton t)) (y i)) q : Type _)

def coordK (q s : ℕ) : PPK R K P A y t (q + 1) s ≃ₗ[K]
    (Fin s → H R K P y t (q + 1)) × (Fin s → H R K P y t q) :=
  ((coord R P y hyS t ht A q s).baseChange R K _ _).trans
    (FinitePolarScalarExtension.positiveEquiv R K G q s)

omit [Module.Flat R K] in
@[simp] theorem coordK_tmul (q s : ℕ) (a : K) (x : PP R P A y t (q + 1) s) :
    coordK R K P A y t hyS ht q s (a ⊗ₜ[R] x) =
      coefficientTensorMap R K P y t q s a (coord R P y hyS t ht A q s x) := by
  simp only [coordK, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    FinitePolarScalarExtension.positiveEquiv_tmul, coefficientTensorMap]

def coordZeroK (s : ℕ) : PPK R K P A y t 0 s ≃ₗ[K] (Fin s → H R K P y t 0) :=
  ((coordZero R P y hyS t ht A s).baseChange R K _ _).trans
    (FinitePolarScalarExtension.arrayEquiv R K (G 0) s)

def resL (q : ℕ) : L R P A y t (q + 1) →ₗ[R] G q :=
  (residueEquiv R P A y t hyS ht q).toLinearMap.comp (logClass R P A y t q)

def resK (q : ℕ) : LK R K P A y t (q + 1) →ₗ[K] H R K P y t q :=
  ((resL R P A y t hyS ht q).baseChange K).comp
    (Submodule.toBaseChange.toLinearEquiv K
      ((L R P A y t (q + 1)).restrictScalars R)).symm.toLinearMap

end Projective.CommonResidue.Intrinsic
