import PoleReduction.DifferentialForms.CommonResidue.LogScalarExtension
import PoleReduction.DifferentialForms.CommonResidue.LogPrincipalPartDifferentialCoordinates

/-! # The scalar-extended logarithmic differential

The differential on the generic module is the extension of the integral
differential. Its finite coordinates retain the normal-first sign.
-/

noncomputable section
open scoped TensorProduct
set_option maxRecDepth 2048
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

namespace Projective.CommonResidue

variable (R K P A : Type*) [CommRing R] [CommRing K] [CommRing P] [CommRing A]
  [Algebra R K] [Module.Flat R K] [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I σ τ : Type*} [Finite I] [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  (y : I → P)
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ R) A] [IsScalarTower R (MvPolynomial τ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ R) [IsLocalization.Away g A]
  (e : I ↪ σ) (eA : I ↪ τ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) P (MvPolynomial.X (e i)))
  (hyA : ∀ i, algebraMap P A (y i) =
    algebraMap (MvPolynomial τ R) A (MvPolynomial.X (eA i)))

/-- The actual integral differential extended to the coefficient algebra. -/
def dK (q : ℕ) : EK R K P A y q →ₗ[K] EK R K P A y (q + 1) :=
  (dE R A (fun i => algebraMap P A (y i)) g eA hyA q).baseChange K

/-- The extended differential on the quotient by regular forms. -/
def quotientDK (q : ℕ) : (K ⊗[R] Q R P A y q) →ₗ[K] K ⊗[R] Q R P A y (q + 1) :=
  (quotientD R P A y f g e eA hy hyA q).baseChange K

omit [Module.Flat R K] in
/-- Taking principal parts commutes with the extended differential. -/
theorem classK_dK (q : ℕ) (w : EK R K P A y q) :
    classK R K P A y (q + 1) (dK R K P A y g eA hyA q w) =
      quotientDK R K P A y f g e eA hy hyA q (classK R K P A y q w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a w => rfl
  | add x z hx hz => simp only [map_add, hx, hz]

variable (t : P) [IsLocalization.Away t A]

/-- The finite differential after extension still loses just one pole order. -/
def boundedDK (q s : ℕ) : PPK R K P A y t q s →ₗ[K] PPK R K P A y t (q + 1) (s + 1) :=
  (boundedD R P A y f g e eA hy hyA t q s).baseChange K

omit [Module.Flat R K] in
/-- The finite extended differential is induced by the actual extended differential. -/
theorem ppKMap_boundedDK (q s : ℕ) (x : PPK R K P A y t q s) :
    ppKMap R K P A y t (q + 1) (s + 1) (boundedDK R K P A y f g e eA hy hyA t q s x) =
      quotientDK R K P A y f g e eA hy hyA q (ppKMap R K P A y t q s x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x z hx hz => simp only [map_add, hx, hz]

variable [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))

local notation "G" => fun q => (LogForms R (P ⧸ Ideal.span (Singleton.singleton t))
  (fun i => algebraMap P (P ⧸ Ideal.span (Singleton.singleton t)) (y i)) q : Type _)
local notation "d" => dC R P y f e hy t hyS ht
local notation "coordinatesK" => coordK R K P A y t hyS ht f e hy

set_option maxHeartbeats 1450000 in
-- The pure tensor case rewrites the positive-degree differential through both coordinate maps.
/-- Positive finite coordinates commute with the scalar-extended differential. -/
theorem coordK_d (q s : ℕ) (x : PPK R K P A y t (q + 1) s) :
    coordinatesK (q + 1) (s + 1) (boundedDK R K P A y f g e eA hy hyA t (q + 1) s x) =
      PolarCoefficientComplex.positive K (H R K P y t) (fun q => (d q).baseChange K) s q
        (coordinatesK q s x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change coordinatesK (q + 1) (s + 1) (a ⊗ₜ[R] boundedD R P A y f g e eA hy hyA t _ _ x) = _
    rw [coordK_tmul, coord_d R P y f e hy t hyS ht A g eA hyA, coordK_tmul]
    exact FinitePolarScalarExtension.positive_natural R K G d q s
      (a ⊗ₜ[R] coord R P y hyS t ht A f e hy q s x)
  | add x z hx hz => simp only [map_add, hx, hz]

set_option maxHeartbeats 600000 in
-- The pure tensor case unfolds the degree-zero coordinate maps.
/-- Function coordinates commute with the scalar-extended differential. -/
theorem coordZeroK_d (s : ℕ) (x : PPK R K P A y t 0 s) :
    coordinatesK 0 (s + 1) (boundedDK R K P A y f g e eA hy hyA t 0 s x) =
      PolarCoefficientComplex.degreeZero K (H R K P y t) (fun q => (d q).baseChange K) s
        (coordZeroK R K P A y t hyS ht f e hy s x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change coordinatesK 0 (s + 1) (a ⊗ₜ[R] boundedD R P A y f g e eA hy hyA t 0 s x) = _
    rw [coordK_tmul, coordZero_d R P y f e hy t hyS ht A g eA hyA]
    exact FinitePolarScalarExtension.degreeZero_natural R K G d s
      (a ⊗ₜ[R] coordZero R P y hyS t ht A f e hy s x)
  | add x z hx hz => simp only [map_add, hx, hz]

end Projective.CommonResidue
