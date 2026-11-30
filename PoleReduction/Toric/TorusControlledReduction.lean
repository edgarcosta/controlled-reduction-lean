import PoleReduction.Toric.ControlledGeometricReduction
import PoleReduction.DifferentialForms.TorusLaurentComparison

/-! # The stored CHK operator on the actual affine torus complement

The target is the Kaehler de Rham complex of the polynomial localization
`K[x, 1/(x_0 ... x_n f)]`, already compared with the localized Laurent ring.
The fixed splitting is required as an equality of Laurent polynomials over R.
Every support, shift, weight, and matrix in the result is the stored CHK datum.
-/

noncomputable section
open scoped BigOperators

namespace Projective.DifferentialForms

variable (K : Type*) [CommRing K] {n : ℕ}

/-- The actual top class of a logarithmic pole form on the affine torus complement. -/
def torusPoleClass (f : MvPolynomial (Fin (n + 1)) K)
    (a : CHK.TorusRing K f) (k : ℕ) :
    (localizedDeRhamComplex K (CHK.TorusRing K f) (CHK.torusDenominator K f)).homology
      (n + 1) :=
  topDeRhamClass K (CHK.TorusRing K f) (CHK.torusDenominator K f) n (by simp)
    (logarithmicPoleForm K (CHK.TorusRing K f) (CHK.torusCoordinateUnit K f)
      (CHK.torusEquationInverse K f) a k)

variable (R : Type*) [CommRing R] [Algebra R K]
  (f : MvPolynomial (Fin (n + 1)) R)
  {s t : Finset (Fin (n + 1) → ℤ)}

local notation "fK" => MvPolynomial.map (algebraMap R K) f
local notation "T" => CHK.TorusRing K fK
local notation "x" => CHK.torusCoordinateUnit K fK

/-- The inverse used in the pole form is the inverse of the evaluated integral equation. -/
theorem torusEquationInverse_eval :
    CHK.torusEquationInverse K fK * CHK.eval R T x (CHK.polynomialToLaurent R f).coeff = 1 := by
  rw [CHK.eval_polynomialToLaurent_torus_map]
  exact CHK.torusEquationInverse_mul K fK

variable (k : ℕ) (w ν : Fin (n + 1) → ℤ) (fits : ∀ v ∈ s, v + ν ∈ t)
  (A₀ : (t → R) →ₗ[R] (s → R))
  (As : Fin (n + 1) → (t → R) →ₗ[R] (s → R))
  (hsplit : ∀ h : t → R,
    AddMonoidAlgebra.ofCoeff (CHK.laurent h) =
      AddMonoidAlgebra.ofCoeff (CHK.laurent (A₀ h)) * CHK.polynomialToLaurent R f +
        ∑ i, AddMonoidAlgebra.ofCoeff (CHK.laurent (As i h)) *
          AddMonoidAlgebra.ofCoeff
            (CHKToricRow.weighted i 0 (CHK.polynomialToLaurent R f).coeff))

include hsplit in
/-- The stored numerator differs from the higher-pole input by the displayed actual primitive. -/
theorem torus_storedCHK_exact_difference (g : s → R) :
    exteriorDerivative K T (CHK.torusDenominator K fK) n
        (logarithmicReductionPrimitive K T x (CHK.torusEquationInverse K fK)
          (CHK.monomial T x w)
          (fun i => CHK.eval R T x (CHK.laurent (CHK.component ν fits (As i) g))) k) =
      k • logarithmicPoleForm K T x (CHK.torusEquationInverse K fK)
          (CHK.monomial T x (w + ν) * CHK.eval R T x (CHK.laurent g)) (k + 1) -
        logarithmicPoleForm K T x (CHK.torusEquationInverse K fK)
          (CHK.monomial T x w * CHK.eval R T x (CHK.numerator (k : R) w ν fits A₀ As g)) k := by
  apply storedCHK_exact_difference R K T (CHK.torusDenominator K fK) x
    (fun i => CHK.torusCoordinateUnit_val K fK i) (CHK.polynomialToLaurent R f).coeff
    (CHK.torusEquationInverse K fK) (torusEquationInverse_eval K R f) k w ν fits A₀ As
  simpa only [AddMonoidAlgebra.ofCoeff_coeff] using hsplit

include hsplit in
/-- An integral CHK pole step is an equality in the actual affine torus de Rham cohomology. -/
theorem torus_storedCHK_reduction (g : s → R) :
    k • torusPoleClass K fK
        (CHK.monomial T x (w + ν) * CHK.eval R T x (CHK.laurent g)) (k + 1) =
      torusPoleClass K fK
        (CHK.monomial T x w * CHK.eval R T x (CHK.numerator (k : R) w ν fits A₀ As g)) k := by
  apply storedCHK_deRham_reduction R K T (CHK.torusDenominator K fK) x
    (fun i => CHK.torusCoordinateUnit_val K fK i) (CHK.polynomialToLaurent R f).coeff
    (CHK.torusEquationInverse K fK) (torusEquationInverse_eval K R f) k w ν fits A₀ As
  simpa only [AddMonoidAlgebra.ofCoeff_coeff] using hsplit

include hsplit in
/-- Inverting the pole index gives exactly the single divided stored numerator. -/
theorem torus_storedCHK_reduction_divided (g : s → R) (c : K) (hc : c * (k : K) = 1) :
    torusPoleClass K fK
        (CHK.monomial T x (w + ν) * CHK.eval R T x (CHK.laurent g)) (k + 1) =
      c • torusPoleClass K fK
        (CHK.monomial T x w * CHK.eval R T x (CHK.numerator (k : R) w ν fits A₀ As g)) k := by
  apply storedCHK_deRham_reduction_divided R K T (CHK.torusDenominator K fK) x
    (fun i => CHK.torusCoordinateUnit_val K fK i) (CHK.polynomialToLaurent R f).coeff
    (CHK.torusEquationInverse K fK) (torusEquationInverse_eval K R f) k w ν fits A₀ As
    _ g c hc
  simpa only [AddMonoidAlgebra.ofCoeff_coeff] using hsplit

end Projective.DifferentialForms
