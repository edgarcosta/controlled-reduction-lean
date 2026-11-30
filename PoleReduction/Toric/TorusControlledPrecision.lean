import PoleReduction.Toric.TorusControlledReduction
import PoleReduction.Toric.DividedNumerator

/-! # Geometric pole reduction with the exact stored coefficient precision

The lower-pole representative is the literal divided Laurent numerator whose
coefficient errors are computed in CHKWitt.dividedNumerator_exact_all. The
target cohomology is the actual affine torus de Rham cohomology. Exactness of
coefficient errors is not a claim about a norm on that cohomology quotient.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open scoped BigOperators

namespace Projective.DifferentialForms

variable (K : Type*) [Field K] {n : ℕ}

/-- Scaling a pole numerator scales its actual de Rham class. -/
theorem torusPoleClass_smul (f : MvPolynomial (Fin (n + 1)) K)
    (c : K) (a : CHK.TorusRing K f) (k : ℕ) :
    torusPoleClass K f (c • a) k = c • torusPoleClass K f a k := by
  simp only [torusPoleClass, logarithmicPoleForm, smul_mul_assoc, smul_assoc]
  exact (topDeRhamClass K (CHK.TorusRing K f) (CHK.torusDenominator K f) n (by simp)).map_smul c _

variable (R : Type*) [CommRing R] [Algebra R K]
  (f : MvPolynomial (Fin (n + 1)) R) {s t : Finset (Fin (n + 1) → ℤ)}

local notation "fK" => MvPolynomial.map (algebraMap R K) f
local notation "T" => CHK.TorusRing K fK
local notation "x" => CHK.torusCoordinateUnit K fK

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
/-- The literal divided Laurent numerator represents the higher-pole input in actual cohomology. -/
theorem torus_dividedNumerator_reduction (hk : (k : K) ≠ 0) (g : s → R) :
    torusPoleClass K fK
        (CHK.monomial T x (w + ν) * CHK.eval R T x (CHK.laurent g)) (k + 1) =
      torusPoleClass K fK
        (CHK.monomial T x w *
          CHK.eval K T x (CHK.dividedNumerator R K k w ν fits A₀ As g)) k := by
  rw [CHK.eval_dividedNumerator, mul_smul_comm, torusPoleClass_smul]
  exact torus_storedCHK_reduction_divided K R f k w ν fits A₀ As hsplit g
    (k : K)⁻¹ (inv_mul_cancel₀ hk)

end Projective.DifferentialForms

namespace CHKWitt

open Projective.DifferentialForms

variable (p a : ℕ) [Fact p.Prime] {n : ℕ}
  (f : MvPolynomial (Fin (n + 1)) (R p a))
  {s t : Finset (Fin (n + 1) → ℤ)}
  (k : ℕ) (w ν : Fin (n + 1) → ℤ) (fits : ∀ v ∈ s, v + ν ∈ t)
  (A₀ : (t → R p a) →ₗ[R p a] (s → R p a))
  (As : Fin (n + 1) → (t → R p a) →ₗ[R p a] (s → R p a))
  (hsplit : ∀ h : t → R p a,
    AddMonoidAlgebra.ofCoeff (CHK.laurent h) =
      AddMonoidAlgebra.ofCoeff (CHK.laurent (A₀ h)) * CHK.polynomialToLaurent (R p a) f +
        ∑ i, AddMonoidAlgebra.ofCoeff (CHK.laurent (As i h)) *
          AddMonoidAlgebra.ofCoeff
            (CHKToricRow.weighted i 0 (CHK.polynomialToLaurent (R p a) f).coeff))

local notation "fK" => MvPolynomial.map (algebraMap (R p a) (K p a)) f
local notation "T" => CHK.TorusRing (K p a) fK
local notation "x" => CHK.torusCoordinateUnit (K p a) fK

include hsplit in
/-- Over the Witt fraction field, every nonzero pole index permits the actual divided pole step. -/
theorem torus_divided_reduction (hk : k ≠ 0) (g : s → R p a) :
    torusPoleClass (K p a) fK
        (CHK.monomial T x (w + ν) * CHK.eval (R p a) T x (CHK.laurent g)) (k + 1) =
      torusPoleClass (K p a) fK
        (CHK.monomial T x w *
          CHK.eval (K p a) T x (CHK.dividedNumerator (R p a) (K p a) k w ν fits A₀ As g)) k := by
  apply torus_dividedNumerator_reduction (K p a) (R p a) f k w ν fits A₀ As hsplit
  simpa only [map_natCast, map_zero] using
    (IsFractionRing.injective (R p a) (K p a)).ne (natCast_ne_zero p a k hk)

include hsplit in
/-- One fixed geometric reduction and its exact coefficient error ideal, for every starting input.
The errors concern the displayed representative, not a claimed cohomology valuation. -/
theorem torus_reduction_with_exact_precision (hk : k ≠ 0) (v : s)
    (hm : ∃ z, CHK.entry (CHK.storedRow (k : R p a) w ν fits A₀ As v) z ≠ 0) :
    (∀ g : s → R p a,
      torusPoleClass (K p a) fK
          (CHK.monomial T x (w + ν) * CHK.eval (R p a) T x (CHK.laurent g)) (k + 1) =
        torusPoleClass (K p a) fK
          (CHK.monomial T x w *
            CHK.eval (K p a) T x (CHK.dividedNumerator (R p a) (K p a) k w ν fits A₀ As g)) k) ∧
    ∃ b : ℕ, CHK.multMin (k : R p a) (CHK.shifts w v) ≤ b ∧
      (∀ z, (b : ℕ∞) ≤ IsDiscreteValuationRing.addVal (R p a)
        (CHK.entry (CHK.storedRow (k : R p a) w ν fits A₀ As v) z)) ∧
      (∃ z, IsDiscreteValuationRing.addVal (R p a)
        (CHK.entry (CHK.storedRow (k : R p a) w ν fits A₀ As v) z) = b) ∧
      ∀ (N : ℕ) (g : s → R p a),
        (Set.range fun e : s → R p a =>
          CHK.dividedNumerator (R p a) (K p a) k w ν fits A₀ As
            (g + (p : R p a) ^ N • e) v -
          CHK.dividedNumerator (R p a) (K p a) k w ν fits A₀ As g v) =
        CHK.fractionalPower (p : R p a) ((N : ℤ) + b - padicValNat p k) :=
  ⟨torus_divided_reduction p a f k w ν fits A₀ As hsplit hk,
    dividedNumerator_exact_all p a k w ν fits A₀ As v hk hm⟩

end CHKWitt
