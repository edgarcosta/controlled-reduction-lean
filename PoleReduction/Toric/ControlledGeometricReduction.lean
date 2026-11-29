import PoleReduction.Toric.LogarithmicPoleReduction
import PoleReduction.Toric.LaurentDifferentiation

/-! # The stored CHK numerator represents an actual de Rham pole step

The coefficient arrays and linear maps are exactly those of
`PoleReduction.DifferentialForms.ControlledRow`. The required splitting equation
is an equality in the actual Laurent group algebra. After evaluation it gives an
explicit primitive in the localization's Kaehler de Rham complex. The coefficient
ring may differ from the de Rham base, so an integral stored matrix can act on forms
over its fraction field.
-/

noncomputable section
open scoped BigOperators
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

variable (R K A : Type*) [CommRing R] [CommRing K] [CommRing A]
  [Algebra R K] [Algebra K A] [Algebra R A] [IsScalarTower R K A] {n : ℕ}
  [Algebra (MvPolynomial (Fin (n + 1)) K) A]
  [IsScalarTower K (MvPolynomial (Fin (n + 1)) K) A]
  (F : MvPolynomial (Fin (n + 1)) K) [IsLocalization.Away F A]
  (x : Fin (n + 1) → Aˣ)
  (hx : ∀ i, (x i : A) = polynomialCoordinates K A i)

include hx in
/-- The actual logarithmic coordinate derivations are also derivations over the integral base. -/
theorem logarithmicPartial_restrict_coordinate (i j : Fin (n + 1)) :
    (logarithmicPartial K A F i).restrictScalars R (x j : A) =
      if j = i then (x j : A) else 0 := by
  simpa only [Derivation.restrictScalars_apply, hx, eq_comm] using
    logarithmicPartial_coordinate K A F i j

variable {s t : Finset (Fin (n + 1) → ℤ)}

include hx in
/-- The evaluated stored numerator is the actual logarithmic differential formula. -/
theorem storedCHK_numerator_evaluation (k : ℕ) (w ν : Fin (n + 1) → ℤ)
    (fits : ∀ v ∈ s, v + ν ∈ t)
    (A₀ : (t → R) →ₗ[R] (s → R))
    (As : Fin (n + 1) → (t → R) →ₗ[R] (s → R)) (g : s → R) :
    CHK.eval R A x (CHK.numerator (k : R) w ν fits A₀ As g) =
      logarithmicControlledNumerator K A F k (fun i => (w i : A))
        (CHK.eval R A x (CHK.laurent (CHK.component ν fits A₀ g)))
        (fun i => CHK.eval R A x (CHK.laurent (CHK.component ν fits (As i) g))) := by
  simpa only [Derivation.restrictScalars_apply, map_natCast, logarithmicControlledNumerator]
    using CHK.eval_numerator (fun i => (logarithmicPartial K A F i).restrictScalars R) x
      (logarithmicPartial_restrict_coordinate R K A F x hx) (k : R) w ν fits A₀ As g

include hx in
/-- An actual Laurent splitting evaluates to the required geometric decomposition. -/
theorem storedCHK_splitting_evaluation
    (f : (Fin (n + 1) → ℤ) →₀ R)
    (A₀ : (t → R) →ₗ[R] (s → R))
    (As : Fin (n + 1) → (t → R) →ₗ[R] (s → R))
    (hsplit : ∀ h : t → R,
      AddMonoidAlgebra.ofCoeff (CHK.laurent h) =
        AddMonoidAlgebra.ofCoeff (CHK.laurent (A₀ h)) * AddMonoidAlgebra.ofCoeff f +
          ∑ i, AddMonoidAlgebra.ofCoeff (CHK.laurent (As i h)) *
            AddMonoidAlgebra.ofCoeff (CHKToricRow.weighted i 0 f))
    (h : t → R) :
    CHK.eval R A x (CHK.laurent (A₀ h)) * CHK.eval R A x f +
        ∑ i, CHK.eval R A x (CHK.laurent (As i h)) *
          logarithmicPartial K A F i (CHK.eval R A x f) =
      CHK.eval R A x (CHK.laurent h) := by
  have he := congrArg (CHK.evalAlgHom R A x) (hsplit h)
  simp only [map_add, map_mul, map_sum, ← CHK.eval_eq_evalAlgHom] at he
  have hd (i : Fin (n + 1)) :
      CHK.eval R A x (CHKToricRow.weighted i 0 f) =
        logarithmicPartial K A F i (CHK.eval R A x f) := by
    simpa only [Derivation.restrictScalars_apply, Pi.zero_apply, Int.cast_zero,
      zero_mul, add_zero] using
      CHK.eval_weighted ((logarithmicPartial K A F i).restrictScalars R) x i
        (logarithmicPartial_restrict_coordinate R K A F x hx i) 0 f
  simpa only [hd] using he.symm

include hx in
/-- The exact stored arrays give an explicit primitive for their geometric reduction step. -/
theorem storedCHK_exact_difference
    (f : (Fin (n + 1) → ℤ) →₀ R) (u : A) (hu : u * CHK.eval R A x f = 1)
    (k : ℕ) (w ν : Fin (n + 1) → ℤ) (fits : ∀ v ∈ s, v + ν ∈ t)
    (A₀ : (t → R) →ₗ[R] (s → R))
    (As : Fin (n + 1) → (t → R) →ₗ[R] (s → R))
    (hsplit : ∀ h : t → R,
      AddMonoidAlgebra.ofCoeff (CHK.laurent h) =
        AddMonoidAlgebra.ofCoeff (CHK.laurent (A₀ h)) * AddMonoidAlgebra.ofCoeff f +
          ∑ i, AddMonoidAlgebra.ofCoeff (CHK.laurent (As i h)) *
            AddMonoidAlgebra.ofCoeff (CHKToricRow.weighted i 0 f))
    (g : s → R) :
    exteriorDerivative K A F n
        (logarithmicReductionPrimitive K A x u (CHK.monomial A x w)
          (fun i => CHK.eval R A x (CHK.laurent (CHK.component ν fits (As i) g))) k) =
      k • logarithmicPoleForm K A x u
          (CHK.monomial A x (w + ν) * CHK.eval R A x (CHK.laurent g)) (k + 1) -
        logarithmicPoleForm K A x u
          (CHK.monomial A x w * CHK.eval R A x (CHK.numerator (k : R) w ν fits A₀ As g)) k := by
  have hs := storedCHK_splitting_evaluation R K A F x hx f A₀ As hsplit
    (CHK.shiftInto s t ν fits g)
  rw [CHK.eval_shiftInto] at hs
  have hz (i : Fin (n + 1)) :
      logarithmicPartial K A F i (CHK.monomial A x w) =
        (w i : A) * CHK.monomial A x w :=
    CHK.deriv_monomial ((logarithmicPartial K A F i).restrictScalars R) x i
      (logarithmicPartial_restrict_coordinate R K A F x hx i) w
  have h := logarithmicReductionPrimitive_derivative K A F x hx (CHK.eval R A x f) u
    (CHK.monomial A x ν * CHK.eval R A x (CHK.laurent g))
    (CHK.eval R A x (CHK.laurent (CHK.component ν fits A₀ g)))
    (CHK.monomial A x w)
    (fun i => CHK.eval R A x (CHK.laurent (CHK.component ν fits (As i) g)))
    (fun i => (w i : A)) hu hs hz k
  rw [← storedCHK_numerator_evaluation R K A F x hx k w ν fits A₀ As g] at h
  simpa only [CHK.monomial_add, mul_assoc] using h

include hx in
/-- The exact stored CHK numerator induces pole reduction in actual top de Rham cohomology. -/
theorem storedCHK_deRham_reduction
    (f : (Fin (n + 1) → ℤ) →₀ R) (u : A) (hu : u * CHK.eval R A x f = 1)
    (k : ℕ) (w ν : Fin (n + 1) → ℤ) (fits : ∀ v ∈ s, v + ν ∈ t)
    (A₀ : (t → R) →ₗ[R] (s → R))
    (As : Fin (n + 1) → (t → R) →ₗ[R] (s → R))
    (hsplit : ∀ h : t → R,
      AddMonoidAlgebra.ofCoeff (CHK.laurent h) =
        AddMonoidAlgebra.ofCoeff (CHK.laurent (A₀ h)) * AddMonoidAlgebra.ofCoeff f +
          ∑ i, AddMonoidAlgebra.ofCoeff (CHK.laurent (As i h)) *
            AddMonoidAlgebra.ofCoeff (CHKToricRow.weighted i 0 f))
    (g : s → R) :
    k • topDeRhamClass K A F n (by simp)
        (logarithmicPoleForm K A x u
          (CHK.monomial A x (w + ν) * CHK.eval R A x (CHK.laurent g)) (k + 1)) =
      topDeRhamClass K A F n (by simp)
        (logarithmicPoleForm K A x u
          (CHK.monomial A x w * CHK.eval R A x (CHK.numerator (k : R) w ν fits A₀ As g)) k) := by
  calc
    _ = topDeRhamClass K A F n (by simp)
        (k • logarithmicPoleForm K A x u
          (CHK.monomial A x (w + ν) * CHK.eval R A x (CHK.laurent g)) (k + 1)) :=
      (map_nsmul (topDeRhamClass K A F n (by simp)) k _).symm
    _ = _ := (topDeRhamClass_eq_iff K A F n (by simp) _ _).mpr (by
      rw [← range_exteriorDerivative K A F n]
      exact ⟨logarithmicReductionPrimitive K A x u (CHK.monomial A x w)
        (fun i => CHK.eval R A x (CHK.laurent (CHK.component ν fits (As i) g))) k,
        storedCHK_exact_difference R K A F x hx f u hu k w ν fits A₀ As hsplit g⟩)

include hx in
/-- A supplied inverse of k gives the paper's single divided numerator in actual cohomology. -/
theorem storedCHK_deRham_reduction_divided
    (f : (Fin (n + 1) → ℤ) →₀ R) (u : A) (hu : u * CHK.eval R A x f = 1)
    (k : ℕ) (w ν : Fin (n + 1) → ℤ) (fits : ∀ v ∈ s, v + ν ∈ t)
    (A₀ : (t → R) →ₗ[R] (s → R))
    (As : Fin (n + 1) → (t → R) →ₗ[R] (s → R))
    (hsplit : ∀ h : t → R,
      AddMonoidAlgebra.ofCoeff (CHK.laurent h) =
        AddMonoidAlgebra.ofCoeff (CHK.laurent (A₀ h)) * AddMonoidAlgebra.ofCoeff f +
          ∑ i, AddMonoidAlgebra.ofCoeff (CHK.laurent (As i h)) *
            AddMonoidAlgebra.ofCoeff (CHKToricRow.weighted i 0 f))
    (g : s → R) (c : K) (hc : c * (k : K) = 1) :
    topDeRhamClass K A F n (by simp)
        (logarithmicPoleForm K A x u
          (CHK.monomial A x (w + ν) * CHK.eval R A x (CHK.laurent g)) (k + 1)) =
      c • topDeRhamClass K A F n (by simp)
        (logarithmicPoleForm K A x u
          (CHK.monomial A x w * CHK.eval R A x (CHK.numerator (k : R) w ν fits A₀ As g)) k) := by
  have h := congrArg (fun v => c • v)
    (storedCHK_deRham_reduction R K A F x hx f u hu k w ν fits A₀ As hsplit g)
  simpa only [← Nat.cast_smul_eq_nsmul K, smul_smul, hc, one_smul] using h

end Projective.DifferentialForms
