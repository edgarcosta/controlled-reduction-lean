import PoleReduction.DifferentialForms.TorusLaurentComparison
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Monomial denominator clearing for arbitrary Laurent equations

Every finite Laurent polynomial becomes an ordinary polynomial after multiplication
by a lattice character. Consequently its actual principal complement is a polynomial
torus complement, without a positivity restriction on the original exponents.
-/

noncomputable section
open scoped BigOperators

namespace CHK

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (R : Type*) [CommRing R]

/-- Polynomial monomials map to the same finite Laurent coefficient arrays. -/
theorem polynomialToLaurent_monomial (d : ι →₀ ℕ) (c : R) :
    polynomialToLaurent R (MvPolynomial.monomial d c) =
      AddMonoidAlgebra.single (fun i => (d i : ℤ)) c := by
  rw [polynomialToLaurent, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have h : (∏ i, (laurentCoordinateUnit R i : LaurentRing (ι := ι) R) ^ d i) =
      AddMonoidAlgebra.single (fun i => (d i : ℤ)) 1 := by
    rw [← monomial_laurentCoordinates R, monomial_eq_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp
  rw [h]
  change AddMonoidAlgebra.single 0 c *
    AddMonoidAlgebra.single (fun i => (d i : ℤ)) 1 = _
  simp

/-- A finite-support bound for every negative exponent in every coordinate. -/
def clearingShift (h : LaurentRing (ι := ι) R) : ι → ℤ :=
  fun i => (∑ v ∈ h.coeff.support, (-v i).toNat : ℕ)

omit [Fintype ι] [DecidableEq ι] in
theorem clearingShift_nonnegative (h : LaurentRing (ι := ι) R)
    (v : ι → ℤ) (hv : v ∈ h.coeff.support) (i : ι) :
    0 ≤ clearingShift R h i + v i := by
  have hn : (-v i).toNat ≤ ∑ u ∈ h.coeff.support, (-u i).toNat :=
    Finset.single_le_sum (f := fun u => (-u i).toNat) (fun _ _ => Nat.zero_le _) hv
  dsimp [clearingShift]
  omega

/-- The natural exponent of a monomial after the chosen denominator clearing. -/
def clearedExponent (h : LaurentRing (ι := ι) R) (v : ι → ℤ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (clearingShift R h i + v i).toNat)

/-- An explicit polynomial numerator for the chosen Laurent monomial denominator. -/
def clearedPolynomial (h : LaurentRing (ι := ι) R) : MvPolynomial ι R :=
  h.coeff.sum (fun v c => MvPolynomial.monomial (clearedExponent R h v) c)

theorem clearedPolynomial_spec (h : LaurentRing (ι := ι) R) :
    polynomialToLaurent R (clearedPolynomial R h) =
      AddMonoidAlgebra.single (clearingShift R h) 1 * h := by
  rw [clearedPolynomial, Finsupp.sum, map_sum]
  conv_rhs => arg 2; rw [← h.sum_coeff_single, Finsupp.sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [polynomialToLaurent_monomial, AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  funext i
  exact Int.toNat_of_nonneg (clearingShift_nonnegative R h v hv i)

/-- The original Laurent equation and its cleared polynomial differ by an actual unit. -/
theorem clearedPolynomial_associated (h : LaurentRing (ι := ι) R) :
    Associated h (polynomialToLaurent R (clearedPolynomial R h)) := by
  refine ⟨latticeUnit R (clearingShift R h), ?_⟩
  rw [clearedPolynomial_spec]
  exact mul_comm _ _

/-- An arbitrary Laurent hypersurface complement has an actual polynomial torus presentation. -/
def laurentComplementTorusEquiv (h : LaurentRing (ι := ι) R) :
    Localization.Away h ≃ₐ[R] TorusRing R (clearedPolynomial R h) := by
  letI : IsLocalization.Away h (LaurentComplementRing R (clearedPolynomial R h)) :=
    IsLocalization.Away.of_associated (clearedPolynomial_associated R h).symm
  exact ((IsLocalization.algEquiv (Submonoid.powers h) (Localization.Away h)
    (LaurentComplementRing R (clearedPolynomial R h))).restrictScalars R).trans
      (torusLaurentEquiv R (clearedPolynomial R h)).symm

/-- The presentation equivalence sends each Laurent function to its actual torus evaluation. -/
theorem laurentComplementTorusEquiv_base (h g : LaurentRing (ι := ι) R) :
    laurentComplementTorusEquiv R h
        (algebraMap (LaurentRing (ι := ι) R) (Localization.Away h) g) =
      evalAlgHom R (TorusRing R (clearedPolynomial R h))
        (torusCoordinateUnit R (clearedPolynomial R h)) g := by
  simp [laurentComplementTorusEquiv, torusLaurentEquiv]

/-- The original signed Laurent equation is invertible in the cleared polynomial presentation. -/
theorem clearedTorus_equation_isUnit (h : LaurentRing (ι := ι) R) :
    IsUnit (evalAlgHom R (TorusRing R (clearedPolynomial R h))
      (torusCoordinateUnit R (clearedPolynomial R h)) h) := by
  rw [← laurentComplementTorusEquiv_base]
  exact (IsLocalization.Away.algebraMap_isUnit h).map
    (laurentComplementTorusEquiv R h).toMonoidHom

end CHK
