import PoleReduction.DifferentialForms.LaurentEvaluation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.Away.Basic

/-! # An actual affine torus complement and its universal property -/

noncomputable section
open scoped BigOperators
open MvPolynomial

namespace CHK

variable {ι : Type*} [Fintype ι]
variable (R : Type*) [CommRing R]

/-- Inverting this polynomial inverts every coordinate and the hypersurface equation. -/
def torusDenominator (f : MvPolynomial ι R) : MvPolynomial ι R := (∏ i, X i) * f

/-- The actual coordinate ring of the complement of a polynomial hypersurface in the torus. -/
abbrev TorusRing (f : MvPolynomial ι R) := Localization.Away (torusDenominator R f)

variable (f : MvPolynomial ι R)

theorem torus_coordinate_isUnit (i : ι) :
    IsUnit (algebraMap (MvPolynomial ι R) (TorusRing R f) (X i)) := by
  apply IsLocalization.Away.isUnit_of_dvd (torusDenominator R f)
  exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _

theorem torus_equation_isUnit :
    IsUnit (algebraMap (MvPolynomial ι R) (TorusRing R f) f) := by
  apply IsLocalization.Away.isUnit_of_dvd (torusDenominator R f)
  exact dvd_mul_left _ _

/-- The original polynomial coordinate, now bundled as an actual unit. -/
def torusCoordinateUnit (i : ι) : (TorusRing R f)ˣ := (torus_coordinate_isUnit R f i).unit

@[simp] theorem torusCoordinateUnit_val (i : ι) :
    (torusCoordinateUnit R f i : TorusRing R f) =
      algebraMap (MvPolynomial ι R) (TorusRing R f) (X i) :=
  (torus_coordinate_isUnit R f i).unit_spec

/-- The hypersurface equation, bundled as an actual unit. -/
def torusEquationUnit : (TorusRing R f)ˣ := (torus_equation_isUnit R f).unit

@[simp] theorem torusEquationUnit_val :
    (torusEquationUnit R f : TorusRing R f) =
      algebraMap (MvPolynomial ι R) (TorusRing R f) f :=
  (torus_equation_isUnit R f).unit_spec

/-- The inverse of the equation used by the geometric pole forms. -/
def torusEquationInverse : TorusRing R f :=
  ((torusEquationUnit R f)⁻¹ : (TorusRing R f)ˣ)

theorem torusEquationInverse_mul :
    torusEquationInverse R f * algebraMap (MvPolynomial ι R) (TorusRing R f) f = 1 := by
  rw [← torusEquationUnit_val]
  exact (torusEquationUnit R f).inv_mul

variable (A : Type*) [CommRing A] [Algebra R A]

/-- Coordinate images determine an algebra map out of the torus complement. -/
theorem torusHom_ext {φ ψ : TorusRing R f →ₐ[R] A}
    (h : ∀ i, φ (algebraMap (MvPolynomial ι R) (TorusRing R f) (X i)) =
      ψ (algebraMap (MvPolynomial ι R) (TorusRing R f) (X i))) : φ = ψ := by
  apply IsLocalization.algHom_ext (Submonoid.powers (torusDenominator R f))
  apply MvPolynomial.algHom_ext
  exact h

/-- An assignment of unit coordinates extends whenever the equation also becomes a unit. -/
def torusLift (x : ι → Aˣ) (hf : IsUnit (MvPolynomial.aeval (fun i => (x i : A)) f)) :
    TorusRing R f →ₐ[R] A :=
  IsLocalization.Away.liftAlgHom (torusDenominator R f) (f := MvPolynomial.aeval _)
    (by
      rw [torusDenominator, map_mul, map_prod]
      simp only [MvPolynomial.aeval_X]
      exact (show IsUnit (∏ i, (x i : A)) from ⟨∏ i, x i, by simp⟩).mul hf)

@[simp] theorem torusLift_polynomial (x : ι → Aˣ)
    (hf : IsUnit (MvPolynomial.aeval (fun i => (x i : A)) f)) (g : MvPolynomial ι R) :
    torusLift R f A x hf (algebraMap (MvPolynomial ι R) (TorusRing R f) g) =
      MvPolynomial.aeval (fun i => (x i : A)) g := by
  simp [torusLift]

@[simp] theorem torusLift_coordinate (x : ι → Aˣ)
    (hf : IsUnit (MvPolynomial.aeval (fun i => (x i : A)) f)) (i : ι) :
    torusLift R f A x hf (torusCoordinateUnit R f i : TorusRing R f) = (x i : A) := by
  rw [torusCoordinateUnit_val, torusLift_polynomial, MvPolynomial.aeval_X]

/-- Existence and uniqueness of the actual algebra extension from invertible coordinate data. -/
theorem torusLift_existsUnique (x : ι → Aˣ)
    (hf : IsUnit (MvPolynomial.aeval (fun i => (x i : A)) f)) :
    ∃! φ : TorusRing R f →ₐ[R] A,
      ∀ i, φ (torusCoordinateUnit R f i : TorusRing R f) = (x i : A) := by
  refine ⟨torusLift R f A x hf, torusLift_coordinate R f A x hf, ?_⟩
  intro φ hφ
  apply torusHom_ext R f A
  intro i
  simpa only [← torusCoordinateUnit_val, torusLift_coordinate] using hφ i

end CHK
