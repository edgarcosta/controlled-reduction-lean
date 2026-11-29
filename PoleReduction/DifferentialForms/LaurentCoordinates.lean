import PoleReduction.DifferentialForms.LaurentEvaluation
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Canonical units and polynomial functions in the actual Laurent group algebra -/

noncomputable section
open scoped BigOperators
open MvPolynomial

namespace CHK

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (R : Type*) [CommRing R]

/-- The Laurent polynomial ring with the same exponent type as the stored arrays. -/
abbrev LaurentRing := AddMonoidAlgebra R (ι → ℤ)

/-- Every lattice character is an actual unit in the Laurent group algebra. -/
def latticeUnit (v : ι → ℤ) : (LaurentRing (ι := ι) R)ˣ where
  val := AddMonoidAlgebra.single v 1
  inv := AddMonoidAlgebra.single (-v) 1
  val_inv := by simp; rfl
  inv_val := by simp; rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem latticeUnit_zero : latticeUnit R (0 : ι → ℤ) = 1 := by
  apply Units.ext
  simp [latticeUnit]
  rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem latticeUnit_add (v w : ι → ℤ) :
    latticeUnit R (v + w) = latticeUnit R v * latticeUnit R w := by
  apply Units.ext
  simp [latticeUnit]

/-- Characters as a homomorphism to the units of the Laurent algebra. -/
def latticeUnitHom : Multiplicative (ι → ℤ) →* (LaurentRing (ι := ι) R)ˣ where
  toFun v := latticeUnit R v.toAdd
  map_one' := latticeUnit_zero R
  map_mul' v w := latticeUnit_add R v.toAdd w.toAdd

omit [Fintype ι] [DecidableEq ι] in
theorem latticeUnit_zsmul (v : ι → ℤ) (z : ℤ) :
    latticeUnit R (z • v) = latticeUnit R v ^ z :=
  map_zpow (latticeUnitHom R) (Multiplicative.ofAdd v) z

omit [Fintype ι] [DecidableEq ι] in
theorem latticeUnit_sum {κ : Type*} (s : Finset κ) (v : κ → ι → ℤ) :
    latticeUnit R (∑ j ∈ s, v j) = ∏ j ∈ s, latticeUnit R (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp [Finset.sum_insert hj, Finset.prod_insert hj, ih]

/-- The i-th coordinate of the torus as a unit in its Laurent polynomial ring. -/
def laurentCoordinateUnit (i : ι) : (LaurentRing (ι := ι) R)ˣ :=
  latticeUnit R (Pi.single i 1)

/-- The unit attached to an arbitrary exponent is the product of coordinate powers. -/
theorem monomialUnit_laurentCoordinates (v : ι → ℤ) :
    monomialUnit (LaurentRing (ι := ι) R) (laurentCoordinateUnit R) v = latticeUnit R v := by
  have hsingle (i : ι) :
      laurentCoordinateUnit R i ^ v i = latticeUnit R (Pi.single i (v i)) := by
    rw [laurentCoordinateUnit, ← latticeUnit_zsmul]
    congr 1
    rw [← Pi.single_smul]
    simp
  unfold monomialUnit
  simp_rw [hsingle]
  rw [← latticeUnit_sum]
  exact congrArg (latticeUnit R) (LinearMap.sum_single_apply (fun _ : ι => ℤ) v)

/-- Evaluation at the actual Laurent coordinates recovers the original lattice character. -/
theorem monomial_laurentCoordinates (v : ι → ℤ) :
    monomial (LaurentRing (ι := ι) R) (laurentCoordinateUnit R) v =
      AddMonoidAlgebra.single v 1 := by
  rw [monomial, monomialUnit_laurentCoordinates]
  rfl

/-- Algebra maps from the Laurent ring are determined by their coordinate values. -/
theorem laurentHom_ext {A : Type*} [CommRing A] [Algebra R A]
    {φ ψ : LaurentRing (ι := ι) R →ₐ[R] A}
    (h : ∀ i : ι, φ ↑(laurentCoordinateUnit R i) = ψ ↑(laurentCoordinateUnit R i)) : φ = ψ := by
  apply AddMonoidAlgebra.algHom_ext
  · intro v
    rw [← monomial_laurentCoordinates R v]
    calc
      _ = monomial A (fun i => Units.map φ.toRingHom.toMonoidHom
          (laurentCoordinateUnit R i)) v :=
        map_monomial _ φ.toRingHom _ _
      _ = monomial A (fun i => Units.map ψ.toRingHom.toMonoidHom
          (laurentCoordinateUnit R i)) v := by
        congr 1
        funext i
        apply Units.ext
        exact h i
      _ = _ := (map_monomial _ ψ.toRingHom _ _).symm
  · exact Subsingleton.elim _ _

/-- The canonical map from polynomials to Laurent polynomials, preserving each coordinate. -/
def polynomialToLaurent : MvPolynomial ι R →ₐ[R] LaurentRing (ι := ι) R :=
  MvPolynomial.aeval (fun i => (laurentCoordinateUnit R i : LaurentRing (ι := ι) R))

omit [Fintype ι] in
@[simp] theorem polynomialToLaurent_X (i : ι) :
    polynomialToLaurent R (X i) = (laurentCoordinateUnit R i : LaurentRing (ι := ι) R) :=
  MvPolynomial.aeval_X _ _

theorem eval_polynomialToLaurent (A : Type*) [CommRing A] [Algebra R A]
    (x : ι → Aˣ) (g : MvPolynomial ι R) :
    evalAlgHom R A x (polynomialToLaurent R g) = MvPolynomial.aeval (fun i => (x i : A)) g := by
  have h : (evalAlgHom R A x).comp (polynomialToLaurent R) =
      MvPolynomial.aeval (fun i => (x i : A)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [polynomialToLaurent, laurentCoordinateUnit, latticeUnit,
      evalAlgHom, monomialHom]
  exact AlgHom.congr_fun h g

theorem eval_polynomialToLaurent_coeff (A : Type*) [CommRing A] [Algebra R A]
    (x : ι → Aˣ) (g : MvPolynomial ι R) :
    eval R A x (polynomialToLaurent R g).coeff =
      MvPolynomial.aeval (fun i => (x i : A)) g := by
  rw [eval_eq_evalAlgHom, AddMonoidAlgebra.ofCoeff_coeff, eval_polynomialToLaurent]

/-- Integral Laurent coefficients evaluate compatibly with extension of the coefficient ring. -/
theorem eval_polynomialToLaurent_map (K A : Type*) [CommRing K] [CommRing A]
    [Algebra R K] [Algebra K A] [Algebra R A] [IsScalarTower R K A]
    (x : ι → Aˣ) (g : MvPolynomial ι R) :
    eval R A x (polynomialToLaurent R g).coeff =
      MvPolynomial.aeval (fun i => (x i : A)) (MvPolynomial.map (algebraMap R K) g) := by
  rw [eval_polynomialToLaurent_coeff, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_map, ← IsScalarTower.algebraMap_eq R K A]

end CHK
