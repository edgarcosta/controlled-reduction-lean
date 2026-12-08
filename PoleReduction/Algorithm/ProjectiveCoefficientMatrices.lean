import PoleReduction.Algorithm.HomogeneousEnumeration
import PoleReduction.Algorithm.TruncatedCoefficients
import PoleReduction.Projective.IntegralQuotientComplements
import Mathlib.Data.Matrix.Mul

/-!
# Projective coefficient matrices

Columns are the images of the enumerated coefficient-one monomials.
Integer source degrees include empty spaces in negative degrees. Generator
columns are indexed by a generator and a monomial of the required source degree.
-/

noncomputable section

open MvPolynomial
open scoped BigOperators

namespace Projective.VerifiedAlgorithm

variable {R S : Type*} [CommRing R] [CommRing S] {N : Nat}

theorem homogeneousCoefficientCoordinates_symm_repr (q : Int)
    (b : Koszul.coefficientSpace R (Fin (N + 1)) q)
    (i : Fin (homogeneousMonomials N q).length) :
    (homogeneousCoefficientCoordinates R N q).symm b i =
      (Koszul.homogeneousMonomialBasis R (Fin (N + 1)) q).repr b
        (homogeneousMonomialIndex N q i) := by
  classical
  symm
  apply (Koszul.homogeneousMonomialBasis R (Fin (N + 1)) q).repr_apply_eq
    (fun b u => b.val.coeff u.val)
  · intro x y
    funext u
    rfl
  · intro c x
    funext u
    exact MvPolynomial.coeff_smul _ _ _
  · intro u
    funext v
    simp only [Koszul.homogeneousMonomialBasis_apply, Koszul.homogeneousMonomial_val,
      MvPolynomial.coeff_monomial, Finsupp.single_apply]
    congr 1
    exact propext Subtype.val_injective.eq_iff

theorem homogeneousCoordinates_symm_repr (n d m : Nat)
    (b : DifferentialForms.complementNumeratorSpace R n d m)
    (i : Fin (homogeneousMonomials (n + 1)
      ((m : Int) * (d : Int) - (n + 2 : Nat))).length) :
    (homogeneousCoordinates R n d m).symm b i =
      (Koszul.homogeneousMonomialBasis R (Fin (n + 2))
        ((m : Int) * (d : Int) - (n + 2 : Nat))).repr b
          (homogeneousMonomialIndex (n + 1) ((m : Int) * (d : Int) - (n + 2 : Nat)) i) :=
  homogeneousCoefficientCoordinates_symm_repr _ b i

/-- The matrix of a polynomial operator between two enumerated degrees. -/
def polynomialCoefficientMatrix
    (L : MvPolynomial (Fin (N + 1)) R →ₗ[R] MvPolynomial (Fin (N + 1)) R)
    (q r : Int) :
    Matrix (Fin (homogeneousMonomials N r).length)
      (Fin (homogeneousMonomials N q).length) R :=
  fun i j => (L (monomial (homogeneousMonomialIndex N q j).val 1)).coeff
    (homogeneousMonomialIndex N r i).val

theorem polynomialCoefficientMatrix_spec
    (L : MvPolynomial (Fin (N + 1)) R →ₗ[R] MvPolynomial (Fin (N + 1)) R)
    (q r : Int) (c : Fin (homogeneousMonomials N q).length → R)
    (i : Fin (homogeneousMonomials N r).length) :
    (polynomialCoefficientMatrix L q r).mulVec c i =
      (L (homogeneousSynthesis R N q c).val).coeff
        (homogeneousMonomialIndex N r i).val := by
  classical
  simp [polynomialCoefficientMatrix, Matrix.mulVec, dotProduct, homogeneousSynthesis,
    map_sum, mul_comm]

/-- Multiply degree `q-e` numerators by the supplied polynomial of degree `e`. -/
def homogeneousMultiplicationMatrix (g : MvPolynomial (Fin (N + 1)) R)
    (e : Nat) (q : Int) :
    Matrix (Fin (homogeneousMonomials N q).length)
      (Fin (homogeneousMonomials N (q - (e : Int))).length) R :=
  polynomialCoefficientMatrix (LinearMap.mulRight R g) (q - (e : Int)) q

theorem homogeneousMultiplicationMatrix_spec (g : MvPolynomial (Fin (N + 1)) R)
    (e : Nat) (hg : g.IsHomogeneous e) (q : Int)
    (c : Fin (homogeneousMonomials N (q - (e : Int))).length → R) :
    (homogeneousMultiplicationMatrix g e q).mulVec c =
      (homogeneousCoefficientCoordinates R N q).symm
        ⟨(homogeneousSynthesis R N (q - (e : Int)) c).val * g, by
          change (_ * g).IsWeightedHomogeneous (1 : Fin (N + 1) → Int) q
          simpa only [sub_add_cancel] using
            (homogeneousSynthesis R N (q - (e : Int)) c).property.mul
              (Koszul.homogeneous_int_of_nat hg)⟩ := by
  funext i
  exact polynomialCoefficientMatrix_spec (LinearMap.mulRight R g) _ _ c i

/-- Scalar multiplication is multiplication by a constant of degree zero. -/
def homogeneousScalarMatrix (a : R) (N : Nat) (q : Int) :
    Matrix (Fin (homogeneousMonomials N q).length)
      (Fin (homogeneousMonomials N q).length) R :=
  Matrix.diagonal (fun _ => a)

theorem homogeneousScalarMatrix_spec (a : R) (N : Nat) (q : Int)
    (c : Fin (homogeneousMonomials N q).length → R) :
    (homogeneousScalarMatrix a N q).mulVec c = a • c := by
  classical
  ext i
  simp [homogeneousScalarMatrix, Matrix.mulVec_diagonal, smul_eq_mul]

/-- Partial differentiation lowers the integer degree by one. -/
def homogeneousPartialMatrix (i : Fin (N + 1)) (q : Int) :
    Matrix (Fin (homogeneousMonomials N (q - 1)).length)
      (Fin (homogeneousMonomials N q).length) R :=
  polynomialCoefficientMatrix (pderiv i).toLinearMap q (q - 1)

theorem homogeneousPartialMatrix_spec (i : Fin (N + 1)) (q : Int)
    (c : Fin (homogeneousMonomials N q).length → R) :
    (homogeneousPartialMatrix (R := R) i q).mulVec c =
      (homogeneousCoefficientCoordinates R N (q - 1)).symm
        ⟨pderiv i (homogeneousSynthesis R N q c).val,
          DifferentialForms.pderiv_weighted_homogeneous R
            (homogeneousSynthesis R N q c).property i⟩ := by
  funext j
  exact polynomialCoefficientMatrix_spec (pderiv i).toLinearMap _ _ c j

/-- Logarithmic differentiation preserves degree. -/
def homogeneousLogPartialMatrix (i : Fin (N + 1)) (q : Int) :
    Matrix (Fin (homogeneousMonomials N q).length)
      (Fin (homogeneousMonomials N q).length) R :=
  polynomialCoefficientMatrix ((LinearMap.mulLeft R (X i)).comp
    (pderiv i).toLinearMap) q q

theorem homogeneousLogPartialMatrix_spec (i : Fin (N + 1)) (q : Int)
    (c : Fin (homogeneousMonomials N q).length → R) :
    (homogeneousLogPartialMatrix (R := R) i q).mulVec c =
      (homogeneousCoefficientCoordinates R N q).symm
        ⟨X i * pderiv i (homogeneousSynthesis R N q c).val, by
          change (X i * pderiv i (homogeneousSynthesis R N q c).val).IsWeightedHomogeneous
            (1 : Fin (N + 1) → Int) q
          simpa using (isWeightedHomogeneous_X (R := R) (1 : Fin (N + 1) → Int) i).mul
            (DifferentialForms.pderiv_weighted_homogeneous R
              (homogeneousSynthesis R N q c).property i)⟩ := by
  funext j
  exact polynomialCoefficientMatrix_spec _ _ _ c j

/-- Mixed generator degrees determine the source degree of each block. -/
def homogeneousGeneratorMatrix (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R)
    (e : Fin (N + 1) → Nat) (q : Int) :
    Matrix (Fin (homogeneousMonomials N q).length)
      ((i : Fin (N + 1)) × Fin (homogeneousMonomials N (q - (e i : Int))).length) R :=
  fun row col => homogeneousMultiplicationMatrix (g col.1) (e col.1) q row col.2

theorem homogeneousGeneratorMatrix_spec
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R)
    (e : Fin (N + 1) → Nat) (hg : ∀ i, (g i).IsHomogeneous (e i)) (q : Int)
    (c : ((i : Fin (N + 1)) × Fin (homogeneousMonomials N (q - (e i : Int))).length) → R) :
    (homogeneousGeneratorMatrix g e q).mulVec c =
      (homogeneousCoefficientCoordinates R N q).symm
        (Koszul.homogeneousGeneratorMap g e hg q
          (fun i => homogeneousSynthesis R N (q - (e i : Int)) (fun j => c ⟨i, j⟩))) := by
  classical
  funext row
  change _ = (∑ i, (homogeneousSynthesis R N (q - (e i : Int))
    (fun j => c ⟨i, j⟩)).val * g i).coeff (homogeneousMonomialIndex N q row).val
  simp only [homogeneousGeneratorMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
    MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact polynomialCoefficientMatrix_spec (LinearMap.mulRight R (g i)) _ _ _ row

/-- The Jacobian block source degree is the integer `q - (D - 1 : Nat)`. -/
def projectiveGeneratorMatrix (f : MvPolynomial (Fin (N + 1)) R) (D : Nat) (q : Int) :
    Matrix (Fin (homogeneousMonomials N q).length)
      ((_i : Fin (N + 1)) × Fin (homogeneousMonomials N (q - ((D - 1 : Nat) : Int))).length) R :=
  homogeneousGeneratorMatrix (fun i => pderiv i f) (fun _ => D - 1) q

theorem projectiveGeneratorMatrix_spec (f : MvPolynomial (Fin (N + 1)) R)
    (D : Nat) (hf : f.IsHomogeneous D) (q : Int)
    (c : ((_i : Fin (N + 1)) ×
      Fin (homogeneousMonomials N (q - ((D - 1 : Nat) : Int))).length) → R) :
    (projectiveGeneratorMatrix f D q).mulVec c =
      (homogeneousCoefficientCoordinates R N q).symm
        (Koszul.homogeneousGeneratorMap (fun i => pderiv i f) (fun _ => D - 1)
          (fun _ => hf.pderiv) q
          (fun i => homogeneousSynthesis R N (q - ((D - 1 : Nat) : Int))
            (fun j => c ⟨i, j⟩))) :=
  homogeneousGeneratorMatrix_spec _ _ _ _ c

/-- The logarithmic Jacobian generators use source degree `q-D`. -/
def projectiveLogGeneratorMatrix (f : MvPolynomial (Fin (N + 1)) R) (D : Nat) (q : Int) :
    Matrix (Fin (homogeneousMonomials N q).length)
      ((_i : Fin (N + 1)) × Fin (homogeneousMonomials N (q - (D : Int))).length) R :=
  homogeneousGeneratorMatrix (fun i => X i * pderiv i f) (fun _ => D) q

theorem logGenerator_homogeneous (f : MvPolynomial (Fin (N + 1)) R)
    (D : Nat) (hf : f.IsHomogeneous D) (i : Fin (N + 1)) :
    (X i * pderiv i f).IsHomogeneous D := by
  apply Koszul.homogeneous_nat_of_int
  simpa using (isWeightedHomogeneous_X (R := R) (1 : Fin (N + 1) → Int) i).mul
    (DifferentialForms.pderiv_weighted_homogeneous R (Koszul.homogeneous_int_of_nat hf) i)

theorem projectiveLogGeneratorMatrix_spec (f : MvPolynomial (Fin (N + 1)) R)
    (D : Nat) (hf : f.IsHomogeneous D) (q : Int)
    (c : ((_i : Fin (N + 1)) × Fin (homogeneousMonomials N (q - (D : Int))).length) → R) :
    (projectiveLogGeneratorMatrix f D q).mulVec c =
      (homogeneousCoefficientCoordinates R N q).symm
        (Koszul.homogeneousGeneratorMap (fun i => X i * pderiv i f) (fun _ => D)
          (logGenerator_homogeneous f D hf) q
          (fun i => homogeneousSynthesis R N (q - (D : Int)) (fun j => c ⟨i, j⟩))) :=
  homogeneousGeneratorMatrix_spec _ _ _ _ c

theorem homogeneousScalarMatrix_map (φ : R →+* S) (a : R) (N : Nat) (q : Int) :
    homogeneousScalarMatrix (φ a) N q = (homogeneousScalarMatrix a N q).map φ := by
  classical
  ext i j
  simp [homogeneousScalarMatrix, Matrix.diagonal, apply_ite φ]

theorem homogeneousPartialMatrix_map (φ : R →+* S) (i : Fin (N + 1)) (q : Int) :
    homogeneousPartialMatrix (R := S) i q = (homogeneousPartialMatrix (R := R) i q).map φ := by
  ext row col
  change (pderiv i (monomial (homogeneousMonomialIndex N q col).val 1)).coeff _ =
    φ ((pderiv i (monomial (homogeneousMonomialIndex N q col).val 1)).coeff _)
  rw [← MvPolynomial.coeff_map, ← MvPolynomial.pderiv_map]
  simp only [MvPolynomial.map_monomial, map_one]

theorem homogeneousLogPartialMatrix_map (φ : R →+* S) (i : Fin (N + 1)) (q : Int) :
    homogeneousLogPartialMatrix (R := S) i q =
      (homogeneousLogPartialMatrix (R := R) i q).map φ := by
  ext row col
  change (X i * pderiv i (monomial (homogeneousMonomialIndex N q col).val (1 : S))).coeff _ =
    φ ((X i * pderiv i (monomial (homogeneousMonomialIndex N q col).val (1 : R))).coeff _)
  rw [← MvPolynomial.coeff_map, map_mul, MvPolynomial.map_X,
    ← MvPolynomial.pderiv_map, MvPolynomial.map_monomial, φ.map_one]

theorem homogeneousMultiplicationMatrix_map (φ : R →+* S)
    (g : MvPolynomial (Fin (N + 1)) R) (e : Nat) (q : Int) :
    homogeneousMultiplicationMatrix (MvPolynomial.map φ g) e q =
      (homogeneousMultiplicationMatrix g e q).map φ := by
  ext i j
  simp [homogeneousMultiplicationMatrix, polynomialCoefficientMatrix, ← MvPolynomial.coeff_map]

theorem homogeneousGeneratorMatrix_map (φ : R →+* S)
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R)
    (e : Fin (N + 1) → Nat) (q : Int) :
    homogeneousGeneratorMatrix (fun i => MvPolynomial.map φ (g i)) e q =
      (homogeneousGeneratorMatrix g e q).map φ := by
  ext row col
  exact congrFun (congrFun (homogeneousMultiplicationMatrix_map φ (g col.1) (e col.1) q)
    row) col.2

/-- Coefficient maps include Witt truncation, finite transitions, and quotient maps. -/
theorem projectiveGeneratorMatrix_truncate (φ : R →+* S)
    (f : MvPolynomial (Fin (N + 1)) R) (D : Nat) (q : Int) :
    projectiveGeneratorMatrix (MvPolynomial.map φ f) D q =
      (projectiveGeneratorMatrix f D q).map φ := by
  simp only [projectiveGeneratorMatrix, MvPolynomial.pderiv_map]
  exact homogeneousGeneratorMatrix_map φ _ _ q

theorem projectiveLogGeneratorMatrix_map (φ : R →+* S)
    (f : MvPolynomial (Fin (N + 1)) R) (D : Nat) (q : Int) :
    projectiveLogGeneratorMatrix (MvPolynomial.map φ f) D q =
      (projectiveLogGeneratorMatrix f D q).map φ := by
  unfold projectiveLogGeneratorMatrix
  rw [← homogeneousGeneratorMatrix_map]
  simp only [map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map]

theorem projectiveGeneratorMatrix_witt_truncate (C : CoefficientInput) (j : Nat)
    (f : MvPolynomial (Fin (N + 1)) (WittVector C.p C.k)) (D : Nat) (q : Int) :
    projectiveGeneratorMatrix (MvPolynomial.map (WittVector.truncate j) f) D q =
      (projectiveGeneratorMatrix f D q).map (WittVector.truncate j) :=
  projectiveGeneratorMatrix_truncate _ f D q

theorem projectiveGeneratorMatrix_transition (C : CoefficientInput) {j M : Nat}
    (h : j ≤ M) (f : MvPolynomial (Fin (N + 1)) (A C M)) (D : Nat) (q : Int) :
    projectiveGeneratorMatrix (MvPolynomial.map (TruncatedWittVector.truncate h) f) D q =
      (projectiveGeneratorMatrix f D q).map (TruncatedWittVector.truncate h) :=
  projectiveGeneratorMatrix_truncate _ f D q

end Projective.VerifiedAlgorithm
