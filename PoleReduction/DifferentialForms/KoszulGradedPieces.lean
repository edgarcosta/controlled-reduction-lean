import Mathlib.RingTheory.Finiteness.Prod
import PoleReduction.DifferentialForms.KoszulGrading
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The finite homogeneous pieces of the Koszul complex -/

noncomputable section
open MvPolynomial

namespace Projective.Koszul

variable {R σ : Type*} [CommRing R]

/-- Restrict the polynomial scalar action to the coefficient ring. -/
instance coefficientModule (s : ℕ) : Module R (term (polynomialModule R σ) s) :=
  Module.compHom _ (algebraMap R (MvPolynomial σ R))

instance coefficientScalarTower (s : ℕ) :
    IsScalarTower R (MvPolynomial σ R) (term (polynomialModule R σ) s) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

theorem coefficientsHomogeneous_iff_project (s : ℕ) (q : ℤ)
    (z : term (polynomialModule R σ) s) :
    coefficientsHomogeneous s q z ↔ projectCoefficients s q z = z := by
  constructor
  · exact projectCoefficients_eq_self s q z
  · intro h
    rw [← h]
    exact projectCoefficients_homogeneous s q z

/-- The submodule of total Koszul elements with homogeneous coefficients. -/
def coefficientPart (s : ℕ) (q : ℤ) : Submodule R (term (polynomialModule R σ) s) where
  carrier := {z | coefficientsHomogeneous s q z}
  zero_mem' := (coefficientsHomogeneous_iff_project s q 0).mpr (projectCoefficients_zero s q)
  add_mem' {z w} hz hw := by
    apply (coefficientsHomogeneous_iff_project s q _).mpr
    rw [projectCoefficients_add, projectCoefficients_eq_self s q z hz,
      projectCoefficients_eq_self s q w hw]
  smul_mem' r z hz := by
    apply (coefficientsHomogeneous_iff_project s q _).mpr
    change projectCoefficients s q ((C r : MvPolynomial σ R) • z) =
      (C r : MvPolynomial σ R) • z
    have hC := homogeneous_int_of_nat (isHomogeneous_C σ r)
    have h := projectCoefficients_smul s q 0 (C r) hC z
    simpa only [add_zero, projectCoefficients_eq_self s q z hz] using h

/-- Exterior degree k and coefficient degree q, as a module over the coefficient ring. -/
def gradedPiece (s : ℕ) (k q : ℤ) : Submodule R (term (polynomialModule R σ) s) :=
  (degree (polynomialModule R σ) s k).restrictScalars R ⊓ coefficientPart s q

@[simp]
theorem mem_gradedPiece (s : ℕ) (k q : ℤ) (z : term (polynomialModule R σ) s) :
    z ∈ gradedPiece s k q ↔
      z ∈ degree (polynomialModule R σ) s k ∧ coefficientsHomogeneous s q z := Iff.rfl

abbrev coefficientSpace (R σ : Type*) [CommRing R] (q : ℤ) :=
  weightedHomogeneousSubmodule R (1 : σ → ℤ) q

/-- Splitting off the last exterior generator gives the binomial recurrence. -/
def gradedPieceSuccEquiv (s : ℕ) (k q : ℤ) :
    gradedPiece (R := R) (σ := σ) (s + 1) k q ≃ₗ[R]
      gradedPiece (R := R) (σ := σ) s k q × gradedPiece (R := R) (σ := σ) s (k - 1) q where
  toFun z := (⟨z.val.1, ⟨z.property.1.1, z.property.2.1⟩⟩,
    ⟨z.val.2, ⟨z.property.1.2, z.property.2.2⟩⟩)
  invFun z := ⟨(z.1.val, z.2.val),
    ⟨⟨z.1.property.1, z.2.property.1⟩, ⟨z.1.property.2, z.2.property.2⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gradedPieceZeroEquiv (q : ℤ) :
    gradedPiece (R := R) (σ := σ) 0 0 q ≃ₗ[R] coefficientSpace R σ q where
  toFun z := ⟨z.val, z.property.2⟩
  invFun z := ⟨z.val, ⟨Submodule.mem_top, z.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r z := by
    apply Subtype.ext
    let f : MvPolynomial σ R := z.val
    change C r * f = r • f
    exact (Algebra.smul_def r f).symm

theorem gradedPiece_eq_bot_of_neg (s : ℕ) (k q : ℤ) (hk : k < 0) :
    gradedPiece (R := R) (σ := σ) s k q = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  exact (Submodule.mem_bot _).mpr (eq_zero_of_degree_neg _ s k z hz.1 hk)

theorem gradedPiece_eq_bot_of_gt (s : ℕ) (k q : ℤ) (hk : (s : ℤ) < k) :
    gradedPiece (R := R) (σ := σ) s k q = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  exact (Submodule.mem_bot _).mpr (eq_zero_of_degree_gt _ s k z hz.1 hk)

theorem gradedPiece_eq_bot_of_coefficient_neg (s : ℕ) (k q : ℤ) (hq : q < 0) :
    gradedPiece (R := R) (σ := σ) s k q = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  exact (Submodule.mem_bot _).mpr (coefficientsHomogeneous_eq_zero_of_neg s q hq z hz.2)

instance coefficientSpace_finite [Finite σ] (q : ℤ) : Module.Finite R (coefficientSpace R σ q) := by
  rw [coefficientSpace, weightedHomogeneousSubmodule_eq_finsupp_supported]
  have hs : {m : σ →₀ ℕ | Finsupp.weight (1 : σ → ℤ) m = q}.Finite := by
    apply (Finsupp.finite_of_degree_le q.toNat).subset
    intro m hm
    have h : Finsupp.weight (1 : σ → ℤ) m = q := hm
    rw [weight_one_int] at h
    change m.degree ≤ q.toNat
    omega
  let := hs.to_subtype
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport R _)

theorem gradedPiece_finite [Finite σ] (s : ℕ) (k q : ℤ) :
    Module.Finite R (gradedPiece (R := R) (σ := σ) s k q) := by
  induction s generalizing k with
  | zero =>
    by_cases hk : k = 0
    · subst k
      exact Module.Finite.of_surjective (gradedPieceZeroEquiv (R := R) (σ := σ) q).symm.toLinearMap
        (gradedPieceZeroEquiv q).symm.surjective
    · have hzero : gradedPiece (R := R) (σ := σ) 0 k q = ⊥ := by
        apply eq_bot_iff.mpr
        intro z hz
        simpa [degree, hk] using hz.1
      rw [hzero]
      infer_instance
  | succ s ih =>
    let := ih k
    let := ih (k - 1)
    exact Module.Finite.of_surjective
      (gradedPieceSuccEquiv (R := R) (σ := σ) s k q).symm.toLinearMap
      (gradedPieceSuccEquiv s k q).symm.surjective

attribute [instance] gradedPiece_finite

section Field
variable {K : Type*} [Field K] [Finite σ]

/-- The degree-k term has binomial(s,k) copies of the homogeneous coefficient space. -/
theorem finrank_gradedPiece (s k : ℕ) (q : ℤ) :
    Module.finrank K (gradedPiece (R := K) (σ := σ) s k q) =
      s.choose k * Module.finrank K (coefficientSpace K σ q) := by
  induction s generalizing k with
  | zero =>
    cases k with
    | zero => simpa using (gradedPieceZeroEquiv (R := K) (σ := σ) q).finrank_eq
    | succ k =>
      rw [gradedPiece_eq_bot_of_gt 0 ((k + 1 : ℕ) : ℤ) q (by omega)]
      simp
  | succ s ih =>
    rw [(gradedPieceSuccEquiv (R := K) (σ := σ) s (k : ℤ) q).finrank_eq,
      Module.finrank_prod, ih]
    cases k with
    | zero =>
      rw [gradedPiece_eq_bot_of_neg s ((0 : ℕ) - (1 : ℤ)) q (by decide)]
      simp
    | succ k =>
      have hcast : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [hcast, ih, Nat.choose_succ_succ]
      ring

end Field
end Projective.Koszul
