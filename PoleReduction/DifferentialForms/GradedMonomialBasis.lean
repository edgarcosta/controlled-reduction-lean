import PoleReduction.DifferentialForms.KoszulQuotientDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Monomial bases in actual homogeneous quotient pieces

The selected monomials belong to the given ideal quotient, not a comparison
coordinate-power quotient. The construction includes all integer degrees.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Module
open scoped BigOperators

namespace Projective.Koszul

attribute [local instance 2000] Submodule.module

variable (R : Type*) [CommRing R] (σ : Type*)

/-- Exponent vectors of the specified integer total degree. -/
def degreeMonomials (q : ℤ) := {u : σ →₀ ℕ // Finsupp.weight (1 : σ → ℤ) u = q}

instance degreeMonomials_finite [Finite σ] (q : ℤ) : Finite (degreeMonomials σ q) := by
  apply Set.Finite.to_subtype
  apply (Finsupp.finite_of_degree_le q.toNat).subset
  intro u hu
  have h : Finsupp.weight (1 : σ → ℤ) u = q := hu
  rw [weight_one_int] at h
  change u.degree ≤ q.toNat
  omega

/-- A negative homogeneous degree has no exponent vectors. -/
theorem degreeMonomials_isEmpty {q : ℤ} (hq : q < 0) : IsEmpty (degreeMonomials σ q) := by
  refine ⟨fun u => ?_⟩
  have h := u.property
  rw [weight_one_int] at h
  omega

/-- The coefficient-one monomial in the actual homogeneous space. -/
def homogeneousMonomial (q : ℤ) (u : degreeMonomials σ q) : coefficientSpace R σ q :=
  ⟨monomial u.val 1, isWeightedHomogeneous_monomial _ _ _ u.property⟩

@[simp]
theorem homogeneousMonomial_val (q : ℤ) (u : degreeMonomials σ q) :
    (homogeneousMonomial R σ q u).val = monomial u.val 1 := rfl

/-- All degree-q monomials are independent in the coefficient space. -/
theorem homogeneousMonomial_linearIndependent (q : ℤ) :
    LinearIndependent R (homogeneousMonomial R σ q) := by
  apply LinearIndependent.of_comp (coefficientSpace R σ q).subtype
  exact (basisMonomials σ R).linearIndependent.comp Subtype.val Subtype.val_injective

/-- The degree-q monomials span over an arbitrary coefficient ring. -/
theorem homogeneousMonomial_span (q : ℤ) :
    Submodule.span R (Set.range (homogeneousMonomial R σ q)) = ⊤ := by
  apply (LinearMap.map_injective (Submodule.ker_subtype (coefficientSpace R σ q)))
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  rw [← Set.range_comp]
  change Submodule.span R (Set.range (fun u : degreeMonomials σ q =>
    (monomial u.val 1 : MvPolynomial σ R))) = coefficientSpace R σ q
  rw [coefficientSpace, weightedHomogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single]
  congr 1
  ext f
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.val, u.property, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩

/-- The homogeneous coefficient space has its literal monomial basis. -/
def homogeneousMonomialBasis (q : ℤ) : Basis (degreeMonomials σ q) R (coefficientSpace R σ q) :=
  Basis.mk (homogeneousMonomial_linearIndependent R σ q)
    (homogeneousMonomial_span R σ q).ge

@[simp]
theorem homogeneousMonomialBasis_apply (q : ℤ) (u : degreeMonomials σ q) :
    homogeneousMonomialBasis R σ q u = homogeneousMonomial R σ q u :=
  Basis.mk_apply _ _ _

/-- A literal monomial class in the degree-q image of an arbitrary ideal quotient. -/
def quotientMonomial (I : Ideal (MvPolynomial σ R)) (q : ℤ) (u : degreeMonomials σ q) :
    quotientPiece I q :=
  ⟨I.mkQ (monomial u.val 1), ⟨homogeneousMonomial R σ q u, rfl⟩⟩

/-- Monomial classes span the actual quotient piece, regardless of the ideal. -/
theorem quotientMonomial_span (I : Ideal (MvPolynomial σ R)) (q : ℤ) :
    Submodule.span R (Set.range (quotientMonomial R σ I q)) = ⊤ := by
  let F := (quotientProjection I q).rangeRestrict
  have hs : Function.Surjective F := by
    rintro ⟨x, u, rfl⟩
    exact ⟨u, rfl⟩
  have h := congrArg (Submodule.map F) (homogeneousMonomial_span R σ q)
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr hs] at h
  have he : F ∘ homogeneousMonomial R σ q = quotientMonomial R σ I q := rfl
  rw [← Set.range_comp, he] at h
  exact h

/-- Every negative homogeneous quotient piece is zero. -/
theorem quotientPiece_eq_bot_of_negative (I : Ideal (MvPolynomial σ R))
    {q : ℤ} (hq : q < 0) : quotientPiece I q = ⊥ := by
  apply eq_bot_iff.mpr
  rintro z ⟨p, rfl⟩
  have hp : p = 0 := Subtype.ext
    (coefficientsHomogeneous_eq_zero_of_neg 0 q hq p.val p.property)
  change quotientProjection I q p = 0
  rw [hp, map_zero]

variable (K : Type*) [Field K] (σ : Type*)

/-- Choose exponent vectors whose actual quotient classes are a basis. -/
def quotientMonomialBasisIndex (I : Ideal (MvPolynomial σ K)) (q : ℤ) :
    Set (degreeMonomials σ q) :=
  (linearIndepOn_empty K (quotientMonomial K σ I q)).extend (Set.empty_subset Set.univ)

instance quotientMonomialBasisIndex_finite [Finite σ] (I : Ideal (MvPolynomial σ K)) (q : ℤ) :
    Finite (quotientMonomialBasisIndex K σ I q) := inferInstance

/-- The selected actual monomial classes form a basis of the given quotient piece. -/
def quotientMonomialBasis (I : Ideal (MvPolynomial σ K)) (q : ℤ) :
    Basis (quotientMonomialBasisIndex K σ I q) K (quotientPiece I q) := by
  let h := linearIndepOn_empty K (quotientMonomial K σ I q)
  apply Basis.mk (h.linearIndepOn_extend (Set.empty_subset Set.univ))
  have hs := h.span_image_extend_eq_span_image (Set.empty_subset Set.univ)
  rw [Set.image_univ, quotientMonomial_span] at hs
  simpa only [Set.image_eq_range] using hs.ge

@[simp]
theorem quotientMonomialBasis_apply (I : Ideal (MvPolynomial σ K)) (q : ℤ)
    (u : quotientMonomialBasisIndex K σ I q) :
    quotientMonomialBasis K σ I q u = quotientMonomial K σ I q u.val := by
  unfold quotientMonomialBasis
  exact Basis.mk_apply _ _ u

/-- Selected basis vectors are coefficient-one monomial classes. -/
theorem quotientMonomialBasis_val (I : Ideal (MvPolynomial σ K)) (q : ℤ)
    (u : quotientMonomialBasisIndex K σ I q) :
    (quotientMonomialBasis K σ I q u).val = I.mkQ (monomial u.val.val 1) := by
  rw [quotientMonomialBasis_apply]
  rfl

/-- The selected index set is empty in every negative degree. -/
theorem quotientMonomialBasisIndex_isEmpty (I : Ideal (MvPolynomial σ K))
    {q : ℤ} (hq : q < 0) : IsEmpty (quotientMonomialBasisIndex K σ I q) := by
  let := degreeMonomials_isEmpty σ hq
  infer_instance

/-- The selected count is the dimension of the actual quotient piece. -/
theorem card_quotientMonomialBasisIndex [Finite σ] (I : Ideal (MvPolynomial σ K)) (q : ℤ) :
    Nat.card (quotientMonomialBasisIndex K σ I q) = Module.finrank K (quotientPiece I q) :=
  (Module.finrank_eq_nat_card_basis (quotientMonomialBasis K σ I q)).symm

/-- The actual Jacobian monomial basis has the complete-intersection Hilbert count. -/
theorem jacobianMonomialBasisIndex_card {n D : ℕ}
    (f : MvPolynomial (Fin n) K) (hf : f.IsHomogeneous D)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j f))
    (q : ℤ) :
    Nat.card (quotientMonomialBasisIndex K (Fin n)
      (Ideal.span (Set.range fun j => pderiv j f)) q) =
      Nat.card (boundedMonomials (Fin n) (D - 1) q) := by
  rw [card_quotientMonomialBasisIndex]
  exact hilbertFunction_eq_card_boundedMonomials (fun j => pderiv j f) hpowers
    (D - 1) (fun _ => hf.pderiv) q

end Projective.Koszul
