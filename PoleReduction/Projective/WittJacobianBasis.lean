import PoleReduction.Projective.IntegralMonomialBasis
import PoleReduction.DifferentialForms.GriffithsMonomialLifts
import Mathlib.RingTheory.Localization.FractionRing

/-! # Integral Jacobian bases over the Witt vectors

The residue-selected coefficient-one monomials are a basis of each actual
integral Jacobian quotient piece when the projective divisor is smooth and
its degree is prime to p. Independence is proved on a field fiber using the
actual coefficient-extension map and the complete-intersection Hilbert count.
No de Rham independence or cohomology lattice identification is asserted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Module
open scoped BigOperators TensorProduct

namespace Projective.Koszul

attribute [local instance 2000] Submodule.module

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
variable {n D : ℕ}

/-- The same selected exponent vectors, evaluated in an actual field-fiber
Jacobian quotient. -/
def wittJacobianFieldMonomialClass (K : Type*) [Field K] [Algebra (WittVector p k) K]
    (f : MvPolynomial (Fin n) (WittVector p k)) (q : ℤ)
    (u : wittJacobianMonomialIndex f q) :
    quotientPiece (Ideal.span (Set.range fun j =>
      map (algebraMap (WittVector p k) K) (pderiv j f))) q :=
  quotientMonomial K (Fin n) _ q u.val

/-- Integral generation implies generation on every receiving field fiber. -/
theorem wittJacobianFieldMonomialClass_span
    (K : Type*) [Field K] [Algebra (WittVector p k) K]
    (f : MvPolynomial (Fin n) (WittVector p k)) (hf : f.IsHomogeneous D) (q : ℤ) :
    Submodule.span K (Set.range (wittJacobianFieldMonomialClass K f q)) = ⊤ := by
  exact quotientMonomial_span_coefficientExtension (S := K)
    (fun j => pderiv j f) q (fun u : wittJacobianMonomialIndex f q => u.val)
    (wittJacobianMonomialClass_span f hf q)

omit [PerfectRing k p] in
/-- Smoothness of the original divisor computes every actual field-fiber
homogeneous Jacobian quotient dimension when D is prime to p. -/
theorem wittJacobianField_finrank_of_smooth
    (K : Type*) [Field K] [Algebra (WittVector p k) K]
    (f : Hypersurface.Coordinates (WittVector p k) n) (hf : f.IsHomogeneous D) (h0 : f ≠ 0)
    [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector p k) n f hf)]
    (hD : ¬p ∣ D) (q : ℤ) :
    Module.finrank K (quotientPiece (Ideal.span (Set.range fun j =>
      map (algebraMap (WittVector p k) K) (pderiv j f))) q) =
      Nat.card (boundedMonomials (Fin (n + 1)) (D - 1) q) := by
  have hu : IsUnit (D : WittVector p k) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change WittVector.constantCoeff (D : WittVector p k) ≠ 0
    rw [map_natCast]
    exact (CharP.cast_eq_zero_iff k p D).not.mpr hD
  have hDK : (D : AlgebraicClosure K) ≠ 0 := by
    have hK := hu.map (algebraMap (WittVector p k) K)
    have hL := hK.map (algebraMap K (AlgebraicClosure K))
    simpa only [map_natCast] using hL.ne_zero
  apply hilbertFunction_eq_card_boundedMonomials
    (fun j => map (algebraMap (WittVector p k) K) (pderiv j f)) _
    (D - 1) (fun j => hf.pderiv.map _) q
  intro i
  obtain ⟨e, _, he⟩ := Hypersurface.coordinate_powers_mem_jacobian_of_smooth
    (WittVector p k) n f hf h0 (L := AlgebraicClosure K)
    (algebraMap (WittVector p k) K) hDK i
  exact ⟨e, by simpa only [Hypersurface.jacobianIdeal, pderiv_map] using he⟩

/-- The residue-selected monomials are independent on every field fiber. -/
theorem wittJacobianFieldMonomialClass_linearIndependent
    (K : Type*) [Field K] [Algebra (WittVector p k) K]
    (f : Hypersurface.Coordinates (WittVector p k) n) (hf : f.IsHomogeneous D) (h0 : f ≠ 0)
    [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector p k) n f hf)]
    (hD : ¬p ∣ D) (q : ℤ) :
    LinearIndependent K (wittJacobianFieldMonomialClass K f q) := by
  classical
  let := Fintype.ofFinite (wittJacobianMonomialIndex f q)
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · exact (wittJacobianFieldMonomialClass_span K f hf q).ge
  · rw [← Nat.card_eq_fintype_card, wittJacobianMonomialIndex_card_of_smooth f hf h0 hD q,
      wittJacobianField_finrank_of_smooth K f hf h0 hD q]

/-- The lifted monomial classes are independent in the integral quotient.
The injective generic fiber is used only in the proof. -/
theorem wittJacobianMonomialClass_linearIndependent_of_smooth
    (f : Hypersurface.Coordinates (WittVector p k) n) (hf : f.IsHomogeneous D) (h0 : f ≠ 0)
    [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector p k) n f hf)]
    (hD : ¬p ∣ D) (q : ℤ) :
    LinearIndependent (WittVector p k) (wittJacobianMonomialClass f q) := by
  apply quotientMonomial_linearIndependent_of_field_dimension
    (K := FractionRing (WittVector p k))
    (IsFractionRing.injective (WittVector p k) (FractionRing (WittVector p k)))
    (fun j => pderiv j f) q (fun u : wittJacobianMonomialIndex f q => u.val)
    (wittJacobianMonomialClass_span f hf q)
  rw [wittJacobianMonomialIndex_card_of_smooth f hf h0 hD q,
    wittJacobianField_finrank_of_smooth (FractionRing (WittVector p k)) f hf h0 hD q]

/-- A basis of the actual integral homogeneous Jacobian quotient piece. -/
def wittJacobianMonomialBasis
    (f : Hypersurface.Coordinates (WittVector p k) n) (hf : f.IsHomogeneous D) (h0 : f ≠ 0)
    [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector p k) n f hf)]
    (hD : ¬p ∣ D) (q : ℤ) :
    Basis (wittJacobianMonomialIndex f q) (WittVector p k)
      (quotientPiece (Ideal.span (Set.range fun j => pderiv j f)) q) :=
  Basis.mk (wittJacobianMonomialClass_linearIndependent_of_smooth f hf h0 hD q)
    (wittJacobianMonomialClass_span f hf q).ge

@[simp]
theorem wittJacobianMonomialBasis_apply
    (f : Hypersurface.Coordinates (WittVector p k) n) (hf : f.IsHomogeneous D) (h0 : f ≠ 0)
    [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector p k) n f hf)]
    (hD : ¬p ∣ D) (q : ℤ) (u : wittJacobianMonomialIndex f q) :
    wittJacobianMonomialBasis f hf h0 hD q u = wittJacobianMonomialClass f q u :=
  Basis.mk_apply _ _ _

/-- In particular, no uniformizer torsion occurs in these homogeneous pieces. -/
theorem wittJacobianPiece_free_of_smooth
    (f : Hypersurface.Coordinates (WittVector p k) n) (hf : f.IsHomogeneous D) (h0 : f ≠ 0)
    [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector p k) n f hf)]
    (hD : ¬p ∣ D) (q : ℤ) :
    Module.Free (WittVector p k)
      (quotientPiece (Ideal.span (Set.range fun j => pderiv j f)) q) :=
  Module.Free.of_basis (wittJacobianMonomialBasis f hf h0 hD q)

/-- The same selected monomials give the actual basis on every field fiber. -/
def wittJacobianFieldMonomialBasis
    (K : Type*) [Field K] [Algebra (WittVector p k) K]
    (f : Hypersurface.Coordinates (WittVector p k) n) (hf : f.IsHomogeneous D) (h0 : f ≠ 0)
    [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector p k) n f hf)]
    (hD : ¬p ∣ D) (q : ℤ) :
    Basis (wittJacobianMonomialIndex f q) K (quotientPiece (Ideal.span (Set.range fun j =>
      map (algebraMap (WittVector p k) K) (pderiv j f))) q) :=
  Basis.mk (wittJacobianFieldMonomialClass_linearIndependent K f hf h0 hD q)
    (wittJacobianFieldMonomialClass_span K f hf q).ge

@[simp]
theorem wittJacobianFieldMonomialBasis_apply
    (K : Type*) [Field K] [Algebra (WittVector p k) K]
    (f : Hypersurface.Coordinates (WittVector p k) n) (hf : f.IsHomogeneous D) (h0 : f ≠ 0)
    [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector p k) n f hf)]
    (hD : ¬p ∣ D) (q : ℤ) (u : wittJacobianMonomialIndex f q) :
    wittJacobianFieldMonomialBasis K f hf h0 hD q u =
      wittJacobianFieldMonomialClass K f q u :=
  Basis.mk_apply _ _ _

/-- Actual scalar extension of an integral Jacobian quotient piece is the
corresponding field-fiber quotient piece. -/
def wittJacobianPieceBaseChangeEquiv
    (K : Type*) [Field K] [Algebra (WittVector p k) K]
    (f : Hypersurface.Coordinates (WittVector p k) n) (hf : f.IsHomogeneous D) (h0 : f ≠ 0)
    [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector p k) n f hf)]
    (hD : ¬p ∣ D) (q : ℤ) :
    K ⊗[WittVector p k] (quotientPiece (Ideal.span (Set.range fun j => pderiv j f)) q) ≃ₗ[K]
      quotientPiece (Ideal.span (Set.range fun j =>
        map (algebraMap (WittVector p k) K) (pderiv j f))) q :=
  ((wittJacobianMonomialBasis f hf h0 hD q).baseChange K).equiv
    (wittJacobianFieldMonomialBasis K f hf h0 hD q) (Equiv.refl _)

@[simp]
theorem wittJacobianPieceBaseChangeEquiv_monomial
    (K : Type*) [Field K] [Algebra (WittVector p k) K]
    (f : Hypersurface.Coordinates (WittVector p k) n) (hf : f.IsHomogeneous D) (h0 : f ≠ 0)
    [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector p k) n f hf)]
    (hD : ¬p ∣ D) (q : ℤ) (u : wittJacobianMonomialIndex f q) :
    wittJacobianPieceBaseChangeEquiv K f hf h0 hD q
        (1 ⊗ₜ[WittVector p k] wittJacobianMonomialClass f q u) =
      wittJacobianFieldMonomialClass K f q u := by
  have h := Basis.equiv_apply
    ((wittJacobianMonomialBasis f hf h0 hD q).baseChange K) u
    (wittJacobianFieldMonomialBasis K f hf h0 hD q) (Equiv.refl _)
  simpa only [wittJacobianPieceBaseChangeEquiv, Basis.baseChange_apply,
    wittJacobianMonomialBasis_apply, wittJacobianFieldMonomialBasis_apply, Equiv.refl_apply] using h

/-- The equivalence agrees with the actual quotient coefficient map on every
integral class, rather than just on the chosen basis. -/
theorem wittJacobianPieceBaseChangeEquiv_one_tmul
    (K : Type*) [Field K] [Algebra (WittVector p k) K]
    (f : Hypersurface.Coordinates (WittVector p k) n) (hf : f.IsHomogeneous D) (h0 : f ≠ 0)
    [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector p k) n f hf)]
    (hD : ¬p ∣ D) (q : ℤ)
    (z : quotientPiece (Ideal.span (Set.range fun j => pderiv j f)) q) :
    wittJacobianPieceBaseChangeEquiv K f hf h0 hD q (1 ⊗ₜ[WittVector p k] z) =
      quotientPieceCoefficientExtension (S := K) (fun j => pderiv j f) q z := by
  let M := quotientPiece (Ideal.span (Set.range fun j => pderiv j f)) q
  let E := wittJacobianPieceBaseChangeEquiv K f hf h0 hD q
  let F : M →ₗ[WittVector p k] _ :=
    (E.toLinearMap.restrictScalars (WittVector p k)).comp
      (TensorProduct.mk (WittVector p k) K M 1)
  have he : F = quotientPieceCoefficientExtension (S := K) (fun j => pderiv j f) q := by
    apply (wittJacobianMonomialBasis f hf h0 hD q).ext
    intro u
    change E (1 ⊗ₜ[WittVector p k] wittJacobianMonomialBasis f hf h0 hD q u) = _
    rw [wittJacobianMonomialBasis_apply]
    change E (1 ⊗ₜ[WittVector p k] wittJacobianMonomialClass f q u) =
      quotientPieceCoefficientExtension (S := K) (fun j => pderiv j f) q
        (quotientMonomial (WittVector p k) (Fin (n + 1)) _ q u.val)
    rw [quotientPieceCoefficientExtension_monomial]
    exact wittJacobianPieceBaseChangeEquiv_monomial K f hf h0 hD q u
  exact LinearMap.congr_fun he z

/-- Formula for the actual scalar-extension equivalence on pure tensors. -/
theorem wittJacobianPieceBaseChangeEquiv_tmul
    (K : Type*) [Field K] [Algebra (WittVector p k) K]
    (f : Hypersurface.Coordinates (WittVector p k) n) (hf : f.IsHomogeneous D) (h0 : f ≠ 0)
    [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector p k) n f hf)]
    (hD : ¬p ∣ D) (q : ℤ) (a : K)
    (z : quotientPiece (Ideal.span (Set.range fun j => pderiv j f)) q) :
    wittJacobianPieceBaseChangeEquiv K f hf h0 hD q (a ⊗ₜ[WittVector p k] z) =
      a • quotientPieceCoefficientExtension (S := K) (fun j => pderiv j f) q z := by
  have ht : a ⊗ₜ[WittVector p k] z = a • (1 ⊗ₜ[WittVector p k] z) := by
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ht, map_smul, wittJacobianPieceBaseChangeEquiv_one_tmul]

end Projective.Koszul
