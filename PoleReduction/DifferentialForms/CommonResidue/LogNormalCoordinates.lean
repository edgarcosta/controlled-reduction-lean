import PoleReduction.DifferentialForms.NormalJetCoordinates

/-! # Normal coordinates that fix the boundary equations

Formal smoothness over the polynomial ring in the boundary equations
chooses sections that fix those equations at every jet order. The resulting
normal coordinates retain this property after restriction to the base ring.
-/

noncomputable section

namespace Projective.CommonResidue.LogNormalCoordinates

variable {R P I : Type*} [CommRing R] [CommRing P]
  [Algebra (MvPolynomial I R) P]
  (y : I → P)
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  (t : P) [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]

local notation "S" => MvPolynomial I R
local notation "C" => P ⧸ Ideal.span (Singleton.singleton t)

include hyS in
/-- Each chosen section fixes every boundary equation. -/
theorem sections_boundary (r : ℕ) (i : I) :
    NormalJets.sections S (Ideal.span {t}) r (algebraMap P C (y i)) =
      algebraMap P (NormalJets.Jet P (Ideal.span {t}) r) (y i) := by
  have h := (NormalJets.sections S (Ideal.span {t}) r).commutes (MvPolynomial.X i)
  rw [IsScalarTower.algebraMap_apply S P C,
    IsScalarTower.algebraMap_apply S P (NormalJets.Jet P (Ideal.span {t}) r), hyS] at h
  exact h

include hyS in
/-- Normal coordinates send a constant boundary equation to its original image. -/
theorem normalCoordinateEquiv_boundary (ht : Function.Injective (fun p : P => t * p))
    (r : ℕ) (i : I) :
    NormalJets.normalCoordinateEquiv S t ht r
        (Ideal.Quotient.mk _ (Polynomial.C (algebraMap P C (y i)))) =
      algebraMap P (NormalJets.Jet P (Ideal.span {t}) r) (y i) := by
  rw [NormalJets.normalCoordinateEquiv, NormalJets.finiteNormalCoordinateEquiv_C]
  exact sections_boundary y hyS t r i

variable [Algebra R P] [IsScalarTower R (MvPolynomial I R) P]

/-- Boundary-fixed normal coordinates, regarded as an equivalence over `R`. -/
def normalCoordinateEquiv (ht : Function.Injective (fun p : P => t * p)) (r : ℕ) :
    NormalJets.NormalPolynomialJet t r ≃ₐ[R] NormalJets.Jet P (Ideal.span {t}) r :=
  (NormalJets.normalCoordinateEquiv S t ht r).restrictScalars R

include hyS in
/-- Restricting scalars retains the boundary equations. -/
@[simp] theorem normalCoordinateEquiv_boundary_apply
    (ht : Function.Injective (fun p : P => t * p)) (r : ℕ) (i : I) :
    normalCoordinateEquiv (R := R) (I := I) t ht r
        (Ideal.Quotient.mk _ (Polynomial.C (algebraMap P C (y i)))) =
      algebraMap P (NormalJets.Jet P (Ideal.span {t}) r) (y i) :=
  normalCoordinateEquiv_boundary y hyS t ht r i

/-- The equivalences over `R` commute with truncation. -/
theorem normalCoordinateEquiv_truncate
    (ht : Function.Injective (fun p : P => t * p)) {r s : ℕ} (h : r ≤ s) :
    (NormalJets.truncate R (Ideal.span {t}) h).comp
        (normalCoordinateEquiv (I := I) t ht s).toAlgHom =
      (normalCoordinateEquiv (I := I) t ht r).toAlgHom.comp
        (NormalJets.truncate R (Ideal.span {(Polynomial.X : Polynomial C)}) h) := by
  ext z
  exact DFunLike.congr_fun (NormalJets.normalCoordinateEquiv_truncate S t ht h) z

end Projective.CommonResidue.LogNormalCoordinates
