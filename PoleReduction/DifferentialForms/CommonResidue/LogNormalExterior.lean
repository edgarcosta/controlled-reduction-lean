import PoleReduction.DifferentialForms.CommonResidue.LogFormMaps
import PoleReduction.DifferentialForms.CommonResidue.LogFiniteExterior
import PoleReduction.DifferentialForms.CommonResidue.LogNormalCoordinates
import PoleReduction.DifferentialForms.CommonResidue.LogPolynomialSplitting
import PoleReduction.DifferentialForms.NormalJetCompatibility

/-! # Finite normal coordinates for logarithmic forms

Boundary-fixed function coordinates transport logarithmic exterior powers.
The comparison uses function jets one order above the form jets, retaining
both ordinary differentials and the constant logarithmic boundary symbols.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048

open scoped Pointwise

namespace Projective.CommonResidue.LogNormalExterior

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {I : Type*} (y : I → A)

abbrev Jet (t : A) (q m : ℕ) := QuotSMulTop (t ^ m) (LogForms R A y q)

variable (B : Type*) [CommRing B] [Algebra R B] (z : I → B)

/-- Pullback on scalar-quotient jets along a map preserving the boundary and parameter. -/
def mapJet (h : A →ₐ[R] B) (hy : ∀ i, h (y i) = z i)
    (t : A) (s : B) (hs : h t = s) (q m : ℕ) :
    Jet R A y t q m →ₗ[R] Jet R B z s q m := by
  let P : Submodule A (LogForms R A y q) := t ^ m • ⊤
  let Q : Submodule B (LogForms R B z q) := s ^ m • ⊤
  let F := (P.restrictScalars R).mapQ (Q.restrictScalars R)
    (LogFormMaps.map R A y B z h hy q) (by
      intro w hw
      change w ∈ t ^ m • (⊤ : Submodule A (LogForms R A y q)) at hw
      rw [Submodule.mem_smul_pointwise_iff_exists] at hw
      obtain ⟨v, _, rfl⟩ := hw
      change LogFormMaps.map R A y B z h hy q (t ^ m • v) ∈
        s ^ m • (⊤ : Submodule B (LogForms R B z q))
      rw [LogFormMaps.map_smul, map_pow, hs]
      exact Submodule.smul_mem_pointwise_smul _ _ ⊤ trivial)
  exact (Submodule.Quotient.restrictScalarsEquiv R Q).toLinearMap.comp
    (F.comp (Submodule.Quotient.restrictScalarsEquiv R P).symm.toLinearMap)

@[simp] theorem mapJet_mk (h : A →ₐ[R] B) (hy : ∀ i, h (y i) = z i)
    (t : A) (s : B) (hs : h t = s) (q m : ℕ) (w : LogForms R A y q) :
    mapJet R A y B z h hy t s hs q m (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (LogFormMaps.map R A y B z h hy q w) := rfl

set_option maxHeartbeats 800000 in
-- Comparing the scalar actions through the quotient requires additional normalization.
/-- Boundary-preserving algebra equivalences transport finite logarithmic form jets. -/
def jetEquiv (e : A ≃ₐ[R] B) (he : ∀ i, e (y i) = z i)
    (t : A) (s : B) (hs : e t = s) (q m : ℕ) :
    Jet R A y t q m ≃ₗ[R] Jet R B z s q m :=
  LinearEquiv.ofLinearMap
    (mapJet R A y B z e.toAlgHom he t s hs q m)
    (mapJet R B z A y e.symm.toAlgHom (fun i => e.symm_apply_eq.mpr (he i).symm)
      s t (e.symm_apply_eq.mpr hs.symm) q m)
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact congrArg Submodule.Quotient.mk
        ((LogFormMaps.equiv R A y B z e he q).apply_symm_apply w))
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact congrArg Submodule.Quotient.mk
        ((LogFormMaps.equiv R A y B z e he q).symm_apply_apply w))

set_option maxHeartbeats 800000 in
-- Comparing the scalar actions through the quotient requires additional normalization.
@[simp] theorem jetEquiv_weightedLogWedge (e : A ≃ₐ[R] B)
    (he : ∀ i, e (y i) = z i) (t : A) (s : B) (hs : e t = s) (q m : ℕ)
    (a : A) (v : Fin q → Sum A I) :
    jetEquiv R A y B z e he t s hs q m
      (Submodule.Quotient.mk (weightedLogWedge R A y q a v)) =
      Submodule.Quotient.mk (weightedLogWedge R B z q (e a)
        (fun i => (v i).map e id)) := by
  exact congrArg Submodule.Quotient.mk
    (LogFormMaps.map_weightedLogWedge R A y B z e.toAlgHom he q a v)

set_option maxHeartbeats 1000000 in
-- The quotient retains both coefficient actions.
theorem jetEquiv_smul (e : A ≃ₐ[R] B) (he : ∀ i, e (y i) = z i)
    (t : A) (s : B) (hs : e t = s) (q m : ℕ) (a : A) (x : Jet R A y t q m) :
    jetEquiv R A y B z e he t s hs q m (a • x) =
      e a • jetEquiv R A y B z e he t s hs q m x := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (LogFormMaps.map R A y B z e.toAlgHom he q (a • w)) = _
  rw [LogFormMaps.map_smul]
  rfl

variable [Algebra A B] [IsScalarTower R A B]

/-- The scalar quotient can be taken over either coefficient ring. -/
def scalarJetEquiv (t : A) (q m : ℕ) :
    QuotSMulTop (t ^ m) (LogForms R B z q) ≃ₗ[R]
      Jet R B z (algebraMap A B t) q m := by
  let P : Submodule A (LogForms R B z q) := t ^ m • ⊤
  let Q : Submodule B (LogForms R B z q) := (algebraMap A B t) ^ m • ⊤
  have hPQ : P.restrictScalars R = Q.restrictScalars R := by
    ext w
    change w ∈ t ^ m • (⊤ : Submodule A (LogForms R B z q)) ↔
      w ∈ (algebraMap A B t) ^ m • (⊤ : Submodule B (LogForms R B z q))
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
    apply exists_congr
    intro v
    rw [← map_pow (algebraMap A B), IsScalarTower.algebraMap_smul]
  exact (Submodule.Quotient.restrictScalarsEquiv R P).symm.trans
    ((Submodule.quotEquivOfEq _ _ hPQ).trans (Submodule.Quotient.restrictScalarsEquiv R Q))

/-- Finite exterior comparison expressed over the thickening's coefficient ring. -/
def finiteComparison (t : A) (q m : ℕ) :
    Jet R A y t q m ≃ₗ[R]
      Jet R (LogFiniteJet.Thickening A t m)
        (fun i => algebraMap A (LogFiniteJet.Thickening A t m) (y i))
        (NormalJets.normalParameter t m) q m :=
  ((logFiniteExteriorEquiv R A y t q m).restrictScalars R).trans
    (scalarJetEquiv R A (LogFiniteJet.Thickening A t m) _ t q m)

set_option maxHeartbeats 800000 in
-- Comparing the scalar actions through the quotient requires additional normalization.
@[simp] theorem finiteComparison_weightedLogWedge (t : A) (q m : ℕ) (a : A)
    (v : Fin q → Sum A I) :
    finiteComparison R A y t q m (Submodule.Quotient.mk (weightedLogWedge R A y q a v)) =
      Submodule.Quotient.mk (weightedLogWedge R (LogFiniteJet.Thickening A t m)
        (fun i => algebraMap A (LogFiniteJet.Thickening A t m) (y i)) q
        (Ideal.Quotient.mk _ a) (fun i => (v i).map (Ideal.Quotient.mk _) id)) := by
  change Submodule.Quotient.mk (logFormMap R A y (LogFiniteJet.Thickening A t m) q
    (weightedLogWedge R A y q a v)) = _
  rw [logFormMap_weightedLogWedge]
  rfl

set_option maxHeartbeats 1000000 in
-- The quotient retains both coefficient actions.
theorem scalarJetEquiv_smul (t : A) (q m : ℕ) (a : A)
    (x : QuotSMulTop (t ^ m) (LogForms R B z q)) :
    scalarJetEquiv R A B z t q m (a • x) =
      algebraMap A B a • scalarJetEquiv R A B z t q m x := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (a • w) = Submodule.Quotient.mk (algebraMap A B a • w)
  rw [IsScalarTower.algebraMap_smul]

set_option maxHeartbeats 800000 in
-- Comparing the scalar actions through the quotient requires additional normalization.
theorem finiteComparison_smul (t : A) (q m : ℕ) (a : A) (x : Jet R A y t q m) :
    finiteComparison R A y t q m (a • x) =
      Ideal.Quotient.mk ((Ideal.span {t}) ^ (m + 1)) a • finiteComparison R A y t q m x := by
  exact (congrArg
    (scalarJetEquiv R A (LogFiniteJet.Thickening A t m)
      (fun i => algebraMap A (LogFiniteJet.Thickening A t m) (y i)) t q m)
    ((logFiniteExteriorEquiv R A y t q m).map_smul a x)).trans
      (scalarJetEquiv_smul R A (LogFiniteJet.Thickening A t m)
        (fun i => algebraMap A (LogFiniteJet.Thickening A t m) (y i)) t q m a
        (logFiniteExteriorEquiv R A y t q m x))

end Projective.CommonResidue.LogNormalExterior

namespace Projective.CommonResidue

variable (R P : Type*) [CommRing R] [CommRing P] [Algebra R P]
  {I : Type*} (y : I → P) [Algebra (MvPolynomial I R) P]
  [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  (t : P) [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))

local notation "C" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "yC" => fun i => algebraMap P C (y i)
local notation "yPoly" => fun i => Polynomial.C (yC i)

set_option maxHeartbeats 800000 in
-- Comparing the scalar actions through the quotient requires additional normalization.
/-- Boundary-fixed normal coordinates on logarithmic exterior forms in every degree. -/
def logNormalExteriorEquiv (q r : ℕ) :
    QuotSMulTop (t ^ r) (LogForms R P y q) ≃ₗ[R]
      QuotSMulTop ((Polynomial.X : Polynomial C) ^ r) (LogForms R (Polynomial C) yPoly q) := by
  let e := LogNormalCoordinates.normalCoordinateEquiv (R := R) (I := I) t ht r
  have he : ∀ i, e (algebraMap (Polynomial C)
      (LogFiniteJet.Thickening (Polynomial C) Polynomial.X r) (yPoly i)) =
      algebraMap P (LogFiniteJet.Thickening P t r) (y i) :=
    LogNormalCoordinates.normalCoordinateEquiv_boundary_apply y hyS t ht r
  have hs : e (NormalJets.normalParameter (Polynomial.X : Polynomial C) r) =
      NormalJets.normalParameter t r :=
    (e.symm_apply_eq.mp
      (NormalJetDifferentials.normalCoordinateEquiv_symm_parameter
        (MvPolynomial I R) P t ht r)).symm
  exact (LogNormalExterior.finiteComparison R P y t q r).trans
    ((LogNormalExterior.jetEquiv R
      (LogFiniteJet.Thickening (Polynomial C) Polynomial.X r)
      (fun i => algebraMap (Polynomial C) _ (yPoly i))
      (LogFiniteJet.Thickening P t r) (fun i => algebraMap P _ (y i)) e
      he (NormalJets.normalParameter (Polynomial.X : Polynomial C) r)
      (NormalJets.normalParameter t r) hs q r).symm.trans
      (LogNormalExterior.finiteComparison R (Polynomial C) yPoly Polynomial.X q r).symm)

omit [Algebra R P] [IsScalarTower R (MvPolynomial I R) P] in
/-- Every original function has a polynomial lift in the chosen finite coordinates. -/
theorem exists_logNormalLift (r : ℕ) (a : P) :
    ∃ u : Polynomial C, NormalJets.normalCoordinateEquiv (MvPolynomial I R) t ht r
      (Ideal.Quotient.mk _ u) = Ideal.Quotient.mk _ a := by
  obtain ⟨v, hv⟩ := (NormalJets.normalCoordinateEquiv (MvPolynomial I R) t ht r).surjective
    (Ideal.Quotient.mk _ a)
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective v
  exact ⟨u, hv⟩

end Projective.CommonResidue
