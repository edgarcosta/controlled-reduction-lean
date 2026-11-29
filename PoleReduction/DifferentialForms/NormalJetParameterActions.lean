import PoleReduction.DifferentialForms.CompletedNormalExterior
import PoleReduction.DifferentialForms.ExteriorWedge

/-!
# Parameter multiplication and normal wedges in actual jet coordinates

The selected exterior normal coordinates preserve multiplication by the
original parameter and left exterior multiplication by its differential.
The assertions concern the actual finite form quotients in every degree
and every order, including zero. The scalar statement is also provided in
the standard adic quotient convention.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- The scalar quotients retain the coefficient actions on the original exterior powers.
set_option maxRecDepth 2048

namespace Projective.NormalJetExterior

open scoped Pointwise
open DifferentialForms FiniteJetExterior KaehlerDifferential

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] formCoefficientTower formIntermediateTower

universe u v
variable (R : Type u) [CommRing R]
variable {A B : Type v} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

section ScalarChange

variable (A B) [Algebra A B] [IsScalarTower R A B]

/-- The identification of scalar form quotients retains coefficient actions. -/
theorem scalarJetEquiv_smul (t : A) (q m : Nat) (a : A)
    (x : QuotSMulTop (t ^ m) (Forms R B q)) :
    scalarJetEquiv R A B t q m (a • x) =
      algebraMap A B a • scalarJetEquiv R A B t q m x := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (a • w) =
    Submodule.Quotient.mk (algebraMap A B a • w)
  rw [IsScalarTower.algebraMap_smul]

end ScalarChange

/-- Exterior jet transport is semilinear for its actual algebra equivalence. -/
theorem jetEquivOfAlgEquiv_smul (e : A ≃ₐ[R] B) (t : A) (s : B)
    (hs : e t = s) (q m : Nat) (a : A) (x : RegularJet R A t q m) :
    jetEquivOfAlgEquiv R e t s hs q m (a • x) =
      e a • jetEquivOfAlgEquiv R e t s hs q m x := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (formMapOfHom R A B e.toAlgHom q (a • w)) =
    Submodule.Quotient.mk (e a • formMapOfHom R A B e.toAlgHom q w)
  rw [formMapOfHom_smul]
  rfl

variable (A)

set_option maxHeartbeats 1000000 in
-- Normalizing the two scalar actions passes through the higher function quotient.
/-- Finite exterior comparison retains multiplication by a coefficient. -/
theorem finiteComparison_smul (t : A) (q m : Nat) (a : A)
    (x : RegularJet R A t q m) :
    finiteComparison R A t q m (a • x) =
      Ideal.Quotient.mk ((Ideal.span {t}) ^ (m + 1)) a •
        finiteComparison R A t q m x := by
  change scalarJetEquiv R A (FiniteJetCotangent.Thickening A t m) t q m
      (FiniteJetExterior.equiv R A t q m (a • x)) = _
  rw [map_smul, scalarJetEquiv_smul]
  rfl

set_option maxHeartbeats 1000000 in
-- The inverse uses the same nested scalar comparison as the forward map.
/-- The inverse comparison retains multiplication by lifted coefficients. -/
theorem finiteComparison_symm_smul (t : A) (q m : Nat) (a : A)
    (x : RegularJet R (FiniteJetCotangent.Thickening A t m)
      (NormalJets.normalParameter t m) q m) :
    (finiteComparison R A t q m).symm
        (Ideal.Quotient.mk ((Ideal.span {t}) ^ (m + 1)) a • x) =
      a • (finiteComparison R A t q m).symm x := by
  apply (finiteComparison R A t q m).injective
  rw [LinearEquiv.apply_symm_apply, finiteComparison_smul,
    LinearEquiv.apply_symm_apply]

/-- Left wedge by the actual parameter differential on finite form jets. -/
def parameterWedgeJet (t : A) (q m : Nat) :
    RegularJet R A t q m →ₗ[R] RegularJet R A t (q + 1) m :=
  ((t ^ m • (⊤ : Submodule A (Forms R A q))).mapQ
    (t ^ m • (⊤ : Submodule A (Forms R A (q + 1))))
    (wedgeLeft R A q (D R A t)) (by
      intro w hw
      change wedgeLeft R A q (D R A t) w ∈
        t ^ m • (⊤ : Submodule A (Forms R A (q + 1)))
      rw [Submodule.mem_smul_pointwise_iff_exists] at hw ⊢
      obtain ⟨v, _, rfl⟩ := hw
      exact ⟨wedgeLeft R A q (D R A t) v, trivial, (map_smul _ _ _).symm⟩)).restrictScalars R

@[simp]
theorem parameterWedgeJet_mk (t : A) (q m : Nat) (w : Forms R A q) :
    parameterWedgeJet R A t q m (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (wedgeLeft R A q (D R A t) w) := rfl

theorem parameterWedgeJet_sq (t : A) (q m : Nat) (x : RegularJet R A t q m) :
    parameterWedgeJet R A t (q + 1) m (parameterWedgeJet R A t q m x) = 0 := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [parameterWedgeJet_mk, wedgeLeft_self, Submodule.Quotient.mk_zero]

/-- The change from principal scalar quotients to ideal-power quotients is linear over `A`. -/
theorem formAdicQuotientEquiv_smul (t : A) (q m : Nat) (a : A)
    (x : RegularJet R A t q m) :
    formAdicQuotientEquiv R A t q m (a • x) =
      a • formAdicQuotientEquiv R A t q m x := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem formAdicQuotientEquiv_symm_smul (t : A) (q m : Nat) (a : A)
    (x : Forms R A q ⧸ ((Ideal.span {t}) ^ m • (⊤ : Submodule A (Forms R A q)))) :
    (formAdicQuotientEquiv R A t q m).symm (a • x) =
      a • (formAdicQuotientEquiv R A t q m).symm x := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

variable (t : A) [Algebra.FormallySmooth R (A ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))

set_option maxHeartbeats 1000000 in
-- The actual comparison composes three exterior quotient equivalences.
/-- Lifted coefficients act through the selected normal function coordinates. -/
theorem normalExteriorEquiv_smul_of_lift (q m : Nat) (a : A)
    (u : Polynomial (A ⧸ Ideal.span {t}))
    (hu : NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ u) =
      Ideal.Quotient.mk _ a) (x : RegularJet R A t q m) :
    normalExteriorEquiv R A t ht q m (a • x) =
      u • normalExteriorEquiv R A t ht q m x := by
  have hu' : (NormalJets.normalCoordinateEquiv R t ht m).symm
      (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ u :=
    (NormalJets.normalCoordinateEquiv R t ht m).symm_apply_eq.mpr hu.symm
  simp only [normalExteriorEquiv, LinearEquiv.trans_apply, finiteComparison_smul,
    jetEquivOfAlgEquiv_smul, hu', finiteComparison_symm_smul]

/-- The original parameter is the polynomial normal parameter in every degree. -/
theorem normalExteriorEquiv_parameter_smul (q m : Nat) (x : RegularJet R A t q m) :
    normalExteriorEquiv R A t ht q m (t • x) =
      (Polynomial.X : Polynomial (A ⧸ Ideal.span {t})) •
        normalExteriorEquiv R A t ht q m x := by
  apply normalExteriorEquiv_smul_of_lift
  rw [NormalJets.normalCoordinateEquiv_mk, NormalCoordinates.evaluation_X]
  rfl

set_option maxHeartbeats 1000000 in
-- Conversion between principal and ideal-power quotients retains the original modules.
/-- Parameter multiplication in the standard finite adic form quotients. -/
theorem adicNormalExteriorEquiv_parameter_smul (q m : Nat)
    (x : Forms R A q ⧸ ((Ideal.span {t}) ^ m • (⊤ : Submodule A (Forms R A q)))) :
    adicNormalExteriorEquiv R A t ht q m (t • x) =
      (Polynomial.X : Polynomial (A ⧸ Ideal.span {t})) •
        adicNormalExteriorEquiv R A t ht q m x := by
  simp only [adicNormalExteriorEquiv, LinearEquiv.trans_apply,
    formAdicQuotientEquiv_symm_smul, normalExteriorEquiv_parameter_smul,
    formAdicQuotientEquiv_smul]

set_option maxHeartbeats 1000000 in
-- The weighted generators compare two adjacent exterior degrees in nested quotients.
/-- Left wedge by `dt` is left wedge by `dX` in the same actual finite coordinates. -/
theorem normalExteriorEquiv_parameterWedge (q m : Nat) (x : RegularJet R A t q m) :
    normalExteriorEquiv R A t ht (q + 1) m (parameterWedgeJet R A t q m x) =
      parameterWedgeJet R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X q m
        (normalExteriorEquiv R A t ht q m x) := by
  suffices h : (normalExteriorEquiv R A t ht (q + 1) m).toLinearMap.comp
      (parameterWedgeJet R A t q m) =
    (parameterWedgeJet R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X q m).comp
      (normalExteriorEquiv R A t ht q m).toLinearMap from LinearMap.congr_fun h x
  apply linearMap_ext R A t q m
  intro a v
  classical
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective
    ((NormalJets.normalCoordinateEquiv R t ht m).symm (Ideal.Quotient.mk _ a))
  choose w hw using fun i => Ideal.Quotient.mk_surjective
    ((NormalJets.normalCoordinateEquiv R t ht m).symm (Ideal.Quotient.mk _ (v i)))
  have hu' : NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ u) =
      Ideal.Quotient.mk _ a := by rw [hu, AlgEquiv.apply_symm_apply]
  have hw' (i) : NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ (w i)) =
      Ideal.Quotient.mk _ (v i) := by rw [hw i, AlgEquiv.apply_symm_apply]
  have hx : NormalJets.normalCoordinateEquiv R t ht m
      (Ideal.Quotient.mk _ (Polynomial.X : Polynomial (A ⧸ Ideal.span {t}))) =
      Ideal.Quotient.mk _ t := by
    rw [NormalJets.normalCoordinateEquiv_mk, NormalCoordinates.evaluation_X]
    rfl
  have hcons (i : Fin (q + 1)) : NormalJets.normalCoordinateEquiv R t ht m
      (Ideal.Quotient.mk _ ((Fin.cons Polynomial.X w :
        Fin (q + 1) → Polynomial (A ⧸ Ideal.span {t})) i)) =
      Ideal.Quotient.mk _ ((Fin.cons t v : Fin (q + 1) → A) i) := by
    exact Fin.cases hx hw' i
  have hhigh := normalExteriorEquiv_weighted_exact_wedge_of_lifts
    R A t ht (q + 1) m a (Fin.cons t v) u (Fin.cons Polynomial.X w) hu' hcons
  have hlow := normalExteriorEquiv_weighted_exact_wedge_of_lifts
    R A t ht q m a v u w hu' hw'
  have hA : (fun i : Fin (q + 1) => D R A ((Fin.cons t v : Fin (q + 1) → A) i)) =
      Fin.cons (D R A t) (fun i => D R A (v i)) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hP : (fun i : Fin (q + 1) => D R (Polynomial (A ⧸ Ideal.span {t}))
      ((Fin.cons Polynomial.X w : Fin (q + 1) → Polynomial (A ⧸ Ideal.span {t})) i)) =
      Fin.cons (D R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X)
        (fun i => D R (Polynomial (A ⧸ Ideal.span {t})) (w i)) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, parameterWedgeJet_mk,
    map_smul, wedgeLeft_ιMulti, hlow]
  simpa only [hA, hP] using hhigh

end Projective.NormalJetExterior
