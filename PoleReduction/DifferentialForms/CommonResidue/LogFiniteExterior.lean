import PoleReduction.DifferentialForms.CommonResidue.LogFiniteJet
import PoleReduction.DifferentialForms.QuotientExterior
import PoleReduction.DifferentialForms.LocalizedExteriorPower

/-! # Finite exterior comparison for logarithmic forms

Restriction to the function quotient of order `r + 1` induces an equivalence
of logarithmic form modules modulo `t ^ r`. The logarithmic cotangent kernel
bound supplies the quotient-exterior comparison in every degree.
-/

noncomputable section

open scoped Pointwise

namespace Projective.CommonResidue

private instance (priority := low) logExteriorScalarModule (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] (M : Type*) [AddCommGroup M] [Module B M] (q : ℕ) :
    Module A (⋀[B]^q M) := Module.compHom _ (algebraMap A B)

private instance (priority := low) logExteriorScalarTower (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] (M : Type*) [AddCommGroup M] [Module B M] (q : ℕ) :
    IsScalarTower A B (⋀[B]^q M) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

private instance logCotangentScalarTower (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R B] [Algebra A B] [SMulCommClass R A B] {I : Type*} (u : I → B) :
    IsScalarTower A B (LogCotangent R B u) := by
  infer_instance

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable {I : Type*} (y : I → A) (t : A)

/-- Finite logarithmic exterior comparison, including degree zero and order zero. -/
def logFiniteExteriorEquiv (q r : ℕ) :
    QuotSMulTop (t ^ r) (LogForms R A y q) ≃ₗ[A]
      QuotSMulTop (t ^ r) (LogForms R (LogFiniteJet.Thickening A t r)
        (fun i => algebraMap A (LogFiniteJet.Thickening A t r) (y i)) q) :=
  QuotientExterior.equiv A ((Ideal.span {t}) ^ (r + 1)) (t ^ r)
    (by rw [← Ideal.span_singleton_pow]; exact Ideal.pow_le_pow_right (Nat.le_succ r))
    (LogCotangent.restrictionLinear R A y (LogFiniteJet.Thickening A t r))
    (LogFiniteJet.restriction_surjective R A y _ Ideal.Quotient.mk_surjective)
    (LogFiniteJet.restriction_ker_le R A y t r) q

@[simp] theorem logFiniteExteriorEquiv_mk (q r : ℕ) (w : LogForms R A y q) :
    logFiniteExteriorEquiv R A y t q r (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk
        (DifferentialForms.localizedExteriorMap A (LogFiniteJet.Thickening A t r)
          (LogCotangent.restrictionLinear R A y (LogFiniteJet.Thickening A t r)) q w) := rfl

set_option maxHeartbeats 800000 in
-- Normalizing the quotient exterior scalar actions exceeds the default budget.
/-- Arbitrary wedges retain each restricted logarithmic cotangent vector. -/
@[simp] theorem logFiniteExteriorEquiv_ιMulti (q r : ℕ) (v : Fin q → LogCotangent R A y) :
    logFiniteExteriorEquiv R A y t q r
      (Submodule.Quotient.mk (exteriorPower.ιMulti A q v)) =
      Submodule.Quotient.mk
        (exteriorPower.ιMulti (LogFiniteJet.Thickening A t r) q
          (fun i => LogCotangent.restrictionLinear R A y
            (LogFiniteJet.Thickening A t r) (v i))) := by
  rw [logFiniteExteriorEquiv_mk, DifferentialForms.localizedExteriorMap_ιMulti]

namespace LogFiniteExterior

/-- Reducing the scalar quotient truncates logarithmic form jets. -/
def truncate (q : ℕ) {m n : ℕ} (h : m ≤ n) :
    QuotSMulTop (t ^ n) (LogForms R A y q) →ₗ[A]
      QuotSMulTop (t ^ m) (LogForms R A y q) :=
  (t ^ n • (⊤ : Submodule A (LogForms R A y q))).mapQ
    (t ^ m • (⊤ : Submodule A (LogForms R A y q))) LinearMap.id (by
      rw [← Submodule.ideal_span_singleton_smul, ← Submodule.ideal_span_singleton_smul,
        ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
      exact Submodule.smul_mono_left (Ideal.pow_le_pow_right h))

@[simp] theorem truncate_mk (q : ℕ) {m n : ℕ} (h : m ≤ n) (w : LogForms R A y q) :
    truncate R A y t q h (Submodule.Quotient.mk w) = Submodule.Quotient.mk w := rfl

private instance transitionAlgebra (r : ℕ) :
    Algebra (LogFiniteJet.Thickening A t (r + 1)) (LogFiniteJet.Thickening A t r) :=
  (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right
    (show r + 1 ≤ (r + 1) + 1 from Nat.le_succ _))).toRingHom.toAlgebra

private instance transitionTowerA (r : ℕ) :
    IsScalarTower A (LogFiniteJet.Thickening A t (r + 1)) (LogFiniteJet.Thickening A t r) := by
  apply IsScalarTower.of_algebraMap_eq'
  ext a
  rfl

private instance transitionTowerR (r : ℕ) :
    IsScalarTower R (LogFiniteJet.Thickening A t (r + 1)) (LogFiniteJet.Thickening A t r) := by
  apply IsScalarTower.of_algebraMap_eq'
  ext a
  rfl

private def transitionCotangent (r : ℕ) :
    LogCotangent R (LogFiniteJet.Thickening A t (r + 1))
      (fun i => algebraMap A (LogFiniteJet.Thickening A t (r + 1)) (y i)) →ₗ[A]
    LogCotangent R (LogFiniteJet.Thickening A t r)
      (fun i => algebraMap A (LogFiniteJet.Thickening A t r) (y i)) :=
  (LogCotangent.restrictionLinear R (LogFiniteJet.Thickening A t (r + 1))
    (fun i => algebraMap A (LogFiniteJet.Thickening A t (r + 1)) (y i))
    (LogFiniteJet.Thickening A t r)).restrictScalars A

private theorem transitionCotangent_comp (r : ℕ) :
    (transitionCotangent R A y t r).comp
      (LogCotangent.restrictionLinear R A y (LogFiniteJet.Thickening A t (r + 1))) =
    LogCotangent.restrictionLinear R A y (LogFiniteJet.Thickening A t r) := by
  apply LogCotangent.linearMap_ext_d
  · intro a
    change LogCotangent.restrictionLinear R (LogFiniteJet.Thickening A t (r + 1)) _
      (LogFiniteJet.Thickening A t r)
      (LogCotangent.restrictionLinear R A y (LogFiniteJet.Thickening A t (r + 1))
        (LogCotangent.d R A y a)) = _
    rw [LogCotangent.restrictionLinear_d, LogCotangent.restrictionLinear_d,
      LogCotangent.restrictionLinear_d]
    rfl
  · intro i
    change LogCotangent.restrictionLinear R (LogFiniteJet.Thickening A t (r + 1)) _
      (LogFiniteJet.Thickening A t r)
      (LogCotangent.restrictionLinear R A y (LogFiniteJet.Thickening A t (r + 1))
        (LogCotangent.dlog R A y i)) = _
    rw [LogCotangent.restrictionLinear_dlog, LogCotangent.restrictionLinear_dlog,
      LogCotangent.restrictionLinear_dlog]
    rfl

/-- Form restriction along the successive function-jet truncation. -/
def transitionForms (q r : ℕ) :
    LogForms R (LogFiniteJet.Thickening A t (r + 1))
      (fun i => algebraMap A (LogFiniteJet.Thickening A t (r + 1)) (y i)) q →ₗ[A]
    LogForms R (LogFiniteJet.Thickening A t r)
      (fun i => algebraMap A (LogFiniteJet.Thickening A t r) (y i)) q :=
  (DifferentialForms.localizedExteriorMap (LogFiniteJet.Thickening A t (r + 1))
    (LogFiniteJet.Thickening A t r)
    (LogCotangent.restrictionLinear R (LogFiniteJet.Thickening A t (r + 1))
      (fun i => algebraMap A (LogFiniteJet.Thickening A t (r + 1)) (y i))
      (LogFiniteJet.Thickening A t r)) q).restrictScalars A

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
-- The boundary equations agree after unfolding the quotient algebra maps.
private theorem transitionForms_comp (q r : ℕ) :
    (transitionForms R A y t q r).comp
      (DifferentialForms.localizedExteriorMap A (LogFiniteJet.Thickening A t (r + 1))
        (LogCotangent.restrictionLinear R A y (LogFiniteJet.Thickening A t (r + 1))) q) =
    DifferentialForms.localizedExteriorMap A (LogFiniteJet.Thickening A t r)
      (LogCotangent.restrictionLinear R A y (LogFiniteJet.Thickening A t r)) q := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change DifferentialForms.localizedExteriorMap (LogFiniteJet.Thickening A t (r + 1))
    (LogFiniteJet.Thickening A t r) _ q
      (DifferentialForms.localizedExteriorMap A (LogFiniteJet.Thickening A t (r + 1)) _ q
        (exteriorPower.ιMulti A q v)) =
    DifferentialForms.localizedExteriorMap A (LogFiniteJet.Thickening A t r) _ q
      (exteriorPower.ιMulti A q v)
  rw [DifferentialForms.localizedExteriorMap_ιMulti,
    DifferentialForms.localizedExteriorMap_ιMulti, DifferentialForms.localizedExteriorMap_ιMulti]
  apply congrArg (exteriorPower.ιMulti (LogFiniteJet.Thickening A t r) q)
  funext i
  exact LinearMap.congr_fun (transitionCotangent_comp R A y t r) (v i)

private def moduleTruncate {M : Type*} [AddCommGroup M] [Module A M] (r : ℕ) :
    QuotSMulTop (t ^ (r + 1)) M →ₗ[A] QuotSMulTop (t ^ r) M :=
  (t ^ (r + 1) • (⊤ : Submodule A M)).mapQ
    (t ^ r • (⊤ : Submodule A M)) LinearMap.id (by
      rw [← Submodule.ideal_span_singleton_smul, ← Submodule.ideal_span_singleton_smul,
        ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
      exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ r)))

/-- Truncation of the lower form jets, induced by truncation of the higher function jets. -/
def thickeningTruncate (q r : ℕ) :
    QuotSMulTop (t ^ (r + 1)) (LogForms R (LogFiniteJet.Thickening A t (r + 1))
      (fun i => algebraMap A (LogFiniteJet.Thickening A t (r + 1)) (y i)) q) →ₗ[A]
    QuotSMulTop (t ^ r) (LogForms R (LogFiniteJet.Thickening A t r)
      (fun i => algebraMap A (LogFiniteJet.Thickening A t r) (y i)) q) :=
  (moduleTruncate A t r).comp (QuotSMulTop.map (t ^ (r + 1)) (transitionForms R A y t q r))

@[simp] theorem thickeningTruncate_mk (q r : ℕ)
    (w : LogForms R (LogFiniteJet.Thickening A t (r + 1))
      (fun i => algebraMap A (LogFiniteJet.Thickening A t (r + 1)) (y i)) q) :
    thickeningTruncate R A y t q r (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (transitionForms R A y t q r w) := rfl

/-- Finite exterior comparison commutes with successive truncation. -/
theorem equiv_truncate (q r : ℕ) :
    (thickeningTruncate R A y t q r).comp
      (logFiniteExteriorEquiv R A y t q (r + 1)).toLinearMap =
    (logFiniteExteriorEquiv R A y t q r).toLinearMap.comp
      (truncate R A y t q (Nat.le_succ r)) := by
  apply Submodule.quot_hom_ext
  intro w
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun (transitionForms_comp R A y t q r) w)

section Naturality

variable (B : Type*) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

private instance (priority := low) exteriorIntermediateTower
    (D : Type*) [CommRing D] [Algebra A D] [Algebra B D] [IsScalarTower A B D]
    (M : Type*) [AddCommGroup M] [Module D M] (q : ℕ) :
    IsScalarTower A B (⋀[D]^q M) := by
  apply IsScalarTower.of_algebraMap_smul
  intro a w
  change (algebraMap B D (algebraMap A B a)) • w = (algebraMap A D a) • w
  rw [← IsScalarTower.algebraMap_apply A B D]

attribute [local instance] LogFiniteJet.thickeningAlgebra

private instance thickeningTowerA (r : ℕ) :
    IsScalarTower A (LogFiniteJet.Thickening A t r)
      (LogFiniteJet.Thickening B (algebraMap A B t) r) := by
  apply IsScalarTower.of_algebraMap_eq'
  ext a
  rfl

private instance thickeningTowerR (r : ℕ) :
    IsScalarTower R (LogFiniteJet.Thickening A t r)
      (LogFiniteJet.Thickening B (algebraMap A B t) r) := by
  apply IsScalarTower.of_algebraMap_eq'
  ext a
  change algebraMap R _ a =
    Ideal.Quotient.mk _ (algebraMap A B (algebraMap R A a))
  rw [← IsScalarTower.algebraMap_apply R A B a]
  rfl

/-- Restriction on finite logarithmic form jets along an algebra map. -/
def restrictionJet (q r : ℕ) :
    QuotSMulTop (t ^ r) (LogForms R A y q) →ₗ[A]
      QuotSMulTop ((algebraMap A B t) ^ r)
        (LogForms R B (fun i => algebraMap A B (y i)) q) :=
  LogFiniteJet.jetMap A B _ _ (map_pow _ _ _)
    (DifferentialForms.localizedExteriorMap A B (LogCotangent.restrictionLinear R A y B) q)

/-- Restriction of exterior forms between the higher function quotients. -/
def thickeningRestriction (q r : ℕ) :
    LogForms R (LogFiniteJet.Thickening A t r)
      (fun i => algebraMap A (LogFiniteJet.Thickening A t r) (y i)) q →ₗ[A]
    LogForms R (LogFiniteJet.Thickening B (algebraMap A B t) r)
      (fun i => algebraMap B (LogFiniteJet.Thickening B (algebraMap A B t) r)
        (algebraMap A B (y i))) q :=
  (DifferentialForms.localizedExteriorMap (LogFiniteJet.Thickening A t r)
    (LogFiniteJet.Thickening B (algebraMap A B t) r)
    (LogCotangent.restrictionLinear R (LogFiniteJet.Thickening A t r)
      (fun i => algebraMap A (LogFiniteJet.Thickening A t r) (y i))
      (LogFiniteJet.Thickening B (algebraMap A B t) r)) q).restrictScalars A

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
-- The two boundary presentations agree after unfolding the quotient algebra maps.
/-- The restriction square commutes before the scalar quotients. -/
theorem thickeningRestriction_comp (q r : ℕ) :
    (thickeningRestriction R A y t B q r).comp
      (DifferentialForms.localizedExteriorMap A (LogFiniteJet.Thickening A t r)
        (LogCotangent.restrictionLinear R A y (LogFiniteJet.Thickening A t r)) q) =
    ((DifferentialForms.localizedExteriorMap B (LogFiniteJet.Thickening B (algebraMap A B t) r)
      (LogCotangent.restrictionLinear R B (fun i => algebraMap A B (y i))
        (LogFiniteJet.Thickening B (algebraMap A B t) r)) q).restrictScalars A).comp
      (DifferentialForms.localizedExteriorMap A B (LogCotangent.restrictionLinear R A y B) q) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change DifferentialForms.localizedExteriorMap (LogFiniteJet.Thickening A t r)
    (LogFiniteJet.Thickening B (algebraMap A B t) r) _ q
      (DifferentialForms.localizedExteriorMap A (LogFiniteJet.Thickening A t r) _ q
        (exteriorPower.ιMulti A q v)) =
    DifferentialForms.localizedExteriorMap B (LogFiniteJet.Thickening B (algebraMap A B t) r) _ q
      (DifferentialForms.localizedExteriorMap A B _ q (exteriorPower.ιMulti A q v))
  rw [DifferentialForms.localizedExteriorMap_ιMulti, DifferentialForms.localizedExteriorMap_ιMulti,
    DifferentialForms.localizedExteriorMap_ιMulti, DifferentialForms.localizedExteriorMap_ιMulti]
  apply congrArg (exteriorPower.ιMulti (LogFiniteJet.Thickening B (algebraMap A B t) r) q)
  funext i
  exact LinearMap.congr_fun (LogFiniteJet.thickeningRestriction_comp R A y B t r) (v i)

/-- Restriction of the lower form jets on the higher function quotients. -/
def thickeningRestrictionJet (q r : ℕ) :
    QuotSMulTop (t ^ r) (LogForms R (LogFiniteJet.Thickening A t r)
      (fun i => algebraMap A (LogFiniteJet.Thickening A t r) (y i)) q) →ₗ[A]
    QuotSMulTop ((algebraMap A B t) ^ r)
      (LogForms R (LogFiniteJet.Thickening B (algebraMap A B t) r)
        (fun i => algebraMap B (LogFiniteJet.Thickening B (algebraMap A B t) r)
          (algebraMap A B (y i))) q) :=
  LogFiniteJet.jetMap A B _ _ (map_pow _ _ _) (thickeningRestriction R A y t B q r)

/-- Finite exterior comparison commutes with restriction along algebra maps. -/
theorem equiv_naturality (q r : ℕ) :
    ((logFiniteExteriorEquiv R B (fun i => algebraMap A B (y i))
      (algebraMap A B t) q r).toLinearMap.restrictScalars A).comp
      (restrictionJet R A y t B q r) =
    (thickeningRestrictionJet R A y t B q r).comp
      (logFiniteExteriorEquiv R A y t q r).toLinearMap := by
  apply Submodule.quot_hom_ext
  intro w
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  exact congrArg Submodule.Quotient.mk
    (LinearMap.congr_fun (thickeningRestriction_comp R A y t B q r) w).symm

end Naturality

end LogFiniteExterior

end Projective.CommonResidue
