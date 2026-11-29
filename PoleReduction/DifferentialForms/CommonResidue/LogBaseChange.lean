import PoleReduction.DifferentialForms.CommonResidue.LogForms
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact

/-! # Localization and scalar extension of logarithmic forms

The logarithmic presentation is a cokernel. Scalar extension commutes
with this cokernel and with exterior powers, so the corresponding
comparison for ordinary differentials gives the logarithmic comparison.
-/

noncomputable section

open KaehlerDifferential
open scoped TensorProduct

namespace Projective.CommonResidue

variable (R S U V : Type*) [CommRing R] [CommRing S] [CommRing U] [CommRing V]
  [Algebra R S] [Algebra R U] [Algebra R V] [Algebra S V] [Algebra U V]
  [IsScalarTower R S V] [IsScalarTower R U V]
  {I : Type*} (u : I → U)

/-- The cotangent map when both the coefficient ring and the function ring change. -/
def logCotangentScalarMap : LogCotangent R U u →ₗ[U]
    LogCotangent S V (fun i => algebraMap U V (u i)) :=
  LogCotangent.liftLinear
    (((LogCotangent.ofKaehler S V (fun i => algebraMap U V (u i))).restrictScalars U).comp
      (KaehlerDifferential.map R S U V))
    (LogCotangent.dlog S V (fun i => algebraMap U V (u i))) (by
      intro i
      simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        KaehlerDifferential.map_D, algebraMap_smul, LogCotangent.d_apply] using
        LogCotangent.relation S V (fun i => algebraMap U V (u i)) i)

@[simp] theorem logCotangentScalarMap_ofKaehler (w : Ω[U⁄R]) :
    logCotangentScalarMap R S U V u (LogCotangent.ofKaehler R U u w) =
      LogCotangent.ofKaehler S V (fun i => algebraMap U V (u i))
        (KaehlerDifferential.map R S U V w) := by
  simp [logCotangentScalarMap]

@[simp] theorem logCotangentScalarMap_d (a : U) :
    logCotangentScalarMap R S U V u (LogCotangent.d R U u a) =
      LogCotangent.d S V (fun i => algebraMap U V (u i)) (algebraMap U V a) := by
  simp only [LogCotangent.d_apply, logCotangentScalarMap_ofKaehler,
    KaehlerDifferential.map_D]

@[simp] theorem logCotangentScalarMap_dlog (i : I) :
    logCotangentScalarMap R S U V u (LogCotangent.dlog R U u i) =
      LogCotangent.dlog S V (fun i => algebraMap U V (u i)) i := by
  simp [logCotangentScalarMap]

private def relationMap : (I →₀ U) →ₗ[U] (Ω[U⁄R] × (I →₀ U)) :=
  Finsupp.linearCombination U (fun i => (D R U (u i), -Finsupp.single i (u i)))

private theorem relationMap_exact :
    Function.Exact (relationMap R U u) (logRelations R U u).mkQ := by
  rw [LinearMap.exact_iff, Submodule.ker_mkQ, relationMap,
    Finsupp.range_linearCombination, logRelations]

private def scalarPresentationMap : (Ω[U⁄R] × (I →₀ U)) →ₗ[U]
    (Ω[V⁄S] × (I →₀ V)) :=
  (KaehlerDifferential.map R S U V).prodMap
    (Finsupp.mapRange.linearMap (Algebra.linearMap U V))

/-- Scalar extension of the ordinary cotangent map extends the logarithmic presentation. -/
theorem isBaseChange_logCotangent
    (hΩ : IsBaseChange V (KaehlerDifferential.map R S U V)) :
    IsBaseChange V (logCotangentScalarMap R S U V u) := by
  apply IsBaseChange.of_right_exact V
    (Finsupp.mapRange.linearMap (Algebra.linearMap U V))
    (scalarPresentationMap R S U V (I := I)) (logCotangentScalarMap R S U V u)
    (f := relationMap R U u) (g := (logRelations R U u).mkQ)
    (f' := relationMap S V (fun i => algebraMap U V (u i)))
    (g' := (logRelations S V (fun i => algebraMap U V (u i))).mkQ)
  · apply Finsupp.lhom_ext
    intro i a
    simp [relationMap, scalarPresentationMap, Finsupp.mapRange.linearMap_apply,
      Finsupp.smul_single, Algebra.smul_def, Finsupp.mapRange_neg']
  · apply LinearMap.prod_ext
    · ext w
      simp [scalarPresentationMap, LogCotangent.ofKaehler,
        logCotangentScalarMap, LogCotangent.liftLinear]
    · apply Finsupp.lhom_ext
      intro i a
      have hs : ((0 : Ω[U⁄R]), Finsupp.single i a) =
          a • (0, Finsupp.single i (1 : U)) := by
        simp [Prod.smul_mk, Finsupp.smul_single]
      change logCotangentScalarMap R S U V u
          ((logRelations R U u).mkQ (0, Finsupp.single i a)) = _
      rw [hs, map_smul, map_smul]
      simp only [Submodule.mkQ_apply, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
        LinearMap.coe_inr, Function.comp_apply]
      change a • logCotangentScalarMap R S U V u (LogCotangent.dlog R U u i) = _
      rw [logCotangentScalarMap_dlog]
      change (logRelations S V _).mkQ (a • (0, Finsupp.single i (1 : V))) = _
      simp [scalarPresentationMap, Finsupp.mapRange.linearMap_apply,
        Prod.smul_mk, Finsupp.smul_single, Algebra.smul_def]
  · exact IsBaseChange.finsuppPow I (IsBaseChange.linearMap U V)
  · exact IsBaseChange.prodMap _ _ hΩ
      (IsBaseChange.finsuppPow I (IsBaseChange.linearMap U V))
  · exact relationMap_exact R U u
  · exact (logRelations R U u).mkQ_surjective
  · exact relationMap_exact S V (fun i => algebraMap U V (u i))
  · exact (logRelations S V (fun i => algebraMap U V (u i))).mkQ_surjective

/-- The logarithmic cotangent comparison induced by an ordinary base change comparison. -/
def logCotangentEquivOfIsBaseChange
    (hΩ : IsBaseChange V (KaehlerDifferential.map R S U V)) :
    V ⊗[U] LogCotangent R U u ≃ₗ[V]
      LogCotangent S V (fun i => algebraMap U V (u i)) :=
  (isBaseChange_logCotangent R S U V u hΩ).equiv

@[simp] theorem logCotangentEquivOfIsBaseChange_tmul
    (hΩ : IsBaseChange V (KaehlerDifferential.map R S U V))
    (a : V) (w : LogCotangent R U u) :
    logCotangentEquivOfIsBaseChange R S U V u hΩ (a ⊗ₜ[U] w) =
      a • logCotangentScalarMap R S U V u w := rfl

/-- Exterior powers of the logarithmic cotangent comparison. -/
def logFormsEquivOfIsBaseChange
    (hΩ : IsBaseChange V (KaehlerDifferential.map R S U V)) (q : ℕ) :
    V ⊗[U] LogForms R U u q ≃ₗ[V]
      LogForms S V (fun i => algebraMap U V (u i)) q :=
  (ExteriorBaseChange.equiv U V (LogCotangent R U u) q).symm.trans
    (exteriorEquiv V (logCotangentEquivOfIsBaseChange R S U V u hΩ) q)

@[simp] theorem logFormsEquivOfIsBaseChange_tmul_ιMulti
    (hΩ : IsBaseChange V (KaehlerDifferential.map R S U V))
    (q : ℕ) (a : V) (v : Fin q → LogCotangent R U u) :
    logFormsEquivOfIsBaseChange R S U V u hΩ q (a ⊗ₜ[U] exteriorPower.ιMulti U q v) =
      a • exteriorPower.ιMulti V q (fun i => logCotangentScalarMap R S U V u (v i)) := by
  simp only [logFormsEquivOfIsBaseChange, LinearEquiv.trans_apply,
    ExteriorBaseChange.equiv_symm_tmul_ιMulti, map_smul]
  congr 1
  change exteriorPower.map q _ _ = _
  rw [exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  exact (logCotangentEquivOfIsBaseChange_tmul R S U V u hΩ 1 (v i)).trans (one_smul _ _)

@[simp] theorem logCotangentScalarMap_self :
    logCotangentScalarMap R R U V u = LogCotangent.restrictionLinear R U u V := by
  apply LogCotangent.linearMap_ext_d
  · intro a
    rw [logCotangentScalarMap_d, LogCotangent.restrictionLinear_d]
  · intro i
    rw [logCotangentScalarMap_dlog, LogCotangent.restrictionLinear_dlog]

/-- Localization commutes with the logarithmic cotangent presentation. -/
def logLocalizationCotangentEquiv (a : U) [IsLocalization.Away a V] :
    V ⊗[U] LogCotangent R U u ≃ₗ[V]
      LogCotangent R V (fun i => algebraMap U V (u i)) := by
  letI : Algebra.FormallyEtale U V :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := V) (.powers a)
  exact logCotangentEquivOfIsBaseChange R R U V u
    (KaehlerDifferential.isBaseChange_of_formallyEtale R U V)

/-- Localization commutes with logarithmic forms in every degree. -/
def logLocalizationEquiv (a : U) [IsLocalization.Away a V] (q : ℕ) :
    V ⊗[U] LogForms R U u q ≃ₗ[V]
      LogForms R V (fun i => algebraMap U V (u i)) q := by
  letI : Algebra.FormallyEtale U V :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := V) (.powers a)
  exact logFormsEquivOfIsBaseChange R R U V u
    (KaehlerDifferential.isBaseChange_of_formallyEtale R U V) q

@[simp] theorem logLocalizationEquiv_tmul (a : U) [IsLocalization.Away a V]
    (q : ℕ) (c : V) (w : LogForms R U u q) :
    logLocalizationEquiv R U V u a q (c ⊗ₜ[U] w) = c • logFormMap R U u V q w := by
  have h : ((logLocalizationEquiv R U V u a q).toLinearMap.restrictScalars U).comp
      (TensorProduct.mk U V (LogForms R U u q) 1) = logFormMap R U u V q := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, TensorProduct.mk_apply, logLocalizationEquiv,
      LinearEquiv.coe_coe,
      logFormsEquivOfIsBaseChange_tmul_ιMulti, logCotangentScalarMap_self, one_smul,
      logFormMap_ιMulti]
  have hc : c ⊗ₜ[U] w = c • ((1 : V) ⊗ₜ[U] w) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hc, map_smul]
  exact congrArg (c • ·) (LinearMap.congr_fun h w)

variable [Algebra.IsPushout R S U V]

private theorem ordinary_isBaseChange : IsBaseChange V (KaehlerDifferential.map R S U V) := by
  apply IsBaseChange.of_equiv (KaehlerDifferential.tensorKaehlerEquiv R S U V)
  have h : ((KaehlerDifferential.tensorKaehlerEquiv R S U V).toLinearMap.restrictScalars U).comp
      (TensorProduct.mk U V Ω[U⁄R] 1) = KaehlerDifferential.map R S U V := by
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    simp
  exact LinearMap.congr_fun h

/-- Extension of the coefficient ring commutes with the logarithmic cotangent presentation. -/
def logBaseChangeCotangentEquiv :
    V ⊗[U] LogCotangent R U u ≃ₗ[V]
      LogCotangent S V (fun i => algebraMap U V (u i)) :=
  logCotangentEquivOfIsBaseChange R S U V u (ordinary_isBaseChange R S U V)

/-- Extension of the coefficient ring commutes with logarithmic forms in every degree. -/
def logBaseChangeEquiv (q : ℕ) : V ⊗[U] LogForms R U u q ≃ₗ[V]
    LogForms S V (fun i => algebraMap U V (u i)) q :=
  logFormsEquivOfIsBaseChange R S U V u (ordinary_isBaseChange R S U V) q

@[simp] theorem logBaseChangeEquiv_tmul_ιMulti
    (q : ℕ) (a : V) (v : Fin q → LogCotangent R U u) :
    logBaseChangeEquiv R S U V u q (a ⊗ₜ[U] exteriorPower.ιMulti U q v) =
      a • exteriorPower.ιMulti V q (fun i => logCotangentScalarMap R S U V u (v i)) :=
  logFormsEquivOfIsBaseChange_tmul_ιMulti R S U V u _ q a v

end Projective.CommonResidue
