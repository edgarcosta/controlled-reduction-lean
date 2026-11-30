import PoleReduction.DifferentialForms.CommonResidue.LogarithmicStage
import PoleReduction.DifferentialForms.CommonResidue.LogResidueOne
import PoleReduction.DifferentialForms.ExteriorRankOneSplitting
import PoleReduction.DifferentialForms.LocalizedExteriorPower

/-! # The logarithmic stage is the image of the enlarged boundary

Adjoining `t` to the boundary adds the generator `dlog t`. In the normal
localization it maps to `dt/t`. The rank-one exterior splitting identifies
its image in every degree with the geometric logarithmic stage.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Projective.CommonResidue

variable (R P A : Type*) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P) (t : P) [IsLocalization.Away t A]

private def boundaryPresentation : LogCotangent R P y × P →ₗ[P]
    LogCotangent R P (LogResidueOne.boundary P y t) :=
  (LogResidueOne.inclusion R P y t).coprod
    (LinearMap.toSpanSingleton P _ (LogCotangent.dlog R P (LogResidueOne.boundary P y t) none))

private theorem boundaryPresentation_surjective :
    Function.Surjective (boundaryPresentation R P y t) := by
  apply LinearMap.range_eq_top.mp
  let S := LinearMap.range (boundaryPresentation R P y t)
  have h : S.mkQ = 0 := by
    apply LogCotangent.linearMap_ext_d
    · intro a
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        ⟨(LogCotangent.d R P y a, 0), by
          simp only [boundaryPresentation, LinearMap.coprod_apply, map_zero,
          add_zero, LogResidueOne.inclusion_d]⟩
    · intro i
      cases i with
      | none =>
          apply (Submodule.Quotient.mk_eq_zero _).mpr
          exact ⟨(0, 1), by simp [boundaryPresentation]⟩
      | some i =>
          apply (Submodule.Quotient.mk_eq_zero _).mpr
          exact ⟨(LogCotangent.dlog R P y i, 0), by simp [boundaryPresentation]⟩
  apply top_unique
  intro w _
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun h w)

/-- Restriction of the enlarged cotangent presentation, sending the new symbol to `dt/t`. -/
def boundaryRestriction : LogCotangent R P (LogResidueOne.boundary P y t) →ₗ[P]
    LogCotangent R A (fun i => algebraMap P A (y i)) :=
  LogCotangent.lift
    ((LogCotangent.restrictionLinear R P y A).compDer (LogCotangent.d R P y))
    (fun i => i.elim
      (IsLocalization.Away.invSelf (S := A) t •
        LogCotangent.restrictionLinear R P y A (LogCotangent.d R P y t))
      (fun j => LogCotangent.restrictionLinear R P y A (LogCotangent.dlog R P y j))) (by
        intro i
        cases i with
        | none =>
          change t • (IsLocalization.Away.invSelf (S := A) t •
            LogCotangent.restrictionLinear R P y A (LogCotangent.d R P y t)) = _
          rw [← algebraMap_smul A t, smul_smul, IsLocalization.Away.mul_invSelf, one_smul]
          rfl
        | some i =>
          change y i • LogCotangent.restrictionLinear R P y A (LogCotangent.dlog R P y i) = _
          rw [← map_smul, LogCotangent.relation]
          rfl)

@[simp] theorem boundaryRestriction_d (a : P) :
    boundaryRestriction R P A y t (LogCotangent.d R P (LogResidueOne.boundary P y t) a) =
      LogCotangent.restrictionLinear R P y A (LogCotangent.d R P y a) :=
  LogCotangent.lift_d _ _ _ _

@[simp] theorem boundaryRestriction_dlog_none :
    boundaryRestriction R P A y t (LogCotangent.dlog R P (LogResidueOne.boundary P y t) none) =
      IsLocalization.Away.invSelf (S := A) t •
        LogCotangent.restrictionLinear R P y A (LogCotangent.d R P y t) :=
  LogCotangent.lift_dlog _ _ _ _

@[simp] theorem boundaryRestriction_dlog_some (i : I) :
    boundaryRestriction R P A y t (LogCotangent.dlog R P (LogResidueOne.boundary P y t) (some i)) =
      LogCotangent.restrictionLinear R P y A (LogCotangent.dlog R P y i) :=
  LogCotangent.lift_dlog _ _ _ _

private theorem boundaryRestriction_inclusion :
    (boundaryRestriction R P A y t).comp (LogResidueOne.inclusion R P y t) =
      LogCotangent.restrictionLinear R P y A := by
  apply LogCotangent.linearMap_ext_d
  · intro a
    simp only [LinearMap.comp_apply, LogResidueOne.inclusion_d, boundaryRestriction_d]
  · intro i
    simp only [LinearMap.comp_apply, LogResidueOne.inclusion_dlog, boundaryRestriction_dlog_some]

/-- Restriction of all exterior degrees of the boundary `none = t`, `some i = y i`. -/
def boundaryFormMap (q : ℕ) : LogForms R P (LogResidueOne.boundary P y t) q →ₗ[P]
    LogForms R A (fun i => algebraMap P A (y i)) q :=
  DifferentialForms.localizedExteriorMap P A (boundaryRestriction R P A y t) q

@[simp] theorem boundaryFormMap_ιMulti (q : ℕ)
    (v : Fin q → LogCotangent R P (LogResidueOne.boundary P y t)) :
    boundaryFormMap R P A y t q (exteriorPower.ιMulti P q v) =
      exteriorPower.ιMulti A q (fun i => boundaryRestriction R P A y t (v i)) :=
  DifferentialForms.localizedExteriorMap_ιMulti _ _ _ _ _

private theorem boundaryFormMap_presentation (q : ℕ) :
    (boundaryFormMap R P A y t (q + 1)).comp
      (exteriorPower.map (q + 1) (boundaryPresentation R P y t)) =
      ((reg R P A y (q + 1)).coprod (logWedge R P A y t q)).comp
        (ExteriorRankOne.equiv P (LogCotangent R P y) q).toLinearMap := by
  apply ExteriorRankOne.linearMap_ext_tangential_normal
  · intro v
    change boundaryFormMap R P A y t (q + 1)
      (exteriorPower.map (q + 1) (boundaryPresentation R P y t)
        (exteriorPower.ιMulti P (q + 1) (fun i => (v i, 0)))) =
      ((reg R P A y (q + 1)).coprod (logWedge R P A y t q))
        (ExteriorRankOne.equiv P (LogCotangent R P y) q
          (exteriorPower.ιMulti P (q + 1) (fun i => (v i, 0))))
    rw [ExteriorRankOne.equiv_tangential_generator, LinearMap.coprod_apply, map_zero, add_zero,
      exteriorPower.map_apply_ιMulti, boundaryFormMap_ιMulti]
    have he : (fun i => boundaryRestriction R P A y t
        (boundaryPresentation R P y t (v i, 0))) =
        (fun i => LogCotangent.restrictionLinear R P y A (v i)) := by
      funext i
      simp only [boundaryPresentation, LinearMap.coprod_apply, map_zero, add_zero]
      exact LinearMap.congr_fun (boundaryRestriction_inclusion R P A y t) (v i)
    change exteriorPower.ιMulti A (q + 1) _ = _
    simp only [Function.comp_def]
    rw [he]
    exact (logFormMap_ιMulti R P y A (q + 1) v).symm
  · intro v
    let n := ExteriorRankOne.normalVector P (LogCotangent R P y)
    change boundaryFormMap R P A y t (q + 1)
      (exteriorPower.map (q + 1) (boundaryPresentation R P y t)
        (exteriorPower.ιMulti P (q + 1) (Fin.cons n (fun i => (v i, 0))))) =
      ((reg R P A y (q + 1)).coprod (logWedge R P A y t q))
        (ExteriorRankOne.equiv P (LogCotangent R P y) q
          (exteriorPower.ιMulti P (q + 1) (Fin.cons n (fun i => (v i, 0)))))
    rw [ExteriorRankOne.equiv_normal_generator, LinearMap.coprod_apply, map_zero, zero_add,
      exteriorPower.map_apply_ιMulti, boundaryFormMap_ιMulti]
    have he : (fun i : Fin (q + 1) => boundaryRestriction R P A y t
        (boundaryPresentation R P y t
          ((Fin.cons n (fun i => (v i, 0)) : Fin (q + 1) → LogCotangent R P y × P) i))) =
        Fin.cons (IsLocalization.Away.invSelf (S := A) t •
          LogCotangent.restrictionLinear R P y A (LogCotangent.d R P y t))
          (fun i => LogCotangent.restrictionLinear R P y A (v i)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [boundaryPresentation, n, ExteriorRankOne.normalVector]
      · simp only [Fin.cons_succ, boundaryPresentation, LinearMap.coprod_apply, map_zero, add_zero]
        exact LinearMap.congr_fun (boundaryRestriction_inclusion R P A y t) (v j)
    change exteriorPower.ιMulti A (q + 1) _ = _
    simp only [Function.comp_def]
    rw [he, ← logWedgeLeft_ιMulti, map_smul, LinearMap.smul_apply]
    change _ = IsLocalization.Away.invSelf (S := A) t ^ 1 •
      logFormMap R P y A (q + 1)
        (logWedgeLeft R P y q (LogCotangent.d R P y t) (exteriorPower.ιMulti P q v))
    rw [logWedgeLeft_ιMulti (R := R) (A := P), logFormMap_ιMulti, pow_one,
      logWedgeLeft_ιMulti]
    congr 2
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- The enlarged logarithmic boundary has exactly the geometric positive-degree image. -/
theorem range_boundaryFormMap (q : ℕ) :
    LinearMap.range (boundaryFormMap R P A y t (q + 1)) = L R P A y t (q + 1) := by
  have hs := exteriorPower.map_surjective (n := q + 1) (boundaryPresentation_surjective R P y t)
  rw [← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hs),
    boundaryFormMap_presentation, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (ExteriorRankOne.equiv P (LogCotangent R P y) q).surjective),
    LinearMap.range_coprod]
  rfl

/-- The enlarged-boundary image agrees with the geometric stage also in degree zero. -/
theorem range_boundaryFormMap_all (q : ℕ) :
    LinearMap.range (boundaryFormMap R P A y t q) = L R P A y t q := by
  cases q with
  | succ q => exact range_boundaryFormMap R P A y t q
  | zero =>
    let e := (exteriorPower.zeroEquiv P (LogCotangent R P (LogResidueOne.boundary P y t))).trans
      (exteriorPower.zeroEquiv P (LogCotangent R P y)).symm
    have he : boundaryFormMap R P A y t 0 = (reg R P A y 0).comp e.toLinearMap := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      rw [LinearMap.compAlternatingMap_apply, boundaryFormMap_ιMulti]
      change _ = reg R P A y 0 ((exteriorPower.zeroEquiv P (LogCotangent R P y)).symm
        ((exteriorPower.zeroEquiv P (LogCotangent R P (LogResidueOne.boundary P y t)))
          (exteriorPower.ιMulti P 0 v)))
      rw [exteriorPower.zeroEquiv_ιMulti]
      have hz : (exteriorPower.zeroEquiv P (LogCotangent R P y)).symm 1 =
          exteriorPower.ιMulti P 0 (fun i => Fin.elim0 i) := by
        apply (exteriorPower.zeroEquiv P _).injective
        simp
      rw [hz, reg, logFormMap_ιMulti]
      congr 1
      exact funext (fun i => Fin.elim0 i)
    rw [he, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective)]
    change _ = LinearMap.range (divide R P A y t 0 0)
    congr 1
    ext w
    simp [divide]

end Projective.CommonResidue
