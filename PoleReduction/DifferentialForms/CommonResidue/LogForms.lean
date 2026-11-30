import PoleReduction.DifferentialForms.CommonResidue.LogCotangent
import PoleReduction.DifferentialForms.ExteriorBaseChange

/-! # Restriction of logarithmic forms

Restriction sends ordinary differentials and logarithmic symbols to their
images. The target wedge uses the target ring as scalars; restricting that
alternating map to the source ring gives the map on exterior powers.
-/

noncomputable section

namespace Projective.CommonResidue

variable (R U : Type*) [CommRing R] [CommRing U] [Algebra R U]
variable {I : Type*} (u : I → U)

/-- A generator is an ordinary differential or a logarithmic boundary symbol. -/
def logDifferentialGenerator : Sum U I → LogCotangent R U u
  | .inl a => LogCotangent.d R U u a
  | .inr i => LogCotangent.dlog R U u i

/-- A scalar multiple of a wedge of ordinary and logarithmic differentials. -/
def weightedLogWedge (q : ℕ) (a : U) (v : Fin q → Sum U I) : LogForms R U u q :=
  a • exteriorPower.ιMulti U q (logDifferentialGenerator R U u ∘ v)

/-- Transport of forms when the boundary equations agree. -/
def logFormsBoundaryEquiv {u' : I → U} (h : u = u') (q : ℕ) :
    LogForms R U u q ≃ₗ[U] LogForms R U u' q :=
  exteriorEquiv U (LogCotangent.boundaryEquiv R U u h) q

@[simp] theorem logFormsBoundaryEquiv_ιMulti {u' : I → U} (h : u = u')
    (q : ℕ) (v : Fin q → LogCotangent R U u) :
    logFormsBoundaryEquiv R U u h q (exteriorPower.ιMulti U q v) =
      exteriorPower.ιMulti U q (fun i => LogCotangent.boundaryEquiv R U u h (v i)) :=
  exteriorPower.map_apply_ιMulti _ _

variable (V : Type*) [CommRing V] [Algebra R V] [Algebra U V] [IsScalarTower R U V]

/-- The target wedge, viewed as alternating over the source ring. -/
def logTargetWedge (q : ℕ) :
    LogCotangent R V (fun i => algebraMap U V (u i)) [⋀^Fin q]→ₗ[U]
      LogForms R V (fun i => algebraMap U V (u i)) q where
  toMultilinearMap := (exteriorPower.ιMulti V q).toMultilinearMap.restrictScalars U
  map_eq_zero_of_eq' := (exteriorPower.ιMulti V q).map_eq_zero_of_eq

/-- Restriction of logarithmic forms along an algebra map. -/
def logFormMap (q : ℕ) : LogForms R U u q →ₗ[U]
    LogForms R V (fun i => algebraMap U V (u i)) q :=
  exteriorPower.alternatingMapLinearEquiv
    ((logTargetWedge R U u V q).compLinearMap (LogCotangent.restrictionLinear R U u V))

/-- Change the scalar ring of the target exterior power from `U` to `V`. -/
def logExteriorScalarMap (q : ℕ) :
    (⋀[U]^q (LogCotangent R V (fun i => algebraMap U V (u i)))) →ₗ[U]
      LogForms R V (fun i => algebraMap U V (u i)) q :=
  exteriorPower.alternatingMapLinearEquiv (logTargetWedge R U u V q)

@[simp] theorem logFormMap_ιMulti (q : ℕ) (v : Fin q → LogCotangent R U u) :
    logFormMap R U u V q (exteriorPower.ιMulti U q v) =
      exteriorPower.ιMulti V q (fun i => LogCotangent.restrictionLinear R U u V (v i)) := by
  rw [logFormMap, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- Restriction is the ordinary exterior map followed by the change of scalar ring. -/
theorem logFormMap_eq_scalarMap_comp (q : ℕ) :
    logFormMap R U u V q = (logExteriorScalarMap R U u V q).comp
      (exteriorPower.map q (LogCotangent.restrictionLinear R U u V)) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    exteriorPower.map_apply_ιMulti, logFormMap_ιMulti, logExteriorScalarMap,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

@[simp] theorem restrictionLinear_logDifferentialGenerator (v : Sum U I) :
    LogCotangent.restrictionLinear R U u V (logDifferentialGenerator R U u v) =
      logDifferentialGenerator R V (fun i => algebraMap U V (u i)) (v.map (algebraMap U V) id) := by
  cases v with
  | inl a => exact LogCotangent.restrictionLinear_d R U u V a
  | inr i => exact LogCotangent.restrictionLinear_dlog R U u V i

@[simp] theorem logFormMap_weightedLogWedge (q : ℕ) (a : U) (v : Fin q → Sum U I) :
    logFormMap R U u V q (weightedLogWedge R U u q a v) =
      weightedLogWedge R V (fun i => algebraMap U V (u i)) q (algebraMap U V a)
        (fun i => (v i).map (algebraMap U V) id) := by
  simp only [weightedLogWedge, map_smul, logFormMap_ιMulti, Function.comp_apply,
    restrictionLinear_logDifferentialGenerator, algebraMap_smul]
  rfl

@[simp] theorem logFormMap_self (q : ℕ) : logFormMap R U u U q = LinearMap.id := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply, logFormMap_ιMulti,
    LogCotangent.restrictionLinear_self, LinearMap.id_apply]

variable (W : Type*) [CommRing W] [Algebra R W] [Algebra U W] [Algebra V W]
  [IsScalarTower R U W] [IsScalarTower R V W] [IsScalarTower U V W]

/-- Restriction is compatible with composition, after identifying the boundary equations. -/
theorem logFormMap_comp (q : ℕ) :
    (LinearMap.restrictScalars U (logFormsBoundaryEquiv R W
      (fun i => algebraMap V W (algebraMap U V (u i)))
      (funext fun i => (IsScalarTower.algebraMap_apply U V W (u i)).symm) q).toLinearMap).comp
      (((logFormMap R V (fun i => algebraMap U V (u i)) W q).restrictScalars U).comp
        (logFormMap R U u V q)) = logFormMap R U u W q := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, logFormMap_ιMulti, LinearEquiv.coe_coe,
    logFormsBoundaryEquiv_ιMulti]
  congr 1
  funext i
  exact LinearMap.congr_fun (LogCotangent.restrictionLinear_comp R U u V W) (v i)

end Projective.CommonResidue
