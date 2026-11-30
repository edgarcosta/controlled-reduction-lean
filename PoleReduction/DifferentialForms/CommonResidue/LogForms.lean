import PoleReduction.DifferentialForms.CommonResidue.LogCotangent
import PoleReduction.DifferentialForms.ExteriorBaseChange
import PoleReduction.DifferentialForms.LocalizedExteriorPower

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

theorem logDifferentialGenerator_span :
    Submodule.span U (Set.range (logDifferentialGenerator R U u)) = ⊤ := by
  let S := Submodule.span U (Set.range (logDifferentialGenerator R U u))
  have h : S.mkQ = 0 := by
    apply LogCotangent.linearMap_ext_d
    · intro a
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
    · intro i
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨Sum.inr i, rfl⟩)
  apply top_unique
  intro w _
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun h w)

/-- Weighted mixed wedges suffice for additive induction, in every degree. -/
theorem logForms_induction (q : ℕ) {p : LogForms R U u q → Prop}
    (hz : p 0) (ha : ∀ w z, p w → p z → p (w + z))
    (hv : ∀ a v, p (weightedLogWedge R U u q a v)) (w : LogForms R U u q) : p w := by
  have hs := exteriorPower.ιMulti_span_of_span U q (LogCotangent R U u)
    (logDifferentialGenerator_span R U u)
  have hw : w ∈ Submodule.span U (exteriorPower.ιMulti U q ''
      {v | Set.range v ⊆ Set.range (logDifferentialGenerator R U u)}) := by
    rw [hs]
    trivial
  have hp : ∀ a : U, p (a • w) := by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv', rfl⟩ := hx
      choose z hz' using fun i => hv' ⟨i, rfl⟩
      intro a
      simpa only [weightedLogWedge, Function.comp_def, hz'] using hv a z
    | zero => intro a; simpa using hz
    | add x z _ _ hx hz' => intro a; simpa only [smul_add] using ha _ _ (hx a) (hz' a)
    | smul b x _ hx => intro a; simpa only [smul_smul] using hx (a * b)
  simpa using hp 1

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

/-- Restriction of logarithmic forms along an algebra map. -/
def logFormMap (q : ℕ) : LogForms R U u q →ₗ[U]
    LogForms R V (fun i => algebraMap U V (u i)) q :=
  DifferentialForms.localizedExteriorMap U V (LogCotangent.restrictionLinear R U u V) q

@[simp] theorem logFormMap_ιMulti (q : ℕ) (v : Fin q → LogCotangent R U u) :
    logFormMap R U u V q (exteriorPower.ιMulti U q v) =
      exteriorPower.ιMulti V q (fun i => LogCotangent.restrictionLinear R U u V (v i)) :=
  DifferentialForms.localizedExteriorMap_ιMulti U V _ q v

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

end Projective.CommonResidue
