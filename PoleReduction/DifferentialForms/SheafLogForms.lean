import PoleReduction.DifferentialForms.SheafLogBoundary
import PoleReduction.DifferentialForms.SheafExteriorOperations
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.SetTheory.Cardinal.NatCard
import PoleReduction.DifferentialForms.CommonResidue.LogCotangent
import PoleReduction.DifferentialForms.CommonResidue.LogBasis
import PoleReduction.DifferentialForms.CommonResidue.LogBaseChange
import PoleReduction.DifferentialForms.SheafFormsAffine.Cotangent
import PoleReduction.DifferentialForms.SheafFormsPullback

/-!
# Logarithmic forms for labelled Cartier ideals

Local regular generators supply logarithmic symbols.
The unit-change relation identifies symbols on overlapping frames before sheafification.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Projective.GeometricCohomology

universe v w

variable {R : Type} [CommRing R] {X : Scheme}
  (pX : Quiver.Hom X (Spec (CommRingCat.of R))) (B : LabelledCartierBoundary.{0, v} X)

/-- A Cartier frame on an affine neighbourhood of an open subset. -/
structure LogFrame (U : X.Opens) where
  label : Fin (Nat.card B.J)
  domain : X.affineOpens
  equation : X.presheaf.obj (op domain.1)
  ideal : (B.component ((Finite.equivFin B.J).symm label)).val.ideal domain =
    Ideal.span {equation}
  regular : Function.Injective (fun a => equation * a)
  contains : U <= domain.1

namespace LogFrame

variable {B}

/-- The equation restricted to the open on which the symbol is used. -/
def value {U : X.Opens} (f : LogFrame B U) : X.presheaf.obj (op U) :=
  X.presheaf.map (homOfLE f.contains).op f.equation

/-- A frame remains available after restricting the open subset. -/
def restrict {U V : X.Opens} (h : V <= U) (f : LogFrame B U) : LogFrame B V :=
  { f with contains := h.trans f.contains }

@[simp]
theorem value_restrict {U V : X.Opens} (h : V <= U) (f : LogFrame B U) :
    (f.restrict h).value = X.presheaf.map (homOfLE h).op f.value := by
  simp only [value, restrict, <- CommRingCat.comp_apply, <- Functor.map_comp]
  rfl

end LogFrame

private def logGenerators : X.Opensᵒᵖ ⥤ Type where
  obj U := Sum (X.presheaf.obj U) (LogFrame B U.unop)
  map i := ↾(Sum.map (X.presheaf.map i) (LogFrame.restrict (B := B) (leOfHom i.unop)))
  map_id U := by
    ext z
    cases z <;> simp [LogFrame.restrict]
  map_comp i j := by
    ext z
    cases z <;> simp [LogFrame.restrict, Functor.map_comp]

private abbrev logFree : X.PresheafOfModules := PresheafOfModules.freeObj (logGenerators B)

local instance (U : X.Opensᵒᵖ) : Module (X.presheaf.obj U) ((logFree B).obj U) :=
  ((logFree B).obj U).isModule

private def rawOrdinary (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) : (logFree B).obj U :=
  ModuleCat.freeMk (Sum.inl a)

private def rawLog (U : X.Opensᵒᵖ) (f : LogFrame B U.unop) : (logFree B).obj U :=
  ModuleCat.freeMk (Sum.inr f)

private inductive LogRelation (U : X.Opensᵒᵖ) : Type
  | add (a b : X.presheaf.obj U)
  | mul (a b : X.presheaf.obj U)
  | base (r : R)
  | boundary (f : LogFrame B U.unop)
  | unitChange (f g : LogFrame B U.unop) (label : f.label = g.label)
      (u : (X.presheaf.obj U)ˣ) (equation : f.value = (u : X.presheaf.obj U) * g.value)

private def relationValue (U : X.Opensᵒᵖ) : LogRelation (R := R) B U -> (logFree B).obj U
  | .add a b => rawOrdinary B U (a + b) - rawOrdinary B U a - rawOrdinary B U b
  | .mul a b => rawOrdinary B U (a * b) - a • rawOrdinary B U b - b • rawOrdinary B U a
  | .base r => rawOrdinary B U ((baseScalars pX).app U r)
  | .boundary f => f.value • rawLog B U f - rawOrdinary B U f.value
  | .unitChange f g _ u _ => rawLog B U f - rawLog B U g -
      ((u⁻¹ : (X.presheaf.obj U)ˣ) : X.presheaf.obj U) • rawOrdinary B U u

private def relationRestrict {U V : X.Opensᵒᵖ} (i : U ⟶ V) :
    LogRelation (R := R) B U -> LogRelation (R := R) B V
  | .add a b => .add (X.presheaf.map i a) (X.presheaf.map i b)
  | .mul a b => .mul (X.presheaf.map i a) (X.presheaf.map i b)
  | .base r => .base r
  | .boundary f => .boundary (f.restrict (leOfHom i.unop))
  | .unitChange f g h u e => .unitChange (f.restrict (leOfHom i.unop))
      (g.restrict (leOfHom i.unop)) h (Units.map (X.presheaf.map i).hom u) (by
        rw [LogFrame.value_restrict, LogFrame.value_restrict]
        have hi : (homOfLE (leOfHom i.unop)).op = i := Subsingleton.elim _ _
        rw [hi]
        exact (congrArg (X.presheaf.map i) e).trans (map_mul _ _ _))

private def logRelations : X.Opensᵒᵖ ⥤ Type where
  obj := LogRelation (R := R) B
  map i := ↾(relationRestrict (R := R) B i)
  map_id U := by
    ext z
    cases z <;> simp [relationRestrict, LogFrame.restrict]
  map_comp i j := by
    ext z
    cases z <;>
      simp only [TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk,
        comp_apply, relationRestrict, LogFrame.restrict, Functor.map_comp]
    all_goals rfl

private theorem logFree_map_ordinary {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (a : X.presheaf.obj U) :
    (logFree B).map i (rawOrdinary B U a) = rawOrdinary B V (X.presheaf.map i a) := by
  exact ModuleCat.freeDesc_apply (R := (X.presheaf.obj U)) _ _

private theorem logFree_map_log {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (f : LogFrame B U.unop) :
    (logFree B).map i (rawLog B U f) = rawLog B V (f.restrict (leOfHom i.unop)) := by
  exact ModuleCat.freeDesc_apply (R := (X.presheaf.obj U)) _ _

private theorem logFree_map_smul {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (a : X.presheaf.obj U) (m : (logFree B).obj U) :
    (logFree B).map i (a • m) = X.presheaf.map i a • (logFree B).map i m :=
  (logFree B).map_smul i a m

private theorem relationValue_natural {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (z : LogRelation (R := R) B U) :
    (logFree B).map i (relationValue pX B U z) =
      relationValue pX B V (relationRestrict B i z) := by
  have hi : (homOfLE (leOfHom i.unop)).op = i := Subsingleton.elim _ _
  cases z <;>
    simp only [relationValue, relationRestrict, map_sub, logFree_map_smul,
      logFree_map_ordinary, logFree_map_log, map_add, map_mul, LogFrame.value_restrict,
      Units.coe_map, Units.coe_map_inv, hi]
  all_goals first
    | rfl
    | exact congrArg (rawOrdinary B V)
        (congrArg (fun f : CommRingCat.of R ⟶ X.presheaf.obj V => f _)
          ((baseScalars pX).naturality i)).symm

private def logRelationMap :
    PresheafOfModules.freeObj (logRelations (R := R) B) ⟶ logFree B :=
  PresheafOfModules.freeObjDesc
    { app := fun U => ↾(relationValue pX B U)
      naturality := fun {U V} i => by
        ext z
        exact (relationValue_natural pX B i z).symm }

/-- The sheaf representing the Cartier-frame generators and relations in degree one. -/
def logCotangentSheaf : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (cokernel (logRelationMap pX B))

/-- Logarithmic forms are exterior powers of the constructed cotangent sheaf. -/
def omegaLog (q : Nat) : X.Modules := sheafExterior (logCotangentSheaf pX B) q

private local instance logCotangentSectionModule (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

/-- A relative derivation with compatible values on local Cartier frames. -/
@[ext]
structure LogDerivation (M : X.Modules) where
  ordinary : PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf) M.val (baseScalars pX)
  logValue (U : X.Opensᵒᵖ) (f : LogFrame B U.unop) : M.val.obj U
  natural {U V : X.Opensᵒᵖ} (i : U ⟶ V) (f : LogFrame B U.unop) :
    M.val.map i (logValue U f) = logValue V (f.restrict (leOfHom i.unop))
  boundary (U : X.Opensᵒᵖ) (f : LogFrame B U.unop) :
    f.value • logValue U f = ordinary.d f.value
  unitChange (U : X.Opensᵒᵖ) (f g : LogFrame B U.unop) (h : f.label = g.label)
      (u : (X.presheaf.obj U)ˣ) (e : f.value = (u : X.presheaf.obj U) * g.value) :
    logValue U f = logValue U g + (↑u⁻¹ : X.presheaf.obj U) • ordinary.d u

private def logGeneratorMap : logFree B ⟶ (logCotangentSheaf pX B).val :=
  cokernel.π (logRelationMap pX B) ≫
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app _

private theorem logGeneratorMap_relation (U : X.Opensᵒᵖ)
    (z : LogRelation (R := R) B U) :
    (logGeneratorMap pX B).app U (relationValue pX B U z) = 0 := by
  have h : logRelationMap pX B ≫ logGeneratorMap pX B = 0 := by
    simp [logGeneratorMap, <- Category.assoc]
  have hz := congrArg (fun f => (f.app U) (ModuleCat.freeMk z)) h
  change (logGeneratorMap pX B).app U
    ((logRelationMap pX B).app U (ModuleCat.freeMk z)) = 0 at hz
  rw [show (logRelationMap pX B).app U (ModuleCat.freeMk z) = relationValue pX B U z from
    ModuleCat.freeDesc_apply _ _] at hz
  exact hz

/-- The ordinary differential in the logarithmic cotangent sheaf. -/
def logCotangentD (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (logCotangentSheaf pX B).val.obj U :=
  (logGeneratorMap pX B).app U (rawOrdinary B U a)

/-- The logarithmic symbol of an actual local Cartier frame. -/
def logCotangentDlog (U : X.Opensᵒᵖ) (f : LogFrame B U.unop) :
    (logCotangentSheaf pX B).val.obj U :=
  (logGeneratorMap pX B).app U (rawLog B U f)

private theorem logCotangentD_add (U : X.Opensᵒᵖ) (a b : X.presheaf.obj U) :
    logCotangentD pX B U (a + b) = logCotangentD pX B U a + logCotangentD pX B U b := by
  have h := logGeneratorMap_relation pX B U (.add a b)
  simpa only [relationValue, map_sub, map_add, sub_sub, sub_eq_zero, logCotangentD] using h

private theorem logCotangentD_mul (U : X.Opensᵒᵖ) (a b : X.presheaf.obj U) :
    logCotangentD pX B U (a * b) =
      a • logCotangentD pX B U b + b • logCotangentD pX B U a := by
  have h := logGeneratorMap_relation pX B U (.mul a b)
  simpa only [relationValue, map_sub, map_add, map_smul, sub_sub, sub_eq_zero,
      logCotangentD, logCotangentDlog, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using h

private theorem logCotangentD_base (U : X.Opensᵒᵖ) (r : R) :
    logCotangentD pX B U ((baseScalars pX).app U r) = 0 :=
  logGeneratorMap_relation pX B U (.base r)

private theorem logCotangentD_natural {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (a : X.presheaf.obj U) :
    (logCotangentSheaf pX B).val.map i (logCotangentD pX B U a) =
      logCotangentD pX B V (X.presheaf.map i a) := by
  exact (PresheafOfModules.naturality_apply (logGeneratorMap pX B) i
    (rawOrdinary B U a)).symm.trans
      (congrArg ((logGeneratorMap pX B).app V) (logFree_map_ordinary B i a))

/-- The ordinary differential and Cartier-frame symbols define a logarithmic derivation. -/
def logCotangentDerivation : LogDerivation pX B (logCotangentSheaf pX B) where
  ordinary :=
    { d := fun {U} =>
        { toFun := logCotangentD pX B U
          map_zero' := by simpa using logCotangentD_base pX B U 0
          map_add' := logCotangentD_add pX B U }
      d_mul := logCotangentD_mul pX B _
      d_map := fun i a => (logCotangentD_natural pX B i a).symm
      d_app := logCotangentD_base pX B _ }
  logValue := logCotangentDlog pX B
  natural := fun i f =>
    (PresheafOfModules.naturality_apply (logGeneratorMap pX B) i (rawLog B _ f)).symm.trans
      (congrArg ((logGeneratorMap pX B).app _) (logFree_map_log B i f))
  boundary U f := by
    have h := logGeneratorMap_relation pX B U (.boundary f)
    simpa only [relationValue, map_sub, map_smul, sub_eq_zero, logCotangentD,
      logCotangentDlog, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using h
  unitChange U f g h u e := by
    have hz := logGeneratorMap_relation pX B U (.unitChange f g h u e)
    simpa only [relationValue, map_sub, map_add, map_smul, sub_sub, sub_eq_zero,
      logCotangentD, logCotangentDlog, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using hz

variable {pX B}

private def logFreeDesc {M : X.Modules} (d : LogDerivation pX B M) : logFree B ⟶ M.val :=
  PresheafOfModules.freeObjDesc
    { app := fun U => ↾(Sum.elim d.ordinary.d (d.logValue U))
      naturality := fun {U V} i => by
        ext z
        cases z with
        | inl a => exact d.ordinary.d_map i a
        | inr f => exact (d.natural i f).symm }

private theorem logFreeDesc_ordinary {M : X.Modules} (d : LogDerivation pX B M)
    (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (logFreeDesc d).app U (rawOrdinary B U a) = d.ordinary.d a :=
  ModuleCat.freeDesc_apply _ _

private theorem logFreeDesc_log {M : X.Modules} (d : LogDerivation pX B M)
    (U : X.Opensᵒᵖ) (f : LogFrame B U.unop) :
    (logFreeDesc d).app U (rawLog B U f) = d.logValue U f :=
  ModuleCat.freeDesc_apply _ _

private theorem logFreeDesc_relation {M : X.Modules} (d : LogDerivation pX B M) :
    logRelationMap pX B ≫ logFreeDesc d = 0 := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.free_hom_ext
  intro z
  change (logFreeDesc d).app U ((logRelationMap pX B).app U (ModuleCat.freeMk z)) = 0
  rw [show (logRelationMap pX B).app U (ModuleCat.freeMk z) = relationValue pX B U z from
    ModuleCat.freeDesc_apply _ _]
  cases z <;>
    simp only [relationValue, map_sub, map_smul, logFreeDesc_ordinary, logFreeDesc_log,
      map_add, d.ordinary.d_mul, PresheafOfModulesOfCommRing.Derivation'.d_app,
      d.boundary, sub_sub, sub_eq_zero, sub_self]
  case unitChange f g h u e => exact d.unitChange U f g h u e

/-- A logarithmic derivation factors through the constructed cotangent sheaf. -/
def logCotangentDesc {M : X.Modules} (d : LogDerivation pX B M) :
    logCotangentSheaf pX B ⟶ M :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm
    (cokernel.desc (logRelationMap pX B) (logFreeDesc d) (logFreeDesc_relation d))

private theorem logCotangentDesc_factor {M : X.Modules} (d : LogDerivation pX B M) :
    logGeneratorMap pX B ≫ (logCotangentDesc d).val = logFreeDesc d := by
  change cokernel.π (logRelationMap pX B) ≫
    (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)
      (logCotangentDesc d)) = logFreeDesc d
  rw [logCotangentDesc, Equiv.apply_symm_apply, cokernel.π_desc]

@[simp]
theorem logCotangentDesc_d {M : X.Modules} (d : LogDerivation pX B M)
    (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (logCotangentDesc d).val.app U (logCotangentD pX B U a) = d.ordinary.d a := by
  have h := congrArg (fun f : logFree B ⟶ M.val => f.app U (rawOrdinary B U a))
    (logCotangentDesc_factor d)
  exact h.trans (logFreeDesc_ordinary d U a)

@[simp]
theorem logCotangentDesc_dlog {M : X.Modules} (d : LogDerivation pX B M)
    (U : X.Opensᵒᵖ) (f : LogFrame B U.unop) :
    (logCotangentDesc d).val.app U (logCotangentDlog pX B U f) = d.logValue U f := by
  have h := congrArg (fun g : logFree B ⟶ M.val => g.app U (rawLog B U f))
    (logCotangentDesc_factor d)
  exact h.trans (logFreeDesc_log d U f)

namespace LogDerivation

/-- Postcompose a logarithmic derivation by a morphism of module sheaves. -/
def postcomp {M N : X.Modules} (d : LogDerivation pX B M) (f : M ⟶ N) :
    LogDerivation pX B N where
  ordinary := d.ordinary.postcomp f.val
  logValue U t := f.val.app U (d.logValue U t)
  natural i t :=
    (PresheafOfModules.naturality_apply f.val i (d.logValue _ t)).symm.trans
      (congrArg (f.val.app _) (d.natural i t))
  boundary U t := by
    change t.value • (f.val.app U).hom (d.logValue U t) =
      (f.val.app U).hom (d.ordinary.d t.value)
    rw [<- map_smul, d.boundary]
  unitChange U t s h u e := by
    change (f.val.app U).hom (d.logValue U t) = (f.val.app U).hom (d.logValue U s) +
      (↑u⁻¹ : X.presheaf.obj U) • (f.val.app U).hom (d.ordinary.d u)
    rw [d.unitChange U t s h u e, map_add, map_smul]

end LogDerivation

variable (pX B)

/-- Ordinary derivatives and Cartier-frame symbols determine a sheaf morphism. -/
theorem logCotangent_hom_ext {M : X.Modules} (f g : logCotangentSheaf pX B ⟶ M)
    (hd : forall U a, f.val.app U (logCotangentD pX B U a) =
      g.val.app U (logCotangentD pX B U a))
    (hl : forall U t, f.val.app U (logCotangentDlog pX B U t) =
      g.val.app U (logCotangentDlog pX B U t)) : f = g := by
  apply (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).injective
  apply (cancel_epi (cokernel.π (logRelationMap pX B))).mp
  change logGeneratorMap pX B ≫ f.val = logGeneratorMap pX B ≫ g.val
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.free_hom_ext
  intro z
  cases z with
  | inl a => exact hd U a
  | inr t => exact hl U t

/-- The logarithmic cotangent sheaf represents relative logarithmic derivations. -/
def logCotangentHomEquiv (M : X.Modules) :
    (logCotangentSheaf pX B ⟶ M) ≃ LogDerivation pX B M where
  toFun f := (logCotangentDerivation pX B).postcomp f
  invFun := logCotangentDesc
  left_inv f := by
    apply logCotangent_hom_ext pX B
    · intro U a
      exact logCotangentDesc_d _ U a
    · intro U t
      exact logCotangentDesc_dlog _ U t
  right_inv d := by
    apply LogDerivation.ext
    · ext U a
      exact logCotangentDesc_d d U a
    · funext U t
      exact logCotangentDesc_dlog d U t

/-- The first exterior power recovers the constructed logarithmic cotangent sheaf. -/
def omegaLogOneIso : omegaLog pX B 1 ≅ logCotangentSheaf pX B :=
  sheafExteriorOneIso (logCotangentSheaf pX B)

/-- Degree-one logarithmic forms have the relative logarithmic derivation universal property. -/
def omegaLogHomEquiv (M : X.Modules) :
    (omegaLog pX B 1 ⟶ M) ≃ LogDerivation pX B M :=
  (omegaLogOneIso pX B).homFromEquiv.trans (logCotangentHomEquiv pX B M)

private def exteriorIso {M N : X.Modules} (e : M ≅ N) (q : Nat) :
    sheafExterior M q ≅ sheafExterior N q where
  hom := sheafExteriorMap e.hom q
  inv := sheafExteriorMap e.inv q
  hom_inv_id := by rw [<- sheafExteriorMap_comp, e.hom_inv_id, sheafExteriorMap_id]
  inv_hom_id := by rw [<- sheafExteriorMap_comp, e.inv_hom_id, sheafExteriorMap_id]

/-- Every degree is the corresponding exterior power of degree one. -/
def omegaLog_exterior (q : Nat) : omegaLog pX B q ≅ sheafExterior (omegaLog pX B 1) q :=
  exteriorIso (omegaLogOneIso pX B).symm q

/-- Degree-zero logarithmic forms are the structure sheaf. -/
def omegaLog_zero : omegaLog pX B 0 ≅ SheafOfModules.unit X.ringCatSheaf :=
  sheafExteriorZeroIso (logCotangentSheaf pX B)

/-- The universal logarithmic derivation valued in degree-one forms. -/
def omegaLogDerivation : LogDerivation pX B (omegaLog pX B 1) :=
  (logCotangentDerivation pX B).postcomp (omegaLogOneIso pX B).inv

theorem omegaLog_frame_relation (U : X.Opensᵒᵖ) (f : LogFrame B U.unop) :
    f.value • (omegaLogDerivation pX B).logValue U f =
      (omegaLogDerivation pX B).ordinary.d f.value :=
  (omegaLogDerivation pX B).boundary U f

theorem omegaLog_unitFrame (U : X.Opensᵒᵖ) (f g : LogFrame B U.unop)
    (h : f.label = g.label) (u : (X.presheaf.obj U)ˣ)
    (e : f.value = (u : X.presheaf.obj U) * g.value) :
    (omegaLogDerivation pX B).logValue U f =
      (omegaLogDerivation pX B).logValue U g +
        (↑u⁻¹ : X.presheaf.obj U) • (omegaLogDerivation pX B).ordinary.d u :=
  (omegaLogDerivation pX B).unitChange U f g h u e

theorem omegaLog_dlog_one (U : X.Opensᵒᵖ) (f : LogFrame B U.unop) (h : f.value = 1) :
    (omegaLogDerivation pX B).logValue U f = 0 := by
  have hf := omegaLog_frame_relation pX B U f
  simpa only [h, one_smul, PresheafOfModulesOfCommRing.Derivation.d_one] using hf

theorem omegaLog_dlog_restrict {U V : X.Opensᵒᵖ} (i : U ⟶ V) (f : LogFrame B U.unop) :
    (omegaLog pX B 1).val.map i ((omegaLogDerivation pX B).logValue U f) =
      (omegaLogDerivation pX B).logValue V (f.restrict (leOfHom i.unop)) :=
  (omegaLogDerivation pX B).natural i f

instance {U : X.Opens} [IsEmpty B.J] : IsEmpty (LogFrame B U) :=
  ⟨fun f => isEmptyElim ((Finite.equivFin B.J).symm f.label)⟩

private def noBoundaryDerivation [IsEmpty B.J] {M : X.Modules}
    (d : PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf) M.val (baseScalars pX)) :
    LogDerivation pX B M where
  ordinary := d
  logValue _ f := isEmptyElim f
  natural _ f := isEmptyElim f
  boundary _ f := isEmptyElim f
  unitChange _ f := isEmptyElim f

private def logToOrdinary [IsEmpty B.J] : logCotangentSheaf pX B ⟶ cotangentSheaf pX :=
  logCotangentDesc (noBoundaryDerivation pX B (cotangentDerivation pX))

private def ordinaryToLog : cotangentSheaf pX ⟶ logCotangentSheaf pX B :=
  (cotangentHomEquiv pX _).symm (logCotangentDerivation pX B).ordinary

private theorem ordinaryToLog_d (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (ordinaryToLog pX B).val.app U ((cotangentDerivation pX).d a) =
      logCotangentD pX B U a := by
  have h := PresheafOfModulesOfCommRing.Derivation.congr_d
    ((cotangentHomEquiv pX _).apply_symm_apply (logCotangentDerivation pX B).ordinary) a
  rw [cotangentHomEquiv_apply] at h
  exact h

/-- With no labels the representing sheaf is the ordinary cotangent sheaf. -/
def logCotangentEmptyIso [IsEmpty B.J] : logCotangentSheaf pX B ≅ cotangentSheaf pX where
  hom := logToOrdinary pX B
  inv := ordinaryToLog pX B
  hom_inv_id := by
    apply logCotangent_hom_ext pX B
    · intro U a
      change (ordinaryToLog pX B).val.app U
        ((logToOrdinary pX B).val.app U (logCotangentD pX B U a)) = logCotangentD pX B U a
      rw [logToOrdinary, logCotangentDesc_d]
      exact ordinaryToLog_d pX B U a
    · intro U f
      exact isEmptyElim f
  inv_hom_id := by
    apply (cotangentHomEquiv pX _).injective
    ext U a
    simp only [cotangentHomEquiv_apply]
    change (logToOrdinary pX B).val.app U
      ((ordinaryToLog pX B).val.app U ((cotangentDerivation pX).d a)) =
        (cotangentDerivation pX).d a
    rw [ordinaryToLog_d, logToOrdinary, logCotangentDesc_d]
    rfl

/-- An empty labelled boundary gives the ordinary differential forms in every degree. -/
def omegaLog_empty (q : Nat) :
    omegaLog pX (emptyBoundary.{0, v} X) q ≅ omega pX q := by
  letI : IsEmpty (emptyBoundary.{0, v} X).J := by
    change IsEmpty PEmpty
    infer_instance
  exact exteriorIso (logCotangentEmptyIso pX (emptyBoundary.{0, v} X)) q

theorem omegaLog_exterior_section (q : Nat) (U : X.Opensᵒᵖ)
    (w : Fin q -> (logCotangentSheaf pX B).val.obj U) :
    (omegaLog_exterior pX B q).hom.val.app U
        (sheafExteriorSection (logCotangentSheaf pX B) q U w) =
      sheafExteriorSection (omegaLog pX B 1) q U
        (fun j => (omegaLogOneIso pX B).inv.val.app U (w j)) :=
  sheafExteriorMap_section (omegaLogOneIso pX B).inv q U w

variable (C : LabelledCartierBoundary.{0, w} X)

/-- Transport an actual frame along a component-preserving map of labels. -/
def LogFrame.mapLabels (k : B.J -> C.J) (h : forall j, C.component (k j) = B.component j)
    {U : X.Opens} (f : LogFrame B U) : LogFrame C U where
  label := Finite.equivFin C.J (k ((Finite.equivFin B.J).symm f.label))
  domain := f.domain
  equation := f.equation
  ideal := by
    rw [Equiv.symm_apply_apply, h]
    exact f.ideal
  regular := f.regular
  contains := f.contains

private def mapLabelsDerivation (k : B.J -> C.J)
    (h : forall j, C.component (k j) = B.component j) :
    LogDerivation pX B (logCotangentSheaf pX C) where
  ordinary := (logCotangentDerivation pX C).ordinary
  logValue U f := logCotangentDlog pX C U (f.mapLabels B C k h)
  natural i f := (logCotangentDerivation pX C).natural i (f.mapLabels B C k h)
  boundary U f := (logCotangentDerivation pX C).boundary U (f.mapLabels B C k h)
  unitChange U f g he u hy :=
    (logCotangentDerivation pX C).unitChange U (f.mapLabels B C k h)
      (g.mapLabels B C k h)
      (congrArg (fun j => Finite.equivFin C.J (k ((Finite.equivFin B.J).symm j))) he) u hy

/-- A component-preserving map of labels induces a morphism of log cotangent sheaves. -/
def logCotangentMapLabels (k : B.J -> C.J)
    (h : forall j, C.component (k j) = B.component j) :
    logCotangentSheaf pX B ⟶ logCotangentSheaf pX C :=
  logCotangentDesc (mapLabelsDerivation pX B C k h)

@[simp]
theorem logCotangentMapLabels_d (k : B.J -> C.J)
    (h : forall j, C.component (k j) = B.component j)
    (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (logCotangentMapLabels pX B C k h).val.app U (logCotangentD pX B U a) =
      logCotangentD pX C U a :=
  logCotangentDesc_d _ U a

@[simp]
theorem logCotangentMapLabels_dlog (k : B.J -> C.J)
    (h : forall j, C.component (k j) = B.component j)
    (U : X.Opensᵒᵖ) (f : LogFrame B U.unop) :
    (logCotangentMapLabels pX B C k h).val.app U (logCotangentDlog pX B U f) =
      logCotangentDlog pX C U (f.mapLabels B C k h) :=
  logCotangentDesc_dlog _ U f

private theorem mapLabels_inverse (e : B.J ≃ C.J)
    (h : forall j, C.component (e j) = B.component j)
    (h' : forall j, B.component (e.symm j) = C.component j)
    {U : X.Opens} (f : LogFrame B U) :
    (f.mapLabels B C e h).mapLabels C B e.symm h' = f := by
  cases f
  simp only [LogFrame.mapLabels, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- A relabelling of the same Cartier components preserves the representing sheaf. -/
def logCotangentRelabel (e : B.J ≃ C.J) (h : forall j, C.component (e j) = B.component j) :
    logCotangentSheaf pX B ≅ logCotangentSheaf pX C := by
  have h' (j : C.J) : B.component (e.symm j) = C.component j := by
    simpa using (h (e.symm j)).symm
  refine
    { hom := logCotangentMapLabels pX B C e h
      inv := logCotangentMapLabels pX C B e.symm h'
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply logCotangent_hom_ext pX B
    · intro U a
      change (logCotangentMapLabels pX C B e.symm h').val.app U
        ((logCotangentMapLabels pX B C e h).val.app U (logCotangentD pX B U a)) = _
      simp only [logCotangentMapLabels_d]
      rfl
    · intro U f
      change (logCotangentMapLabels pX C B e.symm h').val.app U
        ((logCotangentMapLabels pX B C e h).val.app U (logCotangentDlog pX B U f)) = _
      rw [logCotangentMapLabels_dlog, logCotangentMapLabels_dlog,
        mapLabels_inverse B C e h h']
      rfl
  · apply logCotangent_hom_ext pX C
    · intro U a
      change (logCotangentMapLabels pX B C e h).val.app U
        ((logCotangentMapLabels pX C B e.symm h').val.app U (logCotangentD pX C U a)) = _
      simp only [logCotangentMapLabels_d]
      rfl
    · intro U f
      change (logCotangentMapLabels pX B C e h).val.app U
        ((logCotangentMapLabels pX C B e.symm h').val.app U (logCotangentDlog pX C U f)) = _
      rw [logCotangentMapLabels_dlog, logCotangentMapLabels_dlog]
      change logCotangentDlog pX C U
        ((f.mapLabels C B e.symm h').mapLabels B C e h) = logCotangentDlog pX C U f
      apply congrArg (logCotangentDlog pX C U)
      simpa only [Equiv.symm_symm] using mapLabels_inverse C B e.symm h' h f

/-- Relabelling retains logarithmic forms in every exterior degree. -/
def omegaLog_relabel (e : B.J ≃ C.J) (h : forall j, C.component (e j) = B.component j)
    (q : Nat) : omegaLog pX B q ≅ omegaLog pX C q :=
  exteriorIso (logCotangentRelabel pX B C e h) q

private abbrev augmented := adjoinBoundary B (zeroCartierData X)
private def originalLabel {U : X.Opens} (f : LogFrame (augmented B) U) : Option B.J :=
  (Finite.equivFin (augmented B).J).symm f.label

private def removeFrame {U : X.Opens} (f : LogFrame (augmented B) U)
    (j : B.J) (hj : originalLabel B f = some j) : LogFrame B U where
  label := Finite.equivFin B.J j
  domain := f.domain
  equation := f.equation
  ideal := by
    have hi := f.ideal
    change ((augmented B).component (originalLabel B f)).val.ideal f.domain = _ at hi
    rw [hj] at hi
    change (B.component j).val.ideal f.domain = Ideal.span {f.equation} at hi
    simpa only [Equiv.symm_apply_apply] using hi
  regular := f.regular
  contains := f.contains

private theorem frameEquationUnit {U : X.Opens} (f : LogFrame (augmented B) U)
    (hj : originalLabel B f = none) : IsUnit f.equation := by
  have hi := f.ideal
  change ((augmented B).component (originalLabel B f)).val.ideal f.domain = _ at hi
  rw [hj] at hi
  change (⊤ : Ideal (X.presheaf.obj (op f.domain.1))) = Ideal.span {f.equation} at hi
  exact Ideal.span_singleton_eq_top.mp hi.symm

private def frameUnit {U : X.Opens} (f : LogFrame (augmented B) U)
    (hj : originalLabel B f = none) : (X.presheaf.obj (op U))ˣ :=
  Units.map (X.presheaf.map (homOfLE f.contains).op).hom.toMonoidHom
    (frameEquationUnit B f hj).unit

private theorem frameUnit_value {U : X.Opens} (f : LogFrame (augmented B) U)
    (hj : originalLabel B f = none) : (frameUnit B f hj : X.presheaf.obj (op U)) = f.value := by
  simp only [frameUnit, Units.coe_map, IsUnit.unit_spec]
  rfl

private theorem frameUnit_natural {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (f : LogFrame (augmented B) U.unop) (hj : originalLabel B f = none) :
    frameUnit B (f.restrict (leOfHom i.unop)) hj =
      Units.map (X.presheaf.map i).hom.toMonoidHom (frameUnit B f hj) := by
  apply Units.ext
  rw [frameUnit_value, Units.coe_map, frameUnit_value, LogFrame.value_restrict]
  rfl

private def unitLog (U : X.Opensᵒᵖ) (u : (X.presheaf.obj U)ˣ) :
    (logCotangentSheaf pX B).val.obj U :=
  (↑u⁻¹ : X.presheaf.obj U) • (logCotangentDerivation pX B).ordinary.d u

private theorem unitLog_mul (U : X.Opensᵒᵖ) (u z : (X.presheaf.obj U)ˣ) :
    unitLog pX B U (u * z) = unitLog pX B U u + unitLog pX B U z := by
  have h1 : (↑(u * z)⁻¹ : X.presheaf.obj U) * ↑u = ↑z⁻¹ := by
    change ((↑z⁻¹ : X.presheaf.obj U) * ↑u⁻¹) * ↑u = ↑z⁻¹
    rw [mul_assoc, Units.inv_mul, mul_one]
  have h2 : (↑(u * z)⁻¹ : X.presheaf.obj U) * ↑z = ↑u⁻¹ := by
    change ((↑z⁻¹ : X.presheaf.obj U) * ↑u⁻¹) * ↑z = ↑u⁻¹
    calc
      _ = (↑u⁻¹ : X.presheaf.obj U) * (↑z⁻¹ * ↑z) := by ring
      _ = _ := by simp
  simp only [unitLog, Units.val_mul, (logCotangentDerivation pX B).ordinary.d_mul,
    smul_add, smul_smul, h1, h2, add_comm]

private theorem unitLog_natural {U V : X.Opensᵒᵖ} (i : U ⟶ V) (u : (X.presheaf.obj U)ˣ) :
    (logCotangentSheaf pX B).val.map i (unitLog pX B U u) =
      unitLog pX B V (Units.map (X.presheaf.map i).hom.toMonoidHom u) := by
  unfold unitLog
  erw [(logCotangentSheaf pX B).val.map_smul]
  change (X.presheaf.map i (↑u⁻¹ : X.presheaf.obj U)) •
      ((logCotangentSheaf pX B).val.map i ((logCotangentDerivation pX B).ordinary.d u)) =
    (X.presheaf.map i (↑u⁻¹ : X.presheaf.obj U)) •
      (logCotangentDerivation pX B).ordinary.d (X.presheaf.map i (↑u : X.presheaf.obj U))
  exact congrArg (fun n => X.presheaf.map i (↑u⁻¹ : X.presheaf.obj U) • n)
    ((logCotangentDerivation pX B).ordinary.d_map i (↑u : X.presheaf.obj U)).symm

private def removeUnitValue (U : X.Opensᵒᵖ) (f : LogFrame (augmented B) U.unop) :
    (logCotangentSheaf pX B).val.obj U :=
  match hj : originalLabel B f with
  | none => unitLog pX B U (frameUnit B f hj)
  | some j => logCotangentDlog pX B U (removeFrame B f j hj)

private theorem removeUnitValue_none (U : X.Opensᵒᵖ)
    (f : LogFrame (augmented B) U.unop) (hj : originalLabel B f = none) :
    removeUnitValue pX B U f = unitLog pX B U (frameUnit B f hj) := by
  unfold removeUnitValue
  split
  · rfl
  · rename_i j h
    rw [hj] at h
    cases h

private theorem removeUnitValue_some (U : X.Opensᵒᵖ)
    (f : LogFrame (augmented B) U.unop) (j : B.J)
    (hj : originalLabel B f = some j) :
    removeUnitValue pX B U f = logCotangentDlog pX B U (removeFrame B f j hj) := by
  unfold removeUnitValue
  split
  · rename_i h
    rw [hj] at h
    cases h
  · rename_i k h
    have hk : k = j := Option.some.inj (h.symm.trans hj)
    subst k
    rfl

private def removeUnitDerivation : LogDerivation pX (augmented B) (logCotangentSheaf pX B) where
  ordinary := (logCotangentDerivation pX B).ordinary
  logValue := removeUnitValue pX B
  natural {U V} i f := by
    cases hj : originalLabel B f with
    | none =>
      have hj' : originalLabel B (f.restrict (leOfHom i.unop)) = none := hj
      rw [removeUnitValue_none pX B U f hj,
        removeUnitValue_none pX B V (f.restrict (leOfHom i.unop)) hj']
      exact (unitLog_natural pX B i (frameUnit B f hj)).trans
        (congrArg (unitLog pX B V) (frameUnit_natural B i f hj).symm)
    | some j =>
      have hj' : originalLabel B (f.restrict (leOfHom i.unop)) = some j := hj
      rw [removeUnitValue_some pX B U f j hj,
        removeUnitValue_some pX B V (f.restrict (leOfHom i.unop)) j hj']
      exact (logCotangentDerivation pX B).natural i (removeFrame B f j hj)
  boundary U f := by
    cases hj : originalLabel B f with
    | none =>
      rw [removeUnitValue_none pX B U f hj]
      unfold unitLog
      rw [<- frameUnit_value B f hj, smul_smul, Units.mul_inv, one_smul]
    | some j =>
      rw [removeUnitValue_some pX B U f j hj]
      exact (logCotangentDerivation pX B).boundary U (removeFrame B f j hj)
  unitChange U f g hl u hy := by
    have hlabel : originalLabel B f = originalLabel B g :=
      congrArg (Finite.equivFin (augmented B).J).symm hl
    cases hf : originalLabel B f with
    | none =>
      have hg : originalLabel B g = none := hlabel.symm.trans hf
      rw [removeUnitValue_none pX B U f hf, removeUnitValue_none pX B U g hg]
      have hu : frameUnit B f hf = u * frameUnit B g hg := by
        apply Units.ext
        simpa only [frameUnit_value, Units.val_mul] using hy
      rw [hu, unitLog_mul]
      exact add_comm _ _
    | some j =>
      have hg : originalLabel B g = some j := hlabel.symm.trans hf
      rw [removeUnitValue_some pX B U f j hf, removeUnitValue_some pX B U g j hg]
      exact (logCotangentDerivation pX B).unitChange U (removeFrame B f j hf)
        (removeFrame B g j hg) rfl u hy

private def includeUnitFrame {U : X.Opens} (f : LogFrame B U) : LogFrame (augmented B) U :=
  f.mapLabels B (augmented B) some (fun _ => rfl)

private theorem includeUnitFrame_label {U : X.Opens} (f : LogFrame B U) :
    originalLabel B (includeUnitFrame B f) = some ((Finite.equivFin B.J).symm f.label) := by
  simp only [originalLabel, includeUnitFrame, LogFrame.mapLabels, Equiv.symm_apply_apply]

private theorem remove_include_frame {U : X.Opens} (f : LogFrame B U) :
    removeFrame B (includeUnitFrame B f) ((Finite.equivFin B.J).symm f.label)
      (includeUnitFrame_label B f) = f := by
  cases f
  simp only [removeFrame, includeUnitFrame, LogFrame.mapLabels, Equiv.apply_symm_apply]

private theorem include_remove_frame {U : X.Opens} (f : LogFrame (augmented B) U)
    (j : B.J) (hj : originalLabel B f = some j) :
    includeUnitFrame B (removeFrame B f j hj) = f := by
  have hl := congrArg (Finite.equivFin (augmented B).J) hj
  simp only [originalLabel, Equiv.apply_symm_apply] at hl
  cases f
  simp only [includeUnitFrame, removeFrame, LogFrame.mapLabels, Equiv.symm_apply_apply]
  congr 1
  exact hl.symm

private def forgetUnit : logCotangentSheaf pX (augmented B) ⟶ logCotangentSheaf pX B :=
  logCotangentDesc (removeUnitDerivation pX B)

private def includeUnit : logCotangentSheaf pX B ⟶ logCotangentSheaf pX (augmented B) :=
  logCotangentMapLabels pX B (augmented B) some (fun _ => rfl)

private theorem forgetUnit_d (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (forgetUnit pX B).val.app U (logCotangentD pX (augmented B) U a) =
      logCotangentD pX B U a := logCotangentDesc_d _ U a

private theorem forgetUnit_dlog (U : X.Opensᵒᵖ) (f : LogFrame (augmented B) U.unop) :
    (forgetUnit pX B).val.app U (logCotangentDlog pX (augmented B) U f) =
      removeUnitValue pX B U f := logCotangentDesc_dlog _ U f

private theorem includeUnit_d (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (includeUnit pX B).val.app U (logCotangentD pX B U a) =
      logCotangentD pX (augmented B) U a := logCotangentMapLabels_d _ _ _ _ _ _ _

private theorem includeUnit_dlog (U : X.Opensᵒᵖ) (f : LogFrame B U.unop) :
    (includeUnit pX B).val.app U (logCotangentDlog pX B U f) =
      logCotangentDlog pX (augmented B) U (includeUnitFrame B f) :=
  logCotangentMapLabels_dlog _ _ _ _ _ _ _

/-- Adjoining the empty divisor preserves the logarithmic cotangent sheaf. -/
def logCotangentOmitUnit : logCotangentSheaf pX (augmented B) ≅ logCotangentSheaf pX B where
  hom := forgetUnit pX B
  inv := includeUnit pX B
  hom_inv_id := by
    apply logCotangent_hom_ext pX (augmented B)
    · intro U a
      change (includeUnit pX B).val.app U
        ((forgetUnit pX B).val.app U (logCotangentD pX (augmented B) U a)) = _
      rw [forgetUnit_d, includeUnit_d]
      rfl
    · intro U f
      change (includeUnit pX B).val.app U
        ((forgetUnit pX B).val.app U (logCotangentDlog pX (augmented B) U f)) =
          logCotangentDlog pX (augmented B) U f
      rw [forgetUnit_dlog]
      cases hj : originalLabel B f with
      | none =>
        rw [removeUnitValue_none pX B U f hj]
        unfold unitLog
        rw [map_smul]
        change (↑(frameUnit B f hj)⁻¹ : X.presheaf.obj U) •
          (includeUnit pX B).val.app U (logCotangentD pX B U ↑(frameUnit B f hj)) = _
        rw [includeUnit_d, frameUnit_value]
        have hf := (logCotangentDerivation pX (augmented B)).boundary U f
        change f.value • logCotangentDlog pX (augmented B) U f =
          logCotangentD pX (augmented B) U f.value at hf
        rw [<- hf, smul_smul, <- frameUnit_value B f hj, Units.inv_mul, one_smul]
      | some j =>
        rw [removeUnitValue_some pX B U f j hj, includeUnit_dlog,
          include_remove_frame B f j hj]
  inv_hom_id := by
    apply logCotangent_hom_ext pX B
    · intro U a
      change (forgetUnit pX B).val.app U
        ((includeUnit pX B).val.app U (logCotangentD pX B U a)) = _
      rw [includeUnit_d, forgetUnit_d]
      rfl
    · intro U f
      change (forgetUnit pX B).val.app U
        ((includeUnit pX B).val.app U (logCotangentDlog pX B U f)) = logCotangentDlog pX B U f
      rw [includeUnit_dlog, forgetUnit_dlog,
        removeUnitValue_some pX B U (includeUnitFrame B f) _ (includeUnitFrame_label B f),
        remove_include_frame]

/-- Adjoining the empty divisor preserves logarithmic forms in every degree. -/
def omegaLog_omitUnit (q : Nat) :
    omegaLog pX (adjoinBoundary B (zeroCartierData X)) q ≅ omegaLog pX B q :=
  exteriorIso (logCotangentOmitUnit pX B) q

/-- Exterior multiplication on logarithmic forms. -/
def omegaLogWedge (p q : Nat) :
    sheafTensor (omegaLog pX B p) (omegaLog pX B q) ⟶ omegaLog pX B (p + q) :=
  sheafExteriorWedge (logCotangentSheaf pX B) p q

theorem omegaLog_exterior_wedge (p q : Nat) :
    sheafTensorMap (omegaLog_exterior pX B p).hom (omegaLog_exterior pX B q).hom ≫
        sheafExteriorWedge (omegaLog pX B 1) p q =
      omegaLogWedge pX B p q ≫ (omegaLog_exterior pX B (p + q)).hom :=
  sheafExteriorWedge_naturality (omegaLogOneIso pX B).inv p q

theorem omegaLog_empty_wedge (p q : Nat) :
    sheafTensorMap (omegaLog_empty.{v} pX p).hom (omegaLog_empty.{v} pX q).hom ≫
        omegaWedge pX p q =
      omegaLogWedge pX (emptyBoundary.{0, v} X) p q ≫
        (omegaLog_empty.{v} pX (p + q)).hom := by
  let : IsEmpty (emptyBoundary.{0, v} X).J := by
    change IsEmpty PEmpty
    infer_instance
  exact sheafExteriorWedge_naturality
    (logCotangentEmptyIso pX (emptyBoundary.{0, v} X)).hom p q

theorem omegaLog_relabel_wedge (e : B.J ≃ C.J)
    (h : forall j, C.component (e j) = B.component j) (p q : Nat) :
    sheafTensorMap (omegaLog_relabel pX B C e h p).hom (omegaLog_relabel pX B C e h q).hom ≫
        omegaLogWedge pX C p q =
      omegaLogWedge pX B p q ≫ (omegaLog_relabel pX B C e h (p + q)).hom :=
  sheafExteriorWedge_naturality (logCotangentRelabel pX B C e h).hom p q

theorem omegaLog_omitUnit_wedge (p q : Nat) :
    sheafTensorMap (omegaLog_omitUnit pX B p).hom (omegaLog_omitUnit pX B q).hom ≫
        omegaLogWedge pX B p q =
      omegaLogWedge pX (adjoinBoundary B (zeroCartierData X)) p q ≫
        (omegaLog_omitUnit pX B (p + q)).hom :=
  sheafExteriorWedge_naturality (logCotangentOmitUnit pX B).hom p q

private theorem logRegularAffineRestriction (U V : X.affineOpens) (h : V.1 <= U.1)
    (t : X.presheaf.obj (op U.1))
    (ht : Function.Injective (fun a => t * a)) :
    Function.Injective (fun a : X.presheaf.obj (op V.1) =>
      X.presheaf.map (homOfLE h).op t * a) := by
  let f := (X.presheaf.map (homOfLE h).op).hom
  have hf : f.Flat := by
    have e : V.1 <= (𝟙 X) ⁻¹ᵁ U.1 := by simpa using h
    have hh := Scheme.Hom.flat_appLE (𝟙 X) U.2 V.2 e
    simpa [f, Scheme.Hom.appLE] using hh
  let := f.toAlgebra
  let : Module.Flat (X.presheaf.obj (op U.1)) (X.presheaf.obj (op V.1)) := hf
  have hr : IsRegular t := (Commute.isRegular_iff (fun a => mul_comm t a)).mpr ht
  have hh := Module.Flat.isSMulRegular_of_isRegular (M := X.presheaf.obj (op V.1)) hr
  simpa only [IsSMulRegular, Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hh

private theorem logRegularRestriction {R : Type} [CommRing R]
    (pX : X ⟶ Spec (CommRingCat.of R))
    (V : X.affineOpens) (t : X.presheaf.obj (op V.1))
    (ht : Function.Injective (fun a => t * a)) (U : X.Opens) (h : U <= V.1) :
    Function.Injective (fun a : X.presheaf.obj (op U) =>
      X.presheaf.map (homOfLE h).op t * a) := by
  intro a b hab
  have cover : forall x : U, Exists fun W : X.affineOpens =>
      (x : X) ∈ W.1 ∧ W.1 <= U := by
    intro x
    obtain ⟨W, hW, hx, hWU⟩ := exists_isAffineOpen_mem_and_subset x.property
    exact ⟨⟨W, hW⟩, hx, hWU⟩
  choose W hx hW using cover
  refine ((baseLinear pX).obj (SheafOfModules.unit X.ringCatSheaf)).eq_of_locally_eq'
    (U := fun x : U => (W x).1) U (fun x => homOfLE (hW x)) ?_ a b ?_
  · intro x hxU
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hxU⟩, hx ⟨x, hxU⟩⟩
  · intro x
    change X.presheaf.map (homOfLE (hW x)).op a = X.presheaf.map (homOfLE (hW x)).op b
    apply logRegularAffineRestriction V (W x) ((hW x).trans h) t ht
    have he := congrArg (X.presheaf.map (homOfLE (hW x)).op) hab
    have hi : (homOfLE h).op ≫ (homOfLE (hW x)).op =
        (homOfLE ((hW x).trans h)).op := Subsingleton.elim _ _
    simpa only [map_mul, <- CommRingCat.comp_apply, <- Functor.map_comp, hi] using he

private theorem logRegularGeneratorsAssociated {A : Type} [CommRing A] (t s : A)
    (ht : Function.Injective (fun a => t * a))
    (he : Ideal.span ({t} : Set A) = Ideal.span {s}) :
    Exists fun u : Aˣ => s = (u : A) * t := by
  have hts : t ∣ s := Ideal.mem_span_singleton.mp (by
    rw [he]
    exact Ideal.subset_span (by simp))
  have hst : s ∣ t := Ideal.mem_span_singleton.mp (by
    rw [<- he]
    exact Ideal.subset_span (by simp))
  obtain ⟨a, ha⟩ := hts
  obtain ⟨b, hb⟩ := hst
  have hab : a * b = 1 := by
    apply ht
    calc
      t * (a * b) = (t * a) * b := (mul_assoc _ _ _).symm
      _ = s * b := by rw [<- ha]
      _ = t := hb.symm
      _ = t * 1 := (mul_one _).symm
  exact ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, by simpa [mul_comm] using ha⟩



namespace LogFrame

variable {B}

variable [IsAffine X]

include pX in
private theorem globalRegular (y : X.presheaf.obj (op (⊤ : X.Opens)))
    (hr : Function.Injective (fun a => y * a)) (U : X.Opens) :
    Function.Injective (fun a : X.presheaf.obj (op U) =>
      X.presheaf.map (homOfLE (le_top : U <= ⊤)).op y * a) :=
  logRegularRestriction pX ⟨⊤, isAffineOpen_top X⟩ y hr U le_top

/-- A global regular equation gives a frame on the whole affine scheme. -/
def global (y : B.J -> X.presheaf.obj (op (⊤ : X.Opens)))
    (hy : forall j, (B.component j).val.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {y j})
    (hr : forall j, Function.Injective (fun a => y j * a)) (j : B.J) : LogFrame B ⊤ where
  label := Finite.equivFin B.J j
  domain := ⟨⊤, isAffineOpen_top X⟩
  equation := y j
  ideal := by simpa using hy j
  regular := hr j
  contains := le_rfl

private theorem globalRatioExists
    (y : B.J -> X.presheaf.obj (op (⊤ : X.Opens)))
    (hy : forall j, (B.component j).val.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {y j})
    (hr : forall j, Function.Injective (fun a => y j * a))
    {U : X.Opens} (f : LogFrame B U) :
    Exists fun u : (X.presheaf.obj (op f.domain.1))ˣ =>
      f.equation = (u : X.presheaf.obj (op f.domain.1)) *
        X.presheaf.map (homOfLE (le_top : f.domain.1 <= ⊤)).op
          (y ((Finite.equivFin B.J).symm f.label)) := by
  let j := (Finite.equivFin B.J).symm f.label
  apply logRegularGeneratorsAssociated _ f.equation
    (logRegularAffineRestriction ⟨⊤, isAffineOpen_top X⟩ f.domain le_top (y j) (hr j))
  have htop : f.domain <= ⟨⊤, isAffineOpen_top X⟩ := le_top (a := f.domain.1)
  rw [<- f.ideal, <- (B.component j).val.map_ideal htop, hy j, Ideal.map_span]
  simp only [Set.image_singleton]
  rfl

private def globalRatio
    (y : B.J -> X.presheaf.obj (op (⊤ : X.Opens)))
    (hy : forall j, (B.component j).val.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {y j})
    (hr : forall j, Function.Injective (fun a => y j * a))
    {U : X.Opens} (f : LogFrame B U) : (X.presheaf.obj (op U))ˣ :=
  Units.map (X.presheaf.map (homOfLE f.contains).op).hom.toMonoidHom
    (globalRatioExists y hy hr f).choose

private theorem globalRatio_value
    (y : B.J -> X.presheaf.obj (op (⊤ : X.Opens)))
    (hy : forall j, (B.component j).val.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {y j})
    (hr : forall j, Function.Injective (fun a => y j * a))
    {U : X.Opens} (f : LogFrame B U) :
    f.value = (globalRatio y hy hr f : X.presheaf.obj (op U)) *
      X.presheaf.map (homOfLE (le_top : U <= ⊤)).op
        (y ((Finite.equivFin B.J).symm f.label)) := by
  have h := congrArg (X.presheaf.map (homOfLE f.contains).op)
    (globalRatioExists y hy hr f).choose_spec
  have hi : (homOfLE (le_top : f.domain.1 <= ⊤)).op ≫ (homOfLE f.contains).op =
      (homOfLE (le_top : U <= ⊤)).op := Subsingleton.elim _ _
  simpa only [map_mul, globalRatio, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    value, CommRingCat.Hom.hom,
    <- CommRingCat.comp_apply, <- Functor.map_comp, hi] using h


private theorem globalRatio_natural
    (y : B.J -> X.presheaf.obj (op (⊤ : X.Opens)))
    (hy : forall j, (B.component j).val.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {y j})
    (hr : forall j, Function.Injective (fun a => y j * a))
    {U V : X.Opensᵒᵖ} (i : U ⟶ V) (f : LogFrame B U.unop) :
    globalRatio y hy hr (f.restrict (leOfHom i.unop)) =
      Units.map (X.presheaf.map i).hom.toMonoidHom (globalRatio y hy hr f) := by
  apply Units.ext
  simp only [globalRatio, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    restrict, CommRingCat.Hom.hom,
    <- CommRingCat.comp_apply, <- Functor.map_comp]
  rfl

include pX in
private theorem globalRatio_change
    (y : B.J -> X.presheaf.obj (op (⊤ : X.Opens)))
    (hy : forall j, (B.component j).val.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {y j})
    (hr : forall j, Function.Injective (fun a => y j * a))
    {U : X.Opens} (f g : LogFrame B U) (hl : f.label = g.label)
    (u : (X.presheaf.obj (op U))ˣ) (he : f.value = (u : X.presheaf.obj (op U)) * g.value) :
    globalRatio y hy hr f = u * globalRatio y hy hr g := by
  apply Units.ext
  apply globalRegular pX _ (hr ((Finite.equivFin B.J).symm f.label)) U
  have hf := globalRatio_value y hy hr f
  have hg := globalRatio_value y hy hr g
  rw [<- hl] at hg
  rw [hg, hf] at he
  simpa only [Units.val_mul, mul_comm, mul_left_comm, mul_assoc] using he

private theorem globalRatio_global
    (y : B.J -> X.presheaf.obj (op (⊤ : X.Opens)))
    (hy : forall j, (B.component j).val.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {y j})
    (hr : forall j, Function.Injective (fun a => y j * a)) (j : B.J) :
    globalRatio y hy hr (global y hy hr j) = 1 := by
  apply Units.ext
  apply hr j
  have h := globalRatio_value y hy hr (global y hy hr j)
  have hi : (homOfLE (le_top : (⊤ : X.Opens) <= ⊤)).op = 𝟙 (op (⊤ : X.Opens)) :=
    Subsingleton.elim _ _
  simpa only [global, value, Equiv.symm_apply_apply, hi, CategoryTheory.Functor.map_id,
    CommRingCat.id_apply, Units.val_one, mul_one, mul_comm] using h.symm

end LogFrame

section GlobalPresentation

variable [IsAffine X]
  (y : B.J -> X.presheaf.obj (op (⊤ : X.Opens)))
  (hy : forall j, (B.component j).val.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {y j})
  (hr : forall j, Function.Injective (fun a => y j * a))

private def ordinaryUnitValue {M : X.Modules}
    (d : PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf) M.val (baseScalars pX))
    (U : X.Opensᵒᵖ) (u : (X.presheaf.obj U)ˣ) : M.val.obj U :=
  (↑u⁻¹ : X.presheaf.obj U) • d.d (u : X.presheaf.obj U)

omit [IsAffine X] in
private theorem ordinaryUnitValue_mul {M : X.Modules}
    (d : PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf) M.val (baseScalars pX))
    (U : X.Opensᵒᵖ) (u z : (X.presheaf.obj U)ˣ) :
    ordinaryUnitValue pX d U (u * z) =
      ordinaryUnitValue pX d U u + ordinaryUnitValue pX d U z := by
  have h1 : (↑(u * z)⁻¹ : X.presheaf.obj U) * ↑u = ↑z⁻¹ := by
    change ((↑z⁻¹ : X.presheaf.obj U) * ↑u⁻¹) * ↑u = ↑z⁻¹
    rw [mul_assoc, Units.inv_mul, mul_one]
  have h2 : (↑(u * z)⁻¹ : X.presheaf.obj U) * ↑z = ↑u⁻¹ := by
    change ((↑z⁻¹ : X.presheaf.obj U) * ↑u⁻¹) * ↑z = ↑u⁻¹
    calc
      _ = (↑u⁻¹ : X.presheaf.obj U) * (↑z⁻¹ * ↑z) := by ring
      _ = _ := by simp
  simp only [ordinaryUnitValue, Units.val_mul, d.d_mul,
    smul_add, smul_smul, h1, h2, add_comm]

omit [IsAffine X] in
private theorem ordinaryUnitValue_natural {M : X.Modules}
    (d : PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf) M.val (baseScalars pX))
    {U V : X.Opensᵒᵖ} (i : U ⟶ V) (u : (X.presheaf.obj U)ˣ) :
    M.val.map i (ordinaryUnitValue pX d U u) =
      ordinaryUnitValue pX d V (Units.map (X.presheaf.map i).hom.toMonoidHom u) := by
  unfold ordinaryUnitValue
  erw [M.val.map_smul]
  change X.presheaf.map i (↑u⁻¹ : X.presheaf.obj U) • M.val.map i (d.d (u : X.presheaf.obj U)) =
    X.presheaf.map i (↑u⁻¹ : X.presheaf.obj U) • d.d (X.presheaf.map i (u : X.presheaf.obj U))
  have h := d.d_map i (u : X.presheaf.obj U)
  change d.d (X.presheaf.map i (u : X.presheaf.obj U)) = M.val.map i (d.d _) at h
  rw [h]

private def globalLogValue {M : X.Modules}
    (d : PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf) M.val (baseScalars pX))
    (n : B.J -> M.val.obj (op (⊤ : X.Opens)))
    (U : X.Opensᵒᵖ) (f : LogFrame B U.unop) : M.val.obj U :=
  (show M.val.obj U from M.val.map (homOfLE (le_top : U.unop <= ⊤)).op
      (n ((Finite.equivFin B.J).symm f.label))) +
    ordinaryUnitValue pX d U (f.globalRatio y hy hr)

/-- Global regular equations determine all Cartier-frame values by their unit ratios. -/
def globalLogDerivation {M : X.Modules}
    (d : PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf) M.val (baseScalars pX))
    (n : B.J -> M.val.obj (op (⊤ : X.Opens)))
    (hn : forall j, y j • n j = d.d (y j)) : LogDerivation pX B M where
  ordinary := d
  logValue := globalLogValue pX B y hy hr d n
  natural {U V} i f := by
    unfold globalLogValue
    rw [map_add, ordinaryUnitValue_natural, LogFrame.globalRatio_natural]
    congr 1
    rw [<- PresheafOfModules.map_comp_apply]
    rfl
  boundary U f := by
    let j := (Finite.equivFin B.J).symm f.label
    let u := f.globalRatio y hy hr
    let t := X.presheaf.map (homOfLE (le_top : U.unop <= ⊤)).op (y j)
    have he : f.value = (u : X.presheaf.obj U) * t :=
      LogFrame.globalRatio_value y hy hr f
    have ht : t • M.val.map (homOfLE (le_top : U.unop <= ⊤)).op (n j) = d.d t := by
      have h := congrArg (M.val.map (homOfLE (le_top : U.unop <= ⊤)).op) (hn j)
      rw [M.val.map_smul] at h
      have hd := d.d_map (homOfLE (le_top : U.unop <= ⊤)).op (y j)
      change d.d t = M.val.map _ (d.d (y j)) at hd
      exact h.trans hd.symm
    change f.value • ((show M.val.obj U from
      M.val.map (homOfLE (le_top : U.unop <= ⊤)).op (n j)) + (↑u⁻¹ : X.presheaf.obj U) • d.d (u
        : X.presheaf.obj U)) = d.d f.value
    rw [he, d.d_mul, smul_add, mul_smul, ht, smul_smul]
    have hu : (u : X.presheaf.obj U) * t * ↑u⁻¹ = t := by
      calc
        _ = ((u : X.presheaf.obj U) * ↑u⁻¹) * t := by ring
        _ = t := by simp
    rw [hu]
  unitChange U f g hl u he := by
    unfold globalLogValue
    rw [LogFrame.globalRatio_change pX y hy hr f g hl u he,
      ordinaryUnitValue_mul, hl]
    unfold ordinaryUnitValue
    abel

@[simp]
theorem globalLogDerivation_global {M : X.Modules}
    (d : PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf) M.val (baseScalars pX))
    (n : B.J -> M.val.obj (op (⊤ : X.Opens)))
    (hn : forall j, y j • n j = d.d (y j)) (j : B.J) :
    (globalLogDerivation pX B y hy hr d n hn).logValue (op ⊤)
      (LogFrame.global y hy hr j) = n j := by
  change (show M.val.obj (op (⊤ : X.Opens)) from M.val.map _
    (n ((Finite.equivFin B.J).symm (Finite.equivFin B.J j)))) +
    ordinaryUnitValue pX d (op ⊤) (LogFrame.globalRatio y hy hr (LogFrame.global y hy hr j)) = _
  rw [LogFrame.globalRatio_global, Equiv.symm_apply_apply]
  have hi : (homOfLE (le_top : (⊤ : X.Opens) <= ⊤)).op = 𝟙 (op (⊤ : X.Opens)) :=
    Subsingleton.elim _ _
  simp only [ordinaryUnitValue, inv_one, Units.val_one,
    PresheafOfModulesOfCommRing.Derivation.d_one, smul_zero, add_zero]
  change M.val.map (𝟙 (op (⊤ : X.Opens))) (n j) = n j
  rw [M.val.map_id]
  rfl

/-- Every frame value is determined by the global equations and the ordinary derivation. -/
theorem LogDerivation.global_value {M : X.Modules} (d : LogDerivation pX B M)
    (U : X.Opensᵒᵖ) (f : LogFrame B U.unop) :
    d.logValue U f =
      (show M.val.obj U from M.val.map (homOfLE (le_top : U.unop <= ⊤)).op
        (d.logValue (op ⊤) (LogFrame.global y hy hr ((Finite.equivFin B.J).symm f.label)))) +
      (↑(f.globalRatio y hy hr)⁻¹ : X.presheaf.obj U) • d.ordinary.d (f.globalRatio y hy hr) := by
  let j := (Finite.equivFin B.J).symm f.label
  let g := (LogFrame.global y hy hr j).restrict (le_top : U.unop <= ⊤)
  have hl : f.label = g.label := by simp only [g, LogFrame.restrict,
    LogFrame.global, j, Equiv.apply_symm_apply]
  have he : f.value = (f.globalRatio y hy hr : X.presheaf.obj U) * g.value := by
    simpa only [g, LogFrame.value, LogFrame.restrict, LogFrame.global] using
      LogFrame.globalRatio_value y hy hr f
  have h := d.unitChange U f g hl (f.globalRatio y hy hr) he
  rw [show d.logValue U g = M.val.map (homOfLE (le_top : U.unop <= ⊤)).op
      (d.logValue (op ⊤) (LogFrame.global y hy hr j)) from
    (d.natural (homOfLE (le_top : U.unop <= ⊤)).op (LogFrame.global y hy hr j)).symm] at h
  exact h

/-- With global Cartier equations it suffices to compare the corresponding global symbols. -/
theorem logCotangent_hom_ext_global {M : X.Modules} (f g : logCotangentSheaf pX B ⟶ M)
    (hd : forall U a, f.val.app U (logCotangentD pX B U a) =
      g.val.app U (logCotangentD pX B U a))
    (hn : forall j, f.val.app (op ⊤) (logCotangentDlog pX B (op ⊤) (LogFrame.global y hy hr j)) =
      g.val.app (op ⊤) (logCotangentDlog pX B (op ⊤) (LogFrame.global y hy hr j))) : f = g := by
  apply logCotangent_hom_ext pX B f g hd
  intro U t
  have hf := LogDerivation.global_value pX B y hy hr ((logCotangentDerivation pX B).postcomp f) U t
  have hg := LogDerivation.global_value pX B y hy hr ((logCotangentDerivation pX B).postcomp g) U t
  change f.val.app U (logCotangentDlog pX B U t) = _ at hf
  change g.val.app U (logCotangentDlog pX B U t) = _ at hg
  rw [hf, hg]
  congr 1
  · exact congrArg (M.val.map (homOfLE (le_top : U.unop <= ⊤)).op)
      (hn ((Finite.equivFin B.J).symm t.label))
  · exact congrArg (fun m => (↑(t.globalRatio y hy hr)⁻¹ : X.presheaf.obj U) • m) (hd U _)

end GlobalPresentation

section Affine

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
  (B : LabelledCartierBoundary.{0, v} (Spec (CommRingCat.of A)))
  (y : Fin (Nat.card B.J) -> A)
  (hy : forall j, (B.component ((Finite.equivFin B.J).symm j)).val.ideal
    ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y j)})
  (hr : forall j, Function.Injective (fun a => y j * a))

private abbrev logAffineX := Spec (CommRingCat.of A)
private abbrev logAffineP := Spec.map (CommRingCat.ofHom (algebraMap R A))
private abbrev logAffineModule := ModuleCat.of A (_root_.Projective.CommonResidue.LogCotangent
  R A y)
private abbrev logAffineTilde := tilde (R := CommRingCat.of A) (logAffineModule R A B y)
private abbrev logAffineEquations (j : B.J) :
    (logAffineX A).presheaf.obj (op (⊤ : (logAffineX A).Opens)) :=
  (Scheme.ΓSpecIso (CommRingCat.of A)).inv (y (Finite.equivFin B.J j))

include hy in
private theorem logAffineIdeals (j : B.J) :
    (B.component j).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {logAffineEquations A B y j} := by
  simpa only [Equiv.symm_apply_apply] using hy (Finite.equivFin B.J j)

include hr in
private theorem logAffineRegular (j : B.J) :
    Function.Injective (fun a => logAffineEquations A B y j * a) := by
  intro a b h
  apply (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.injective
  apply hr (Finite.equivFin B.J j)
  change y (Finite.equivFin B.J j) * (Scheme.ΓSpecIso (CommRingCat.of A)).hom a =
    y (Finite.equivFin B.J j) * (Scheme.ΓSpecIso (CommRingCat.of A)).hom b
  have h' := congrArg (Scheme.ΓSpecIso (CommRingCat.of A)).hom h
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (y (Finite.equivFin B.J j)) * a) =
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (y (Finite.equivFin B.J j)) * b) at h'
  have hi : (Scheme.ΓSpecIso (CommRingCat.of A)).hom
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (y (Finite.equivFin B.J j))) =
        y (Finite.equivFin B.J j) :=
    ConcreteCategory.congr_hom (Iso.inv_hom_id (Scheme.ΓSpecIso (CommRingCat.of A))) _
  simpa only [map_mul, hi] using h'

local instance (U : (logAffineX A).Opens) :
    Algebra A ((logAffineX A).presheaf.obj (op U)) :=
  inferInstanceAs (Algebra A ((Spec.structureSheaf A).obj.obj (op U)))

private def logAffineOrdinary :
    PresheafOfModulesOfCommRing.Derivation' (R := (logAffineX A).presheaf)
      (logAffineTilde R A B y).val (baseScalars (logAffineP R A)) :=
  (cotangentAffineDerivation R A).postcomp
    (tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom
      (_root_.Projective.CommonResidue.LogCotangent.ofKaehler R A y))).val

private theorem logAffineOrdinary_algebraMap (U : (logAffineX A).Opens) (a : A) :
    (logAffineOrdinary R A B y).d (algebraMap A ((logAffineX A).presheaf.obj (op U)) a) =
      tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) U
        (_root_.Projective.CommonResidue.LogCotangent.d R A y a) := by
  change (tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom
    (_root_.Projective.CommonResidue.LogCotangent.ofKaehler R A y))).val.app (op U)
      ((cotangentAffineDerivation R A).d _) = _
  rw [<- cotangentAffineIso_hom_d, cotangentAffineIso_hom_algebraMap]
  exact ConcreteCategory.congr_hom (tilde.toOpen_map_app _ U) _

private theorem logAffineOrdinary_top (a : A) :
    (logAffineOrdinary R A B y).d ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) =
      tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) ⊤
        (_root_.Projective.CommonResidue.LogCotangent.d R A y a) := by
  have ha : algebraMap A ((logAffineX A).presheaf.obj (op ⊤)) a =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv a := by
    change (logAffineX A).presheaf.map (𝟙 (op ⊤))
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [<- ha, logAffineOrdinary_algebraMap]

private def logAffineValues (j : B.J) : (logAffineTilde R A B y).val.obj (op ⊤) :=
  tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) ⊤
    (_root_.Projective.CommonResidue.LogCotangent.dlog R A y (Finite.equivFin B.J j))

private theorem logAffineValues_relation (j : B.J) :
    logAffineEquations A B y j • logAffineValues R A B y j =
      (logAffineOrdinary R A B y).d (logAffineEquations A B y j) := by
  rw [logAffineEquations, logAffineOrdinary_top]
  change y (Finite.equivFin B.J j) •
      tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) ⊤ _ = _
  rw [<- map_smul, _root_.Projective.CommonResidue.LogCotangent.relation]

private def logAffineDerivation :
    LogDerivation (logAffineP R A) B (logAffineTilde R A B y) :=
  globalLogDerivation (logAffineP R A) B (logAffineEquations A B y)
    (logAffineIdeals A B y hy) (logAffineRegular A B y hr)
    (logAffineOrdinary R A B y) (logAffineValues R A B y) (logAffineValues_relation R A B y)

private def logAffineHom : logCotangentSheaf (logAffineP R A) B ⟶ logAffineTilde R A B y :=
  logCotangentDesc (logAffineDerivation R A B y hy hr)

private abbrev logAffineTop :=
  (moduleSpecΓFunctor (R := CommRingCat.of A)).obj (logCotangentSheaf (logAffineP R A) B)

private def logAffineTopKaehler :
    KaehlerDifferential R A →ₗ[A] logAffineTop R A B :=
  ((moduleSpecΓFunctor (R := CommRingCat.of A)).map
    ((cotangentAffineIso R A).inv ≫ ordinaryToLog (logAffineP R A) B)).hom.comp
      (tilde.isoTop (R := CommRingCat.of A) (ModuleCat.of A (KaehlerDifferential R A))).hom.hom

private theorem logAffineTopKaehler_d (a : A) :
    logAffineTopKaehler R A B (KaehlerDifferential.D R A a) =
      logCotangentD (logAffineP R A) B (op ⊤)
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) := by
  change (ordinaryToLog (logAffineP R A) B).val.app (op ⊤)
    ((cotangentAffineIso R A).inv.val.app (op ⊤)
      (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (KaehlerDifferential R A)) ⊤
        (KaehlerDifferential.D R A a))) = _
  rw [cotangentAffineIso_inv_algebraMap, ordinaryToLog_d]
  rfl

/-- The actual global Cartier frame associated with an affine boundary equation. -/
def logCotangentAffineFrame (j : Fin (Nat.card B.J)) : LogFrame B ⊤ :=
  LogFrame.global (logAffineEquations A B y) (logAffineIdeals A B y hy)
    (logAffineRegular A B y hr) ((Finite.equivFin B.J).symm j)

/-- The logarithmic symbol of the actual global affine frame. -/
def logCotangentAffineSymbol (j : Fin (Nat.card B.J)) : logAffineTop R A B :=
  logCotangentDlog (logAffineP R A) B (op ⊤) (logCotangentAffineFrame A B y hy hr j)

private theorem logCotangentAffineSymbol_relation (j : Fin (Nat.card B.J)) :
    y j • logCotangentAffineSymbol R A B y hy hr j =
      logAffineTopKaehler R A B (KaehlerDifferential.D R A (y j)) := by
  rw [logAffineTopKaehler_d]
  have h := (logCotangentDerivation (logAffineP R A) B).boundary (op ⊤)
    (LogFrame.global (logAffineEquations A B y) (logAffineIdeals A B y hy)
      (logAffineRegular A B y hr) ((Finite.equivFin B.J).symm j))
  have hi : (homOfLE (le_rfl : (⊤ : (logAffineX A).Opens) <= ⊤)).op = 𝟙 (op ⊤) :=
    Subsingleton.elim _ _
  change (Scheme.ΓSpecIso (CommRingCat.of A)).inv (y j) •
      logCotangentDlog (logAffineP R A) B (op ⊤)
        (LogFrame.global (logAffineEquations A B y) (logAffineIdeals A B y hy)
          (logAffineRegular A B y hr) ((Finite.equivFin B.J).symm j)) = _
  simpa only [LogFrame.value, LogFrame.global, logAffineEquations, hi,
    CategoryTheory.Functor.map_id, CommRingCat.id_apply, Equiv.apply_symm_apply,
    logCotangentDerivation, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using h

private def logAffineToTop : logAffineModule R A B y ⟶ logAffineTop R A B :=
  ModuleCat.ofHom (X := logAffineModule R A B y) (Y := logAffineTop R A B)
    (_root_.Projective.CommonResidue.LogCotangent.liftLinear (M := logAffineTop R A B)
    (logAffineTopKaehler R A B) (logCotangentAffineSymbol R A B y hy hr)
      (logCotangentAffineSymbol_relation R A B y hy hr))

private def logAffineInv : logAffineTilde R A B y ⟶ logCotangentSheaf (logAffineP R A) B :=
  tilde.map (R := CommRingCat.of A) (logAffineToTop R A B y hy hr) ≫
    (logCotangentSheaf (logAffineP R A) B).fromTildeΓ

private theorem logAffineInv_toOpen (U : (logAffineX A).Opens)
    (m : logAffineModule R A B y) :
    (logAffineInv R A B y hy hr).val.app (op U)
      (tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) U m) =
        (logCotangentSheaf (logAffineP R A) B).val.map (homOfLE (le_top : U <= ⊤)).op
          (logAffineToTop R A B y hy hr m) := by
  have hh := ConcreteCategory.congr_hom
    (tilde.toOpen_map_app (logAffineToTop R A B y hy hr) U) m
  change (logCotangentSheaf (logAffineP R A) B).fromTildeΓ.val.app (op U)
    ((tilde.map (R := CommRingCat.of A) (logAffineToTop R A B y hy hr)).val.app (op U) _) = _
  change (tilde.map (R := CommRingCat.of A) (logAffineToTop R A B y hy hr)).val.app (op U)
      (tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) U m) =
    tilde.toOpen (R := CommRingCat.of A) (logAffineTop R A B) U
      (logAffineToTop R A B y hy hr m) at hh
  rw [hh]
  exact ConcreteCategory.congr_hom
    (Scheme.Modules.toOpen_fromTildeΓ_app (logCotangentSheaf (logAffineP R A) B) U) _

private theorem logAffineInv_d (U : (logAffineX A).Opens) (a : A) :
    (logAffineInv R A B y hy hr).val.app (op U)
      (tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) U
        (_root_.Projective.CommonResidue.LogCotangent.d R A y a)) =
      logCotangentD (logAffineP R A) B (op U)
        (algebraMap A ((logAffineX A).presheaf.obj (op U)) a) := by
  rw [logAffineInv_toOpen]
  change (logCotangentSheaf (logAffineP R A) B).val.map _
    (_root_.Projective.CommonResidue.LogCotangent.liftLinear (M := logAffineTop R A B)
      (logAffineTopKaehler R A B) (logCotangentAffineSymbol R A B y hy hr)
      (logCotangentAffineSymbol_relation R A B y hy hr)
      (_root_.Projective.CommonResidue.LogCotangent.ofKaehler R A y
        (KaehlerDifferential.D R A a))) = _
  rw [_root_.Projective.CommonResidue.LogCotangent.liftLinear_ofKaehler,
    logAffineTopKaehler_d, logCotangentD_natural]
  rfl

private theorem logAffineInv_dlog (j : Fin (Nat.card B.J)) :
    (logAffineInv R A B y hy hr).val.app (op ⊤)
      (tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) ⊤
        (_root_.Projective.CommonResidue.LogCotangent.dlog R A y j)) =
      logCotangentAffineSymbol R A B y hy hr j := by
  rw [logAffineInv_toOpen]
  change (logCotangentSheaf (logAffineP R A) B).val.map (𝟙 (op ⊤))
    (_root_.Projective.CommonResidue.LogCotangent.liftLinear (M := logAffineTop R A B)
      (logAffineTopKaehler R A B) (logCotangentAffineSymbol R A B y hy hr)
      (logCotangentAffineSymbol_relation R A B y hy hr)
      (_root_.Projective.CommonResidue.LogCotangent.dlog R A y j)) = _
  rw [_root_.Projective.CommonResidue.LogCotangent.liftLinear_dlog,
    PresheafOfModules.map_id]
  rfl

private theorem logAffineHom_d (U : (logAffineX A).Opensᵒᵖ)
    (a : (logAffineX A).presheaf.obj U) :
    (logAffineHom R A B y hy hr).val.app U (logCotangentD (logAffineP R A) B U a) =
      (logAffineOrdinary R A B y).d a :=
  logCotangentDesc_d _ U a

private theorem logAffineHom_topValues (j : Fin (Nat.card B.J)) :
    (logAffineHom R A B y hy hr).val.app (op ⊤) (logCotangentAffineSymbol R A B y hy hr j) =
      tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) ⊤
        (_root_.Projective.CommonResidue.LogCotangent.dlog R A y j) := by
  rw [logAffineHom, logCotangentAffineSymbol, logCotangentAffineFrame, logCotangentDesc_dlog]
  change (globalLogDerivation (logAffineP R A) B (logAffineEquations A B y)
    (logAffineIdeals A B y hy) (logAffineRegular A B y hr)
    (logAffineOrdinary R A B y) (logAffineValues R A B y) (logAffineValues_relation R A B
      y)).logValue _ _ = _
  rw [globalLogDerivation_global]
  simp only [logAffineValues, Equiv.apply_symm_apply]

local instance (M : (logAffineX A).Modules) :
    Module R ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj M) :=
  Module.compHom _ (algebraMap R A)

local instance (M : (logAffineX A).Modules) :
    IsScalarTower R A ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj M) :=
  IsScalarTower.of_compHom R A _

private theorem logAffineInv_ordinary :
    tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom
        (_root_.Projective.CommonResidue.LogCotangent.ofKaehler R A y)) ≫
      logAffineInv R A B y hy hr =
        (cotangentAffineIso R A).inv ≫ ordinaryToLog (logAffineP R A) B := by
  apply (tilde.adjunction (R := CommRingCat.of A)).homEquiv _ _ |>.injective
  apply ModuleCat.hom_ext
  apply Derivation.liftKaehlerDifferential_unique
  ext a
  change (logAffineInv R A B y hy hr).val.app (op ⊤)
    ((tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom
      (_root_.Projective.CommonResidue.LogCotangent.ofKaehler R A y))).val.app (op ⊤)
        (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (KaehlerDifferential R A)) ⊤
          (KaehlerDifferential.D R A a))) =
    (ordinaryToLog (logAffineP R A) B).val.app (op ⊤)
      ((cotangentAffineIso R A).inv.val.app (op ⊤)
        (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (KaehlerDifferential R A)) ⊤
          (KaehlerDifferential.D R A a)))
  have h := ConcreteCategory.congr_hom (tilde.toOpen_map_app (R := CommRingCat.of A)
    (ModuleCat.ofHom (_root_.Projective.CommonResidue.LogCotangent.ofKaehler R A y)) ⊤)
      (KaehlerDifferential.D R A a)
  change (tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom
      (_root_.Projective.CommonResidue.LogCotangent.ofKaehler R A y))).val.app (op ⊤)
        (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (KaehlerDifferential R A)) ⊤
          (KaehlerDifferential.D R A a)) =
    tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) ⊤
      (_root_.Projective.CommonResidue.LogCotangent.d R A y a) at h
  rw [h, logAffineInv_d, cotangentAffineIso_inv_algebraMap, ordinaryToLog_d]

/-- The universal Cartier-frame cotangent sheaf has the algebraic affine presentation. -/
def logCotangentAffineIso :
    logCotangentSheaf (logAffineP R A) B ≅ logAffineTilde R A B y where
  hom := logAffineHom R A B y hy hr
  inv := logAffineInv R A B y hy hr
  hom_inv_id := by
    apply logCotangent_hom_ext_global (logAffineP R A) B (logAffineEquations A B y)
      (logAffineIdeals A B y hy) (logAffineRegular A B y hr)
    · intro U a
      change (logAffineInv R A B y hy hr).val.app U
        ((logAffineHom R A B y hy hr).val.app U (logCotangentD (logAffineP R A) B U a)) =
          logCotangentD (logAffineP R A) B U a
      rw [logAffineHom_d]
      have he : (cotangentAffineIso R A).hom ≫
          tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom
            (_root_.Projective.CommonResidue.LogCotangent.ofKaehler R A y)) ≫
          logAffineInv R A B y hy hr = ordinaryToLog (logAffineP R A) B := by
        rw [logAffineInv_ordinary, Iso.hom_inv_id_assoc]
      have h := congrArg (fun k : cotangentSheaf (logAffineP R A) ⟶
          logCotangentSheaf (logAffineP R A) B =>
        k.val.app U ((cotangentDerivation (logAffineP R A)).d a)) he
      change (logAffineInv R A B y hy hr).val.app U
        ((tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom
          (_root_.Projective.CommonResidue.LogCotangent.ofKaehler R A y))).val.app U
            ((cotangentAffineIso R A).hom.val.app U ((cotangentDerivation (logAffineP R A)).d
              a))) = _ at h
      rw [cotangentAffineIso_hom_d] at h
      exact h.trans (ordinaryToLog_d _ _ _ _)
    · intro j
      have h := logAffineHom_topValues R A B y hy hr (Finite.equivFin B.J j)
      have k := logAffineInv_dlog R A B y hy hr (Finite.equivFin B.J j)
      simp only [logCotangentAffineSymbol, logCotangentAffineFrame, Equiv.symm_apply_apply] at h k
      change (logAffineInv R A B y hy hr).val.app (op ⊤)
        ((logAffineHom R A B y hy hr).val.app (op ⊤) _) = _
      rw [h, k]
      rfl
  inv_hom_id := by
    apply (tilde.adjunction (R := CommRingCat.of A)).homEquiv _ _ |>.injective
    apply ModuleCat.hom_ext
    apply _root_.Projective.CommonResidue.LogCotangent.linearMap_ext_d
    · intro a
      change (logAffineHom R A B y hy hr).val.app (op ⊤)
        ((logAffineInv R A B y hy hr).val.app (op ⊤)
          (tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) ⊤
            (_root_.Projective.CommonResidue.LogCotangent.d R A y a))) =
        tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) ⊤
          (_root_.Projective.CommonResidue.LogCotangent.d R A y a)
      rw [logAffineInv_d, logAffineHom_d, logAffineOrdinary_algebraMap]
    · intro j
      change (logAffineHom R A B y hy hr).val.app (op ⊤)
        ((logAffineInv R A B y hy hr).val.app (op ⊤)
          (tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) ⊤
            (_root_.Projective.CommonResidue.LogCotangent.dlog R A y j))) =
        tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) ⊤
          (_root_.Projective.CommonResidue.LogCotangent.dlog R A y j)
      rw [logAffineInv_dlog, logAffineHom_topValues]

/-- In every degree the affine logarithmic sheaf is the tilde of algebraic logarithmic forms. -/
def omegaLog_affine (q : Nat) :
    omegaLog (logAffineP R A) B q ≅
      tilde (R := CommRingCat.of A)
        (ModuleCat.of A (_root_.Projective.CommonResidue.LogForms R A y q)) :=
  exteriorIso (logCotangentAffineIso R A B y hy hr) q ≪≫
    sheafExteriorTildeIso (logAffineModule R A B y) q

@[simp]
theorem logCotangentAffineIso_hom_d (U : (logAffineX A).Opens) (a : A) :
    (logCotangentAffineIso R A B y hy hr).hom.val.app (op U)
      (logCotangentD (logAffineP R A) B (op U)
        (algebraMap A ((logAffineX A).presheaf.obj (op U)) a)) =
      tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) U
        (_root_.Projective.CommonResidue.LogCotangent.d R A y a) := by
  exact (logAffineHom_d R A B y hy hr _ _).trans
    (logAffineOrdinary_algebraMap R A B y U a)

@[simp]
theorem logCotangentAffineIso_inv_d (U : (logAffineX A).Opens) (a : A) :
    (logCotangentAffineIso R A B y hy hr).inv.val.app (op U)
      (tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) U
        (_root_.Projective.CommonResidue.LogCotangent.d R A y a)) =
      logCotangentD (logAffineP R A) B (op U)
        (algebraMap A ((logAffineX A).presheaf.obj (op U)) a) :=
  logAffineInv_d R A B y hy hr U a

@[simp]
theorem logCotangentAffineIso_hom_dlog (U : (logAffineX A).Opens)
    (j : Fin (Nat.card B.J)) :
    (logCotangentAffineIso R A B y hy hr).hom.val.app (op U)
      (logCotangentDlog (logAffineP R A) B (op U)
        ((LogFrame.global (logAffineEquations A B y) (logAffineIdeals A B y hy)
          (logAffineRegular A B y hr) ((Finite.equivFin B.J).symm j)).restrict le_top)) =
      tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) U
        (_root_.Projective.CommonResidue.LogCotangent.dlog R A y j) := by
  have hn := (logCotangentDerivation (logAffineP R A) B).natural
    (homOfLE (le_top : U <= ⊤)).op
      (LogFrame.global (logAffineEquations A B y) (logAffineIdeals A B y hy)
        (logAffineRegular A B y hr) ((Finite.equivFin B.J).symm j))
  change (logCotangentSheaf (logAffineP R A) B).val.map
      (homOfLE (le_top : U <= ⊤)).op (logCotangentAffineSymbol R A B y hy hr j) =
    logCotangentDlog (logAffineP R A) B (op U)
      ((LogFrame.global (logAffineEquations A B y) (logAffineIdeals A B y hy)
        (logAffineRegular A B y hr) ((Finite.equivFin B.J).symm j)).restrict le_top) at hn
  change (logAffineHom R A B y hy hr).val.app (op U) _ = _
  rw [<- hn, PresheafOfModules.naturality_apply, logAffineHom_topValues]
  exact ConcreteCategory.congr_hom
    (tilde.toOpen_res (R := CommRingCat.of A) (logAffineModule R A B y) ⊤ U
      (homOfLE le_top)) _

@[simp]
theorem logCotangentAffineIso_inv_dlog (U : (logAffineX A).Opens)
    (j : Fin (Nat.card B.J)) :
    (logCotangentAffineIso R A B y hy hr).inv.val.app (op U)
      (tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) U
        (_root_.Projective.CommonResidue.LogCotangent.dlog R A y j)) =
      logCotangentDlog (logAffineP R A) B (op U)
        ((LogFrame.global (logAffineEquations A B y) (logAffineIdeals A B y hy)
          (logAffineRegular A B y hr) ((Finite.equivFin B.J).symm j)).restrict le_top) := by
  have h := congrArg ((logCotangentAffineIso R A B y hy hr).inv.val.app (op U))
    (logCotangentAffineIso_hom_dlog R A B y hy hr U j)
  have hid := ConcreteCategory.congr_hom
    (congrArg (fun k => k.val.app (op U)) (logCotangentAffineIso R A B y hy hr).hom_inv_id)
      (logCotangentDlog (logAffineP R A) B (op U)
        ((LogFrame.global (logAffineEquations A B y) (logAffineIdeals A B y hy)
          (logAffineRegular A B y hr) ((Finite.equivFin B.J).symm j)).restrict le_top))
  exact h.symm.trans hid

/-- The affine comparison sends every exterior generator to the same algebraic exterior product. -/
theorem omegaLog_affine_generator (q : Nat) (U : (logAffineX A).Opens)
    (w : Fin q -> logAffineModule R A B y) :
    (omegaLog_affine R A B y hy hr q).hom.val.app (op U)
      (sheafExteriorSection (logCotangentSheaf (logAffineP R A) B) q (op U)
        (fun j => (logCotangentAffineIso R A B y hy hr).inv.val.app (op U)
          (tilde.toOpen (R := CommRingCat.of A) (logAffineModule R A B y) U (w j)))) =
      tilde.toOpen (R := CommRingCat.of A) ((logAffineModule R A B y).exteriorPower q) U
        (exteriorPower.ιMulti A q w) := by
  change (sheafExteriorTildeIso (logAffineModule R A B y) q).hom.val.app (op U)
    ((sheafExteriorMap (logCotangentAffineIso R A B y hy hr).hom q).val.app (op U) _) = _
  rw [sheafExteriorMap_section]
  have hi (m : (logAffineTilde R A B y).val.obj (op U)) :
      (logCotangentAffineIso R A B y hy hr).hom.val.app (op U)
        ((logCotangentAffineIso R A B y hy hr).inv.val.app (op U) m) = m :=
    ConcreteCategory.congr_hom
      (congrArg (fun k => k.val.app (op U)) (logCotangentAffineIso R A B y hy hr).inv_hom_id) m
  simp only [hi]
  exact sheafExteriorTildeIso_hom_section (logAffineModule R A B y) q U w

/-- The affine identification respects multiplication of exterior forms. -/
theorem omegaLog_affine_wedge (p q : Nat) :
    omegaLogWedge (logAffineP R A) B p q ≫ (omegaLog_affine R A B y hy hr (p + q)).hom =
      sheafTensorMap (omegaLog_affine R A B y hy hr p).hom
        (omegaLog_affine R A B y hy hr q).hom ≫
        (sheafTensorTildeIso ((logAffineModule R A B y).exteriorPower p)
          ((logAffineModule R A B y).exteriorPower q)).hom ≫
        tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.lift
          (DirectSum.gMulLHom A (fun i : Nat => ⋀[A]^i (logAffineModule R A B y))))) := by
  change sheafExteriorWedge (logCotangentSheaf (logAffineP R A) B) p q ≫
    (sheafExteriorMap (logCotangentAffineIso R A B y hy hr).hom (p + q) ≫
      (sheafExteriorTildeIso (logAffineModule R A B y) (p + q)).hom) = _
  rw [<- Category.assoc, <- sheafExteriorWedge_naturality, Category.assoc,
    sheafExteriorTildeIso_wedge]
  dsimp only [omegaLog_affine, exteriorIso, Iso.trans_hom]
  rw [sheafTensorMap_comp, Category.assoc]

theorem omegaLog_affine_zero :
    (omegaLog_affine R A B y hy hr 0).hom ≫
      tilde.map (R := CommRingCat.of A)
        (exteriorPower.zeroEquiv A (logAffineModule R A B y)).toModuleIso.hom ≫
        (tildeSelf (R := CommRingCat.of A)).hom = (omegaLog_zero (logAffineP R A) B).hom := by
  change sheafExteriorMap (logCotangentAffineIso R A B y hy hr).hom 0 ≫
    ((sheafExteriorTildeIso (logAffineModule R A B y) 0).hom ≫
      tilde.map (R := CommRingCat.of A)
        (exteriorPower.zeroEquiv A (logAffineModule R A B y)).toModuleIso.hom ≫
        (tildeSelf (R := CommRingCat.of A)).hom) = _
  rw [sheafExteriorTildeIso_zero, sheafExteriorMap_zero]
  rfl

theorem omegaLog_affine_one :
    (omegaLog_affine R A B y hy hr 1).hom ≫
      tilde.map (R := CommRingCat.of A)
        (exteriorPower.oneEquiv A (logAffineModule R A B y)).toModuleIso.hom =
      (omegaLogOneIso (logAffineP R A) B).hom ≫ (logCotangentAffineIso R A B y hy hr).hom := by
  change (sheafExteriorMap (logCotangentAffineIso R A B y hy hr).hom 1 ≫
    (sheafExteriorTildeIso (logAffineModule R A B y) 1).hom) ≫ _ = _
  rw [Category.assoc, sheafExteriorTildeIso_one, sheafExteriorMap_one]
  rfl

/-- Global sections of the affine cotangent comparison retain the algebraic generators. -/
def logCotangentAffineSections : logAffineTop R A B ≃ₗ[A] logAffineModule R A B y :=
  (((moduleSpecΓFunctor (R := CommRingCat.of A)).mapIso
    (logCotangentAffineIso R A B y hy hr)) ≪≫
      (tilde.isoTop (R := CommRingCat.of A) (logAffineModule R A B y)).symm).toLinearEquiv

@[simp]
theorem logCotangentAffineSections_d (a : A) :
    logCotangentAffineSections R A B y hy hr
      (logCotangentD (logAffineP R A) B (op ⊤)
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
      _root_.Projective.CommonResidue.LogCotangent.d R A y a := by
  change (tilde.isoTop (R := CommRingCat.of A) (logAffineModule R A B y)).inv
    ((logAffineHom R A B y hy hr).val.app (op ⊤) _) = _
  rw [logAffineHom_d, logAffineOrdinary_top]
  exact (tilde.isoTop (R := CommRingCat.of A) (logAffineModule R A B
    y)).toLinearEquiv.symm_apply_apply _

@[simp]
theorem logCotangentAffineSections_dlog (j : Fin (Nat.card B.J)) :
    logCotangentAffineSections R A B y hy hr (logCotangentAffineSymbol R A B y hy hr j) =
      _root_.Projective.CommonResidue.LogCotangent.dlog R A y j := by
  change (tilde.isoTop (R := CommRingCat.of A) (logAffineModule R A B y)).inv
    ((logAffineHom R A B y hy hr).val.app (op ⊤) _) = _
  rw [logAffineHom_topValues]
  exact (tilde.isoTop (R := CommRingCat.of A) (logAffineModule R A B
    y)).toLinearEquiv.symm_apply_apply _

variable {σ : Type} (b : Module.Basis σ A (KaehlerDifferential R A))
  (e : Fin (Nat.card B.J) ↪ σ) (x : σ -> A)
  (hb : forall j, b j = KaehlerDifferential.D R A (x j)) (hxy : forall i, y i = x (e i))

/-- An ordinary coordinate chart gives the dlog and ordinary-differential basis on the actual
  sheaf. -/
def logCotangentAffineBasis : Module.Basis σ A (logAffineTop R A B) :=
  (_root_.Projective.CommonResidue.logBasis y b e x hb hxy).map
    (logCotangentAffineSections R A B y hy hr).symm

@[simp]
theorem logCotangentAffineBasis_boundary (i : Fin (Nat.card B.J)) :
    logCotangentAffineBasis R A B y hy hr b e x hb hxy (e i) =
      logCotangentAffineSymbol R A B y hy hr i := by
  change (logCotangentAffineSections R A B y hy hr).symm
    (_root_.Projective.CommonResidue.logBasis y b e x hb hxy (e i)) = _
  rw [_root_.Projective.CommonResidue.logBasis_boundary]
  apply (logCotangentAffineSections R A B y hy hr).injective
  rw [LinearEquiv.apply_symm_apply, logCotangentAffineSections_dlog]

theorem logCotangentAffineBasis_complement (j : σ) (hj : j ∉ Set.range e) :
    logCotangentAffineBasis R A B y hy hr b e x hb hxy j =
      logCotangentD (logAffineP R A) B (op ⊤)
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (x j)) := by
  change (logCotangentAffineSections R A B y hy hr).symm
    (_root_.Projective.CommonResidue.logBasis y b e x hb hxy j) = _
  rw [_root_.Projective.CommonResidue.logBasis_complement _ _ _ _ _ _ j hj, hb j]
  apply (logCotangentAffineSections R A B y hy hr).injective
  rw [LinearEquiv.apply_symm_apply, logCotangentAffineSections_d]
  rfl

/-- Global sections in every exterior degree agree with the algebraic affine forms. -/
def omegaLogAffineSections (q : Nat) :
    (moduleSpecΓFunctor (R := CommRingCat.of A)).obj (omegaLog (logAffineP R A) B q) ≃ₗ[A]
      _root_.Projective.CommonResidue.LogForms R A y q :=
  (((moduleSpecΓFunctor (R := CommRingCat.of A)).mapIso
    (omegaLog_affine R A B y hy hr q)) ≪≫
      (tilde.isoTop (R := CommRingCat.of A) ((logAffineModule R A B y).exteriorPower
        q)).symm).toLinearEquiv

variable [LinearOrder σ]

/-- Exterior powers of the coordinate basis give bases of the actual affine logarithmic forms. -/
def omegaLogAffineBasis (q : Nat) : Module.Basis (Set.powersetCard σ q) A
    ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj (omegaLog (logAffineP R A) B q)) :=
  ((_root_.Projective.CommonResidue.logBasis y b e x hb hxy).exteriorPower q).map
    (omegaLogAffineSections R A B y hy hr q).symm

end Affine

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)


@[ext]
private structure LogEquation (U : X.Opens) where
  label : Fin (Nat.card B.J)
  value : X.presheaf.obj (op U)
  ideal (V : X.affineOpens) (h : V.1 <= U) :
    (B.component ((Finite.equivFin B.J).symm label)).val.ideal V =
      Ideal.span {X.presheaf.map (homOfLE h).op value}
  regular (V : X.affineOpens) (h : V.1 <= U) :
    Function.Injective (fun a => X.presheaf.map (homOfLE h).op value * a)

namespace LogEquation
variable {B} {U : X.Opens} (t : LogEquation B U)

private def frame (V : X.affineOpens) (h : V.1 <= U) : LogFrame B V.1 where
  label := t.label
  domain := V
  equation := X.presheaf.map (homOfLE h).op t.value
  ideal := t.ideal V h
  regular := t.regular V h
  contains := le_rfl

private theorem frame_value (V : X.affineOpens) (h : V.1 <= U) {W : X.Opens} (k : W <= V.1) :
    ((t.frame V h).restrict k).value = X.presheaf.map (homOfLE (k.trans h)).op t.value := by
  simp only [LogFrame.value, LogFrame.restrict, frame, <- CommRingCat.comp_apply,
    <- CategoryTheory.Functor.map_comp]
  rfl

private abbrev affineCover := {V : X.affineOpens // V.1 <= U}

private theorem cover : U <= ⨆ V : affineCover (U := U), V.val.1 := by
  intro x hx
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, hVU⟩, hxV⟩

private def sections (V : affineCover (U := U)) :
    (logCotangentSheaf pX B).val.obj (op V.val.1) :=
  logCotangentDlog pX B (op V.val.1) (t.frame V.val V.property)

private theorem compatible (V W : affineCover (U := U)) :
    (logCotangentSheaf pX B).val.map (homOfLE (inf_le_left : V.val.1 ⊓ W.val.1 <= V.val.1)).op
      (sections pX t V) =
    (logCotangentSheaf pX B).val.map (homOfLE (inf_le_right : V.val.1 ⊓ W.val.1 <= W.val.1)).op
      (sections pX t W) := by
  have he : ((t.frame V.val V.property).restrict inf_le_left).value =
      (1 : X.presheaf.obj (op (V.val.1 ⊓ W.val.1))) *
        ((t.frame W.val W.property).restrict inf_le_right).value := by
    rw [t.frame_value, t.frame_value, one_mul]
  change (logCotangentSheaf pX B).val.map
      (homOfLE (inf_le_left : V.val.1 ⊓ W.val.1 <= V.val.1)).op
        ((logCotangentDerivation pX B).logValue (op V.val.1) (t.frame V.val V.property)) =
    (logCotangentSheaf pX B).val.map
      (homOfLE (inf_le_right : V.val.1 ⊓ W.val.1 <= W.val.1)).op
        ((logCotangentDerivation pX B).logValue (op W.val.1) (t.frame W.val W.property))
  rw [(logCotangentDerivation pX B).natural, (logCotangentDerivation pX B).natural]
  have h := (logCotangentDerivation pX B).unitChange _
    ((t.frame V.val V.property).restrict inf_le_left)
    ((t.frame W.val W.property).restrict inf_le_right) rfl 1 he
  simpa only [inv_one, Units.val_one, PresheafOfModulesOfCommRing.Derivation.d_one,
    smul_zero, add_zero] using h

private theorem dlog_exists : Exists fun s : (logCotangentSheaf pX B).val.obj (op U) =>
    forall V : affineCover (U := U),
      (logCotangentSheaf pX B).val.map (homOfLE V.property).op s = sections pX t V := by
  let F := (baseLinear pX).obj (logCotangentSheaf pX B)
  have h := F.existsUnique_gluing' (fun V : affineCover (U := U) => V.val.1) U
    (fun V => homOfLE V.property) cover (sections pX t) (by
      intro V W
      exact compatible pX t V W)
  obtain ⟨s, hs, _⟩ := h
  exact ⟨s, hs⟩

private def dlog : (logCotangentSheaf pX B).val.obj (op U) := (dlog_exists pX t).choose

private theorem dlog_affine (V : X.affineOpens) (h : V.1 <= U) :
    (logCotangentSheaf pX B).val.map (homOfLE h).op (dlog pX t) =
      logCotangentDlog pX B (op V.1) (t.frame V h) :=
  (dlog_exists pX t).choose_spec ⟨V, h⟩

private def restrict {V : X.Opens} (h : V <= U) : LogEquation B V where
  label := t.label
  value := X.presheaf.map (homOfLE h).op t.value
  ideal W k := by
    have hh := t.ideal W (k.trans h)
    have hi : (homOfLE h).op ≫ (homOfLE k).op = (homOfLE (k.trans h)).op :=
      Subsingleton.elim _ _
    simpa only [<- CommRingCat.comp_apply, <- CategoryTheory.Functor.map_comp, hi] using hh
  regular W k := by
    have hh := t.regular W (k.trans h)
    have hi : (homOfLE h).op ≫ (homOfLE k).op = (homOfLE (k.trans h)).op :=
      Subsingleton.elim _ _
    simpa only [<- CommRingCat.comp_apply, <- CategoryTheory.Functor.map_comp, hi] using hh

private theorem frame_restrict {V : X.Opens} (h : V <= U) (W : X.affineOpens) (k : W.1 <= V) :
    (t.restrict h).frame W k = t.frame W (k.trans h) := by
  dsimp only [restrict, frame]
  congr 1
  rw [<- CommRingCat.comp_apply, <- CategoryTheory.Functor.map_comp]
  rfl

private theorem dlog_restrict {V : X.Opens} (h : V <= U) :
    (t.restrict h).dlog pX = (logCotangentSheaf pX B).val.map (homOfLE h).op (t.dlog pX) := by
  let F := (baseLinear pX).obj (logCotangentSheaf pX B)
  refine F.eq_of_locally_eq' (fun W : affineCover (U := V) => W.val.1) V
    (fun W => homOfLE W.property) cover _ _ ?_
  intro W
  change (logCotangentSheaf pX B).val.map (homOfLE W.property).op ((t.restrict h).dlog pX) =
    (logCotangentSheaf pX B).val.map (homOfLE W.property).op
      ((logCotangentSheaf pX B).val.map (homOfLE h).op (t.dlog pX))
  rw [dlog_affine, <- PresheafOfModules.map_comp_apply]
  have hi : (homOfLE h).op ≫ (homOfLE W.property).op =
      (homOfLE (W.property.trans h)).op := Subsingleton.elim _ _
  rw [hi, dlog_affine, frame_restrict]

private theorem frame_value_self (V : X.affineOpens) (h : V.1 <= U) :
    (t.frame V h).value = X.presheaf.map (homOfLE h).op t.value := by
  change X.presheaf.map (𝟙 (op V.1)) _ = _
  rw [CategoryTheory.Functor.map_id]
  rfl

private theorem boundary : t.value • t.dlog pX = logCotangentD pX B (op U) t.value := by
  let F := (baseLinear pX).obj (logCotangentSheaf pX B)
  refine F.eq_of_locally_eq' (fun W : affineCover (U := U) => W.val.1) U
    (fun W => homOfLE W.property) cover _ _ ?_
  intro W
  change (logCotangentSheaf pX B).val.map (homOfLE W.property).op
      (t.value • t.dlog pX) =
    (logCotangentSheaf pX B).val.map (homOfLE W.property).op
      (logCotangentD pX B (op U) t.value)
  rw [PresheafOfModules.map_smul, dlog_affine]
  have hd := (logCotangentDerivation pX B).ordinary.d_map (homOfLE W.property).op t.value
  change logCotangentD pX B (op W.val.1) (X.presheaf.map (homOfLE W.property).op t.value) =
    (logCotangentSheaf pX B).val.map (homOfLE W.property).op
      (logCotangentD pX B (op U) t.value) at hd
  rw [<- hd]
  have hh := (logCotangentDerivation pX B).boundary (op W.val.1) (t.frame W.val W.property)
  change (t.frame W.val W.property).value •
      logCotangentDlog pX B (op W.val.1) (t.frame W.val W.property) =
    logCotangentD pX B (op W.val.1) (t.frame W.val W.property).value at hh
  rw [frame_value_self] at hh
  exact hh

private theorem unitChange (s : LogEquation B U) (hl : t.label = s.label)
    (u : (X.presheaf.obj (op U))ˣ)
    (he : t.value = (u : X.presheaf.obj (op U)) * s.value) :
    t.dlog pX = s.dlog pX + (↑u⁻¹ : X.presheaf.obj (op U)) •
      logCotangentD pX B (op U) (u : X.presheaf.obj (op U)) := by
  let F := (baseLinear pX).obj (logCotangentSheaf pX B)
  refine F.eq_of_locally_eq' (fun W : affineCover (U := U) => W.val.1) U
    (fun W => homOfLE W.property) cover _ _ ?_
  intro W
  change (logCotangentSheaf pX B).val.map (homOfLE W.property).op (t.dlog pX) =
    (logCotangentSheaf pX B).val.map (homOfLE W.property).op
      (s.dlog pX + (↑u⁻¹ : X.presheaf.obj (op U)) •
        logCotangentD pX B (op U) (u : X.presheaf.obj (op U)))
  rw [map_add, PresheafOfModules.map_smul, dlog_affine, dlog_affine]
  let uW := Units.map (X.presheaf.map (homOfLE W.property).op).hom.toMonoidHom u
  have heW : (t.frame W.val W.property).value =
      (uW : X.presheaf.obj (op W.val.1)) * (s.frame W.val W.property).value := by
    rw [frame_value_self, frame_value_self]
    simpa only [uW, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      CommRingCat.Hom.hom, map_mul] using
      congrArg (X.presheaf.map (homOfLE W.property).op) he
  have hd := (logCotangentDerivation pX B).ordinary.d_map (homOfLE W.property).op
    (u : X.presheaf.obj (op U))
  change logCotangentD pX B (op W.val.1)
      (X.presheaf.map (homOfLE W.property).op (u : X.presheaf.obj (op U))) =
    (logCotangentSheaf pX B).val.map (homOfLE W.property).op
      (logCotangentD pX B (op U) (u : X.presheaf.obj (op U))) at hd
  rw [<- hd]
  have hh := (logCotangentDerivation pX B).unitChange (op W.val.1)
    (t.frame W.val W.property) (s.frame W.val W.property) hl uW heW
  change logCotangentDlog pX B (op W.val.1) (t.frame W.val W.property) =
    logCotangentDlog pX B (op W.val.1) (s.frame W.val W.property) +
      (↑uW⁻¹ : X.presheaf.obj (op W.val.1)) •
        logCotangentD pX B (op W.val.1) (uW : X.presheaf.obj (op W.val.1)) at hh
  exact hh

end LogEquation
end Projective.GeometricCohomology

noncomputable section
namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R))

include pX in
private theorem logCartierGeneratorRegular (D : EffectiveCartierData X) (V : X.affineOpens)
    (t : X.presheaf.obj (op V.1)) (ht : D.val.ideal V = Ideal.span {t}) :
    Function.Injective (fun a => t * a) := by
  have localRegular : forall x : V.1, Exists fun W : X.affineOpens =>
      And ((x : X) ∈ W.1) (Exists fun h : W.1 <= V.1 =>
        Function.Injective (fun a => X.presheaf.map (homOfLE h).op t * a)) := by
    intro x
    obtain ⟨Z, hxZ, s, hs, hrs⟩ := D.property x
    obtain ⟨W, hW, hxW, hWZV⟩ := exists_isAffineOpen_mem_and_subset
      (show (x : X) ∈ Z.1 ⊓ V.1 from ⟨hxZ, x.property⟩)
    let Wa : X.affineOpens := ⟨W, hW⟩
    have hWZ : W <= Z.1 := hWZV.trans inf_le_left
    have hWV : W <= V.1 := hWZV.trans inf_le_right
    let sW := X.presheaf.map (homOfLE hWZ).op s
    let tW := X.presheaf.map (homOfLE hWV).op t
    have hrsW : Function.Injective (fun a => sW * a) := logRegularAffineRestriction Z Wa hWZ s hrs
    have hsW : D.val.ideal Wa = Ideal.span {sW} := by
      rw [<- D.val.map_ideal (U := Wa) (V := Z) hWZ, hs, Ideal.map_span]
      simp only [Set.image_singleton]
      rfl
    have htW : D.val.ideal Wa = Ideal.span {tW} := by
      rw [<- D.val.map_ideal (U := Wa) (V := V) hWV, ht, Ideal.map_span]
      simp only [Set.image_singleton]
      rfl
    have he : Ideal.span {sW} = Ideal.span {tW} := hsW.symm.trans htW
    obtain ⟨u, hu⟩ := logRegularGeneratorsAssociated sW tW hrsW he
    refine ⟨Wa, hxW, hWV, ?_⟩
    intro a b hab
    apply hrsW
    have hh := congrArg (fun z => (↑u⁻¹ : X.presheaf.obj (op W)) * z) hab
    change (↑u⁻¹ : X.presheaf.obj (op W)) * (tW * a) =
      (↑u⁻¹ : X.presheaf.obj (op W)) * (tW * b) at hh
    rw [hu] at hh
    simpa only [<- mul_assoc, Units.inv_mul, one_mul] using hh
  choose W hx hWV hreg using localRegular
  intro a b hab
  refine ((baseLinear pX).obj (SheafOfModules.unit X.ringCatSheaf)).eq_of_locally_eq'
    (fun x : V.1 => (W x).1) V.1 (fun x => homOfLE (hWV x)) ?_ a b ?_
  · intro x hxV
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hxV⟩, hx ⟨x, hxV⟩⟩
  · intro x
    change X.presheaf.map (homOfLE (hWV x)).op a = X.presheaf.map (homOfLE (hWV x)).op b
    apply hreg x
    simpa only [map_mul] using congrArg (X.presheaf.map (homOfLE (hWV x)).op) hab

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
private abbrev logOpenInclusion {X : Scheme.{0}} (U : X.Opens) :
    Quiver.Hom U.toScheme X := CategoryTheory.over U.toScheme X

private instance {X : Scheme.{0}} (U : X.Opens) : IsOpenImmersion (logOpenInclusion U) :=
  by
    rw [logOpenInclusion, Scheme.Opens.over_def]
    infer_instance
private theorem logIdealComapTop {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y]
    (I : Y.IdealSheafData) (f : Quiver.Hom X Y) :
    (I.comap f).ideal (Subtype.mk Top.top (isAffineOpen_top X)) =
      (I.ideal (Subtype.mk Top.top (isAffineOpen_top Y))).map f.appTop.hom := by
  apply le_antisymm
  next =>
    have h : I.comap f <= Scheme.IdealSheafData.ofIdealTop
        ((I.ideal (Subtype.mk Top.top (isAffineOpen_top Y))).map f.appTop.hom) := by
      rw [<- Scheme.IdealSheafData.le_map_iff_comap_le]
      apply Scheme.IdealSheafData.le_of_isAffine
      rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
      convert! (Ideal.le_comap_map (I := I.ideal (Subtype.mk Top.top (isAffineOpen_top Y)))
        (f := f.appTop.hom)) using 1
      simp
    simpa using h (Subtype.mk Top.top (isAffineOpen_top X))
  next =>
    rw [Ideal.map_le_iff_le_comap]
    have h := I.le_map_comap f
    have hh := h (Subtype.mk Top.top (isAffineOpen_top Y))
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom] at hh
    exact hh

private theorem logIdealComapOpenTop {X : Scheme.{0}} (I : X.IdealSheafData)
    (U : X.affineOpens) :
    (I.comap (logOpenInclusion U.1)).ideal
        (show U.1.toScheme.affineOpens from Subtype.mk Top.top (isAffineOpen_top U.1.toScheme)) =
      (I.ideal U).map U.1.topIso.inv.hom := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have hIso : (logOpenInclusion U.1).appIso (Top.top : U.1.toScheme.Opens) = Iso.refl _ :=
    X.ofRestrict_appIso _ _
  rw [hIso]
  simp only [Iso.refl_inv]
  have himage : (logOpenInclusion U.1).opensFunctor.obj Top.top = U.1 :=
    U.1.isOpenEmbedding_obj_top
  convert! (I.map_ideal
    (U := Subtype.mk ((logOpenInclusion U.1).opensFunctor.obj Top.top)
      ((isAffineOpen_top U.1.toScheme).image_of_isOpenImmersion
        (logOpenInclusion U.1)))
    (V := U) (show (Subtype.mk _ _ : X.affineOpens) <= U from himage.le)).symm using 1

private theorem logIdealComapAffine {X Y : Scheme.{0}} (I : Y.IdealSheafData)
    (f : Quiver.Hom X Y) (U : Y.affineOpens) (V : X.affineOpens)
    (e : V.1 <= (TopologicalSpace.Opens.map f.base).obj U.1) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U V e).hom := by
  have h := logIdealComapTop (I.comap (logOpenInclusion U.1)) (f.resLE U V e)
  have he : CategoryStruct.comp (f.resLE U V e) (logOpenInclusion U.1) =
      CategoryStruct.comp (logOpenInclusion V.1) f := by simp [logOpenInclusion]
  rw [<- Scheme.IdealSheafData.comap_comp, he,
    Scheme.IdealSheafData.comap_comp, logIdealComapOpenTop, logIdealComapOpenTop] at h
  have hh := congrArg (Ideal.map V.1.topIso.hom.hom) h
  simp only [Ideal.map_map, <- CommRingCat.hom_comp, Scheme.Hom.appTop,
    Scheme.Hom.resLE_app_top, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, CommRingCat.hom_id, Ideal.map_id] at hh
  exact hh

universe w
variable {R : Type} [CommRing R] {X Y : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (i : Y ⟶ X)
  (B : LabelledCartierBoundary.{0, w} X)
  (h : forall j, IsEffectiveCartierIdeal Y ((B.component j).val.comap i))

private theorem logPullbackFrameIdeal {U : X.Opens} (f : LogFrame B U)
    (V : Y.affineOpens) (k : V.1 <= i ⁻¹ᵁ U) :
    ((restrictBoundary B i h).component ((Finite.equivFin B.J).symm f.label)).val.ideal V =
      Ideal.span {i.appLE U V k f.value} := by
  let e : V.1 <= i ⁻¹ᵁ f.domain.1 :=
    k.trans ((TopologicalSpace.Opens.map i.base).map (homOfLE f.contains)).le
  change ((B.component ((Finite.equivFin B.J).symm f.label)).val.comap i).ideal V = _
  rw [logIdealComapAffine _ i f.domain V e, f.ideal, Ideal.map_span]
  simp only [Set.image_singleton]
  have he : i.appLE U V k f.value = i.appLE f.domain.1 V e f.equation := by
    exact ConcreteCategory.congr_hom (i.map_appLE k (homOfLE f.contains).op) f.equation
  rw [he]

/-- Pull an actual frame back to an affine open on which its equation is defined. -/
def LogFrame.pullbackAffine {U : X.Opens} (f : LogFrame B U)
    (V : Y.affineOpens) (k : V.1 <= i ⁻¹ᵁ U) : LogFrame (restrictBoundary B i h) V.1 where
  label := f.label
  domain := V
  equation := i.appLE U V k f.value
  ideal := logPullbackFrameIdeal i B h f V k
  regular := logCartierGeneratorRegular (i ≫ pX)
    ((restrictBoundary B i h).component ((Finite.equivFin B.J).symm f.label)) V
      (i.appLE U V k f.value) (logPullbackFrameIdeal i B h f V k)
  contains := le_rfl

private def pullbackEquation {U : X.Opens} (f : LogFrame B U) :
    LogEquation (restrictBoundary B i h) (i ⁻¹ᵁ U) where
  label := f.label
  value := i.app U f.value
  ideal V k := by
    exact (f.pullbackAffine pX i B h V k).ideal
  regular V k := by
    exact (f.pullbackAffine pX i B h V k).regular

private theorem pullbackEquation_natural {U V : X.Opensᵒᵖ} (a : U ⟶ V)
    (f : LogFrame B U.unop) :
    pullbackEquation pX i B h (f.restrict (leOfHom a.unop)) =
      (pullbackEquation pX i B h f).restrict
        ((TopologicalSpace.Opens.map i.base).map a.unop).le := by
  apply LogEquation.ext
  · rfl
  · change i.app V.unop ((f.restrict (leOfHom a.unop)).value) =
      Y.presheaf.map (homOfLE ((TopologicalSpace.Opens.map i.base).map a.unop).le).op
        (i.app U.unop f.value)
    rw [LogFrame.value_restrict]
    have hs : (homOfLE (leOfHom a.unop)).op = a := Subsingleton.elim _ _
    rw [hs]
    exact ConcreteCategory.congr_hom (i.naturality a) f.value

private def logPullOrdinary :
    PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf)
      ((Scheme.Modules.pushforward i).obj
        (logCotangentSheaf (i ≫ pX) (restrictBoundary B i h))).val (baseScalars pX) :=
  cotangentHomEquiv pX _
    (cotangentPushforward pX (i ≫ pX) i rfl ≫
      (Scheme.Modules.pushforward i).map (ordinaryToLog (i ≫ pX) (restrictBoundary B i h)))

private theorem logPullOrdinary_d (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (logPullOrdinary pX i B h).d a =
      logCotangentD (i ≫ pX) (restrictBoundary B i h) (op (i ⁻¹ᵁ U.unop))
        (i.app U.unop a) := by
  rw [logPullOrdinary, cotangentHomEquiv_apply]
  change (ordinaryToLog (i ≫ pX) (restrictBoundary B i h)).val.app (op (i ⁻¹ᵁ U.unop))
    ((cotangentPushforward pX (i ≫ pX) i rfl).val.app U ((cotangentDerivation pX).d a)) = _
  rw [cotangentPushforward_d, ordinaryToLog_d]

private def logPullDerivation : LogDerivation pX B
    ((Scheme.Modules.pushforward i).obj
      (logCotangentSheaf (i ≫ pX) (restrictBoundary B i h))) where
  ordinary := logPullOrdinary pX i B h
  logValue U f := (pullbackEquation pX i B h f).dlog (i ≫ pX)
  natural {U V} a f := by
    change (logCotangentSheaf (i ≫ pX) (restrictBoundary B i h)).val.map
      ((TopologicalSpace.Opens.map i.base).map a.unop).op
        ((pullbackEquation pX i B h f).dlog (i ≫ pX)) = _
    rw [pullbackEquation_natural pX i B h a f, LogEquation.dlog_restrict]
    have ha : (homOfLE ((TopologicalSpace.Opens.map i.base).map a.unop).le).op =
        ((TopologicalSpace.Opens.map i.base).map a.unop).op := Subsingleton.elim _ _
    rw [ha]
  boundary U f := by
    rw [logPullOrdinary_d]
    change i.app U.unop f.value • (pullbackEquation pX i B h f).dlog (i ≫ pX) = _
    exact LogEquation.boundary (i ≫ pX) (pullbackEquation pX i B h f)
  unitChange U f g hl u he := by
    rw [logPullOrdinary_d]
    let ui := Units.map (i.app U.unop).hom.toMonoidHom u
    have hei : (pullbackEquation pX i B h f).value =
        (ui : Y.presheaf.obj (op (i ⁻¹ᵁ U.unop))) * (pullbackEquation pX i B h g).value := by
      simpa only [pullbackEquation, ui, Units.coe_map, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_coe, CommRingCat.Hom.hom, map_mul] using congrArg (i.app U.unop) he
    have hh := LogEquation.unitChange (i ≫ pX) (pullbackEquation pX i B h f)
      (pullbackEquation pX i B h g) hl ui hei
    exact hh

/-- The logarithmic derivation pulls back along the actual map of schemes. -/
def logCotangentPushforward : logCotangentSheaf pX B ⟶
    (Scheme.Modules.pushforward i).obj (logCotangentSheaf (i ≫ pX) (restrictBoundary B i h)) :=
  logCotangentDesc (logPullDerivation pX i B h)

/-- Pullback of logarithmic forms along a map whose comapped components remain Cartier. -/
def omegaLog_restrictBoundary (pX : X ⟶ Spec (CommRingCat.of R))
    (B : LabelledCartierBoundary.{0, w} X) (i : Y ⟶ X)
    (h : forall j, IsEffectiveCartierIdeal Y ((B.component j).val.comap i)) (q : Nat) :
    (Scheme.Modules.pullback i).obj (omegaLog pX B q) ⟶
      omegaLog (i ≫ pX) (restrictBoundary B i h) q :=
  ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).symm
    (sheafExteriorPushforward i (logCotangentPushforward pX i B h) q)

@[simp]
theorem logCotangentPushforward_d (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (logCotangentPushforward pX i B h).val.app U (logCotangentD pX B U a) =
      logCotangentD (i ≫ pX) (restrictBoundary B i h) (op (i ⁻¹ᵁ U.unop))
        (i.app U.unop a) := by
  rw [logCotangentPushforward, logCotangentDesc_d]
  exact logPullOrdinary_d pX i B h U a

private theorem logCotangentPushforward_dlog (U : X.Opensᵒᵖ) (f : LogFrame B U.unop) :
    (logCotangentPushforward pX i B h).val.app U (logCotangentDlog pX B U f) =
      (pullbackEquation pX i B h f).dlog (i ≫ pX) :=
  logCotangentDesc_dlog _ U f

theorem logCotangentPushforward_dlog_affine (U : X.Opensᵒᵖ) (f : LogFrame B U.unop)
    (V : Y.affineOpens) (k : V.1 <= i ⁻¹ᵁ U.unop) :
    (logCotangentSheaf (i ≫ pX) (restrictBoundary B i h)).val.map (homOfLE k).op
      ((logCotangentPushforward pX i B h).val.app U (logCotangentDlog pX B U f)) =
        logCotangentDlog (i ≫ pX) (restrictBoundary B i h) (op V.1)
          (f.pullbackAffine pX i B h V k) := by
  rw [logCotangentPushforward_dlog, LogEquation.dlog_affine]
  rfl

theorem logCotangentPushforward_conormal (U : X.Opensᵒᵖ) (a : X.presheaf.obj U)
    (ha : i.app U.unop a = 0) :
    (logCotangentPushforward pX i B h).val.app U (logCotangentD pX B U a) = 0 := by
  rw [logCotangentPushforward_d, ha]
  exact (logCotangentDerivation (i ≫ pX) (restrictBoundary B i h)).ordinary.d.map_zero

theorem omegaLog_restrictBoundary_adjoint (q : Nat) :
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (omegaLog pX B q) ≫
      (Scheme.Modules.pushforward i).map (omegaLog_restrictBoundary pX B i h q) =
        sheafExteriorPushforward i (logCotangentPushforward pX i B h) q := by
  change (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
    (omegaLog_restrictBoundary pX B i h q) = _
  exact Equiv.apply_symm_apply _ _

theorem omegaLog_restrictBoundary_section (q : Nat) (U : X.Opensᵒᵖ)
    (v : Fin q -> (logCotangentSheaf pX B).val.obj U) :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (omegaLog pX B q) ≫
      (Scheme.Modules.pushforward i).map (omegaLog_restrictBoundary pX B i h q)).val.app U
        (sheafExteriorSection (logCotangentSheaf pX B) q U v) =
      sheafExteriorSection (logCotangentSheaf (i ≫ pX) (restrictBoundary B i h)) q
        (op (i ⁻¹ᵁ U.unop)) (fun j => (logCotangentPushforward pX i B h).val.app U (v j)) := by
  rw [omegaLog_restrictBoundary_adjoint]
  exact sheafExteriorPushforward_section i (logCotangentPushforward pX i B h) q U v

/-- The degree-one morphism adjoint to the pulled-back logarithmic derivation. -/
def logCotangentPullback :
    (Scheme.Modules.pullback i).obj (logCotangentSheaf pX B) ⟶
      logCotangentSheaf (i ≫ pX) (restrictBoundary B i h) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).symm
    (logCotangentPushforward pX i B h)

theorem omegaLog_restrictBoundary_exterior (q : Nat) :
    omegaLog_restrictBoundary pX B i h q =
      (sheafExteriorPullbackIso i (logCotangentSheaf pX B) q).hom ≫
        sheafExteriorMap (logCotangentPullback pX i B h) q := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).injective
  rw [show (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
    (omegaLog_restrictBoundary pX B i h q) =
      sheafExteriorPushforward i (logCotangentPushforward pX i B h) q from
        omegaLog_restrictBoundary_adjoint pX i B h q]
  change sheafExteriorPushforward i (logCotangentPushforward pX i B h) q =
    (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
      (sheafExteriorPullbackHom i (logCotangentSheaf pX B) q ≫
        sheafExteriorMap (logCotangentPullback pX i B h) q)
  rw [homEquiv_sheafExteriorPullbackHom_comp, logCotangentPullback, Equiv.apply_symm_apply]

theorem omegaLog_restrictBoundary_wedge (p q : Nat) :
    (Scheme.Modules.pullback i).map (omegaLogWedge pX B p q) ≫
      omegaLog_restrictBoundary pX B i h (p + q) =
    (sheafTensorPullbackIso i (omegaLog pX B p) (omegaLog pX B q)).hom ≫
      sheafTensorMap (omegaLog_restrictBoundary pX B i h p)
        (omegaLog_restrictBoundary pX B i h q) ≫
        omegaLogWedge (i ≫ pX) (restrictBoundary B i h) p q := by
  rw [omegaLog_restrictBoundary_exterior, omegaLog_restrictBoundary_exterior,
    omegaLog_restrictBoundary_exterior]
  change (Scheme.Modules.pullback i).map (sheafExteriorWedge (logCotangentSheaf pX B) p q) ≫
    ((sheafExteriorPullbackIso i (logCotangentSheaf pX B) (p + q)).hom ≫
      sheafExteriorMap (logCotangentPullback pX i B h) (p + q)) = _
  rw [<- Category.assoc, sheafExteriorPullbackIso_wedge]
  simp only [Category.assoc]
  rw [<- sheafExteriorWedge_naturality]
  simp only [sheafTensorMap_comp, Category.assoc]
  rfl

private theorem omegaLogDerivation_eq_wedge (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (omegaLogDerivation pX B).ordinary.d a =
      sheafExteriorSection (logCotangentSheaf pX B) 1 U
        (fun _ => logCotangentD pX B U a) := by
  have hh := sheafExteriorOneIso_section (logCotangentSheaf pX B) U
    (fun _ => logCotangentD pX B U a)
  have h2 := congrArg ((omegaLogOneIso pX B).inv.val.app U) hh
  change (omegaLogOneIso pX B).inv.val.app U (logCotangentD pX B U a) = _
  rw [<- h2]
  change ((omegaLogOneIso pX B).hom ≫ (omegaLogOneIso pX B).inv).val.app U _ = _
  rw [Iso.hom_inv_id]
  rfl

theorem omegaLog_restrictBoundary_d (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (omegaLog pX B 1) ≫
      (Scheme.Modules.pushforward i).map (omegaLog_restrictBoundary pX B i h 1)).val.app U
        ((omegaLogDerivation pX B).ordinary.d a) =
      (omegaLogDerivation (i ≫ pX) (restrictBoundary B i h)).ordinary.d (i.app U.unop a) := by
  rw [omegaLogDerivation_eq_wedge, omegaLog_restrictBoundary_section]
  simp only [logCotangentPushforward_d]
  exact (omegaLogDerivation_eq_wedge (i ≫ pX) (restrictBoundary B i h) _ _).symm

theorem omegaLog_restrictBoundary_conormal (U : X.Opensᵒᵖ) (a : X.presheaf.obj U)
    (ha : i.app U.unop a = 0) :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (omegaLog pX B 1) ≫
      (Scheme.Modules.pushforward i).map (omegaLog_restrictBoundary pX B i h 1)).val.app U
        ((omegaLogDerivation pX B).ordinary.d a) = 0 := by
  rw [omegaLog_restrictBoundary_d, ha]
  exact (omegaLogDerivation (i ≫ pX) (restrictBoundary B i h)).ordinary.d.map_zero

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {R : Type} [CommRing R] {X Y : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (j : Y ⟶ X) [IsOpenImmersion j]


private abbrev openCartier (a : B.J) : IsEffectiveCartierIdeal Y ((B.component a).val.comap j) :=
  (effectiveCartierData_flatPullback (B.component a) j).property

/-- Transport a frame on the open subscheme to its actual affine image. -/
def LogFrame.imageOpen {U : Y.Opens} (f : LogFrame (flatPullbackBoundary B j) U) :
    LogFrame B (j ''ᵁ U) where
  label := f.label
  domain := ⟨j ''ᵁ f.domain.1, f.domain.2.image_of_isOpenImmersion j⟩
  equation := (j.appIso f.domain.1).inv f.equation
  ideal := by
    have hf := f.ideal
    change ((B.component ((Finite.equivFin B.J).symm f.label)).val.comap j).ideal f.domain = _ at hf
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at hf
    have hh := congrArg (Ideal.map (j.appIso f.domain.1).inv.hom) hf
    have hs : Function.Surjective (j.appIso f.domain.1).inv.hom :=
      (j.appIso f.domain.1).commRingCatIsoToRingEquiv.symm.surjective
    rw [Ideal.map_comap_of_surjective _ hs, Ideal.map_span] at hh
    simpa only [Set.image_singleton] using hh
  regular := by
    intro a b he
    apply (j.appIso f.domain.1).commRingCatIsoToRingEquiv.injective
    apply f.regular
    change f.equation * (j.appIso f.domain.1).hom a =
      f.equation * (j.appIso f.domain.1).hom b
    have hh := congrArg (j.appIso f.domain.1).hom he
    have hi : (j.appIso f.domain.1).hom ((j.appIso f.domain.1).inv f.equation) = f.equation :=
      ConcreteCategory.congr_hom (Iso.inv_hom_id (j.appIso f.domain.1)) _
    simpa only [map_mul, hi] using hh
  contains := (j.opensFunctor.map (homOfLE f.contains)).le

theorem LogFrame.imageOpen_value {U : Y.Opens} (f : LogFrame (flatPullbackBoundary B j) U) :
    (f.imageOpen B j).value = (j.appIso U).inv f.value := by
  exact (ConcreteCategory.congr_hom (j.appIso_inv_naturality (homOfLE f.contains).op)
    f.equation).symm

private def logOpenOrdinary : PresheafOfModulesOfCommRing.Derivation' (R := Y.presheaf)
    ((logCotangentSheaf pX B).restrict j).val (baseScalars (j ≫ pX)) :=
  cotangentHomEquiv (j ≫ pX) _
    ((cotangentRestrictIso pX j).inv ≫
      (Scheme.Modules.restrictFunctor j).map (ordinaryToLog pX B))

private theorem logOpenOrdinary_d (U : Y.Opensᵒᵖ) (a : Y.presheaf.obj U) :
    (logOpenOrdinary pX B j).d a =
      logCotangentD pX B (op (j ''ᵁ U.unop)) ((j.appIso U.unop).inv a) := by
  rw [logOpenOrdinary, cotangentHomEquiv_apply]
  change (ordinaryToLog pX B).val.app (op (j ''ᵁ U.unop))
    ((cotangentRestrictIso pX j).inv.val.app U ((cotangentDerivation (j ≫ pX)).d a)) = _
  rw [cotangentRestrictIso_inv_d, ordinaryToLog_d]

private def logOpenDerivation : LogDerivation (j ≫ pX) (flatPullbackBoundary B j)
    ((logCotangentSheaf pX B).restrict j) where
  ordinary := logOpenOrdinary pX B j
  logValue U f := logCotangentDlog pX B (op (j ''ᵁ U.unop)) (f.imageOpen B j)
  natural {U V} a f := by
    change (logCotangentSheaf pX B).val.map (j.opensFunctor.op.map a)
      ((logCotangentDerivation pX B).logValue _ _) = _
    rw [(logCotangentDerivation pX B).natural]
    rfl
  boundary U f := by
    rw [logOpenOrdinary_d]
    change (j.appIso U.unop).inv f.value • logCotangentDlog pX B _ (f.imageOpen B j) = _
    rw [<- LogFrame.imageOpen_value]
    exact (logCotangentDerivation pX B).boundary _ (f.imageOpen B j)
  unitChange U f g hl u he := by
    rw [logOpenOrdinary_d]
    let uj := Units.map (j.appIso U.unop).inv.hom.toMonoidHom u
    have hej : (f.imageOpen B j).value =
        (uj : X.presheaf.obj (op (j ''ᵁ U.unop))) * (g.imageOpen B j).value := by
      rw [LogFrame.imageOpen_value, LogFrame.imageOpen_value]
      simpa only [uj, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        CommRingCat.Hom.hom, map_mul] using congrArg (j.appIso U.unop).inv he
    have hh := (logCotangentDerivation pX B).unitChange _ (f.imageOpen B j)
      (g.imageOpen B j) hl uj hej
    exact hh

private def logCotangentOpenInv : logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j) ⟶
    (logCotangentSheaf pX B).restrict j := logCotangentDesc (logOpenDerivation pX B j)

private def logCotangentOpenHom : (logCotangentSheaf pX B).restrict j ⟶
    logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j) :=
  (Scheme.Modules.restrictFunctorIsoPullback j).hom.app (logCotangentSheaf pX B) ≫
    logCotangentPullback pX j B (openCartier B j)

private theorem logCotangentOpenHom_adjoint :
    (Scheme.Modules.restrictAdjunction j).homEquiv _ _ (logCotangentOpenHom pX B j) =
      logCotangentPushforward pX j B (openCartier B j) := by
  rw [logCotangentOpenHom, Adjunction.homEquiv_naturality_right]
  change (Scheme.Modules.restrictAdjunction j).homEquiv _ _
    (((Scheme.Modules.restrictAdjunction j).leftAdjointUniq
      (Scheme.Modules.pullbackPushforwardAdjunction j)).hom.app (logCotangentSheaf pX B)) ≫ _ = _
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
  change (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
    (logCotangentPullback pX j B (openCartier B j)) = _
  unfold logCotangentPullback
  exact Equiv.apply_symm_apply _ _

private theorem logOpenInv_d (U : Y.Opensᵒᵖ) (a : Y.presheaf.obj U) :
    (logCotangentOpenInv pX B j).val.app U
      (logCotangentD (j ≫ pX) (flatPullbackBoundary B j) U a) =
        logCotangentD pX B (op (j ''ᵁ U.unop)) ((j.appIso U.unop).inv a) := by
  rw [logCotangentOpenInv, logCotangentDesc_d]
  exact logOpenOrdinary_d pX B j U a

private theorem logOpenInv_dlog (U : Y.Opensᵒᵖ)
    (f : LogFrame (flatPullbackBoundary B j) U.unop) :
    (logCotangentOpenInv pX B j).val.app U (logCotangentDlog (j ≫ pX)
      (flatPullbackBoundary B j) U f) =
        logCotangentDlog pX B (op (j ''ᵁ U.unop)) (f.imageOpen B j) :=
  logCotangentDesc_dlog _ U f

private theorem logOpenHom_apply (U : Y.Opensᵒᵖ)
    (m : (logCotangentSheaf pX B).val.obj (op (j ''ᵁ U.unop))) :
    (logCotangentOpenHom pX B j).val.app U m =
      (logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j)).val.map
        (eqToHom (j.preimage_image_eq U.unop).symm).op
          ((logCotangentPushforward pX j B (openCartier B j)).val.app
            (op (j ''ᵁ U.unop)) m) := by
  have he := ((Scheme.Modules.restrictAdjunction j).homEquiv _ _).symm_apply_apply
    (logCotangentOpenHom pX B j)
  rw [logCotangentOpenHom_adjoint, Adjunction.homEquiv_counit] at he
  rw [<- he]
  rfl

private theorem logOpenHom_d (U : Y.Opensᵒᵖ)
    (a : X.presheaf.obj (op (j ''ᵁ U.unop))) :
    (logCotangentOpenHom pX B j).val.app U
      (logCotangentD pX B (op (j ''ᵁ U.unop)) a) =
      logCotangentD (j ≫ pX) (flatPullbackBoundary B j) U ((j.appIso U.unop).hom a) := by
  rw [logOpenHom_apply, logCotangentPushforward_d]
  have hd := (logCotangentDerivation (j ≫ pX) (flatPullbackBoundary B j)).ordinary.d_map
    (eqToHom (j.preimage_image_eq U.unop).symm).op (j.app (j ''ᵁ U.unop) a)
  change logCotangentD (j ≫ pX) (flatPullbackBoundary B j) U
      (Y.presheaf.map (eqToHom (j.preimage_image_eq U.unop).symm).op
        (j.app (j ''ᵁ U.unop) a)) =
    (logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j)).val.map
      (eqToHom (j.preimage_image_eq U.unop).symm).op
        (logCotangentD (j ≫ pX) (flatPullbackBoundary B j) (op (j ⁻¹ᵁ j ''ᵁ U.unop))
          (j.app (j ''ᵁ U.unop) a)) at hd
  change (logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j)).val.map
      (eqToHom (j.preimage_image_eq U.unop).symm).op
        (logCotangentD (j ≫ pX) (flatPullbackBoundary B j) (op (j ⁻¹ᵁ j ''ᵁ U.unop))
          (j.app (j ''ᵁ U.unop) a)) = _
  rw [<- hd, Scheme.Hom.appIso_hom]
  rfl

private theorem logSymbolsEq {Z : Scheme} (pZ : Z ⟶ Spec (CommRingCat.of R))
    (C : LabelledCartierBoundary.{0, v} Z) {U : Z.Opens} (f g : LogFrame C U)
    (hl : f.label = g.label) (hv : f.value = g.value) :
    logCotangentDlog pZ C (op U) f = logCotangentDlog pZ C (op U) g := by
  have hh := (logCotangentDerivation pZ C).unitChange (op U) f g hl 1 (by simpa using hv)
  change logCotangentDlog pZ C (op U) f = logCotangentDlog pZ C (op U) g +
    (↑((1 : (Z.presheaf.obj (op U))ˣ)⁻¹) : Z.presheaf.obj (op U)) •
      (logCotangentDerivation pZ C).ordinary.d (1 : Z.presheaf.obj (op U)) at hh
  simpa only [inv_one, Units.val_one, PresheafOfModulesOfCommRing.Derivation.d_one,
    smul_zero, add_zero] using hh

private theorem logOpenHom_image_affine (U : Y.Opensᵒᵖ)
    (f : LogFrame (flatPullbackBoundary B j) U.unop)
    (V : Y.affineOpens) (hV : V.1 <= U.unop) :
    (logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j)).val.map (homOfLE hV).op
      ((logCotangentOpenHom pX B j).val.app U
        (logCotangentDlog pX B (op (j ''ᵁ U.unop)) (f.imageOpen B j))) =
    logCotangentDlog (j ≫ pX) (flatPullbackBoundary B j) (op V.1) (f.restrict hV) := by
  rw [logOpenHom_apply, <- PresheafOfModules.map_comp_apply]
  let k : V.1 <= j ⁻¹ᵁ j ''ᵁ U.unop := hV.trans (j.preimage_image_eq U.unop).ge
  have hi : (eqToHom (j.preimage_image_eq U.unop).symm).op ≫ (homOfLE hV).op =
      (homOfLE k).op := Subsingleton.elim _ _
  rw [hi]
  have hh := logCotangentPushforward_dlog_affine pX j B (openCartier B j)
    (op (j ''ᵁ U.unop)) (f.imageOpen B j) V k
  change (logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j)).val.map (homOfLE k).op
    ((logCotangentPushforward pX j B (openCartier B j)).val.app (op (j ''ᵁ U.unop))
      (logCotangentDlog pX B (op (j ''ᵁ U.unop)) (f.imageOpen B j))) =
    logCotangentDlog (j ≫ pX) (flatPullbackBoundary B j) (op V.1)
      ((f.imageOpen B j).pullbackAffine pX j B (openCartier B j) V k) at hh
  rw [hh]
  apply logSymbolsEq (j ≫ pX) (flatPullbackBoundary B j)
  · rfl
  · change Y.presheaf.map (𝟙 (op V.1))
        (j.appLE (j ''ᵁ U.unop) V k (f.imageOpen B j).value) = (f.restrict hV).value
    rw [CategoryTheory.Functor.map_id, LogFrame.imageOpen_value, LogFrame.value_restrict]
    exact ConcreteCategory.congr_hom (j.appIso_inv_appLE k) f.value

private theorem logOpenInv_hom : logCotangentOpenInv pX B j ≫ logCotangentOpenHom pX B j = 𝟙 _ := by
  apply logCotangent_hom_ext (j ≫ pX) (flatPullbackBoundary B j)
  · intro U a
    change (logCotangentOpenHom pX B j).val.app U
      ((logCotangentOpenInv pX B j).val.app U (logCotangentD (j ≫ pX)
        (flatPullbackBoundary B j) U a)) = logCotangentD (j ≫ pX) (flatPullbackBoundary B j) U a
    rw [logOpenInv_d, logOpenHom_d]
    exact congrArg (logCotangentD (j ≫ pX) (flatPullbackBoundary B j) U)
      (ConcreteCategory.congr_hom (j.appIso U.unop).inv_hom_id a)
  · intro U f
    change (logCotangentOpenHom pX B j).val.app U
      ((logCotangentOpenInv pX B j).val.app U (logCotangentDlog (j ≫ pX)
        (flatPullbackBoundary B j) U f)) = logCotangentDlog (j ≫ pX) (flatPullbackBoundary B j) U f
    rw [logOpenInv_dlog]
    let F := (baseLinear (j ≫ pX)).obj (logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j))
    change (show F.obj.obj U from (logCotangentOpenHom pX B j).val.app U
      (logCotangentDlog pX B (op (j ''ᵁ U.unop)) (f.imageOpen B j))) =
      (show F.obj.obj U from logCotangentDlog (j ≫ pX) (flatPullbackBoundary B j) U f)
    apply TopCat.Presheaf.IsSheaf.section_ext F.property
    intro x hx
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
    refine ⟨V, hVU, hxV, ?_⟩
    change (logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j)).val.map (homOfLE hVU).op
        ((logCotangentOpenHom pX B j).val.app U
          (logCotangentDlog pX B (op (j ''ᵁ U.unop)) (f.imageOpen B j))) =
      (logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j)).val.map (homOfLE hVU).op
        (logCotangentDlog (j ≫ pX) (flatPullbackBoundary B j) U f)
    have hh := logOpenHom_image_affine pX B j U f ⟨V, hV⟩ hVU
    have hn := (logCotangentDerivation (j ≫ pX) (flatPullbackBoundary B j)).natural
      (homOfLE hVU).op f
    change (logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j)).val.map (homOfLE hVU).op
      (logCotangentDlog (j ≫ pX) (flatPullbackBoundary B j) U f) =
      logCotangentDlog (j ≫ pX) (flatPullbackBoundary B j) (op V) (f.restrict hVU) at hn
    exact hh.trans hn.symm

private theorem logOpenHom_inv : logCotangentOpenHom pX B j ≫ logCotangentOpenInv pX B j = 𝟙 _ := by
  apply ((Scheme.Modules.restrictAdjunction j).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, logCotangentOpenHom_adjoint,
    Adjunction.homEquiv_unit]
  apply logCotangent_hom_ext pX B
  · intro U a
    change (logCotangentOpenInv pX B j).val.app (op (j ⁻¹ᵁ U.unop))
      ((logCotangentPushforward pX j B (openCartier B j)).val.app U (logCotangentD pX B U a)) =
      (logCotangentSheaf pX B).val.map (homOfLE (j.image_preimage_le U.unop)).op
        (logCotangentD pX B U a)
    rw [logCotangentPushforward_d]
    change (logCotangentOpenInv pX B j).val.app (op (j ⁻¹ᵁ U.unop))
      (logCotangentD (j ≫ pX) (flatPullbackBoundary B j) (op (j ⁻¹ᵁ U.unop))
        (j.app U.unop a)) = _
    rw [logOpenInv_d]
    have hh := ConcreteCategory.congr_hom (j.app_appIso_inv U.unop) a
    have hd := (logCotangentDerivation pX B).ordinary.d_map
      (homOfLE (j.image_preimage_le U.unop)).op a
    change logCotangentD pX B (op (j ''ᵁ j ⁻¹ᵁ U.unop))
        (X.presheaf.map (homOfLE (j.image_preimage_le U.unop)).op a) =
      (logCotangentSheaf pX B).val.map (homOfLE (j.image_preimage_le U.unop)).op
        (logCotangentD pX B U a) at hd
    exact (congrArg (logCotangentD pX B (op (j ''ᵁ j ⁻¹ᵁ U.unop))) hh).trans hd
  · intro U f
    change (logCotangentOpenInv pX B j).val.app (op (j ⁻¹ᵁ U.unop))
      ((logCotangentPushforward pX j B (openCartier B j)).val.app U (logCotangentDlog pX B U f)) =
      (logCotangentSheaf pX B).val.map (homOfLE (j.image_preimage_le U.unop)).op
        (logCotangentDlog pX B U f)
    let G := (baseLinear (j ≫ pX)).obj ((logCotangentSheaf pX B).restrict j)
    change (show G.obj.obj (op (j ⁻¹ᵁ U.unop)) from
      (logCotangentOpenInv pX B j).val.app (op (j ⁻¹ᵁ U.unop))
        ((logCotangentPushforward pX j B (openCartier B j)).val.app U
          (logCotangentDlog pX B U f))) =
      (show G.obj.obj (op (j ⁻¹ᵁ U.unop)) from
        (logCotangentSheaf pX B).val.map (homOfLE (j.image_preimage_le U.unop)).op
          (logCotangentDlog pX B U f))
    apply TopCat.Presheaf.IsSheaf.section_ext G.property
    intro x hx
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
    refine ⟨V, hVU, hxV, ?_⟩
    change ((logCotangentSheaf pX B).restrict j).val.map (homOfLE hVU).op
        ((logCotangentOpenInv pX B j).val.app (op (j ⁻¹ᵁ U.unop))
          ((logCotangentPushforward pX j B (openCartier B j)).val.app U
            (logCotangentDlog pX B U f))) =
      ((logCotangentSheaf pX B).restrict j).val.map (homOfLE hVU).op
        ((logCotangentSheaf pX B).val.map (homOfLE (j.image_preimage_le U.unop)).op
          (logCotangentDlog pX B U f))
    rw [<- PresheafOfModules.naturality_apply (logCotangentOpenInv pX B j).val (homOfLE hVU).op]
    have hh := logCotangentPushforward_dlog_affine pX j B (openCartier B j) U f ⟨V, hV⟩ hVU
    change (logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j)).val.map (homOfLE hVU).op
      ((logCotangentPushforward pX j B (openCartier B j)).val.app U
        (logCotangentDlog pX B U f)) =
      logCotangentDlog (j ≫ pX) (flatPullbackBoundary B j) (op V)
        (f.pullbackAffine pX j B (openCartier B j) ⟨V, hV⟩ hVU) at hh
    rw [hh, logOpenInv_dlog]
    change logCotangentDlog pX B (op (j ''ᵁ V))
        ((f.pullbackAffine pX j B (openCartier B j) ⟨V, hV⟩ hVU).imageOpen B j) =
      (logCotangentSheaf pX B).val.map (j.opensFunctor.op.map (homOfLE hVU).op)
        ((logCotangentSheaf pX B).val.map (homOfLE (j.image_preimage_le U.unop)).op
          (logCotangentDlog pX B U f))
    let hX : j ''ᵁ V <= U.unop := (j.image_mono hVU).trans (j.image_preimage_le U.unop)
    have hi : (homOfLE (j.image_preimage_le U.unop)).op ≫
        j.opensFunctor.op.map (homOfLE hVU).op = (homOfLE hX).op := Subsingleton.elim _ _
    have hm := (logCotangentSheaf pX B).val.map_comp_apply
      (homOfLE (j.image_preimage_le U.unop)).op
      (j.opensFunctor.op.map (homOfLE hVU).op) (logCotangentDlog pX B U f)
    have hc := (logCotangentSheaf pX B).val.congr_map_apply hi (logCotangentDlog pX B U f)
    have hn := (logCotangentDerivation pX B).natural (homOfLE hX).op f
    change (logCotangentSheaf pX B).val.map (homOfLE hX).op (logCotangentDlog pX B U f) =
      logCotangentDlog pX B (op (j ''ᵁ V)) (f.restrict hX) at hn
    refine Eq.trans ?_ ((hn.symm.trans hc.symm).trans hm)
    apply logSymbolsEq pX B
    · rfl
    · rw [LogFrame.imageOpen_value, LogFrame.value_restrict]
      change (j.appIso V).inv (Y.presheaf.map (𝟙 (op V))
        (j.appLE U.unop V hVU f.value)) = X.presheaf.map (homOfLE hX).op f.value
      rw [CategoryTheory.Functor.map_id]
      exact ConcreteCategory.congr_hom (j.appLE_appIso_inv hVU) f.value

/-- Restricting the constructor to an actual open subscheme preserves logarithmic cotangents. -/
def logCotangentRestrictIso : (logCotangentSheaf pX B).restrict j ≅
    logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j) where
  hom := logCotangentOpenHom pX B j
  inv := logCotangentOpenInv pX B j
  hom_inv_id := logOpenHom_inv pX B j
  inv_hom_id := logOpenInv_hom pX B j

/-- The constructor on an open subscheme agrees with restriction in every exterior degree. -/
def omegaLogRestrictIso (q : Nat) : (omegaLog pX B q).restrict j ≅
    omegaLog (j ≫ pX) (flatPullbackBoundary B j) q :=
  sheafExteriorRestrictIso j (logCotangentSheaf pX B) q ≪≫
    sheafExteriorMapIso (logCotangentRestrictIso pX B j) q

theorem logCotangentRestrictIso_hom_d (U : Y.Opensᵒᵖ)
    (a : X.presheaf.obj (op (j ''ᵁ U.unop))) :
    (logCotangentRestrictIso pX B j).hom.val.app U
      (logCotangentD pX B (op (j ''ᵁ U.unop)) a) =
      logCotangentD (j ≫ pX) (flatPullbackBoundary B j) U ((j.appIso U.unop).hom a) :=
  logOpenHom_d pX B j U a

theorem logCotangentRestrictIso_inv_d (U : Y.Opensᵒᵖ) (a : Y.presheaf.obj U) :
    (logCotangentRestrictIso pX B j).inv.val.app U
      (logCotangentD (j ≫ pX) (flatPullbackBoundary B j) U a) =
      logCotangentD pX B (op (j ''ᵁ U.unop)) ((j.appIso U.unop).inv a) :=
  logOpenInv_d pX B j U a

theorem logCotangentRestrictIso_inv_dlog (U : Y.Opensᵒᵖ)
    (f : LogFrame (flatPullbackBoundary B j) U.unop) :
    (logCotangentRestrictIso pX B j).inv.val.app U
      (logCotangentDlog (j ≫ pX) (flatPullbackBoundary B j) U f) =
      logCotangentDlog pX B (op (j ''ᵁ U.unop)) (f.imageOpen B j) :=
  logOpenInv_dlog pX B j U f

theorem logCotangentRestrictIso_hom_dlog_affine (U : Y.Opensᵒᵖ)
    (f : LogFrame B (j ''ᵁ U.unop)) (V : Y.affineOpens) (hV : V.1 <= U.unop) :
    (logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j)).val.map (homOfLE hV).op
      ((logCotangentRestrictIso pX B j).hom.val.app U
        (logCotangentDlog pX B (op (j ''ᵁ U.unop)) f)) =
      logCotangentDlog (j ≫ pX) (flatPullbackBoundary B j) (op V.1)
        (f.pullbackAffine pX j B (openCartier B j) V
          (hV.trans (j.preimage_image_eq U.unop).ge)) := by
  change (logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j)).val.map (homOfLE hV).op
    ((logCotangentOpenHom pX B j).val.app U _) = _
  rw [logOpenHom_apply, <- PresheafOfModules.map_comp_apply]
  have hi : (eqToHom (j.preimage_image_eq U.unop).symm).op ≫ (homOfLE hV).op =
      (homOfLE (hV.trans (j.preimage_image_eq U.unop).ge)).op := Subsingleton.elim _ _
  rw [hi]
  exact logCotangentPushforward_dlog_affine pX j B (openCartier B j)
    (op (j ''ᵁ U.unop)) f V (hV.trans (j.preimage_image_eq U.unop).ge)

theorem omegaLogRestrictIso_hom (q : Nat) :
    (omegaLogRestrictIso pX B j q).hom =
      (Scheme.Modules.restrictFunctorIsoPullback j).hom.app (omegaLog pX B q) ≫
        omegaLog_restrictBoundary pX B j (openCartier B j) q := by
  have hc : (Scheme.Modules.restrictFunctorIsoPullback j).inv.app (logCotangentSheaf pX B) ≫
      logCotangentOpenHom pX B j = logCotangentPullback pX j B (openCartier B j) := by
    change (Scheme.Modules.restrictFunctorIsoPullback j).inv.app (logCotangentSheaf pX B) ≫
      ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app (logCotangentSheaf pX B) ≫
        logCotangentPullback pX j B (openCartier B j)) = _
    rw [<- Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  change (sheafExteriorRestrictIso j (logCotangentSheaf pX B) q).hom ≫
      sheafExteriorMap (logCotangentOpenHom pX B j) q = _
  rw [sheafExteriorRestrictIso_hom_pullback]
  simp only [Category.assoc]
  rw [<- sheafExteriorMap_comp, hc, omegaLog_restrictBoundary_exterior]
  rfl

theorem omegaLogRestrictIso_section (q : Nat) (U : Y.Opens)
    (v : Fin q -> (logCotangentSheaf pX B).val.obj (op (j ''ᵁ U))) :
    (omegaLogRestrictIso pX B j q).hom.val.app (op U)
      (((omegaLog pX B q).restrictAppIso j U).inv
        (sheafExteriorSection (logCotangentSheaf pX B) q (op (j ''ᵁ U)) v)) =
      sheafExteriorSection (logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j)) q (op U)
        (fun a => (logCotangentRestrictIso pX B j).hom.val.app (op U)
          (((logCotangentSheaf pX B).restrictAppIso j U).inv (v a))) := by
  change (sheafExteriorMap (logCotangentRestrictIso pX B j).hom q).val.app (op U)
    ((sheafExteriorRestrictIso j (logCotangentSheaf pX B) q).hom.val.app (op U) _) = _
  have hs := sheafExteriorRestrictIso_hom_section j (logCotangentSheaf pX B) q U v
  exact (congrArg
    ((sheafExteriorMap (logCotangentRestrictIso pX B j).hom q).val.app (op U)) hs).trans
    (sheafExteriorMap_section (logCotangentRestrictIso pX B j).hom q (op U) _)

theorem omegaLogRestrictIso_inv_section (q : Nat) (U : Y.Opens)
    (v : Fin q -> (logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j)).val.obj (op U)) :
    ((omegaLog pX B q).restrictAppIso j U).hom
      ((omegaLogRestrictIso pX B j q).inv.val.app (op U)
        (sheafExteriorSection (logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j)) q (op U) v)) =
      sheafExteriorSection (logCotangentSheaf pX B) q (op (j ''ᵁ U))
        (fun a => ((logCotangentSheaf pX B).restrictAppIso j U).hom
          ((logCotangentRestrictIso pX B j).inv.val.app (op U) (v a))) := by
  change ((omegaLog pX B q).restrictAppIso j U).hom
    ((sheafExteriorRestrictIso j (logCotangentSheaf pX B) q).inv.val.app (op U)
      ((sheafExteriorMap (logCotangentRestrictIso pX B j).inv q).val.app (op U) _)) = _
  rw [sheafExteriorMap_section]
  exact sheafExteriorRestrictIso_inv_section j (logCotangentSheaf pX B) q U _

theorem omegaLogRestrictIso_wedge (p q : Nat) :
    (Scheme.Modules.restrictFunctor j).map (omegaLogWedge pX B p q) ≫
        (omegaLogRestrictIso pX B j (p + q)).hom =
      (sheafTensorRestrictIso j (omegaLog pX B p) (omegaLog pX B q)).hom ≫
        sheafTensorMap (omegaLogRestrictIso pX B j p).hom (omegaLogRestrictIso pX B j q).hom ≫
          omegaLogWedge (j ≫ pX) (flatPullbackBoundary B j) p q := by
  change (Scheme.Modules.restrictFunctor j).map (sheafExteriorWedge (logCotangentSheaf pX B) p q) ≫
    ((sheafExteriorRestrictIso j (logCotangentSheaf pX B) (p + q)).hom ≫
      sheafExteriorMap (logCotangentRestrictIso pX B j).hom (p + q)) = _
  rw [<- Category.assoc, sheafExteriorRestrictIso_wedge]
  simp only [Category.assoc]
  rw [<- sheafExteriorWedge_naturality]
  dsimp only [omegaLogRestrictIso, Iso.trans_hom, sheafExteriorMapIso]
  simp only [sheafTensorMap_comp, Category.assoc]
  rfl

theorem omegaLogRestrictIso_natural (q : Nat) {U V : Y.Opensᵒᵖ} (a : U ⟶ V)
    (s : ((omegaLog pX B q).restrict j).val.obj U) :
    (omegaLog (j ≫ pX) (flatPullbackBoundary B j) q).val.map a
      ((omegaLogRestrictIso pX B j q).hom.val.app U s) =
    (omegaLogRestrictIso pX B j q).hom.val.app V (((omegaLog pX B q).restrict j).val.map a s) :=
  (PresheafOfModules.naturality_apply (omegaLogRestrictIso pX B j q).hom.val a s).symm

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (A : Type) [CommRing A] [Algebra R A] (j : Spec (CommRingCat.of A) ⟶ X)
  [IsOpenImmersion j] (hp : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
  (y : Fin (Nat.card B.J) -> A)
  (hy : forall a, ((flatPullbackBoundary B j).component
    ((Finite.equivFin B.J).symm a)).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a)})
  (hr : forall a, Function.Injective (fun z => y a * z))

def logCotangentAffineChart : (logCotangentSheaf pX B).restrict j ≅
    tilde (R := CommRingCat.of A)
      (ModuleCat.of A (_root_.Projective.CommonResidue.LogCotangent R A y)) :=
  logCotangentRestrictIso pX B j ≪≫
    eqToIso (congrArg (fun p => logCotangentSheaf p (flatPullbackBoundary B j)) hp) ≪≫
      logCotangentAffineIso R A (flatPullbackBoundary B j) y hy hr

def omegaLog_affineChart (q : Nat) : (omegaLog pX B q).restrict j ≅
    tilde (R := CommRingCat.of A)
      (ModuleCat.of A (_root_.Projective.CommonResidue.LogForms R A y q)) :=
  omegaLogRestrictIso pX B j q ≪≫
    eqToIso (congrArg (fun p => omegaLog p (flatPullbackBoundary B j) q) hp) ≪≫
      omegaLog_affine R A (flatPullbackBoundary B j) y hy hr q


end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X : Scheme}
  (pR : X ⟶ Spec (CommRingCat.of R)) (pS : X ⟶ Spec (CommRingCat.of S))
  (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
  (B : LabelledCartierBoundary.{0, v} X)
private def logRestrictBaseOrdinary :
    PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf)
      (logCotangentSheaf pS B).val (baseScalars pR) where
  d := (logCotangentDerivation pS B).ordinary.d
  d_mul := (logCotangentDerivation pS B).ordinary.d_mul
  d_map := (logCotangentDerivation pS B).ordinary.d_map
  d_app {U} r := by
    have he : (baseScalars pR).app U r = (baseScalars pS).app U (algebraMap R S r) := by
      change X.presheaf.map _ (baseScalarMap pR r) =
        X.presheaf.map _ (baseScalarMap pS (algebraMap R S r))
      rw [baseScalarMap_restrictScalars pR pS h]
      rfl
    exact (congrArg (fun z : X.presheaf.obj U =>
      (logCotangentDerivation pS B).ordinary.d z) he).trans
        ((logCotangentDerivation pS B).ordinary.d_app _)

private def logRestrictBaseDerivation : LogDerivation pR B (logCotangentSheaf pS B) where
  ordinary := logRestrictBaseOrdinary pR pS h B
  logValue := (logCotangentDerivation pS B).logValue
  natural := (logCotangentDerivation pS B).natural
  boundary := (logCotangentDerivation pS B).boundary
  unitChange := (logCotangentDerivation pS B).unitChange

/-- Change the coefficient ring using the same local Cartier frames. -/
def logCotangentRestrictBase : logCotangentSheaf pR B ⟶ logCotangentSheaf pS B :=
  logCotangentDesc (logRestrictBaseDerivation pR pS h B)

theorem logCotangentRestrictBase_d (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (logCotangentRestrictBase pR pS h B).val.app U (logCotangentD pR B U a) =
      logCotangentD pS B U a :=
  logCotangentDesc_d (logRestrictBaseDerivation pR pS h B) U a

theorem logCotangentRestrictBase_dlog (U : X.Opensᵒᵖ) (f : LogFrame B U.unop) :
    (logCotangentRestrictBase pR pS h B).val.app U (logCotangentDlog pR B U f) =
      logCotangentDlog pS B U f :=
  logCotangentDesc_dlog (logRestrictBaseDerivation pR pS h B) U f

def omegaLogRestrictBase (q : Nat) : omegaLog pR B q ⟶ omegaLog pS B q :=
  sheafExteriorMap (logCotangentRestrictBase pR pS h B) q

theorem omegaLogRestrictBase_section (q : Nat) (U : X.Opensᵒᵖ)
    (s : Fin q -> (logCotangentSheaf pR B).val.obj U) :
    (omegaLogRestrictBase pR pS h B q).val.app U
      (sheafExteriorSection (logCotangentSheaf pR B) q U s) =
      sheafExteriorSection (logCotangentSheaf pS B) q U
        (fun a => (logCotangentRestrictBase pR pS h B).val.app U (s a)) :=
  sheafExteriorMap_section (logCotangentRestrictBase pR pS h B) q U s

theorem omegaLogRestrictBase_wedge (p q : Nat) :
    sheafTensorMap (omegaLogRestrictBase pR pS h B p) (omegaLogRestrictBase pR pS h B q) ≫
        omegaLogWedge pS B p q =
      omegaLogWedge pR B p q ≫ omegaLogRestrictBase pR pS h B (p + q) :=
  sheafExteriorWedge_naturality (logCotangentRestrictBase pR pS h B) p q

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]

private instance logBaseSpecFlat :
    Flat (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => pullback.fst pX f
local notation "ps" => pullback.snd pX f
local notation "BS" => flatPullbackBoundary B pr

private theorem logBaseCartier (a : B.J) :
    IsEffectiveCartierIdeal (pullback pX f) ((B.component a).val.comap pr) :=
  (effectiveCartierData_flatPullback (B.component a) pr).property

def logCotangentBaseChangeHom :
    (Scheme.Modules.pullback pr).obj (logCotangentSheaf pX B) ⟶ logCotangentSheaf ps BS :=
  logCotangentPullback pX pr B (logBaseCartier pX B S) ≫
    logCotangentRestrictBase (pr ≫ pX) ps (pullback.condition) BS

/-- The generator-defined map on the actual flat Cartesian base change. -/
def omegaLogBaseChangeHom (q : Nat) :
    (Scheme.Modules.pullback pr).obj (omegaLog pX B q) ⟶ omegaLog ps BS q :=
  omegaLog_restrictBoundary pX B pr (logBaseCartier pX B S) q ≫
    omegaLogRestrictBase (pr ≫ pX) ps (pullback.condition) BS q

theorem omegaLogBaseChangeHom_exterior (q : Nat) :
    omegaLogBaseChangeHom pX B S q =
      (sheafExteriorPullbackIso pr (logCotangentSheaf pX B) q).hom ≫
        sheafExteriorMap (logCotangentBaseChangeHom pX B S) q := by
  change omegaLog_restrictBoundary pX B pr (logBaseCartier pX B S) q ≫
    sheafExteriorMap (logCotangentRestrictBase (pr ≫ pX) ps pullback.condition BS) q = _
  rw [omegaLog_restrictBoundary_exterior, Category.assoc, <- sheafExteriorMap_comp]
  rfl

theorem logCotangentBaseChangeHom_adjoint_d (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
      (logCotangentBaseChangeHom pX B S)).val.app U (logCotangentD pX B U a) =
      logCotangentD ps BS (op (pr ⁻¹ᵁ U.unop)) ((pr).app U.unop a) := by
  rw [logCotangentBaseChangeHom, Adjunction.homEquiv_naturality_right]
  change (logCotangentRestrictBase (pr ≫ pX) ps pullback.condition BS).val.app
    (op (pr ⁻¹ᵁ U.unop))
      (((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
        (logCotangentPullback pX pr B (logBaseCartier pX B S))).val.app U
          (logCotangentD pX B U a)) = _
  rw [logCotangentPullback, Equiv.apply_symm_apply, logCotangentPushforward_d]
  exact logCotangentRestrictBase_d (pr ≫ pX) ps pullback.condition BS
    (op (pr ⁻¹ᵁ U.unop)) ((pr).app U.unop a)

theorem logCotangentBaseChangeHom_adjoint_dlog_affine (U : X.Opensᵒᵖ)
    (t : LogFrame B U.unop) (V : (pullback pX f).affineOpens)
    (k : V.1 <= pr ⁻¹ᵁ U.unop) :
    (logCotangentSheaf ps BS).val.map (homOfLE k).op
      (((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
        (logCotangentBaseChangeHom pX B S)).val.app U (logCotangentDlog pX B U t)) =
      logCotangentDlog ps BS (op V.1)
        (t.pullbackAffine pX pr B (logBaseCartier pX B S) V k) := by
  rw [logCotangentBaseChangeHom, Adjunction.homEquiv_naturality_right]
  change (logCotangentSheaf ps BS).val.map (homOfLE k).op
    ((logCotangentRestrictBase (pr ≫ pX) ps pullback.condition BS).val.app
      (op (pr ⁻¹ᵁ U.unop))
        (((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
          (logCotangentPullback pX pr B (logBaseCartier pX B S))).val.app U _)) = _
  rw [logCotangentPullback, Equiv.apply_symm_apply,
    <- PresheafOfModules.naturality_apply]
  have hh := logCotangentPushforward_dlog_affine pX pr B (logBaseCartier pX B S) U t V k
  exact (congrArg
    ((logCotangentRestrictBase (pr ≫ pX) ps pullback.condition BS).val.app (op V.1)) hh).trans
      (logCotangentRestrictBase_dlog (pr ≫ pX) ps pullback.condition BS (op V.1) _)

theorem omegaLogBaseChangeHom_wedge (p q : Nat) :
    (Scheme.Modules.pullback pr).map (omegaLogWedge pX B p q) ≫
      omegaLogBaseChangeHom pX B S (p + q) =
      (sheafTensorPullbackIso pr (omegaLog pX B p) (omegaLog pX B q)).hom ≫
        sheafTensorMap (omegaLogBaseChangeHom pX B S p) (omegaLogBaseChangeHom pX B S q) ≫
          omegaLogWedge ps BS p q := by
  dsimp only [omegaLogBaseChangeHom]
  rw [<- Category.assoc, omegaLog_restrictBoundary_wedge]
  simp only [Category.assoc]
  change (sheafTensorPullbackIso pr (omegaLog pX B p) (omegaLog pX B q)).hom ≫
    sheafTensorMap (omegaLog_restrictBoundary pX B pr (logBaseCartier pX B S) p)
      (omegaLog_restrictBoundary pX B pr (logBaseCartier pX B S) q) ≫
      omegaLogWedge (pr ≫ pX) BS p q ≫ omegaLogRestrictBase (pr ≫ pX) ps pullback.condition BS
        (p + q) = _
  rw [<- omegaLogRestrictBase_wedge]
  simp only [sheafTensorMap_comp, Category.assoc]

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable (A B : CommRingCat.{0}) (phi : A ⟶ B)
private local instance logBaseSectionModule (M : (Spec B).Modules) (U : (Spec B).Opensᵒᵖ) :
    Module ((Spec B).presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule
private def logTildePushforwardTopIso :
    Scheme.Modules.pushforward (Spec.map phi) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars phi.hom := by
  refine NatIso.ofComponents (fun M => LinearEquiv.toModuleIso (show
    ((moduleSpecΓFunctor (R := A)).obj ((Scheme.Modules.pushforward (Spec.map phi)).obj M)) ≃ₗ[A]
      ((ModuleCat.restrictScalars phi.hom).obj ((moduleSpecΓFunctor (R := B)).obj M)) from
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := ?_ })) ?_
  · intro r x
    change (Spec.map phi).appTop ((Scheme.ΓSpecIso A).inv r) •
      (show M.val.obj (op ⊤) from x) =
        (Scheme.ΓSpecIso B).inv (phi r) • (show M.val.obj (op ⊤) from x)
    exact congrArg (fun z => z • (show M.val.obj (op ⊤) from x))
      (congrArg (fun f => f r) (Scheme.ΓSpecIso_inv_naturality phi)).symm
  · intro M N f
    rfl

private def logTildePullbackIso (M : ModuleCat A) :
    (Scheme.Modules.pullback (Spec.map phi)).obj (tilde M) ≅
      tilde ((ModuleCat.extendScalars phi.hom).obj M) := by
  let adj1 := (tilde.adjunction (R := A)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map phi))
  let adj2 := (ModuleCat.extendRestrictScalarsAdj phi.hom).comp (tilde.adjunction (R := B))
  exact (Adjunction.leftAdjointUniq
    (adj1.ofNatIsoRight (logTildePushforwardTopIso A B phi)) adj2).app M
end Projective.GeometricCohomology
namespace Projective.GeometricCohomology
open scoped TensorProduct
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
private def logTildeAlgebraPullbackIso (M : ModuleCat A) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
      (tilde (R := CommRingCat.of A) M) ≅
        tilde (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M)) := by
  let OB := (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)
  letI : IsScalarTower A B OB := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e : OB ≃ₗ[B] B := LinearEquiv.refl B B
  exact logTildePullbackIso (CommRingCat.of A) (CommRingCat.of B)
    (CommRingCat.ofHom (algebraMap A B)) M ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (TensorProduct.AlgebraTensorModule.congr e (LinearEquiv.refl A M)).toModuleIso
end Projective.GeometricCohomology
namespace Projective.GeometricCohomology
universe v
variable (R S A V : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing V]
  [Algebra R S] [Algebra R A] [Algebra R V] [Algebra S V] [Algebra A V]
  [IsScalarTower R A V] [IsScalarTower R S V] [Algebra.IsPushout R S A V]
  (B : LabelledCartierBoundary.{0, v} (Spec (CommRingCat.of A)))
  (g : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of A))
  (hg : g = Spec.map (CommRingCat.ofHom (algebraMap A V))) [Flat g]
  (y : Fin (Nat.card B.J) -> A)
  (hy : forall a, (B.component ((Finite.equivFin B.J).symm a)).val.ideal
    ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a)})
  (hr : forall a, Function.Injective (fun z => y a * z))
  (hyS : forall a, ((flatPullbackBoundary B g).component
    ((Finite.equivFin B.J).symm a)).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of V)).inv (algebraMap A V (y a))})
  (hrS : forall a, Function.Injective (fun z => algebraMap A V (y a) * z))

/-- Scalar extension on an affine boundary with actual regular equations on both schemes. -/
def omegaLogAffineBaseChangeIso (q : Nat) :
    (Scheme.Modules.pullback g).obj
      (omegaLog (Spec.map (CommRingCat.ofHom (algebraMap R A))) B q) ≅
        omegaLog (Spec.map (CommRingCat.ofHom (algebraMap S V))) (flatPullbackBoundary B g) q :=
  (Scheme.Modules.pullback g).mapIso (omegaLog_affine R A B y hy hr q) ≪≫
    (Scheme.Modules.pullbackCongr hg).app _ ≪≫
      logTildeAlgebraPullbackIso A V
        (ModuleCat.of A (_root_.Projective.CommonResidue.LogForms R A y q)) ≪≫
          (tilde.functor (CommRingCat.of V)).mapIso
            (_root_.Projective.CommonResidue.logBaseChangeEquiv R S A V y q).toModuleIso ≪≫
              (omegaLog_affine S V (flatPullbackBoundary B g)
                (fun a => algebraMap A V (y a)) hyS hrS q).symm
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable (A B : CommRingCat.{0}) (phi : A ⟶ B)
private theorem logTildePullbackIso_unit_top (M : ModuleCat A) (m : M) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map phi)).homEquiv _ _
      (logTildePullbackIso A B phi M).hom).val.app (op ⊤) ((tilde.isoTop M).hom m) =
      (tilde.isoTop ((ModuleCat.extendScalars phi.hom).obj M)).hom
        ((ModuleCat.extendRestrictScalarsAdj phi.hom).unit.app M m) := by
  let adj1 := (tilde.adjunction (R := A)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map phi))
  let adj2 := (ModuleCat.extendRestrictScalarsAdj phi.hom).comp (tilde.adjunction (R := B))
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (adj1.ofNatIsoRight (logTildePushforwardTopIso A B phi)) adj2 M
  exact congrArg (fun f => f m) h
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
open scoped TensorProduct
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
set_option backward.isDefEq.respectTransparency false in
private theorem logTildeAlgebraPullbackIso_unit_top (M : ModuleCat A) (m : M) :
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).homEquiv _ _
      (logTildeAlgebraPullbackIso A B M).hom).val.app (op ⊤)
        ((tilde.isoTop (R := CommRingCat.of A) M).hom m) =
      (tilde.isoTop (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M))).hom
        ((1 : B) ⊗ₜ[A] m) := by
  let phi := CommRingCat.ofHom (algebraMap A B)
  let OB := (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)
  let : IsScalarTower A B OB := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e : OB ≃ₗ[B] B := LinearEquiv.refl B B
  let f : (ModuleCat.extendScalars phi.hom).obj M ⟶ ModuleCat.of B (B ⊗[A] M) :=
    (TensorProduct.AlgebraTensorModule.congr e (LinearEquiv.refl A M)).toModuleIso.hom
  have hf : (logTildeAlgebraPullbackIso A B M).hom =
      (logTildePullbackIso (CommRingCat.of A) (CommRingCat.of B) phi M).hom ≫
        tilde.map f := rfl
  rw [hf, Adjunction.homEquiv_naturality_right]
  change (tilde.map f).val.app (op ⊤)
    (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map phi)).homEquiv _ _
      (logTildePullbackIso (CommRingCat.of A) (CommRingCat.of B) phi M).hom).val.app (op ⊤)
        ((tilde.isoTop (R := CommRingCat.of A) M).hom m)) = _
  rw [logTildePullbackIso_unit_top (CommRingCat.of A) (CommRingCat.of B) phi M m]
  exact ConcreteCategory.congr_hom (tilde.toOpen_map_app f ⊤) _
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable {X Y : Scheme} (g : Y ⟶ X)
private local instance affineSectionModule (M : Y.Modules) (U : Y.Opensᵒᵖ) :
    Module (Y.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule
private theorem logAdjointIsoApply {M M' : X.Modules} {N N' N'' : Y.Modules}
    (a : M ≅ M') (b : (Scheme.Modules.pullback g).obj M' ≅ N)
    (c : N ≅ N') (d : N' ≅ N'') (U : X.Opensᵒᵖ) (m : M'.val.obj U) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (((Scheme.Modules.pullback g).mapIso a ≪≫ b ≪≫ c ≪≫ d).hom)).val.app U
        (a.inv.val.app U m) =
      d.hom.val.app (op (g ⁻¹ᵁ U.unop))
        (c.hom.val.app (op (g ⁻¹ᵁ U.unop))
          (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ b.hom).val.app U m)) := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, <- Category.assoc]
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_naturality_left]
  change d.hom.val.app _ (c.hom.val.app _
    (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ b.hom).val.app U
      (a.hom.val.app U (a.inv.val.app U m)))) = _
  have h := ConcreteCategory.congr_hom (congrArg (fun f => f.val.app U) a.inv_hom_id) m
  change a.hom.val.app U (a.inv.val.app U m) = m at h
  rw [h]
  rfl
end Projective.GeometricCohomology
namespace Projective.GeometricCohomology
private theorem logTildeMapTop {A : CommRingCat} {M N : ModuleCat A} (f : M ⟶ N) (m : M) :
    (tilde.map f).val.app (op ⊤) ((tilde.isoTop M).hom m) =
      (tilde.isoTop N).hom (f m) :=
  ConcreteCategory.congr_hom (tilde.toOpen_map_app f ⊤) m
end Projective.GeometricCohomology
namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency true in
private theorem logTildeEquivTop {A : Type} [CommRing A] {M N : Type}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) (m : M) :
    (tilde.map (R := CommRingCat.of A) e.toModuleIso.hom).val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of A) (ModuleCat.of A M)).hom m) =
      (tilde.isoTop (R := CommRingCat.of A) (ModuleCat.of A N)).hom (e m) :=
  @logTildeMapTop (CommRingCat.of A) (ModuleCat.of A M) (ModuleCat.of A N) e.toModuleIso.hom m
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable (R S A V : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing V]
  [Algebra R S] [Algebra R A] [Algebra R V] [Algebra S V] [Algebra A V]
  [IsScalarTower R A V] [IsScalarTower R S V] [Algebra.IsPushout R S A V]
  (B : LabelledCartierBoundary.{0, v} (Spec (CommRingCat.of A)))
  (g : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of A))
  (hg : g = Spec.map (CommRingCat.ofHom (algebraMap A V))) [Flat g]
  (y : Fin (Nat.card B.J) -> A)
  (hy : forall a, (B.component ((Finite.equivFin B.J).symm a)).val.ideal
    ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a)})
  (hr : forall a, Function.Injective (fun z => y a * z))
  (hyS : forall a, ((flatPullbackBoundary B
    g).component
    ((Finite.equivFin B.J).symm a)).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of V)).inv (algebraMap A V (y a))})
  (hrS : forall a, Function.Injective (fun z => algebraMap A V (y a) * z))


set_option backward.isDefEq.respectTransparency true in
theorem omegaLogAffineBaseChangeIso_adjoint_top (q : Nat)
    (w : _root_.Projective.CommonResidue.LogForms R A y q) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (omegaLogAffineBaseChangeIso R S A V B g hg y hy hr hyS hrS q).hom).val.app (op ⊤)
        ((omegaLog_affine R A B y hy hr q).inv.val.app (op ⊤)
          ((tilde.isoTop (R := CommRingCat.of A)
            (ModuleCat.of A (_root_.Projective.CommonResidue.LogForms R A y q))).hom w)) =
      (omegaLog_affine S V (flatPullbackBoundary B g)
        (fun a => algebraMap A V (y a)) hyS hrS q).inv.val.app (op ⊤)
          ((tilde.isoTop (R := CommRingCat.of V)
            (ModuleCat.of V (_root_.Projective.CommonResidue.LogForms S V
              (fun a => algebraMap A V (y a)) q))).hom
                (_root_.Projective.CommonResidue.logBaseChangeEquiv R S A V y q
                  ((1 : V) ⊗ₜ[A] w))) := by
  subst hg
  let g := Spec.map (CommRingCat.ofHom (algebraMap A V))
  let M := ModuleCat.of A (_root_.Projective.CommonResidue.LogForms R A y q)
  let N := ModuleCat.of V (_root_.Projective.CommonResidue.LogForms S V
    (fun a => algebraMap A V (y a)) q)
  let e := _root_.Projective.CommonResidue.logBaseChangeEquiv R S A V y q
  have h := logAdjointIsoApply g
    (omegaLog_affine R A B y hy hr q) (logTildeAlgebraPullbackIso A V M)
    ((tilde.functor (CommRingCat.of V)).mapIso e.toModuleIso)
    (omegaLog_affine S V (flatPullbackBoundary B g)
      (fun a => algebraMap A V (y a)) hyS hrS q).symm (op ⊤)
    ((tilde.isoTop (R := CommRingCat.of A) M).hom w)
  have hi : (omegaLogAffineBaseChangeIso R S A V B _ rfl y hy hr hyS hrS q).hom =
      (((Scheme.Modules.pullback _).mapIso (omegaLog_affine R A B y hy hr q) ≪≫
        logTildeAlgebraPullbackIso A V M ≪≫
        (tilde.functor (CommRingCat.of V)).mapIso e.toModuleIso ≪≫
        (omegaLog_affine S V (flatPullbackBoundary B _)
          (fun a => algebraMap A V (y a)) hyS hrS q).symm).hom) := by
    simp only [omegaLogAffineBaseChangeIso, Scheme.Modules.pullbackCongr,
      eqToIso_refl, Iso.trans_hom]
    rfl
  rw [hi]
  refine h.trans ?_
  rw [logTildeAlgebraPullbackIso_unit_top]
  exact congrArg ((omegaLog_affine S V (flatPullbackBoundary B g)
    (fun a => algebraMap A V (y a)) hyS hrS q).inv.val.app (op ⊤))
      (logTildeEquivTop e ((1 : V) ⊗ₜ[A] w))
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v w x
variable {R : Type} [CommRing R] {X Y : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X) (i : Y ⟶ X)

theorem logCotangent_hom_ext_local {N : Y.Modules}
    (f g : logCotangentSheaf pX B ⟶ (Scheme.Modules.pushforward i).obj N)
    (hd : forall U a, f.val.app U (logCotangentD pX B U a) =
      g.val.app U (logCotangentD pX B U a))
    (hl : forall (U : X.Opensᵒᵖ) (t : LogFrame B U.unop) (y : Y), y ∈ i ⁻¹ᵁ U.unop ->
      Exists fun V : Y.Opens => Exists fun k : V <= i ⁻¹ᵁ U.unop => y ∈ V ∧
        N.val.map (homOfLE k).op (f.val.app U (logCotangentDlog pX B U t)) =
          N.val.map (homOfLE k).op (g.val.app U (logCotangentDlog pX B U t))) : f = g := by
  apply logCotangent_hom_ext pX B f g hd
  intro U t
  let F := (baseLinear (i ≫ pX)).obj N
  change (show F.obj.obj (op (i ⁻¹ᵁ U.unop)) from f.val.app U (logCotangentDlog pX B U t)) =
    (show F.obj.obj (op (i ⁻¹ᵁ U.unop)) from g.val.app U (logCotangentDlog pX B U t))
  apply TopCat.Presheaf.IsSheaf.section_ext F.property
  intro y hy
  obtain ⟨V, k, hyV, he⟩ := hl U t y hy
  exact ⟨V, k, hyV, he⟩

variable (pY : Y ⟶ Spec (CommRingCat.of R)) (hp : i ≫ pX = pY)
  (C : LabelledCartierBoundary.{0, w} Y) (k : B.J -> C.J)
  (hC : forall j, (C.component (k j)).val = (B.component j).val.comap i)

include hC in
theorem logCartierOfComponents (j : B.J) :
    IsEffectiveCartierIdeal Y ((B.component j).val.comap i) := by
  rw [<- hC j]
  exact (C.component (k j)).property

/-- Pull logarithmic derivations back to a boundary whose ideals are the comapped ideals. -/
irreducible_def logCotangentPushforwardTo : logCotangentSheaf pX B ⟶
    (Scheme.Modules.pushforward i).obj (logCotangentSheaf pY C) :=
  logCotangentPushforward pX i B (logCartierOfComponents B i C k hC) ≫
    (Scheme.Modules.pushforward i).map
      (eqToHom (congrArg (fun p => logCotangentSheaf p
        (restrictBoundary B i (logCartierOfComponents B i C k hC))) hp) ≫
        logCotangentMapLabels pY (restrictBoundary B i (logCartierOfComponents B i C k hC)) C k
          (fun j => Subtype.ext (hC j)))

/-- The pulled-back frame on an affine open, with its label in the target boundary. -/
def LogFrame.pullbackTo {U : X.Opens} (t : LogFrame B U) (V : Y.affineOpens)
    (kV : V.1 <= i ⁻¹ᵁ U) : LogFrame C V.1 :=
  (t.pullbackAffine pX i B (logCartierOfComponents B i C k hC) V kV).mapLabels _ C k
    (fun j => Subtype.ext (hC j))

theorem LogFrame.pullbackTo_value {U : X.Opens} (t : LogFrame B U) (V : Y.affineOpens)
    (kV : V.1 <= i ⁻¹ᵁ U) :
    (t.pullbackTo pX B i C k hC V kV).value = i.appLE U V.1 kV t.value := by
  change Y.presheaf.map (𝟙 (op V.1)) _ = _
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem LogFrame.pullbackTo_label {U : X.Opens} (t : LogFrame B U) (V : Y.affineOpens)
    (kV : V.1 <= i ⁻¹ᵁ U) :
    (t.pullbackTo pX B i C k hC V kV).label =
      Finite.equivFin C.J (k ((Finite.equivFin B.J).symm t.label)) := rfl

theorem logCotangentPushforwardTo_d (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (logCotangentPushforwardTo pX B i pY hp C k hC).val.app U (logCotangentD pX B U a) =
      logCotangentD pY C (op (i ⁻¹ᵁ U.unop)) (i.app U.unop a) := by
  subst hp
  simp only [logCotangentPushforwardTo_def, eqToHom_refl, Category.id_comp]
  change (logCotangentMapLabels (i ≫ pX) _ C k _).val.app (op (i ⁻¹ᵁ U.unop))
    ((logCotangentPushforward pX i B _).val.app U (logCotangentD pX B U a)) = _
  rw [logCotangentPushforward_d, logCotangentMapLabels_d]

theorem logCotangentPushforwardTo_dlog_affine (U : X.Opensᵒᵖ) (t : LogFrame B U.unop)
    (V : Y.affineOpens) (kV : V.1 <= i ⁻¹ᵁ U.unop) :
    (logCotangentSheaf pY C).val.map (homOfLE kV).op
      ((logCotangentPushforwardTo pX B i pY hp C k hC).val.app U (logCotangentDlog pX B U t)) =
        logCotangentDlog pY C (op V.1) (t.pullbackTo pX B i C k hC V kV) := by
  subst hp
  let h := logCartierOfComponents B i C k hC
  let m := logCotangentMapLabels (i ≫ pX) (restrictBoundary B i h) C k
    (fun j => Subtype.ext (hC j))
  have hm : logCotangentPushforwardTo pX B i (i ≫ pX) rfl C k hC =
      logCotangentPushforward pX i B h ≫ (Scheme.Modules.pushforward i).map m := by
    simp only [logCotangentPushforwardTo_def, eqToHom_refl, Category.id_comp, m]
  rw [hm]
  change (logCotangentSheaf (i ≫ pX) C).val.map (homOfLE kV).op
    (m.val.app (op (i ⁻¹ᵁ U.unop))
      ((logCotangentPushforward pX i B h).val.app U (logCotangentDlog pX B U t))) = _
  rw [<- PresheafOfModules.naturality_apply m.val (homOfLE kV).op]
  have hh := logCotangentPushforward_dlog_affine pX i B h U t V kV
  have h2 := logCotangentMapLabels_dlog (i ≫ pX) (restrictBoundary B i h) C k
    (fun j => Subtype.ext (hC j)) (op V.1) (t.pullbackAffine pX i B h V kV)
  exact (congrArg (m.val.app (op V.1)) hh).trans h2

/-- Equal labels and equal equations give the same logarithmic symbol. -/
theorem logCotangentDlog_congr {Z : Scheme} (pZ : Z ⟶ Spec (CommRingCat.of R))
    (E : LabelledCartierBoundary.{0, x} Z) {U : Z.Opens} (f g : LogFrame E U)
    (hl : f.label = g.label) (hv : f.value = g.value) :
    logCotangentDlog pZ E (op U) f = logCotangentDlog pZ E (op U) g := by
  have hh := (logCotangentDerivation pZ E).unitChange (op U) f g hl 1 (by simpa using hv)
  change logCotangentDlog pZ E (op U) f = logCotangentDlog pZ E (op U) g +
    (↑((1 : (Z.presheaf.obj (op U))ˣ)⁻¹) : Z.presheaf.obj (op U)) •
      (logCotangentDerivation pZ E).ordinary.d (1 : Z.presheaf.obj (op U)) at hh
  simpa only [inv_one, Units.val_one, PresheafOfModulesOfCommRing.Derivation.d_one,
    smul_zero, add_zero] using hh

/-- The differential and local symbol formulas determine the pulled-back derivation. -/
theorem logCotangentPushforwardTo_unique
    (phi : logCotangentSheaf pX B ⟶ (Scheme.Modules.pushforward i).obj (logCotangentSheaf pY C))
    (hd : forall U a, phi.val.app U (logCotangentD pX B U a) =
      logCotangentD pY C (op (i ⁻¹ᵁ U.unop)) (i.app U.unop a))
    (hl : forall (U : X.Opensᵒᵖ) (t : LogFrame B U.unop) (y : Y), y ∈ i ⁻¹ᵁ U.unop ->
      Exists fun V : Y.affineOpens => Exists fun kV : V.1 <= i ⁻¹ᵁ U.unop => y ∈ V.1 ∧
        (logCotangentSheaf pY C).val.map (homOfLE kV).op
          (phi.val.app U (logCotangentDlog pX B U t)) =
            logCotangentDlog pY C (op V.1) (t.pullbackTo pX B i C k hC V kV)) :
    phi = logCotangentPushforwardTo pX B i pY hp C k hC := by
  apply logCotangent_hom_ext_local pX B i
  · intro U a
    rw [hd, logCotangentPushforwardTo_d]
  · intro U t y hy
    obtain ⟨V, kV, hyV, he⟩ := hl U t y hy
    exact ⟨V.1, kV, hyV, he.trans
      (logCotangentPushforwardTo_dlog_affine pX B i pY hp C k hC U t V kV).symm⟩

theorem logCotangentDlog_pullbackTo_comp {Z : Scheme} (g : Z ⟶ Y)
    (pZ : Z ⟶ Spec (CommRingCat.of R))
    (E : LabelledCartierBoundary.{0, x} Z) (l : C.J -> E.J)
    (hE : forall j, (E.component (l j)).val = (C.component j).val.comap g)
    (hBE : forall j, (E.component ((l ∘ k) j)).val = (B.component j).val.comap (g ≫ i))
    {U : X.Opens} (t : LogFrame B U) (W : Y.affineOpens) (hWU : W.1 <= i ⁻¹ᵁ U)
    (V : Z.affineOpens) (hVW : V.1 <= g ⁻¹ᵁ W.1) (kV : V.1 <= (g ≫ i) ⁻¹ᵁ U) :
    logCotangentDlog pZ E (op V.1)
      ((t.pullbackTo pX B i C k hC W hWU).pullbackTo pY C g E l hE V hVW) =
    logCotangentDlog pZ E (op V.1) (t.pullbackTo pX B (g ≫ i) E (l ∘ k) hBE V kV) := by
  apply logCotangentDlog_congr
  · simp only [LogFrame.pullbackTo_label, Equiv.symm_apply_apply, Function.comp]
  · rw [LogFrame.pullbackTo_value, LogFrame.pullbackTo_value, LogFrame.pullbackTo_value]
    exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE g i U W.1 V.1 hWU hVW) t.value

theorem logPushforward_comp_app {Z : Scheme} (g : Z ⟶ Y) {M : X.Modules} {N : Y.Modules}
    {P : Z.Modules} (a : M ⟶ (Scheme.Modules.pushforward i).obj N)
    (b : N ⟶ (Scheme.Modules.pushforward g).obj P) (U : X.Opensᵒᵖ) (m : M.val.obj U) :
    (a ≫ (Scheme.Modules.pushforward i).map b ≫
      (Scheme.Modules.pushforwardComp g i).hom.app P).val.app U m =
      b.val.app (op (i ⁻¹ᵁ U.unop)) (a.val.app U m) := rfl

theorem logPushforward_comp_restrict {Z : Scheme} (g : Z ⟶ Y) (P : Z.Modules)
    (U : X.Opens) (W : Y.Opens) (hWU : W <= i ⁻¹ᵁ U) (V : Z.Opens) (hVW : V <= g ⁻¹ᵁ W)
    (kV : V <= (g ≫ i) ⁻¹ᵁ U) (m : P.val.obj (op (g ⁻¹ᵁ i ⁻¹ᵁ U))) :
    P.val.map (homOfLE kV).op m =
      P.val.map (homOfLE hVW).op
        (((Scheme.Modules.pushforward g).obj P).val.map (homOfLE hWU).op m) := by
  have hi : (homOfLE kV).op = ((TopologicalSpace.Opens.map g.base).map (homOfLE hWU)).op ≫
      (homOfLE hVW).op := Subsingleton.elim _ _
  rw [hi, PresheafOfModules.map_comp_apply]
  rfl

theorem logCotangentD_comp_app {Z : Scheme} (g : Z ⟶ Y) (pZ : Z ⟶ Spec (CommRingCat.of R))
    (E : LabelledCartierBoundary.{0, x} Z) (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    logCotangentD pZ E (op (g ⁻¹ᵁ i ⁻¹ᵁ U.unop)) (g.app (i ⁻¹ᵁ U.unop) (i.app U.unop a)) =
      logCotangentD pZ E (op ((g ≫ i) ⁻¹ᵁ U.unop)) ((g ≫ i).app U.unop a) := rfl

theorem logPushforward_comp_local {Z : Scheme} (g : Z ⟶ Y) {M : X.Modules} {N : Y.Modules}
    {P : Z.Modules} (a : M ⟶ (Scheme.Modules.pushforward i).obj N)
    (b : N ⟶ (Scheme.Modules.pushforward g).obj P) (U : X.Opensᵒᵖ) (m : M.val.obj U)
    (W : Y.Opens) (hWU : W <= i ⁻¹ᵁ U.unop) (V : Z.Opens) (hVW : V <= g ⁻¹ᵁ W)
    (kV : V <= (g ≫ i) ⁻¹ᵁ U.unop) :
    P.val.map (homOfLE kV).op
      ((a ≫ (Scheme.Modules.pushforward i).map b ≫
        (Scheme.Modules.pushforwardComp g i).hom.app P).val.app U m) =
      P.val.map (homOfLE hVW).op
        (b.val.app (op W) (N.val.map (homOfLE hWU).op (a.val.app U m))) := by
  rw [logPushforward_comp_app,
    logPushforward_comp_restrict i g P U.unop W hWU V hVW kV]
  exact congrArg (P.val.map (homOfLE hVW).op)
    (PresheafOfModules.naturality_apply b.val (homOfLE hWU).op (a.val.app U m)).symm

theorem logCotangentPushforwardTo_comp {Z : Scheme} (g : Z ⟶ Y)
    (pZ : Z ⟶ Spec (CommRingCat.of R)) (hq : g ≫ pY = pZ)
    (E : LabelledCartierBoundary.{0, x} Z) (l : C.J -> E.J)
    (hE : forall j, (E.component (l j)).val = (C.component j).val.comap g)
    (hpq : (g ≫ i) ≫ pX = pZ)
    (hBE : forall j, (E.component ((l ∘ k) j)).val = (B.component j).val.comap (g ≫ i)) :
    logCotangentPushforwardTo pX B i pY hp C k hC ≫
      (Scheme.Modules.pushforward i).map (logCotangentPushforwardTo pY C g pZ hq E l hE) ≫
        (Scheme.Modules.pushforwardComp g i).hom.app (logCotangentSheaf pZ E) =
      logCotangentPushforwardTo pX B (g ≫ i) pZ hpq E (l ∘ k) hBE := by
  apply logCotangentPushforwardTo_unique
  · intro U a
    refine (logPushforward_comp_app i g _ _ U _).trans ?_
    refine (congrArg ((logCotangentPushforwardTo pY C g pZ hq E l hE).val.app (op (i ⁻¹ᵁ U.unop)))
      (logCotangentPushforwardTo_d pX B i pY hp C k hC U a)).trans ?_
    exact (logCotangentPushforwardTo_d pY C g pZ hq E l hE (op (i ⁻¹ᵁ U.unop)) _).trans
      (logCotangentD_comp_app i g pZ E U a)
  · intro U t z hz
    obtain ⟨W, hW, hgz, hWU⟩ := exists_isAffineOpen_mem_and_subset
      (x := g.base z) (U := i ⁻¹ᵁ U.unop) hz
    obtain ⟨V, hV, hzV, hVW⟩ := exists_isAffineOpen_mem_and_subset
      (x := z) (U := g ⁻¹ᵁ W) hgz
    have kV : V <= (g ≫ i) ⁻¹ᵁ U.unop := fun a ha => hWU (hVW ha)
    let Wa : Y.affineOpens := ⟨W, hW⟩
    let Va : Z.affineOpens := ⟨V, hV⟩
    refine ⟨Va, kV, hzV, ?_⟩
    refine (logPushforward_comp_local i g _ _ U _ Wa.1 hWU Va.1 hVW kV).trans ?_
    refine (congrArg (fun m => (logCotangentSheaf pZ E).val.map (homOfLE hVW).op
      ((logCotangentPushforwardTo pY C g pZ hq E l hE).val.app (op Wa.1) m))
      (logCotangentPushforwardTo_dlog_affine pX B i pY hp C k hC U t Wa hWU)).trans ?_
    exact (logCotangentPushforwardTo_dlog_affine pY C g pZ hq E l hE (op Wa.1)
      (t.pullbackTo pX B i C k hC Wa hWU) Va hVW).trans
        (logCotangentDlog_pullbackTo_comp pX B i pY C k hC g pZ E l hE hBE t Wa hWU Va hVW kV)


theorem logCotangentPushforwardTo_id
    (hB : forall j, (B.component (id j)).val = (B.component j).val.comap (𝟙 X)) :
    logCotangentPushforwardTo pX B (𝟙 X) pX (Category.id_comp pX) B id hB =
      (Scheme.Modules.pushforwardId X).inv.app (logCotangentSheaf pX B) := by
  symm
  apply logCotangentPushforwardTo_unique
  · intro U a
    rfl
  · intro U t y hy
    obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := U.unop) hy
    refine ⟨⟨V, hV⟩, hVU, hyV, ?_⟩
    have hn := (logCotangentDerivation pX B).natural (homOfLE hVU).op t
    change (logCotangentSheaf pX B).val.map (homOfLE hVU).op (logCotangentDlog pX B U t) =
      logCotangentDlog pX B (op V) (t.restrict hVU) at hn
    refine hn.trans ?_
    apply logCotangentDlog_congr
    · simp only [LogFrame.pullbackTo_label, Equiv.apply_symm_apply, id]
      rfl
    · rw [LogFrame.pullbackTo_value, LogFrame.value_restrict]
      simp [Scheme.Hom.appLE]


theorem logCotangentMapLabels_id (h : forall j, B.component (id j) = B.component j) :
    logCotangentMapLabels pX B B id h = 𝟙 _ := by
  apply logCotangent_hom_ext pX B
  · intro U a
    exact logCotangentMapLabels_d pX B B id h U a
  · intro U t
    rw [logCotangentMapLabels_dlog]
    change logCotangentDlog pX B U (t.mapLabels B B id h) = logCotangentDlog pX B U t
    apply logCotangentDlog_congr
    · simp only [LogFrame.mapLabels, id_eq, Equiv.apply_symm_apply]
    · rfl

theorem logCotangentPushforwardTo_restrictBoundary
    (h : forall j, IsEffectiveCartierIdeal Y ((B.component j).val.comap i)) :
    logCotangentPushforwardTo pX B i (i ≫ pX) rfl (restrictBoundary B i h) id (fun _ => rfl) =
      logCotangentPushforward pX i B h := by
  rw [logCotangentPushforwardTo_def]
  simp only [eqToHom_refl, logCotangentMapLabels_id, Category.comp_id]
  change logCotangentPushforward pX i B h ≫ (Scheme.Modules.pushforward i).map
    (𝟙 (logCotangentSheaf (i ≫ pX) (restrictBoundary B i h))) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Exterior pullback on a boundary with the actual comapped component ideals. -/
def omegaLogPushforwardTo (q : Nat) : omegaLog pX B q ⟶
    (Scheme.Modules.pushforward i).obj (omegaLog pY C q) :=
  sheafExteriorPushforward i (logCotangentPushforwardTo pX B i pY hp C k hC) q

theorem omegaLogPushforwardTo_restrictBoundary
    (h : forall j, IsEffectiveCartierIdeal Y ((B.component j).val.comap i)) (q : Nat) :
    omegaLogPushforwardTo pX B i (i ≫ pX) rfl (restrictBoundary B i h) id (fun _ => rfl) q =
      ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
        (omegaLog_restrictBoundary pX B i h q)) := by
  rw [omegaLogPushforwardTo, logCotangentPushforwardTo_restrictBoundary]
  exact ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).apply_symm_apply
    (sheafExteriorPushforward i (logCotangentPushforward pX i B h) q) |>.symm

theorem omegaLogPushforwardTo_comp {Z : Scheme} (g : Z ⟶ Y)
    (pZ : Z ⟶ Spec (CommRingCat.of R)) (hq : g ≫ pY = pZ)
    (E : LabelledCartierBoundary.{0, x} Z) (l : C.J -> E.J)
    (hE : forall j, (E.component (l j)).val = (C.component j).val.comap g)
    (hpq : (g ≫ i) ≫ pX = pZ)
    (hBE : forall j, (E.component ((l ∘ k) j)).val = (B.component j).val.comap (g ≫ i))
    (q : Nat) :
    omegaLogPushforwardTo pX B i pY hp C k hC q ≫
      (Scheme.Modules.pushforward i).map (omegaLogPushforwardTo pY C g pZ hq E l hE q) ≫
        (Scheme.Modules.pushforwardComp g i).hom.app (omegaLog pZ E q) =
      omegaLogPushforwardTo pX B (g ≫ i) pZ hpq E (l ∘ k) hBE q := by
  unfold omegaLogPushforwardTo
  exact (sheafExteriorPushforward_comp g i
    (logCotangentPushforwardTo pX B i pY hp C k hC)
    (logCotangentPushforwardTo pY C g pZ hq E l hE) q).symm.trans
      (congrArg (fun m => sheafExteriorPushforward (g ≫ i) m q)
        (logCotangentPushforwardTo_comp pX B i pY hp C k hC g pZ hq E l hE hpq hBE))


theorem omegaLogPushforwardTo_id
    (hB : forall j, (B.component (id j)).val = (B.component j).val.comap (𝟙 X)) (q : Nat) :
    omegaLogPushforwardTo pX B (𝟙 X) pX (Category.id_comp pX) B id hB q =
      (Scheme.Modules.pushforwardId X).inv.app (omegaLog pX B q) := by
  apply sheafExterior_hom_ext
  intro U v
  change (sheafExteriorPushforward (𝟙 X)
    (logCotangentPushforwardTo pX B (𝟙 X) pX (Category.id_comp pX) B id hB) q).val.app U
      (sheafExteriorSection (logCotangentSheaf pX B) q U v) = _
  rw [sheafExteriorPushforward_section, logCotangentPushforwardTo_id]
  rfl

theorem omegaLogPushforwardTo_open [IsOpenImmersion i] (q : Nat) :
    omegaLogPushforwardTo pX B i (i ≫ pX) rfl (flatPullbackBoundary B i) id (fun _ => rfl) q =
      ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
        ((Scheme.Modules.restrictFunctorIsoPullback i).inv.app (omegaLog pX B q) ≫
          (omegaLogRestrictIso pX B i q).hom)) := by
  rw [omegaLogRestrictIso_hom, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  exact omegaLogPushforwardTo_restrictBoundary pX B i _ q

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {R : Type} [CommRing R] {X : Scheme}
  (p : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)

theorem logCotangentRestrictBase_id :
    logCotangentRestrictBase p p (by simp) B = 𝟙 _ := by
  apply logCotangent_hom_ext p B
  · intro U a
    exact logCotangentRestrictBase_d p p (by simp) B U a
  · intro U t
    exact logCotangentRestrictBase_dlog p p (by simp) B U t

theorem omegaLogRestrictBase_id (q : Nat) :
    omegaLogRestrictBase p p (by simp) B q = 𝟙 _ := by
  change sheafExteriorMap _ q = _
  rw [logCotangentRestrictBase_id, sheafExteriorMap_id]
  rfl

variable {S T : Type} [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T]
  (pS : X ⟶ Spec (CommRingCat.of S)) (pT : X ⟶ Spec (CommRingCat.of T))
  (hRS : p = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
  (hST : pS = pT ≫ Spec.map (CommRingCat.ofHom (algebraMap S T)))
  (hRT : p = pT ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)))

theorem logCotangentRestrictBase_comp :
    logCotangentRestrictBase p pS hRS B ≫ logCotangentRestrictBase pS pT hST B =
      logCotangentRestrictBase p pT hRT B := by
  apply logCotangent_hom_ext p B
  · intro U a
    change (logCotangentRestrictBase pS pT hST B).val.app U
      ((logCotangentRestrictBase p pS hRS B).val.app U (logCotangentD p B U a)) = _
    rw [logCotangentRestrictBase_d, logCotangentRestrictBase_d, logCotangentRestrictBase_d]
  · intro U t
    change (logCotangentRestrictBase pS pT hST B).val.app U
      ((logCotangentRestrictBase p pS hRS B).val.app U (logCotangentDlog p B U t)) = _
    rw [logCotangentRestrictBase_dlog, logCotangentRestrictBase_dlog, logCotangentRestrictBase_dlog]

theorem omegaLogRestrictBase_comp (q : Nat) :
    omegaLogRestrictBase p pS hRS B q ≫ omegaLogRestrictBase pS pT hST B q =
      omegaLogRestrictBase p pT hRT B q := by
  change sheafExteriorMap _ q ≫ sheafExteriorMap _ q = sheafExteriorMap _ q
  rw [← sheafExteriorMap_comp, logCotangentRestrictBase_comp p B pS pT hRS hST hRT]
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v w x
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X Y : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (i : Y ⟶ X) (pY : Y ⟶ Spec (CommRingCat.of S))
  (hp : i ≫ pX = pY ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
  (C : LabelledCartierBoundary.{0, w} Y) (k : B.J -> C.J)
  (hC : forall j, (C.component (k j)).val = (B.component j).val.comap i)

/-- Pull back logarithmic derivations while extending the coefficient ring. -/
irreducible_def logCotangentScalarPushforwardTo : logCotangentSheaf pX B ⟶
    (Scheme.Modules.pushforward i).obj (logCotangentSheaf pY C) :=
  logCotangentPushforwardTo pX B i
    (pY ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) hp C k hC ≫
      (Scheme.Modules.pushforward i).map
        (logCotangentRestrictBase
          (pY ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) pY rfl C)

theorem logCotangentScalarPushforwardTo_d (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (logCotangentScalarPushforwardTo pX B i pY hp C k hC).val.app U
      (logCotangentD pX B U a) =
      logCotangentD pY C (op (i ⁻¹ᵁ U.unop)) (i.app U.unop a) := by
  rw [logCotangentScalarPushforwardTo_def]
  change (logCotangentRestrictBase
    (pY ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) pY rfl C).val.app
      (op (i ⁻¹ᵁ U.unop))
      ((logCotangentPushforwardTo pX B i
        (pY ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) hp C k hC).val.app U
        (logCotangentD pX B U a)) = _
  rw [logCotangentPushforwardTo_d, logCotangentRestrictBase_d]

theorem logCotangentScalarPushforwardTo_dlog_affine (U : X.Opensᵒᵖ)
    (t : LogFrame B U.unop) (V : Y.affineOpens) (hV : V.1 <= i ⁻¹ᵁ U.unop) :
    (logCotangentSheaf pY C).val.map (homOfLE hV).op
      ((logCotangentScalarPushforwardTo pX B i pY hp C k hC).val.app U
        (logCotangentDlog pX B U t)) =
      logCotangentDlog pY C (op V.1) (t.pullbackTo pX B i C k hC V hV) := by
  let pYR := pY ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))
  let m := logCotangentRestrictBase pYR pY rfl C
  rw [logCotangentScalarPushforwardTo_def]
  change (logCotangentSheaf pY C).val.map (homOfLE hV).op
    (m.val.app (op (i ⁻¹ᵁ U.unop))
      ((logCotangentPushforwardTo pX B i pYR hp C k hC).val.app U
        (logCotangentDlog pX B U t))) = _
  rw [← PresheafOfModules.naturality_apply m.val (homOfLE hV).op,
    logCotangentPushforwardTo_dlog_affine]
  exact logCotangentRestrictBase_dlog pYR pY rfl C (op V.1) _

theorem logCotangentScalarPushforwardTo_unique
    (phi : logCotangentSheaf pX B ⟶ (Scheme.Modules.pushforward i).obj (logCotangentSheaf pY C))
    (hd : forall U a, phi.val.app U (logCotangentD pX B U a) =
      logCotangentD pY C (op (i ⁻¹ᵁ U.unop)) (i.app U.unop a))
    (hl : forall (U : X.Opensᵒᵖ) (t : LogFrame B U.unop) (y : Y), y ∈ i ⁻¹ᵁ U.unop ->
      Exists fun V : Y.affineOpens => Exists fun hV : V.1 <= i ⁻¹ᵁ U.unop => y ∈ V.1 ∧
        (logCotangentSheaf pY C).val.map (homOfLE hV).op
          (phi.val.app U (logCotangentDlog pX B U t)) =
            logCotangentDlog pY C (op V.1) (t.pullbackTo pX B i C k hC V hV)) :
    phi = logCotangentScalarPushforwardTo pX B i pY hp C k hC := by
  apply logCotangent_hom_ext_local pX B i
  · intro U a
    rw [hd, logCotangentScalarPushforwardTo_d]
  · intro U t y hy
    obtain ⟨V, hV, hyV, he⟩ := hl U t y hy
    exact ⟨V.1, hV, hyV, he.trans
      (logCotangentScalarPushforwardTo_dlog_affine pX B i pY hp C k hC U t V hV).symm⟩

/-- Exterior powers of the coefficient-changing logarithmic pullback. -/
def omegaLogScalarPushforwardTo (q : Nat) : omegaLog pX B q ⟶
    (Scheme.Modules.pushforward i).obj (omegaLog pY C q) :=
  sheafExteriorPushforward i (logCotangentScalarPushforwardTo pX B i pY hp C k hC) q

variable {T : Type} [CommRing T] [Algebra S T] [Algebra R T] {Z : Scheme}
  (g : Z ⟶ Y) (pZ : Z ⟶ Spec (CommRingCat.of T))
  (hq : g ≫ pY = pZ ≫ Spec.map (CommRingCat.ofHom (algebraMap S T)))
  (hpq : (g ≫ i) ≫ pX = pZ ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)))
  (E : LabelledCartierBoundary.{0, x} Z) (l : C.J -> E.J)
  (hE : forall j, (E.component (l j)).val = (C.component j).val.comap g)
  (hBE : forall j, (E.component ((l ∘ k) j)).val = (B.component j).val.comap (g ≫ i))

theorem logCotangentScalarPushforwardTo_comp :
    logCotangentScalarPushforwardTo pX B i pY hp C k hC ≫
      (Scheme.Modules.pushforward i).map (logCotangentScalarPushforwardTo pY C g pZ hq E l hE) ≫
        (Scheme.Modules.pushforwardComp g i).hom.app (logCotangentSheaf pZ E) =
      logCotangentScalarPushforwardTo pX B (g ≫ i) pZ hpq E (l ∘ k) hBE := by
  apply logCotangentScalarPushforwardTo_unique
  · intro U a
    refine (logPushforward_comp_app i g _ _ U _).trans ?_
    refine (congrArg ((logCotangentScalarPushforwardTo pY C g pZ hq E l hE).val.app
      (op (i ⁻¹ᵁ U.unop)))
      (logCotangentScalarPushforwardTo_d pX B i pY hp C k hC U a)).trans ?_
    exact (logCotangentScalarPushforwardTo_d pY C g pZ hq E l hE
      (op (i ⁻¹ᵁ U.unop)) _).trans (by rfl)
  · intro U t z hz
    obtain ⟨W, hW, hgz, hWU⟩ := exists_isAffineOpen_mem_and_subset
      (x := g.base z) (U := i ⁻¹ᵁ U.unop) hz
    obtain ⟨V, hV, hzV, hVW⟩ := exists_isAffineOpen_mem_and_subset
      (x := z) (U := g ⁻¹ᵁ W) hgz
    have kV : V <= (g ≫ i) ⁻¹ᵁ U.unop := fun a ha => hWU (hVW ha)
    let Wa : Y.affineOpens := ⟨W, hW⟩
    let Va : Z.affineOpens := ⟨V, hV⟩
    refine ⟨Va, kV, hzV, ?_⟩
    refine (logPushforward_comp_local i g _ _ U _ Wa.1 hWU Va.1 hVW kV).trans ?_
    refine (congrArg (fun m => (logCotangentSheaf pZ E).val.map (homOfLE hVW).op
      ((logCotangentScalarPushforwardTo pY C g pZ hq E l hE).val.app (op Wa.1) m))
      (logCotangentScalarPushforwardTo_dlog_affine pX B i pY hp C k hC U t Wa hWU)).trans ?_
    refine (logCotangentScalarPushforwardTo_dlog_affine pY C g pZ hq E l hE (op Wa.1)
      (t.pullbackTo pX B i C k hC Wa hWU) Va hVW).trans ?_
    apply logCotangentDlog_congr
    · simp only [LogFrame.pullbackTo_label, Equiv.symm_apply_apply, Function.comp]
    · rw [LogFrame.pullbackTo_value, LogFrame.pullbackTo_value, LogFrame.pullbackTo_value]
      exact ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_comp_appLE g i U.unop Wa.1 Va.1 hWU hVW) t.value

theorem omegaLogScalarPushforwardTo_comp (q : Nat) :
    omegaLogScalarPushforwardTo pX B i pY hp C k hC q ≫
      (Scheme.Modules.pushforward i).map
        (omegaLogScalarPushforwardTo pY C g pZ hq E l hE q) ≫
        (Scheme.Modules.pushforwardComp g i).hom.app (omegaLog pZ E q) =
      omegaLogScalarPushforwardTo pX B (g ≫ i) pZ hpq E (l ∘ k) hBE q := by
  unfold omegaLogScalarPushforwardTo
  exact (sheafExteriorPushforward_comp g i
    (logCotangentScalarPushforwardTo pX B i pY hp C k hC)
    (logCotangentScalarPushforwardTo pY C g pZ hq E l hE) q).symm.trans
      (congrArg (fun m => sheafExteriorPushforward (g ≫ i) m q)
        (logCotangentScalarPushforwardTo_comp pX B i pY hp C k hC g pZ hq hpq E l hE hBE))
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => CategoryTheory.Limits.pullback.fst pX f
local notation "ps" => CategoryTheory.Limits.pullback.snd pX f
local notation "BS" => flatPullbackBoundary B pr

theorem logCotangentBaseChangeHom_adjoint_scalar :
    ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
      (logCotangentBaseChangeHom pX B S)) =
      logCotangentScalarPushforwardTo pX B pr ps CategoryTheory.Limits.pullback.condition
        BS id (fun _ => rfl) := by
  apply logCotangentScalarPushforwardTo_unique
  · exact logCotangentBaseChangeHom_adjoint_d pX B S
  · intro U t y hy
    obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset hy
    refine ⟨⟨V, hV⟩, hVU, hyV, ?_⟩
    refine (logCotangentBaseChangeHom_adjoint_dlog_affine pX B S U t ⟨V, hV⟩ hVU).trans ?_
    apply logCotangentDlog_congr
    · change t.label = Finite.equivFin B.J ((Finite.equivFin B.J).symm t.label)
      exact (Equiv.apply_symm_apply _ _).symm
    · rw [LogFrame.pullbackTo_value]
      change (CategoryTheory.Limits.pullback pX f).presheaf.map (𝟙 (op V)) _ = _
      rw [CategoryTheory.Functor.map_id]
      rfl

theorem omegaLogBaseChangeHom_adjoint_scalar (q : Nat) :
    ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
      (omegaLogBaseChangeHom pX B S q)) =
      omegaLogScalarPushforwardTo pX B pr ps CategoryTheory.Limits.pullback.condition
        BS id (fun _ => rfl) q := by
  rw [omegaLogBaseChangeHom_exterior]
  change (Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
    (sheafExteriorPullbackHom pr (logCotangentSheaf pX B) q ≫
      sheafExteriorMap (logCotangentBaseChangeHom pX B S) q) = _
  rw [homEquiv_sheafExteriorPullbackHom_comp, logCotangentBaseChangeHom_adjoint_scalar]
  rfl
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v

-- At top the section types agree; the restriction morphism still needs its identity law.
private theorem logTopRestriction_apply {X Y : Scheme} (f : Y ⟶ X)
    (M : Y.Modules) (h : (⊤ : Y.Opens) <= f ⁻¹ᵁ (⊤ : X.Opens))
    (m : M.val.obj (op (f ⁻¹ᵁ (⊤ : X.Opens)))) :
    M.val.map (homOfLE h).op m = m := by
  change M.val.map (𝟙 (op (f ⁻¹ᵁ (⊤ : X.Opens)))) m = m
  rw [PresheafOfModules.map_id]
  rfl

private theorem logAppLETop {X Y : Scheme} (f : Y ⟶ X)
    (h : (⊤ : Y.Opens) <= f ⁻¹ᵁ (⊤ : X.Opens)) :
    f.appLE ⊤ ⊤ h = f.appTop := by
  change f.app ⊤ ≫ Y.presheaf.map (𝟙 (op (f ⁻¹ᵁ (⊤ : X.Opens)))) = f.appTop
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

private theorem logAffineFrameTopValue
    (A : Type) [CommRing A]
    (B : LabelledCartierBoundary.{0, v} (Spec (CommRingCat.of A)))
    (y : Fin (Nat.card B.J) -> A)
    (hy : forall j, (B.component ((Finite.equivFin B.J).symm j)).val.ideal
      ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y j)})
    (hr : forall j, Function.Injective (fun a => y j * a))
    (j : Fin (Nat.card B.J)) :
    ((logCotangentAffineFrame A B y hy hr j).restrict le_top).value =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv (y j) := by
  have hi : (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of A)).Opens) <= ⊤)).op =
      𝟙 (op (⊤ : (Spec (CommRingCat.of A)).Opens)) := Subsingleton.elim _ _
  change (Spec (CommRingCat.of A)).presheaf.map
    (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of A)).Opens) <= ⊤)).op
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv
        (y (Finite.equivFin B.J ((Finite.equivFin B.J).symm j)))) = _
  rw [hi, CategoryTheory.Functor.map_id, CommRingCat.id_apply, Equiv.apply_symm_apply]

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
private local instance logBaseChangeSectionAlgebra (C : Type) [CommRing C]
    (U : (Spec (CommRingCat.of C)).Opens) :
    Algebra C ((Spec (CommRingCat.of C)).presheaf.obj (op U)) :=
  inferInstanceAs (Algebra C ((Spec.structureSheaf C).obj.obj (op U)))
variable (R S A V : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing V]
  [Algebra R S] [Algebra R A] [Algebra R V] [Algebra S V] [Algebra A V]
  [IsScalarTower R A V] [IsScalarTower R S V] [Algebra.IsPushout R S A V]
  (B : LabelledCartierBoundary.{0, v} (Spec (CommRingCat.of A)))
  [Flat (Spec.map (CommRingCat.ofHom (algebraMap A V)))]
  (y : Fin (Nat.card B.J) -> A)
  (hy : forall a, (B.component ((Finite.equivFin B.J).symm a)).val.ideal
    ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a)})
  (hr : forall a, Function.Injective (fun z => y a * z))
  (hyS : forall a, ((flatPullbackBoundary B
    (Spec.map (CommRingCat.ofHom (algebraMap A V)))).component
    ((Finite.equivFin B.J).symm a)).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of V)).inv (algebraMap A V (y a))})
  (hrS : forall a, Function.Injective (fun z => algebraMap A V (y a) * z))

local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A V))

/-- Degree-one scalar extension on an affine boundary with regular equations on both schemes. -/
def logCotangentAffineBaseChangeIso :
    (Scheme.Modules.pullback g).obj
      (logCotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A))) B) ≅
        logCotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap S V)))
          (flatPullbackBoundary B g) :=
  (Scheme.Modules.pullback g).mapIso (logCotangentAffineIso R A B y hy hr) ≪≫
    logTildeAlgebraPullbackIso A V
        (ModuleCat.of A (_root_.Projective.CommonResidue.LogCotangent R A y)) ≪≫
          (tilde.functor (CommRingCat.of V)).mapIso
            (_root_.Projective.CommonResidue.logBaseChangeCotangentEquiv R S A V y).toModuleIso ≪≫
              (logCotangentAffineIso S V (flatPullbackBoundary B g)
                (fun a => algebraMap A V (y a)) hyS hrS).symm

set_option backward.isDefEq.respectTransparency true in
/-- The affine degree-one comparison sends `1 tensor w` to its algebraic base change. -/
theorem logCotangentAffineBaseChangeIso_adjoint_top
    (w : _root_.Projective.CommonResidue.LogCotangent R A y) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (logCotangentAffineBaseChangeIso R S A V B y hy hr hyS hrS).hom).val.app (op ⊤)
        ((logCotangentAffineIso R A B y hy hr).inv.val.app (op ⊤)
          ((tilde.isoTop (R := CommRingCat.of A)
            (ModuleCat.of A (_root_.Projective.CommonResidue.LogCotangent R A y))).hom w)) =
      (logCotangentAffineIso S V (flatPullbackBoundary B g)
        (fun a => algebraMap A V (y a)) hyS hrS).inv.val.app (op ⊤)
          ((tilde.isoTop (R := CommRingCat.of V)
            (ModuleCat.of V (_root_.Projective.CommonResidue.LogCotangent S V
              (fun a => algebraMap A V (y a)) ))).hom
                (_root_.Projective.CommonResidue.logBaseChangeCotangentEquiv R S A V y
                  ((1 : V) ⊗ₜ[A] w))) := by
  let M := ModuleCat.of A (_root_.Projective.CommonResidue.LogCotangent R A y)
  let N := ModuleCat.of V (_root_.Projective.CommonResidue.LogCotangent S V
    (fun a => algebraMap A V (y a)) )
  let e := _root_.Projective.CommonResidue.logBaseChangeCotangentEquiv R S A V y
  have h := logAdjointIsoApply g
    (logCotangentAffineIso R A B y hy hr) (logTildeAlgebraPullbackIso A V M)
    ((tilde.functor (CommRingCat.of V)).mapIso e.toModuleIso)
    (logCotangentAffineIso S V (flatPullbackBoundary B g)
      (fun a => algebraMap A V (y a)) hyS hrS).symm (op ⊤)
    ((tilde.isoTop (R := CommRingCat.of A) M).hom w)
  refine h.trans ?_
  rw [logTildeAlgebraPullbackIso_unit_top]
  exact congrArg ((logCotangentAffineIso S V (flatPullbackBoundary B g)
    (fun a => algebraMap A V (y a)) hyS hrS).inv.val.app (op ⊤))
      (logTildeEquivTop e ((1 : V) ⊗ₜ[A] w))

set_option backward.isDefEq.respectTransparency true in
/-- The affine degree-one comparison sends `d a` to `d` of the image of `a`. -/
theorem logCotangentAffineBaseChangeIso_adjoint_d (a : A) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (logCotangentAffineBaseChangeIso R S A V B y hy hr hyS hrS).hom).val.app (op ⊤)
        (logCotangentD (Spec.map (CommRingCat.ofHom (algebraMap R A))) B (op ⊤)
          (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) a)) =
      logCotangentD (Spec.map (CommRingCat.ofHom (algebraMap S V))) (flatPullbackBoundary B g)
        (op ⊤) (algebraMap V ((Spec (CommRingCat.of V)).presheaf.obj (op ⊤))
          (algebraMap A V a)) := by
  refine (congrArg (fun z => ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
    (logCotangentAffineBaseChangeIso R S A V B y hy hr hyS hrS).hom).val.app (op ⊤) z)
      (logCotangentAffineIso_inv_d R A B y hy hr ⊤ a).symm).trans ?_
  refine (logCotangentAffineBaseChangeIso_adjoint_top R S A V B y hy hr hyS hrS
    (_root_.Projective.CommonResidue.LogCotangent.d R A y a)).trans ?_
  simp only [_root_.Projective.CommonResidue.logBaseChangeCotangentEquiv,
    _root_.Projective.CommonResidue.logCotangentEquivOfIsBaseChange_tmul, one_smul,
    _root_.Projective.CommonResidue.logCotangentScalarMap_d]
  exact logCotangentAffineIso_inv_d S V (flatPullbackBoundary B g)
    (fun a => algebraMap A V (y a)) hyS hrS ⊤ (algebraMap A V a)

set_option backward.isDefEq.respectTransparency true in
/-- The affine degree-one comparison sends each global frame symbol to the image frame symbol. -/
theorem logCotangentAffineBaseChangeIso_adjoint_dlog (j : Fin (Nat.card B.J)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (logCotangentAffineBaseChangeIso R S A V B y hy hr hyS hrS).hom).val.app (op ⊤)
        (logCotangentDlog (Spec.map (CommRingCat.ofHom (algebraMap R A))) B (op ⊤)
          ((logCotangentAffineFrame A B y hy hr j).restrict le_top)) =
      logCotangentDlog (Spec.map (CommRingCat.ofHom (algebraMap S V))) (flatPullbackBoundary B g)
        (op ⊤) ((logCotangentAffineFrame V (flatPullbackBoundary B g)
          (fun a => algebraMap A V (y a)) hyS hrS j).restrict le_top) := by
  refine (congrArg (fun z => ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
    (logCotangentAffineBaseChangeIso R S A V B y hy hr hyS hrS).hom).val.app (op ⊤) z)
      (logCotangentAffineIso_inv_dlog R A B y hy hr ⊤ j).symm).trans ?_
  refine (logCotangentAffineBaseChangeIso_adjoint_top R S A V B y hy hr hyS hrS
    (_root_.Projective.CommonResidue.LogCotangent.dlog R A y j)).trans ?_
  simp only [_root_.Projective.CommonResidue.logBaseChangeCotangentEquiv,
    _root_.Projective.CommonResidue.logCotangentEquivOfIsBaseChange_tmul, one_smul,
    _root_.Projective.CommonResidue.logCotangentScalarMap_dlog]
  exact logCotangentAffineIso_inv_dlog S V (flatPullbackBoundary B g)
    (fun a => algebraMap A V (y a)) hyS hrS ⊤ j

set_option backward.isDefEq.respectTransparency true in
private theorem logCotangentAffine_hom_ext {N : (Spec (CommRingCat.of A)).Modules}
    (f h : logCotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A))) B ⟶ N)
    (hd : forall a : A, f.val.app (op ⊤)
      (logCotangentD (Spec.map (CommRingCat.ofHom (algebraMap R A))) B (op ⊤)
        (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) a)) =
      h.val.app (op ⊤)
        (logCotangentD (Spec.map (CommRingCat.ofHom (algebraMap R A))) B (op ⊤)
          (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) a)))
    (hl : forall j, f.val.app (op ⊤)
      (logCotangentDlog (Spec.map (CommRingCat.ofHom (algebraMap R A))) B (op ⊤)
        ((logCotangentAffineFrame A B y hy hr j).restrict le_top)) =
      h.val.app (op ⊤)
        (logCotangentDlog (Spec.map (CommRingCat.ofHom (algebraMap R A))) B (op ⊤)
          ((logCotangentAffineFrame A B y hy hr j).restrict le_top))) : f = h := by
  apply (cancel_epi (logCotangentAffineIso R A B y hy hr).inv).mp
  apply (tilde.adjunction (R := CommRingCat.of A)).homEquiv _ _ |>.injective
  apply ModuleCat.hom_ext
  let : Module R ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj N) :=
    Module.compHom _ (algebraMap R A)
  let : IsScalarTower R A ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj N) :=
    IsScalarTower.of_compHom R A _
  apply _root_.Projective.CommonResidue.LogCotangent.linearMap_ext_d
  · intro a
    change f.val.app (op ⊤) ((logCotangentAffineIso R A B y hy hr).inv.val.app (op ⊤)
      (tilde.toOpen (R := CommRingCat.of A)
        (ModuleCat.of A (_root_.Projective.CommonResidue.LogCotangent R A y)) ⊤
          (_root_.Projective.CommonResidue.LogCotangent.d R A y a))) =
        h.val.app (op ⊤) ((logCotangentAffineIso R A B y hy hr).inv.val.app (op ⊤)
          (tilde.toOpen (R := CommRingCat.of A)
            (ModuleCat.of A (_root_.Projective.CommonResidue.LogCotangent R A y)) ⊤
              (_root_.Projective.CommonResidue.LogCotangent.d R A y a)))
    rw [logCotangentAffineIso_inv_d]
    exact hd a
  · intro j
    change f.val.app (op ⊤) ((logCotangentAffineIso R A B y hy hr).inv.val.app (op ⊤)
      (tilde.toOpen (R := CommRingCat.of A)
        (ModuleCat.of A (_root_.Projective.CommonResidue.LogCotangent R A y)) ⊤
          (_root_.Projective.CommonResidue.LogCotangent.dlog R A y j))) =
        h.val.app (op ⊤) ((logCotangentAffineIso R A B y hy hr).inv.val.app (op ⊤)
          (tilde.toOpen (R := CommRingCat.of A)
            (ModuleCat.of A (_root_.Projective.CommonResidue.LogCotangent R A y)) ⊤
              (_root_.Projective.CommonResidue.LogCotangent.dlog R A y j)))
    rw [logCotangentAffineIso_inv_dlog]
    exact hl j

omit [Algebra.IsPushout R S A V] [Flat (Spec.map (CommRingCat.ofHom (algebraMap A V)))] in
private theorem logAffineBaseCompat :
    g ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap S V)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

set_option backward.isDefEq.respectTransparency true in
/-- The affine degree-one comparison is adjoint to the generator-defined scalar pullback. -/
theorem logCotangentAffineBaseChangeIso_adjoint_scalar :
    (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (logCotangentAffineBaseChangeIso R S A V B y hy hr hyS hrS).hom =
      logCotangentScalarPushforwardTo (Spec.map (CommRingCat.ofHom (algebraMap R A))) B g
        (Spec.map (CommRingCat.ofHom (algebraMap S V))) (logAffineBaseCompat R S A V)
        (flatPullbackBoundary B g) id (fun _ => rfl) := by
  apply logCotangentAffine_hom_ext R A B y hy hr
  · intro a
    have hs := logCotangentScalarPushforwardTo_d
      (R := R) (S := S)
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) B g
      (Spec.map (CommRingCat.ofHom (algebraMap S V))) (logAffineBaseCompat R S A V)
      (flatPullbackBoundary B g) id (fun _ => rfl) (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
    have hn :
        (Scheme.ΓSpecIso (CommRingCat.of V)).inv (algebraMap A V a) =
          Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom (algebraMap A V)))
            ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) :=
      ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap A V))) a
    refine (logCotangentAffineBaseChangeIso_adjoint_d R S A V B y hy hr hyS hrS a).trans ?_
    exact (congrArg
      (logCotangentD (Spec.map (CommRingCat.ofHom (algebraMap S V)))
        (flatPullbackBoundary B g) (op ⊤)) hn).trans hs.symm
  · intro j
    let t : LogFrame B (⊤ : (Spec (CommRingCat.of A)).Opens) :=
      (logCotangentAffineFrame A B y hy hr j).restrict le_top
    let tV : LogFrame (flatPullbackBoundary B g)
        (⊤ : (Spec (CommRingCat.of V)).Opens) :=
      (logCotangentAffineFrame V (flatPullbackBoundary B g)
        (fun a => algebraMap A V (y a)) hyS hrS j).restrict le_top
    have htop : (⊤ : (Spec (CommRingCat.of V)).Opens) <=
        g ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens) := by simp
    have hs := logCotangentScalarPushforwardTo_dlog_affine
      (R := R) (S := S)
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) B g
      (Spec.map (CommRingCat.ofHom (algebraMap S V))) (logAffineBaseCompat R S A V)
      (flatPullbackBoundary B g) id (fun _ => rfl) (op ⊤) t
      ⟨⊤, isAffineOpen_top _⟩ htop
    have hrst := logTopRestriction_apply g
      (logCotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap S V)))
        (flatPullbackBoundary B g)) htop
      ((logCotangentScalarPushforwardTo
        (Spec.map (CommRingCat.ofHom (algebraMap R A))) B g
        (Spec.map (CommRingCat.ofHom (algebraMap S V))) (logAffineBaseCompat R S A V)
        (flatPullbackBoundary B g) id (fun _ => rfl)).val.app (op ⊤)
          (logCotangentDlog (Spec.map (CommRingCat.ofHom (algebraMap R A))) B (op ⊤) t))
    have hl :
        logCotangentDlog (Spec.map (CommRingCat.ofHom (algebraMap S V)))
          (flatPullbackBoundary B g) (op ⊤)
          (t.pullbackTo (Spec.map (CommRingCat.ofHom (algebraMap R A))) B g
            (flatPullbackBoundary B g) id (fun _ => rfl) ⟨⊤, isAffineOpen_top _⟩ htop) =
        logCotangentDlog (Spec.map (CommRingCat.ofHom (algebraMap S V)))
          (flatPullbackBoundary B g) (op ⊤) tV := by
      apply logCotangentDlog_congr
      · change Finite.equivFin B.J
          ((Finite.equivFin B.J).symm
            (Finite.equivFin B.J ((Finite.equivFin B.J).symm j))) =
          Finite.equivFin B.J ((Finite.equivFin B.J).symm j)
        exact congrArg (fun z => Finite.equivFin B.J ((Finite.equivFin B.J).symm z))
          ((Finite.equivFin B.J).apply_symm_apply j)
      · refine (LogFrame.pullbackTo_value (Spec.map (CommRingCat.ofHom (algebraMap R A))) B g
          (flatPullbackBoundary B g) id (fun _ => rfl) t ⟨⊤, isAffineOpen_top _⟩ htop).trans ?_
        change Scheme.Hom.appLE (Spec.map (CommRingCat.ofHom (algebraMap A V))) ⊤ ⊤ htop t.value =
          tV.value
        rw [logAppLETop g htop]
        dsimp only [t, tV]
        rw [logAffineFrameTopValue A B y hy hr j,
          logAffineFrameTopValue V (flatPullbackBoundary B g)
            (fun a => algebraMap A V (y a)) hyS hrS j]
        exact (ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap A V))) (y j)).symm
    refine (logCotangentAffineBaseChangeIso_adjoint_dlog R S A V B y hy hr hyS hrS j).trans ?_
    exact (hrst.symm.trans (hs.trans hl)).symm

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v w x
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R T] {X Y Z : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (i : Y ⟶ X) (pY : Y ⟶ Spec (CommRingCat.of S))
  (C : LabelledCartierBoundary.{0, w} Y) (k : B.J -> C.J)
  (hC : forall j, (C.component (k j)).val = (B.component j).val.comap i)
  (g : Z ⟶ Y) (pZ : Z ⟶ Spec (CommRingCat.of T))
  (E : LabelledCartierBoundary.{0, x} Z) (l : C.J -> E.J)
  (hE : forall j, (E.component (l j)).val = (C.component j).val.comap g)

/-- Composites of maps with the pullback generator formulas have the composite formulas. -/
theorem logCotangentScalarPushforwardTo_eq_comp
    (hpq : (g ≫ i) ≫ pX = pZ ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)))
    (hBE : forall j, (E.component ((l ∘ k) j)).val = (B.component j).val.comap (g ≫ i))
    (phi : logCotangentSheaf pX B ⟶ (Scheme.Modules.pushforward i).obj (logCotangentSheaf pY C))
    (psi : logCotangentSheaf pY C ⟶ (Scheme.Modules.pushforward g).obj (logCotangentSheaf pZ E))
    (hd1 : forall U a, phi.val.app U (logCotangentD pX B U a) =
      logCotangentD pY C (op (i ⁻¹ᵁ U.unop)) (i.app U.unop a))
    (hl1 : forall (U : X.Opensᵒᵖ) (t : LogFrame B U.unop) (V : Y.affineOpens)
      (hV : V.1 <= i ⁻¹ᵁ U.unop),
      (logCotangentSheaf pY C).val.map (homOfLE hV).op
        (phi.val.app U (logCotangentDlog pX B U t)) =
          logCotangentDlog pY C (op V.1) (t.pullbackTo pX B i C k hC V hV))
    (hd2 : forall U a, psi.val.app U (logCotangentD pY C U a) =
      logCotangentD pZ E (op (g ⁻¹ᵁ U.unop)) (g.app U.unop a))
    (hl2 : forall (U : Y.Opensᵒᵖ) (t : LogFrame C U.unop) (V : Z.affineOpens)
      (hV : V.1 <= g ⁻¹ᵁ U.unop),
      (logCotangentSheaf pZ E).val.map (homOfLE hV).op
        (psi.val.app U (logCotangentDlog pY C U t)) =
          logCotangentDlog pZ E (op V.1) (t.pullbackTo pY C g E l hE V hV)) :
    phi ≫ (Scheme.Modules.pushforward i).map psi ≫
        (Scheme.Modules.pushforwardComp g i).hom.app (logCotangentSheaf pZ E) =
      logCotangentScalarPushforwardTo pX B (g ≫ i) pZ hpq E (l ∘ k) hBE := by
  apply logCotangentScalarPushforwardTo_unique
  · intro U a
    refine (logPushforward_comp_app i g _ _ U _).trans ?_
    refine (congrArg (psi.val.app (op (i ⁻¹ᵁ U.unop))) (hd1 U a)).trans ?_
    exact (hd2 (op (i ⁻¹ᵁ U.unop)) _).trans (by rfl)
  · intro U t z hz
    obtain ⟨W, hW, hgz, hWU⟩ := exists_isAffineOpen_mem_and_subset
      (x := g.base z) (U := i ⁻¹ᵁ U.unop) hz
    obtain ⟨V, hV, hzV, hVW⟩ := exists_isAffineOpen_mem_and_subset
      (x := z) (U := g ⁻¹ᵁ W) hgz
    have kV : V <= (g ≫ i) ⁻¹ᵁ U.unop := fun a ha => hWU (hVW ha)
    let Wa : Y.affineOpens := ⟨W, hW⟩
    let Va : Z.affineOpens := ⟨V, hV⟩
    refine ⟨Va, kV, hzV, ?_⟩
    refine (logPushforward_comp_local i g _ _ U _ Wa.1 hWU Va.1 hVW kV).trans ?_
    refine (congrArg (fun m => (logCotangentSheaf pZ E).val.map (homOfLE hVW).op
      (psi.val.app (op Wa.1) m)) (hl1 U t Wa hWU)).trans ?_
    refine (hl2 (op Wa.1) (t.pullbackTo pX B i C k hC Wa hWU) Va hVW).trans ?_
    apply logCotangentDlog_congr
    · simp only [LogFrame.pullbackTo_label, Equiv.symm_apply_apply, Function.comp]
    · rw [LogFrame.pullbackTo_value, LogFrame.pullbackTo_value, LogFrame.pullbackTo_value]
      exact ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_comp_appLE g i U.unop Wa.1 Va.1 hWU hVW) t.value

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable {X Y Z : Scheme} (e : X ⟶ Y) (f : Y ⟶ Z)

/-- Adjoints of a composite pullback morphism compose through the pushforwards. -/
theorem logAdjoint_pullbackComp (M : Z.Modules) (N : Y.Modules) (P : X.Modules)
    (m : (Scheme.Modules.pullback f).obj M ⟶ N)
    (n : (Scheme.Modules.pullback e).obj N ⟶ P) :
    (Scheme.Modules.pullbackPushforwardAdjunction (e ≫ f)).homEquiv _ _
      ((Scheme.Modules.pullbackComp e f).inv.app M ≫ (Scheme.Modules.pullback e).map m ≫ n) =
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ m ≫
        (Scheme.Modules.pushforward f).map
          ((Scheme.Modules.pullbackPushforwardAdjunction e).homEquiv _ _ n) ≫
            (Scheme.Modules.pushforwardComp e f).hom.app P := by
  let adj₁ := (Scheme.Modules.pullbackPushforwardAdjunction f).comp
    (Scheme.Modules.pullbackPushforwardAdjunction e)
  let adj₂ := Scheme.Modules.pullbackPushforwardAdjunction (e ≫ f)
  have hu := unit_conjugateEquiv adj₁ adj₂ (Scheme.Modules.pullbackComp e f).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at hu
  have hm : adj₂.homEquiv _ _ ((Scheme.Modules.pullbackComp e f).inv.app M ≫
      ((Scheme.Modules.pullback e).map m ≫ n)) =
      adj₁.homEquiv _ _ ((Scheme.Modules.pullback e).map m ≫ n) ≫
        (Scheme.Modules.pushforwardComp e f).hom.app P := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, ← hu, Category.assoc,
      ← NatTrans.naturality, ← Category.assoc]
    rfl
  rw [hm, Adjunction.comp_homEquiv]
  change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
    ((Scheme.Modules.pullbackPushforwardAdjunction e).homEquiv _ _
      ((Scheme.Modules.pullback e).map m ≫ n)) ≫ _ = _
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Category.assoc]
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v w
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X Y : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (pY : Y ⟶ Spec (CommRingCat.of S))
  (C : LabelledCartierBoundary.{0, w} Y) (k : B.J -> C.J)

/-- Equal scheme maps give the same coefficient-changing pullback, up to `pullbackCongr`. -/
theorem logCotangentScalarPullbackTo_congr {i i' : Y ⟶ X} (h : i = i')
    (hp : i ≫ pX = pY ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (hp' : i' ≫ pX = pY ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (hC : forall j, (C.component (k j)).val = (B.component j).val.comap i)
    (hC' : forall j, (C.component (k j)).val = (B.component j).val.comap i') :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).symm
        (logCotangentScalarPushforwardTo pX B i pY hp C k hC) =
      (Scheme.Modules.pullbackCongr h).hom.app _ ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction i').homEquiv _ _).symm
          (logCotangentScalarPushforwardTo pX B i' pY hp' C k hC') := by
  subst h
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp]
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v w
variable {R : Type} [CommRing R] {X Y : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (j : Y ⟶ X) [IsOpenImmersion j]

/-- On an open immersion the pullback with relabelled actual comaps is invertible. -/
theorem logCotangentPullbackTo_isIso (pY : Y ⟶ Spec (CommRingCat.of R)) (hp : j ≫ pX = pY)
    (C : LabelledCartierBoundary.{0, w} Y) (e : B.J ≃ C.J)
    (hC : forall a, (C.component (e a)).val = (B.component a).val.comap j) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
      (logCotangentPushforwardTo pX B j pY hp C e hC)) := by
  subst hp
  let h := logCartierOfComponents B j C e hC
  have hp : ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
      (logCotangentPushforwardTo pX B j (j ≫ pX) rfl C e hC) =
      (Scheme.Modules.restrictFunctorIsoPullback j).inv.app (logCotangentSheaf pX B) ≫
        (logCotangentRestrictIso pX B j).hom ≫
          (logCotangentRelabel (j ≫ pX) (restrictBoundary B j h) C e
            (fun a => Subtype.ext (hC a))).hom := by
    rw [logCotangentPushforwardTo_def]
    simp only [eqToHom_refl, Category.id_comp]
    rw [Adjunction.homEquiv_naturality_right_symm]
    have hr : (Scheme.Modules.restrictFunctorIsoPullback j).inv.app (logCotangentSheaf pX B) ≫
        (logCotangentRestrictIso pX B j).hom = logCotangentPullback pX j B h := by
      change (Scheme.Modules.restrictFunctorIsoPullback j).inv.app (logCotangentSheaf pX B) ≫
        ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app (logCotangentSheaf pX B) ≫
          logCotangentPullback pX j B h) = _
      rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    rw [← Category.assoc, hr]
    rfl
  rw [hp]
  infer_instance
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable (R S A V : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing V]
  [Algebra R S] [Algebra R A] [Algebra R V] [Algebra S V] [Algebra A V]
  [IsScalarTower R A V] [IsScalarTower R S V] [Algebra.IsPushout R S A V] [Module.Flat R S]
  (B : LabelledCartierBoundary.{0, v} (Spec (CommRingCat.of A)))
  [Flat (Spec.map (CommRingCat.ofHom (algebraMap A V)))]
  (y : Fin (Nat.card B.J) -> A)
  (hy : forall a, (B.component ((Finite.equivFin B.J).symm a)).val.ideal
    ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a)})
  (hr : forall a, Function.Injective (fun z => y a * z))
  (hyS : forall a, ((flatPullbackBoundary B
    (Spec.map (CommRingCat.ofHom (algebraMap A V)))).component
    ((Finite.equivFin B.J).symm a)).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of V)).inv (algebraMap A V (y a))})
  (hrS : forall a, Function.Injective (fun z => algebraMap A V (y a) * z))

local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pV" => Spec.map (CommRingCat.ofHom (algebraMap S V))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A V))
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => pullback.fst pA f
local notation "ps" => pullback.snd pA f

/-- On the affine Cartesian scheme the base-changed components are the comaps along `g`. -/
theorem flatPullbackBoundary_affineBaseChange (a : B.J) :
    ((flatPullbackBoundary B g).component (id a)).val =
      ((flatPullbackBoundary B pr).component a).val.comap
        (omegaAffineBaseChangeSpecIso R S A V).hom := by
  change (B.component a).val.comap g =
    ((B.component a).val.comap pr).comap (omegaAffineBaseChangeSpecIso R S A V).hom
  rw [← Scheme.IdealSheafData.comap_comp, omegaAffineBaseChangeSpecIso_fst]

set_option backward.isDefEq.respectTransparency true in
/-- On an affine boundary with regular equations, flat base change is the algebraic one. -/
theorem logCotangentAffineBaseChangeIso_cartesian :
    (Scheme.Modules.pullbackCongr (omegaAffineBaseChangeSpecIso_fst R S A V)).hom.app
        (logCotangentSheaf pA B) ≫
      (logCotangentAffineBaseChangeIso R S A V B y hy hr hyS hrS).hom =
    (Scheme.Modules.pullbackComp (omegaAffineBaseChangeSpecIso R S A V).hom pr).inv.app
        (logCotangentSheaf pA B) ≫
      (Scheme.Modules.pullback (omegaAffineBaseChangeSpecIso R S A V).hom).map
        (logCotangentBaseChangeHom pA B S) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction
          (omegaAffineBaseChangeSpecIso R S A V).hom).homEquiv _ _).symm
          (logCotangentPushforwardTo ps (flatPullbackBoundary B pr)
            (omegaAffineBaseChangeSpecIso R S A V).hom pV
            (omegaAffineBaseChangeSpecIso_snd R S A V) (flatPullbackBoundary B g) id
            (flatPullbackBoundary_affineBaseChange R S A V B)) := by
  let e := omegaAffineBaseChangeSpecIso R S A V
  let BS := flatPullbackBoundary B pr
  let Bg := flatPullbackBoundary B g
  have hfst : e.hom ≫ pr = g := omegaAffineBaseChangeSpecIso_fst R S A V
  have hsnd : e.hom ≫ ps = pV := omegaAffineBaseChangeSpecIso_snd R S A V
  have hCe := flatPullbackBoundary_affineBaseChange R S A V B
  have hBE : forall a, (Bg.component (id a)).val = (B.component a).val.comap (e.hom ≫ pr) := by
    intro a
    change (B.component a).val.comap g = _
    rw [hfst]
  have hpq : (e.hom ≫ pr) ≫ pA = pV ≫ f := by
    rw [hfst]
    exact logAffineBaseCompat R S A V
  have hcomp : (Scheme.Modules.pullbackComp e.hom pr).inv.app (logCotangentSheaf pA B) ≫
      (Scheme.Modules.pullback e.hom).map (logCotangentBaseChangeHom pA B S) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction e.hom).homEquiv _ _).symm
          (logCotangentPushforwardTo ps BS e.hom pV hsnd Bg id hCe) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (e.hom ≫ pr)).homEquiv _ _).symm
        (logCotangentScalarPushforwardTo pA B (e.hom ≫ pr) pV hpq Bg id hBE) := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction (e.hom ≫ pr)).homEquiv _ _).injective
    rw [logAdjoint_pullbackComp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      logCotangentBaseChangeHom_adjoint_scalar]
    exact logCotangentScalarPushforwardTo_eq_comp pA B pr ps BS id (fun _ => rfl) e.hom pV Bg id
      hCe hpq hBE _ _
      (logCotangentScalarPushforwardTo_d pA B pr ps pullback.condition BS id (fun _ => rfl))
      (logCotangentScalarPushforwardTo_dlog_affine pA B pr ps pullback.condition BS id
        (fun _ => rfl))
      (logCotangentPushforwardTo_d ps BS e.hom pV hsnd Bg id hCe)
      (logCotangentPushforwardTo_dlog_affine ps BS e.hom pV hsnd Bg id hCe)
  have hI := logCotangentAffineBaseChangeIso_adjoint_scalar R S A V B y hy hr hyS hrS
  have hcongr := logCotangentScalarPullbackTo_congr pA B pV Bg id hfst hpq
    (logAffineBaseCompat R S A V) hBE (fun _ => rfl)
  rw [hcongr, ← hI, Equiv.symm_apply_apply] at hcomp
  exact hcomp.symm
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
open scoped TensorProduct
variable (R S A : Type) [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
  [Module.Flat R S]
  (B : LabelledCartierBoundary.{0, v} (Spec (CommRingCat.of A)))
  (y : Fin (Nat.card B.J) -> A)
  (hy : forall a, (B.component ((Finite.equivFin B.J).symm a)).val.ideal
    ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a)})
  (hr : forall a, Function.Injective (fun z => y a * z))

set_option backward.isDefEq.respectTransparency true in
include hy hr in
/-- The flat base-change morphism is invertible on an affine scheme with global regular frames. -/
theorem logCotangentBaseChangeHom_affine_isIso :
    IsIso (logCotangentBaseChangeHom (Spec.map (CommRingCat.ofHom (algebraMap R A))) B S) := by
  let V := S ⊗[R] A
  let : Algebra A V := Algebra.TensorProduct.rightAlgebra
  let pA := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let g := Spec.map (CommRingCat.ofHom (algebraMap A V))
  let pV := Spec.map (CommRingCat.ofHom (algebraMap S V))
  have hflat : Module.Flat A V :=
    Module.Flat.isBaseChange (R := R) (S := A) (M := S) V
      (Algebra.IsPushout.out (R := R) (S := A) (R' := S) (S' := V))
  have : Flat g := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr hflat)
  have hyS : forall a, ((flatPullbackBoundary B g).component
      ((Finite.equivFin B.J).symm a)).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of V)).inv (algebraMap A V (y a))} := by
    intro a
    rw [flatPullbackBoundary_component_val, logIdealComapTop, hy a, Ideal.map_span,
      Set.image_singleton]
    congr 2
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap A V))) (y a)).symm
  have hrS : forall a, Function.Injective (fun z => algebraMap A V (y a) * z) := by
    intro a
    have hreg : IsRegular (y a) := (Commute.isRegular_iff (fun z => mul_comm (y a) z)).mpr (hr a)
    have hh := Module.Flat.isSMulRegular_of_isRegular (M := V) hreg
    simpa only [IsSMulRegular, Algebra.smul_def] using hh
  let e := omegaAffineBaseChangeSpecIso R S A V
  let pr := pullback.fst pA f
  let ps := pullback.snd pA f
  let γ := ((Scheme.Modules.pullbackPushforwardAdjunction e.hom).homEquiv _ _).symm
    (logCotangentPushforwardTo ps (flatPullbackBoundary B pr) e.hom pV
      (omegaAffineBaseChangeSpecIso_snd R S A V) (flatPullbackBoundary B g) id
      (flatPullbackBoundary_affineBaseChange R S A V B))
  have hγ : IsIso γ := logCotangentPullbackTo_isIso ps (flatPullbackBoundary B pr) e.hom pV
    (omegaAffineBaseChangeSpecIso_snd R S A V) (flatPullbackBoundary B g) (Equiv.refl _)
    (flatPullbackBoundary_affineBaseChange R S A V B)
  have hcomp := (logCotangentAffineBaseChangeIso_cartesian R S A V B y hy hr hyS hrS).symm
  have ht : IsIso ((Scheme.Modules.pullbackComp e.hom pr).inv.app (logCotangentSheaf pA B) ≫
      (Scheme.Modules.pullback e.hom).map (logCotangentBaseChangeHom pA B S) ≫ γ) := by
    rw [hcomp]
    infer_instance
  rw [isIso_comp_left_iff, isIso_comp_right_iff] at ht
  let c : Scheme.Modules.pullback e.hom ⋙ Scheme.Modules.pullback e.inv ≅ 𝟭 _ :=
    Scheme.Modules.pullbackComp e.inv e.hom ≪≫
      Scheme.Modules.pullbackCongr e.inv_hom_id ≪≫ Scheme.Modules.pullbackId _
  have : (Scheme.Modules.pullback e.hom ⋙ Scheme.Modules.pullback e.inv).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso c.symm
  have : (Scheme.Modules.pullback e.hom).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_comp _ (Scheme.Modules.pullback e.inv)
  exact isIso_of_reflects_iso _ (Scheme.Modules.pullback e.hom)
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v w
variable {R : Type} [CommRing R] {X Y : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]
  (g : Y ⟶ X) (pY : Y ⟶ Spec (CommRingCat.of R)) (hg : g ≫ pX = pY)
  (C : LabelledCartierBoundary.{0, w} Y) (k : B.J -> C.J)
  (hC : forall a, (C.component (k a)).val = (B.component a).val.comap g)
  (gS : pullback pY (Spec.map (CommRingCat.ofHom (algebraMap R S))) ⟶
    pullback pX (Spec.map (CommRingCat.ofHom (algebraMap R S))))
  (h1 : gS ≫ pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
    pullback.fst pY (Spec.map (CommRingCat.ofHom (algebraMap R S))) ≫ g)
  (h2 : gS ≫ pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
    pullback.snd pY (Spec.map (CommRingCat.ofHom (algebraMap R S))))

local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))

include hC h1 in
/-- On base changes, the target's flat-pulled-back components are the comapped components. -/
theorem flatPullbackBoundary_comap_baseChange (a : B.J) :
    ((flatPullbackBoundary C (pullback.fst pY f)).component (k a)).val =
      ((flatPullbackBoundary B (pullback.fst pX f)).component a).val.comap gS := by
  change (C.component (k a)).val.comap (pullback.fst pY f) =
    ((B.component a).val.comap (pullback.fst pX f)).comap gS
  rw [hC, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h1]

set_option backward.isDefEq.respectTransparency true in
include hg in
/-- The flat base-change morphisms commute with the actual pullbacks along a map of schemes. -/
theorem logCotangentBaseChangeHom_natural :
    (Scheme.Modules.pullbackComp gS (pullback.fst pX f)).inv.app (logCotangentSheaf pX B) ≫
      (Scheme.Modules.pullback gS).map (logCotangentBaseChangeHom pX B S) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction gS).homEquiv _ _).symm
          (logCotangentPushforwardTo (pullback.snd pX f)
            (flatPullbackBoundary B (pullback.fst pX f)) gS (pullback.snd pY f) h2
            (flatPullbackBoundary C (pullback.fst pY f)) k
            (flatPullbackBoundary_comap_baseChange pX B S g pY C k hC gS h1)) =
    (Scheme.Modules.pullbackCongr h1).hom.app (logCotangentSheaf pX B) ≫
      (Scheme.Modules.pullbackComp (pullback.fst pY f) g).inv.app (logCotangentSheaf pX B) ≫
        (Scheme.Modules.pullback (pullback.fst pY f)).map
          (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
            (logCotangentPushforwardTo pX B g pY hg C k hC)) ≫
          logCotangentBaseChangeHom pY C S := by
  let prX := pullback.fst pX f
  let psX := pullback.snd pX f
  let prY := pullback.fst pY f
  let psY := pullback.snd pY f
  let BS := flatPullbackBoundary B prX
  let CS := flatPullbackBoundary C prY
  have hCS := flatPullbackBoundary_comap_baseChange pX B S g pY C k hC gS h1
  have hpq : (gS ≫ prX) ≫ pX = psY ≫ f := by
    rw [h1, Category.assoc, hg]
    exact pullback.condition
  have hBE : forall a, (CS.component (k a)).val = (B.component a).val.comap (gS ≫ prX) := by
    intro a
    change (C.component (k a)).val.comap prY = _
    rw [hC, h1, Scheme.IdealSheafData.comap_comp]
  have hpq' : (prY ≫ g) ≫ pX = psY ≫ f := by
    rw [Category.assoc, hg]
    exact pullback.condition
  have hBE' : forall a, (CS.component (k a)).val = (B.component a).val.comap (prY ≫ g) := by
    intro a
    change (C.component (k a)).val.comap prY = _
    rw [hC, Scheme.IdealSheafData.comap_comp]
  have hL : (Scheme.Modules.pullbackComp gS prX).inv.app (logCotangentSheaf pX B) ≫
      (Scheme.Modules.pullback gS).map (logCotangentBaseChangeHom pX B S) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction gS).homEquiv _ _).symm
          (logCotangentPushforwardTo psX BS gS psY h2 CS k hCS) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (gS ≫ prX)).homEquiv _ _).symm
        (logCotangentScalarPushforwardTo pX B (gS ≫ prX) psY hpq CS k hBE) := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction (gS ≫ prX)).homEquiv _ _).injective
    rw [logAdjoint_pullbackComp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      logCotangentBaseChangeHom_adjoint_scalar]
    exact logCotangentScalarPushforwardTo_eq_comp pX B prX psX BS id (fun _ => rfl) gS psY CS k
      hCS hpq hBE _ _
      (logCotangentScalarPushforwardTo_d pX B prX psX pullback.condition BS id (fun _ => rfl))
      (logCotangentScalarPushforwardTo_dlog_affine pX B prX psX pullback.condition BS id
        (fun _ => rfl))
      (logCotangentPushforwardTo_d psX BS gS psY h2 CS k hCS)
      (logCotangentPushforwardTo_dlog_affine psX BS gS psY h2 CS k hCS)
  have hR : ((Scheme.Modules.pullbackPushforwardAdjunction (prY ≫ g)).homEquiv _ _).symm
        (logCotangentScalarPushforwardTo pX B (prY ≫ g) psY hpq' CS k hBE') =
      (Scheme.Modules.pullbackComp prY g).inv.app (logCotangentSheaf pX B) ≫
        (Scheme.Modules.pullback prY).map
          (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
            (logCotangentPushforwardTo pX B g pY hg C k hC)) ≫
          logCotangentBaseChangeHom pY C S := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction (prY ≫ g)).homEquiv _ _).injective
    rw [logAdjoint_pullbackComp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      logCotangentBaseChangeHom_adjoint_scalar]
    exact (logCotangentScalarPushforwardTo_eq_comp pX B g pY C k hC prY psY CS id
      (fun _ => rfl) hpq' hBE' _ _
      (logCotangentPushforwardTo_d pX B g pY hg C k hC)
      (logCotangentPushforwardTo_dlog_affine pX B g pY hg C k hC)
      (logCotangentScalarPushforwardTo_d pY C prY psY pullback.condition CS id (fun _ => rfl))
      (logCotangentScalarPushforwardTo_dlog_affine pY C prY psY pullback.condition CS id
        (fun _ => rfl))).symm
  rw [hL, logCotangentScalarPullbackTo_congr pX B psY CS k h1 hpq hpq' hBE hBE', hR]

include hg h1 h2 in
private theorem logBaseChangePullback_isIso [IsOpenImmersion g] [IsOpenImmersion gS]
    (e : B.J ≃ C.J) (hCe : forall a, (C.component (e a)).val = (B.component a).val.comap g)
    (hY : IsIso (logCotangentBaseChangeHom pY C S)) :
    IsIso ((Scheme.Modules.pullback gS).map (logCotangentBaseChangeHom pX B S)) := by
  have sq := logCotangentBaseChangeHom_natural pX B S g pY hg C e hCe gS h1 h2
  have : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction gS).homEquiv _ _).symm
      (logCotangentPushforwardTo (pullback.snd pX f)
        (flatPullbackBoundary B (pullback.fst pX f)) gS (pullback.snd pY f) h2
        (flatPullbackBoundary C (pullback.fst pY f)) e
        (flatPullbackBoundary_comap_baseChange pX B S g pY C e hCe gS h1))) :=
    logCotangentPullbackTo_isIso (pullback.snd pX f) (flatPullbackBoundary B (pullback.fst pX f))
      gS (pullback.snd pY f) h2 (flatPullbackBoundary C (pullback.fst pY f)) e
      (flatPullbackBoundary_comap_baseChange pX B S g pY C e hCe gS h1)
  have : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
      (logCotangentPushforwardTo pX B g pY hg C e hCe)) :=
    logCotangentPullbackTo_isIso pX B g pY hg C e hCe
  have ht : IsIso ((Scheme.Modules.pullbackComp gS (pullback.fst pX f)).inv.app
      (logCotangentSheaf pX B) ≫
      (Scheme.Modules.pullback gS).map (logCotangentBaseChangeHom pX B S) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction gS).homEquiv _ _).symm
          (logCotangentPushforwardTo (pullback.snd pX f)
            (flatPullbackBoundary B (pullback.fst pX f)) gS (pullback.snd pY f) h2
            (flatPullbackBoundary C (pullback.fst pY f)) e
            (flatPullbackBoundary_comap_baseChange pX B S g pY C e hCe gS h1))) := by
    rw [sq]
    infer_instance
  rw [isIso_comp_left_iff, isIso_comp_right_iff] at ht
  exact ht
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {X : Scheme} (B : LabelledCartierBoundary.{0, v} X)

/-- Around each point, one affine open carries regular generators of every component. -/
theorem logBoundaryAffineFrames (x : X) :
    Exists fun U : X.affineOpens => x ∈ U.1 ∧
      Exists fun t : B.J -> X.presheaf.obj (op U.1) =>
        forall j, (B.component j).val.ideal U = Ideal.span {t j} ∧
          Function.Injective (fun a => t j * a) := by
  classical
  choose V hx t ht hr using fun j => (B.component j).property x
  let O : X.Opens := ⨅ j, (V j).1
  have hxO : x ∈ O := by
    change x ∈ (O : Set X)
    simp only [O, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    exact hx
  obtain ⟨U, hU, hxU, hUO⟩ := exists_isAffineOpen_mem_and_subset hxO
  let Ua : X.affineOpens := ⟨U, hU⟩
  have hUV (j : B.J) : U <= (V j).1 :=
    hUO.trans (show O <= (V j).1 from iInf_le (fun a => (V a).1) j)
  refine ⟨Ua, hxU, fun j => X.presheaf.map (homOfLE (hUV j)).op (t j), fun j => ⟨?_, ?_⟩⟩
  · rw [← (B.component j).val.map_ideal (U := Ua) (V := V j) (hUV j), ht j, Ideal.map_span]
    simp only [Set.image_singleton]
    rfl
  · exact logRegularAffineRestriction (V j) Ua (hUV j) (t j) (hr j)
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]

private theorem logFromSpec_appLE {U : X.Opens} (hU : IsAffineOpen U)
    (e : (⊤ : (Spec Γ(X, U)).Opens) <= hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U ⊤ e = (Scheme.ΓSpecIso Γ(X, U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  have hi : (eqToHom hU.fromSpec_preimage_self).op ≫ (homOfLE e).op =
      𝟙 (op (⊤ : (Spec Γ(X, U)).Opens)) := Subsingleton.elim _ _
  rw [hi, CategoryTheory.Functor.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency true in
private theorem logCotangentBaseChangeHom_fromSpec_isIso {U : X.Opens} (hU : IsAffineOpen U)
    (t : B.J -> Γ(X, U)) (ht : forall a, (B.component a).val.ideal ⟨U, hU⟩ = Ideal.span {t a})
    (hr : forall a, Function.Injective (fun z => t a * z)) :
    IsIso (logCotangentBaseChangeHom (hU.fromSpec ≫ pX)
      (flatPullbackBoundary B hU.fromSpec) S) := by
  let A : Type := Γ(X, U)
  let : Algebra R A := (Spec.preimage (hU.fromSpec ≫ pX)).hom.toAlgebra
  have ha : hU.fromSpec ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)) :=
    (Spec.map_preimage (hU.fromSpec ≫ pX)).symm
  rw [ha]
  refine logCotangentBaseChangeHom_affine_isIso R S A (flatPullbackBoundary B hU.fromSpec)
    (fun a => t ((Finite.equivFin B.J).symm a)) ?_ ?_
  · intro a
    have he : (⊤ : (Spec Γ(X, U)).Opens) <= hU.fromSpec ⁻¹ᵁ U := hU.fromSpec_preimage_self.ge
    change ((B.component ((Finite.equivFin B.J).symm a)).val.comap hU.fromSpec).ideal _ = _
    rw [logIdealComapAffine _ hU.fromSpec ⟨U, hU⟩ ⟨⊤, isAffineOpen_top _⟩ he, ht, Ideal.map_span,
      Set.image_singleton, logFromSpec_appLE hU he]
  · intro a
    exact hr _

omit [Module.Flat R S] in
private theorem logBaseChangeOpenSquare {Y : Scheme} (j : Y ⟶ X) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let prX := pullback.fst pX f
    let prY := pullback.fst (j ≫ pX) f
    let jS : pullback (j ≫ pX) f ⟶ pullback pX f :=
      pullback.lift (prY ≫ j) (pullback.snd (j ≫ pX) f)
        (by rw [Category.assoc]; exact pullback.condition)
    IsPullback jS prY prX j := by
  dsimp only
  apply IsPullback.of_right (t := (IsPullback.of_hasPullback pX _).flip)
    (s := ?_) (pullback.lift_fst _ _ _)
  rw [pullback.lift_snd]
  exact (IsPullback.of_hasPullback (j ≫ pX) _).flip

set_option backward.isDefEq.respectTransparency true in
/-- The generator-defined flat base-change morphism of logarithmic cotangents is invertible. -/
theorem logCotangentBaseChangeHom_isIso : IsIso (logCotangentBaseChangeHom pX B S) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let XS := pullback pX f
  let pr := pullback.fst pX f
  let m := logCotangentBaseChangeHom pX B S
  have hs : forall y : XS, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map
      ((Scheme.Modules.toPresheaf XS).map m)) := by
    intro y
    obtain ⟨U, hxU, t, ht⟩ := logBoundaryAffineFrames B (pr y)
    let j := U.2.fromSpec
    have : IsOpenImmersion j := IsAffineOpen.isOpenImmersion_fromSpec _
    obtain ⟨z, hz⟩ : pr y ∈ Set.range j := by
      rw [U.2.range_fromSpec]
      exact hxU
    let pY := j ≫ pX
    let prY := pullback.fst pY f
    let jS : pullback pY f ⟶ XS := pullback.lift (prY ≫ j) (pullback.snd pY f)
      (by rw [Category.assoc]; exact pullback.condition)
    have sq : IsPullback jS prY pr j := logBaseChangeOpenSquare pX S j
    have : IsOpenImmersion jS := MorphismProperty.of_isPullback sq.flip inferInstance
    have hRange : Set.range jS = pr ⁻¹' Set.range j := by
      have he : Function.Surjective sq.isoPullback.hom :=
        sq.isoPullback.hom.homeomorph.surjective
      rw [← sq.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
        Set.range_eq_univ.mpr he, Set.image_univ,
        Scheme.Pullback.range_fst]
    obtain ⟨v, hv⟩ : y ∈ Set.range jS := by
      rw [hRange]
      exact ⟨z, hz⟩
    have hY := logCotangentBaseChangeHom_fromSpec_isIso pX B S U.2 t
      (fun a => (ht a).1) (fun a => (ht a).2)
    have : IsIso ((Scheme.Modules.pullback jS).map m) :=
      logBaseChangePullback_isIso pX B S j pY rfl (flatPullbackBoundary B j)
        jS (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (Equiv.refl _) (fun _ => rfl) hY
    have : IsIso ((Scheme.Modules.restrictFunctor jS).map m) := by
      have hn := (Scheme.Modules.restrictFunctorIsoPullback jS).hom.naturality m
      have ht : IsIso ((Scheme.Modules.restrictFunctor jS).map m ≫
          (Scheme.Modules.restrictFunctorIsoPullback jS).hom.app _) := by
        rw [hn]
        infer_instance
      exact (isIso_comp_right_iff _ _).mp ht
    rw [← hv]
    let e := Scheme.Modules.restrictStalkNatIso jS v
    have hn := e.hom.naturality m
    have ht : IsIso (((Scheme.Modules.restrictFunctor jS ⋙
        Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat v).map m) ≫
          e.hom.app _) := by
      change IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat v).map
        ((Scheme.Modules.toPresheaf _).map ((Scheme.Modules.restrictFunctor jS).map m)) ≫ _)
      infer_instance
    rw [hn] at ht
    exact (isIso_comp_left_iff _ _).mp ht
  let a := (SheafOfModules.toSheaf XS.ringCatSheaf).map m
  have (y : XS) : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map a.hom) := hs y
  have : IsIso a := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso a
  have ha : IsIso ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of XS))
      AddCommGrpCat).map a) := inferInstance
  have : IsIso ((Scheme.Modules.toPresheaf XS).map m) := ha
  exact isIso_of_reflects_iso _ (Scheme.Modules.toPresheaf XS)

/-- The flat base-change morphism is invertible in every exterior degree. -/
theorem omegaLogBaseChangeHom_isIso (q : Nat) : IsIso (omegaLogBaseChangeHom pX B S q) := by
  rw [omegaLogBaseChangeHom_exterior]
  have := logCotangentBaseChangeHom_isIso pX B S
  exact IsIso.comp_isIso' inferInstance
    (sheafExteriorMapIso (asIso (logCotangentBaseChangeHom pX B S)) q).isIso_hom

/-- Flat base change of logarithmic cotangents on the actual Cartesian scheme. -/
def logCotangentFlatBaseChange :
    (Scheme.Modules.pullback (pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S))))).obj
        (logCotangentSheaf pX B) ≅
      logCotangentSheaf (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R S))))
        (flatPullbackBoundary B
          (pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S))))) :=
  haveI := logCotangentBaseChangeHom_isIso pX B S
  asIso (logCotangentBaseChangeHom pX B S)

/-- Flat base change of logarithmic forms on the actual Cartesian scheme, relative to `S`. -/
def omegaLog_flatBaseChange (q : Nat) :
    (Scheme.Modules.pullback (pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S))))).obj
        (omegaLog pX B q) ≅
      omegaLog (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R S))))
        (flatPullbackBoundary B
          (pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S))))) q :=
  haveI := omegaLogBaseChangeHom_isIso pX B S q
  asIso (omegaLogBaseChangeHom pX B S q)

theorem logCotangentFlatBaseChange_hom :
    (logCotangentFlatBaseChange pX B S).hom = logCotangentBaseChangeHom pX B S := rfl

theorem omegaLog_flatBaseChange_hom (q : Nat) :
    (omegaLog_flatBaseChange pX B S q).hom = omegaLogBaseChangeHom pX B S q := rfl
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v w
variable {R T : Type} [CommRing R] [CommRing T] [Algebra R T] {X Y : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (pY : Y ⟶ Spec (CommRingCat.of T))
  (C : LabelledCartierBoundary.{0, w} Y) (k : B.J -> C.J)

/-- Equal scheme maps give the same exterior coefficient-changing pullback. -/
theorem omegaLogScalarPullbackTo_congr {i i' : Y ⟶ X} (h : i = i')
    (hp : i ≫ pX = pY ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)))
    (hp' : i' ≫ pX = pY ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)))
    (hC : forall j, (C.component (k j)).val = (B.component j).val.comap i)
    (hC' : forall j, (C.component (k j)).val = (B.component j).val.comap i') (q : Nat) :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).symm
        (omegaLogScalarPushforwardTo pX B i pY hp C k hC q) =
      (Scheme.Modules.pullbackCongr h).hom.app _ ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction i').homEquiv _ _).symm
          (omegaLogScalarPushforwardTo pX B i' pY hp' C k hC' q) := by
  subst h
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp]
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v w
variable {R : Type} [CommRing R] {X Y : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]
  (g : Y ⟶ X) (pY : Y ⟶ Spec (CommRingCat.of R)) (hg : g ≫ pX = pY)
  (C : LabelledCartierBoundary.{0, w} Y) (k : B.J -> C.J)
  (hC : forall a, (C.component (k a)).val = (B.component a).val.comap g)
  (gS : pullback pY (Spec.map (CommRingCat.ofHom (algebraMap R S))) ⟶
    pullback pX (Spec.map (CommRingCat.ofHom (algebraMap R S))))
  (h1 : gS ≫ pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
    pullback.fst pY (Spec.map (CommRingCat.ofHom (algebraMap R S))) ≫ g)
  (h2 : gS ≫ pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
    pullback.snd pY (Spec.map (CommRingCat.ofHom (algebraMap R S))))

local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))

set_option backward.isDefEq.respectTransparency true in
include hg in
/-- In every exterior degree, flat base change commutes with pullback along a map of schemes. -/
theorem omegaLogBaseChangeHom_natural (q : Nat) :
    (Scheme.Modules.pullbackComp gS (pullback.fst pX f)).inv.app (omegaLog pX B q) ≫
      (Scheme.Modules.pullback gS).map (omegaLogBaseChangeHom pX B S q) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction gS).homEquiv _ _).symm
          (omegaLogPushforwardTo (pullback.snd pX f)
            (flatPullbackBoundary B (pullback.fst pX f)) gS (pullback.snd pY f) h2
            (flatPullbackBoundary C (pullback.fst pY f)) k
            (flatPullbackBoundary_comap_baseChange pX B S g pY C k hC gS h1) q) =
    (Scheme.Modules.pullbackCongr h1).hom.app (omegaLog pX B q) ≫
      (Scheme.Modules.pullbackComp (pullback.fst pY f) g).inv.app (omegaLog pX B q) ≫
        (Scheme.Modules.pullback (pullback.fst pY f)).map
          (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
            (omegaLogPushforwardTo pX B g pY hg C k hC q)) ≫
          omegaLogBaseChangeHom pY C S q := by
  let prX := pullback.fst pX f
  let psX := pullback.snd pX f
  let prY := pullback.fst pY f
  let psY := pullback.snd pY f
  let BS := flatPullbackBoundary B prX
  let CS := flatPullbackBoundary C prY
  have hCS := flatPullbackBoundary_comap_baseChange pX B S g pY C k hC gS h1
  have hpq : (gS ≫ prX) ≫ pX = psY ≫ f := by
    rw [h1, Category.assoc, hg]
    exact pullback.condition
  have hBE : forall a, (CS.component (k a)).val = (B.component a).val.comap (gS ≫ prX) := by
    intro a
    change (C.component (k a)).val.comap prY = _
    rw [hC, h1, Scheme.IdealSheafData.comap_comp]
  have hpq' : (prY ≫ g) ≫ pX = psY ≫ f := by
    rw [Category.assoc, hg]
    exact pullback.condition
  have hBE' : forall a, (CS.component (k a)).val = (B.component a).val.comap (prY ≫ g) := by
    intro a
    change (C.component (k a)).val.comap prY = _
    rw [hC, Scheme.IdealSheafData.comap_comp]
  have e1 := logCotangentScalarPushforwardTo_eq_comp pX B prX psX BS id (fun _ => rfl) gS psY CS k
      hCS hpq hBE _ _
      (logCotangentScalarPushforwardTo_d pX B prX psX pullback.condition BS id (fun _ => rfl))
      (logCotangentScalarPushforwardTo_dlog_affine pX B prX psX pullback.condition BS id
        (fun _ => rfl))
      (logCotangentPushforwardTo_d psX BS gS psY h2 CS k hCS)
      (logCotangentPushforwardTo_dlog_affine psX BS gS psY h2 CS k hCS)
  have e2 := logCotangentScalarPushforwardTo_eq_comp pX B g pY C k hC prY psY CS id
      (fun _ => rfl) hpq' hBE' _ _
      (logCotangentPushforwardTo_d pX B g pY hg C k hC)
      (logCotangentPushforwardTo_dlog_affine pX B g pY hg C k hC)
      (logCotangentScalarPushforwardTo_d pY C prY psY pullback.condition CS id (fun _ => rfl))
      (logCotangentScalarPushforwardTo_dlog_affine pY C prY psY pullback.condition CS id
        (fun _ => rfl))
  have hL : (Scheme.Modules.pullbackComp gS prX).inv.app (omegaLog pX B q) ≫
      (Scheme.Modules.pullback gS).map (omegaLogBaseChangeHom pX B S q) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction gS).homEquiv _ _).symm
          (omegaLogPushforwardTo psX BS gS psY h2 CS k hCS q) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (gS ≫ prX)).homEquiv _ _).symm
        (omegaLogScalarPushforwardTo pX B (gS ≫ prX) psY hpq CS k hBE q) := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction (gS ≫ prX)).homEquiv _ _).injective
    rw [logAdjoint_pullbackComp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      omegaLogBaseChangeHom_adjoint_scalar]
    unfold omegaLogScalarPushforwardTo omegaLogPushforwardTo
    exact (sheafExteriorPushforward_comp gS prX _ _ q).symm.trans
      (congrArg (fun m => sheafExteriorPushforward (gS ≫ prX) m q) e1)
  have hR : ((Scheme.Modules.pullbackPushforwardAdjunction (prY ≫ g)).homEquiv _ _).symm
        (omegaLogScalarPushforwardTo pX B (prY ≫ g) psY hpq' CS k hBE' q) =
      (Scheme.Modules.pullbackComp prY g).inv.app (omegaLog pX B q) ≫
        (Scheme.Modules.pullback prY).map
          (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
            (omegaLogPushforwardTo pX B g pY hg C k hC q)) ≫
          omegaLogBaseChangeHom pY C S q := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction (prY ≫ g)).homEquiv _ _).injective
    rw [logAdjoint_pullbackComp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      omegaLogBaseChangeHom_adjoint_scalar]
    unfold omegaLogScalarPushforwardTo omegaLogPushforwardTo
    exact ((sheafExteriorPushforward_comp prY g _ _ q).symm.trans
      (congrArg (fun m => sheafExteriorPushforward (prY ≫ g) m q) e2)).symm
  rw [hL, omegaLogScalarPullbackTo_congr pX B psY CS k h1 hpq hpq' hBE hBE' q, hR]
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]

local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => pullback.fst pX f
local notation "ps" => pullback.snd pX f
local notation "BS" => flatPullbackBoundary B pr

theorem omegaLog_flatBaseChange_wedge (p q : Nat) :
    (Scheme.Modules.pullback pr).map (omegaLogWedge pX B p q) ≫
      (omegaLog_flatBaseChange pX B S (p + q)).hom =
      (sheafTensorPullbackIso pr (omegaLog pX B p) (omegaLog pX B q)).hom ≫
        sheafTensorMap (omegaLog_flatBaseChange pX B S p).hom
          (omegaLog_flatBaseChange pX B S q).hom ≫ omegaLogWedge ps BS p q :=
  omegaLogBaseChangeHom_wedge pX B S p q

theorem omegaLog_flatBaseChange_inv_wedge (p q : Nat) :
    sheafTensorMap (omegaLog_flatBaseChange pX B S p).inv (omegaLog_flatBaseChange pX B S q).inv ≫
      (sheafTensorPullbackIso pr (omegaLog pX B p) (omegaLog pX B q)).inv ≫
        (Scheme.Modules.pullback pr).map (omegaLogWedge pX B p q) =
      omegaLogWedge ps BS p q ≫ (omegaLog_flatBaseChange pX B S (p + q)).inv := by
  apply (Iso.eq_comp_inv (omegaLog_flatBaseChange pX B S (p + q))).mpr
  simp only [Category.assoc]
  rw [omegaLog_flatBaseChange_wedge]
  simp only [Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← sheafTensorMap_comp]
  simp only [Iso.inv_hom_id, sheafTensorMap_id, Category.id_comp]

/-- In degree zero, flat base change is the pullback of the structure sheaf. -/
theorem omegaLog_flatBaseChange_zero :
    (omegaLog_flatBaseChange pX B S 0).hom ≫ (omegaLog_zero ps BS).hom =
      (Scheme.Modules.pullback pr).map (omegaLog_zero pX B).hom ≫
        (sheafUnitPullbackIso pr).hom := by
  change omegaLogBaseChangeHom pX B S 0 ≫ _ = _
  rw [omegaLogBaseChangeHom_exterior]
  dsimp only [omegaLog_zero]
  rw [Category.assoc, sheafExteriorMap_zero]
  exact sheafExteriorPullbackHom_zero pr (logCotangentSheaf pX B)
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {R : Type} (S T : Type) [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  [Module.Flat R S] [Module.Flat S T] [Module.Flat R T] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)

local notation "fRS" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "fST" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "fRT" => Spec.map (CommRingCat.ofHom (algebraMap R T))
local notation "prS" => pullback.fst pX fRS
local notation "psS" => pullback.snd pX fRS
local notation "prST" => pullback.fst psS fST
local notation "psST" => pullback.snd psS fST
local notation "prT" => pullback.fst pX fRT
local notation "psT" => pullback.snd pX fRT

/-- The iterated base-changed boundary consists of the comaps along the comparison map. -/
theorem flatPullbackBoundary_baseChangeComp (a : B.J) :
    ((flatPullbackBoundary (flatPullbackBoundary B prS) prST).component a).val =
      ((flatPullbackBoundary B prT).component a).val.comap
        (omegaBaseChangeCompSpecIso S T pX).hom := by
  change ((B.component a).val.comap prS).comap prST =
    ((B.component a).val.comap prT).comap (omegaBaseChangeCompSpecIso S T pX).hom
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    omegaBaseChangeCompSpecIso_fst]

set_option backward.isDefEq.respectTransparency true in
/-- Successive flat base changes `R -> S -> T` agree with the direct change `R -> T`. -/
theorem logCotangentBaseChangeHom_comp :
    (Scheme.Modules.pullbackComp prST prS).inv.app (logCotangentSheaf pX B) ≫
      (Scheme.Modules.pullback prST).map (logCotangentBaseChangeHom pX B S) ≫
        logCotangentBaseChangeHom psS (flatPullbackBoundary B prS) T =
    (Scheme.Modules.pullbackCongr (omegaBaseChangeCompSpecIso_fst S T pX).symm).hom.app
        (logCotangentSheaf pX B) ≫
      (Scheme.Modules.pullbackComp (omegaBaseChangeCompSpecIso S T pX).hom prT).inv.app
        (logCotangentSheaf pX B) ≫
        (Scheme.Modules.pullback (omegaBaseChangeCompSpecIso S T pX).hom).map
          (logCotangentBaseChangeHom pX B T) ≫
          ((Scheme.Modules.pullbackPushforwardAdjunction
            (omegaBaseChangeCompSpecIso S T pX).hom).homEquiv _ _).symm
            (logCotangentPushforwardTo psT (flatPullbackBoundary B prT)
              (omegaBaseChangeCompSpecIso S T pX).hom psST
              (omegaBaseChangeCompSpecIso_snd S T pX)
              (flatPullbackBoundary (flatPullbackBoundary B prS) prST) id
              (flatPullbackBoundary_baseChangeComp S T pX B)) := by
  let c := (omegaBaseChangeCompSpecIso S T pX).hom
  let BS := flatPullbackBoundary B prS
  let BT := flatPullbackBoundary B prT
  let BST := flatPullbackBoundary BS prST
  have hfST : fST ≫ fRS = fRT := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have hpq : (prST ≫ prS) ≫ pX = psST ≫ fRT := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
      Category.assoc, hfST]
  have hBE : forall a, (BST.component (id a)).val = (B.component a).val.comap (prST ≫ prS) := by
    intro a
    change ((B.component a).val.comap prS).comap prST = _
    rw [Scheme.IdealSheafData.comap_comp]
  have hpq' : (c ≫ prT) ≫ pX = psST ≫ fRT := by
    rw [omegaBaseChangeCompSpecIso_fst]
    exact hpq
  have hBE' : forall a, (BST.component (id a)).val = (B.component a).val.comap (c ≫ prT) := by
    intro a
    rw [omegaBaseChangeCompSpecIso_fst]
    exact hBE a
  have hCc := flatPullbackBoundary_baseChangeComp S T pX B
  have hL : (Scheme.Modules.pullbackComp prST prS).inv.app (logCotangentSheaf pX B) ≫
      (Scheme.Modules.pullback prST).map (logCotangentBaseChangeHom pX B S) ≫
        logCotangentBaseChangeHom psS BS T =
      ((Scheme.Modules.pullbackPushforwardAdjunction (prST ≫ prS)).homEquiv _ _).symm
        (logCotangentScalarPushforwardTo pX B (prST ≫ prS) psST hpq BST id hBE) := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction (prST ≫ prS)).homEquiv _ _).injective
    rw [logAdjoint_pullbackComp, Equiv.apply_symm_apply,
      logCotangentBaseChangeHom_adjoint_scalar, logCotangentBaseChangeHom_adjoint_scalar]
    exact logCotangentScalarPushforwardTo_eq_comp pX B prS psS BS id (fun _ => rfl) prST psST
      BST id (fun _ => rfl) hpq hBE _ _
      (logCotangentScalarPushforwardTo_d pX B prS psS pullback.condition BS id (fun _ => rfl))
      (logCotangentScalarPushforwardTo_dlog_affine pX B prS psS pullback.condition BS id
        (fun _ => rfl))
      (logCotangentScalarPushforwardTo_d psS BS prST psST pullback.condition BST id
        (fun _ => rfl))
      (logCotangentScalarPushforwardTo_dlog_affine psS BS prST psST pullback.condition BST id
        (fun _ => rfl))
  have hR : ((Scheme.Modules.pullbackPushforwardAdjunction (c ≫ prT)).homEquiv _ _).symm
        (logCotangentScalarPushforwardTo pX B (c ≫ prT) psST hpq' BST id hBE') =
      (Scheme.Modules.pullbackComp c prT).inv.app (logCotangentSheaf pX B) ≫
        (Scheme.Modules.pullback c).map (logCotangentBaseChangeHom pX B T) ≫
          ((Scheme.Modules.pullbackPushforwardAdjunction c).homEquiv _ _).symm
            (logCotangentPushforwardTo psT BT c psST (omegaBaseChangeCompSpecIso_snd S T pX)
              BST id hCc) := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction (c ≫ prT)).homEquiv _ _).injective
    rw [Equiv.apply_symm_apply, logAdjoint_pullbackComp, Equiv.apply_symm_apply,
      logCotangentBaseChangeHom_adjoint_scalar]
    exact (logCotangentScalarPushforwardTo_eq_comp pX B prT psT BT id (fun _ => rfl) c psST
      BST id hCc hpq' hBE' _ _
      (logCotangentScalarPushforwardTo_d pX B prT psT pullback.condition BT id (fun _ => rfl))
      (logCotangentScalarPushforwardTo_dlog_affine pX B prT psT pullback.condition BT id
        (fun _ => rfl))
      (logCotangentPushforwardTo_d psT BT c psST (omegaBaseChangeCompSpecIso_snd S T pX)
        BST id hCc)
      (logCotangentPushforwardTo_dlog_affine psT BT c psST
        (omegaBaseChangeCompSpecIso_snd S T pX) BST id hCc)).symm
  rw [hL, logCotangentScalarPullbackTo_congr pX B psST BST id
    (omegaBaseChangeCompSpecIso_fst S T pX).symm hpq hpq' hBE hBE', hR]
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The fraction-field specialization of flat base change, relative to `K`. -/
def omegaLog_fractionFieldBaseChange (q : Nat) :
    haveI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
    (Scheme.Modules.pullback
        (pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj
        (omegaLog pX B q) ≅
      omegaLog (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R K))))
        (flatPullbackBoundary B
          (pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R K))))) q :=
  haveI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  omegaLog_flatBaseChange pX B K q

theorem omegaLog_fractionFieldBaseChange_hom (q : Nat) :
    haveI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
    (omegaLog_fractionFieldBaseChange pX B K q).hom = omegaLogBaseChangeHom pX B K q := rfl
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v w x
variable {R : Type} [CommRing R] {X Y Z : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (pY : Y ⟶ Spec (CommRingCat.of R)) (C : LabelledCartierBoundary.{0, w} Y)

/-- Equal scheme maps and label maps give the same logarithmic pullback, up to `pullbackCongr`. -/
theorem logCotangentPullbackTo_congr {i i' : Y ⟶ X} (h : i = i') {k k' : B.J -> C.J}
    (hk : k = k') (hp : i ≫ pX = pY) (hp' : i' ≫ pX = pY)
    (hC : forall j, (C.component (k j)).val = (B.component j).val.comap i)
    (hC' : forall j, (C.component (k' j)).val = (B.component j).val.comap i') :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).symm
        (logCotangentPushforwardTo pX B i pY hp C k hC) =
      (Scheme.Modules.pullbackCongr h).hom.app _ ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction i').homEquiv _ _).symm
          (logCotangentPushforwardTo pX B i' pY hp' C k' hC') := by
  subst h hk
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp]

/-- Equal scheme maps and label maps give the same exterior pullback, up to `pullbackCongr`. -/
theorem omegaLogPullbackTo_congr {i i' : Y ⟶ X} (h : i = i') {k k' : B.J -> C.J}
    (hk : k = k') (hp : i ≫ pX = pY) (hp' : i' ≫ pX = pY)
    (hC : forall j, (C.component (k j)).val = (B.component j).val.comap i)
    (hC' : forall j, (C.component (k' j)).val = (B.component j).val.comap i') (q : Nat) :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).symm
        (omegaLogPushforwardTo pX B i pY hp C k hC q) =
      (Scheme.Modules.pullbackCongr h).hom.app _ ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction i').homEquiv _ _).symm
          (omegaLogPushforwardTo pX B i' pY hp' C k' hC' q) := by
  subst h hk
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp]

variable (i : Y ⟶ X) (hp : i ≫ pX = pY) (k : B.J -> C.J)
  (hC : forall j, (C.component (k j)).val = (B.component j).val.comap i)
  (g : Z ⟶ Y) (pZ : Z ⟶ Spec (CommRingCat.of R)) (hq : g ≫ pY = pZ)
  (E : LabelledCartierBoundary.{0, x} Z) (l : C.J -> E.J)
  (hE : forall j, (E.component (l j)).val = (C.component j).val.comap g)

/-- Logarithmic pullback along a composite is the composite of the two pullbacks. -/
theorem logCotangentPullbackTo_comp (hpq : (g ≫ i) ≫ pX = pZ)
    (hBE : forall j, (E.component ((l ∘ k) j)).val = (B.component j).val.comap (g ≫ i)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).homEquiv _ _).symm
        (logCotangentPushforwardTo pX B (g ≫ i) pZ hpq E (l ∘ k) hBE) =
      (Scheme.Modules.pullbackComp g i).inv.app (logCotangentSheaf pX B) ≫
        (Scheme.Modules.pullback g).map
          (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).symm
            (logCotangentPushforwardTo pX B i pY hp C k hC)) ≫
          ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
            (logCotangentPushforwardTo pY C g pZ hq E l hE) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).homEquiv _ _).injective
  rw [logAdjoint_pullbackComp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact (logCotangentPushforwardTo_comp pX B i pY hp C k hC g pZ hq E l hE hpq hBE).symm

/-- Exterior logarithmic pullback along a composite is the composite of the two pullbacks. -/
theorem omegaLogPullbackTo_comp (hpq : (g ≫ i) ≫ pX = pZ)
    (hBE : forall j, (E.component ((l ∘ k) j)).val = (B.component j).val.comap (g ≫ i))
    (q : Nat) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).homEquiv _ _).symm
        (omegaLogPushforwardTo pX B (g ≫ i) pZ hpq E (l ∘ k) hBE q) =
      (Scheme.Modules.pullbackComp g i).inv.app (omegaLog pX B q) ≫
        (Scheme.Modules.pullback g).map
          (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).symm
            (omegaLogPushforwardTo pX B i pY hp C k hC q)) ≫
          ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
            (omegaLogPushforwardTo pY C g pZ hq E l hE q) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).homEquiv _ _).injective
  rw [logAdjoint_pullbackComp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact (omegaLogPushforwardTo_comp pX B i pY hp C k hC g pZ hq E l hE hpq hBE q).symm
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)

/-- Logarithmic pullback along the identity, into the same boundary, is the identity. -/
theorem logCotangentPullbackTo_id
    (hB : forall j, (B.component (id j)).val = (B.component j).val.comap (𝟙 X)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _).symm
        (logCotangentPushforwardTo pX B (𝟙 X) pX (Category.id_comp pX) B id hB) =
      (Scheme.Modules.pullbackId X).hom.app (logCotangentSheaf pX B) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply, logCotangentPushforwardTo_id]
  exact (congrArg (fun k => k.app (logCotangentSheaf pX B))
    (Scheme.Modules.conjugateEquiv_pullbackId_hom X)).symm

theorem omegaLogPullbackTo_id
    (hB : forall j, (B.component (id j)).val = (B.component j).val.comap (𝟙 X)) (q : Nat) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _).symm
        (omegaLogPushforwardTo pX B (𝟙 X) pX (Category.id_comp pX) B id hB q) =
      (Scheme.Modules.pullbackId X).hom.app (omegaLog pX B q) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply, omegaLogPushforwardTo_id]
  exact (congrArg (fun k => k.app (omegaLog pX B q))
    (Scheme.Modules.conjugateEquiv_pullbackId_hom X)).symm
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {R : Type} [CommRing R] {X Y : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (j : Y ⟶ X) [IsOpenImmersion j]

/-- On an open immersion the logarithmic pullback is the actual restriction isomorphism. -/
theorem logCotangentPullbackTo_open :
    ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
        (logCotangentPushforwardTo pX B j (j ≫ pX) rfl (flatPullbackBoundary B j) id
          (fun _ => rfl)) =
      (Scheme.Modules.restrictFunctorIsoPullback j).inv.app (logCotangentSheaf pX B) ≫
        (logCotangentRestrictIso pX B j).hom := by
  let h := fun a => (effectiveCartierData_flatPullback (B.component a) j).property
  change ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
    (logCotangentPushforwardTo pX B j (j ≫ pX) rfl (restrictBoundary B j h) id
      (fun _ => rfl)) = _
  rw [logCotangentPushforwardTo_restrictBoundary]
  change logCotangentPullback pX j B h = _
  change _ = (Scheme.Modules.restrictFunctorIsoPullback j).inv.app (logCotangentSheaf pX B) ≫
    ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app (logCotangentSheaf pX B) ≫
      logCotangentPullback pX j B _)
  rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

theorem omegaLogPullbackTo_open (q : Nat) :
    ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
        (omegaLogPushforwardTo pX B j (j ≫ pX) rfl (flatPullbackBoundary B j) id
          (fun _ => rfl) q) =
      (Scheme.Modules.restrictFunctorIsoPullback j).inv.app (omegaLog pX B q) ≫
        (omegaLogRestrictIso pX B j q).hom := by
  rw [omegaLogPushforwardTo_open, Equiv.symm_apply_apply]
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {R : Type} [CommRing R] {X U V : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (j₁ : U ⟶ X) [IsOpenImmersion j₁] (j₂ : V ⟶ U) [IsOpenImmersion j₂]

/-- Successive open restrictions compose to the logarithmic pullback along the composite. -/
theorem omegaLogRestrictIso_comp (q : Nat) :
    (Scheme.Modules.pullbackComp j₂ j₁).inv.app (omegaLog pX B q) ≫
      (Scheme.Modules.pullback j₂).map
        ((Scheme.Modules.restrictFunctorIsoPullback j₁).inv.app (omegaLog pX B q) ≫
          (omegaLogRestrictIso pX B j₁ q).hom) ≫
        (Scheme.Modules.restrictFunctorIsoPullback j₂).inv.app _ ≫
          (omegaLogRestrictIso (j₁ ≫ pX) (flatPullbackBoundary B j₁) j₂ q).hom =
      ((Scheme.Modules.pullbackPushforwardAdjunction (j₂ ≫ j₁)).homEquiv _ _).symm
        (omegaLogPushforwardTo pX B (j₂ ≫ j₁) (j₂ ≫ j₁ ≫ pX) (Category.assoc _ _ _)
          (flatPullbackBoundary (flatPullbackBoundary B j₁) j₂) id
          (fun _ => (Scheme.IdealSheafData.comap_comp _ _ _).symm) q) := by
  rw [← omegaLogPullbackTo_open, ← omegaLogPullbackTo_open]
  exact (omegaLogPullbackTo_comp pX B (j₁ ≫ pX) (flatPullbackBoundary B j₁) j₁ rfl id
    (fun _ => rfl) j₂ (j₂ ≫ j₁ ≫ pX) rfl (flatPullbackBoundary (flatPullbackBoundary B j₁) j₂)
    id (fun _ => rfl) (Category.assoc _ _ _)
    (fun _ => (Scheme.IdealSheafData.comap_comp _ _ _).symm) q).symm
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v w
variable {R : Type} [CommRing R] {X Y : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X) (i : Y ⟶ X)

/-- Transport of the exterior pullback along equal structure maps and equal boundaries. -/
theorem omegaLogPullbackTo_transport {pY pY' : Y ⟶ Spec (CommRingCat.of R)} (hY : pY = pY')
    {C C' : LabelledCartierBoundary.{0, w} Y} (hCC : C = C') (hp : i ≫ pX = pY)
    (hp' : i ≫ pX = pY') (k : B.J -> C.J) (k' : B.J -> C'.J) (hk : HEq k k')
    (hC : forall j, (C.component (k j)).val = (B.component j).val.comap i)
    (hC' : forall j, (C'.component (k' j)).val = (B.component j).val.comap i) (q : Nat)
    (hO : omegaLog pY C q = omegaLog pY' C' q) :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).symm
        (omegaLogPushforwardTo pX B i pY hp C k hC q) ≫ eqToHom hO =
      ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).symm
        (omegaLogPushforwardTo pX B i pY' hp' C' k' hC' q) := by
  subst hY hCC
  cases hk
  simp only [eqToHom_refl, Category.comp_id]

/-- The constructor on the identity open subscheme is the original one. -/
theorem omegaLog_identityTransport (q : Nat) :
    omegaLog (𝟙 X ≫ pX) (flatPullbackBoundary B (𝟙 X)) q = omegaLog pX B q := by
  rw [Category.id_comp, flatPullbackBoundary_id]

/-- Restriction along the identity is the identity, after the evident transport. -/
theorem omegaLogRestrictIso_id (q : Nat)
    (hO : omegaLog (𝟙 X ≫ pX) (flatPullbackBoundary B (𝟙 X)) q = omegaLog pX B q) :
    (Scheme.Modules.restrictFunctorIsoPullback (𝟙 X)).inv.app (omegaLog pX B q) ≫
      (omegaLogRestrictIso pX B (𝟙 X) q).hom ≫ eqToHom hO =
      (Scheme.Modules.pullbackId X).hom.app (omegaLog pX B q) := by
  rw [← Category.assoc, ← omegaLogPullbackTo_open,
    omegaLogPullbackTo_transport pX B (𝟙 X) (Category.id_comp pX) (flatPullbackBoundary_id B)
      rfl (Category.id_comp pX) id id HEq.rfl (fun _ => rfl)
      (fun j => (Scheme.IdealSheafData.comap_id (B.component j).val).symm) q hO]
  exact omegaLogPullbackTo_id pX B _ q

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v w x y
variable {R : Type} [CommRing R] {X D U W : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (i : D ⟶ X) (pD : D ⟶ Spec (CommRingCat.of R)) (hpD : i ≫ pX = pD)
  (CD : LabelledCartierBoundary.{0, w} D) (kD : B.J -> CD.J)
  (hCD : forall a, (CD.component (kD a)).val = (B.component a).val.comap i)
  (j : U ⟶ X) (pU : U ⟶ Spec (CommRingCat.of R)) (hpU : j ≫ pX = pU)
  (CU : LabelledCartierBoundary.{0, x} U) (kU : B.J -> CU.J)
  (hCU : forall a, (CU.component (kU a)).val = (B.component a).val.comap j)
  (a : W ⟶ D) (b : W ⟶ U) (pW : W ⟶ Spec (CommRingCat.of R))
  (hpa : a ≫ pD = pW) (hpb : b ≫ pU = pW)
  (E : LabelledCartierBoundary.{0, y} W) (la : CD.J -> E.J) (lb : CU.J -> E.J)
  (hEa : forall c, (E.component (la c)).val = (CD.component c).val.comap a)
  (hEb : forall c, (E.component (lb c)).val = (CU.component c).val.comap b)

include hpD hCD hpU hCU hpa hpb hEa hEb in
/-- Logarithmic pullbacks around a commutative square of schemes agree, in every degree. -/
theorem omegaLogPullbackTo_square (hab : a ≫ i = b ≫ j) (hl : la ∘ kD = lb ∘ kU) (q : Nat) :
    (Scheme.Modules.pullbackComp a i).inv.app (omegaLog pX B q) ≫
      (Scheme.Modules.pullback a).map
        (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).symm
          (omegaLogPushforwardTo pX B i pD hpD CD kD hCD q)) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction a).homEquiv _ _).symm
          (omegaLogPushforwardTo pD CD a pW hpa E la hEa q) =
    (Scheme.Modules.pullbackCongr hab).hom.app (omegaLog pX B q) ≫
      (Scheme.Modules.pullbackComp b j).inv.app (omegaLog pX B q) ≫
        (Scheme.Modules.pullback b).map
          (((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
            (omegaLogPushforwardTo pX B j pU hpU CU kU hCU q)) ≫
          ((Scheme.Modules.pullbackPushforwardAdjunction b).homEquiv _ _).symm
            (omegaLogPushforwardTo pU CU b pW hpb E lb hEb q) := by
  have hpqa : (a ≫ i) ≫ pX = pW := by rw [Category.assoc, hpD, hpa]
  have hpqb : (b ≫ j) ≫ pX = pW := by rw [Category.assoc, hpU, hpb]
  have hBa : forall c, (E.component ((la ∘ kD) c)).val = (B.component c).val.comap (a ≫ i) := by
    intro c
    rw [Function.comp_apply, hEa, hCD, Scheme.IdealSheafData.comap_comp]
  have hBb : forall c, (E.component ((lb ∘ kU) c)).val = (B.component c).val.comap (b ≫ j) := by
    intro c
    rw [Function.comp_apply, hEb, hCU, Scheme.IdealSheafData.comap_comp]
  rw [← omegaLogPullbackTo_comp pX B pD CD i hpD kD hCD a pW hpa E la hEa hpqa hBa q,
    ← omegaLogPullbackTo_comp pX B pU CU j hpU kU hCU b pW hpb E lb hEb hpqb hBb q]
  exact omegaLogPullbackTo_congr pX B pW E hab hl hpqa hpqb hBa hBb q
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {R : Type} [CommRing R] {X Y : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X) (i : Y ⟶ X)
  (h : forall j, IsEffectiveCartierIdeal Y ((B.component j).val.comap i))

/-- The closed-boundary morphism is the exterior logarithmic pullback into the comapped boundary. -/
theorem omegaLog_restrictBoundary_eq_pullbackTo (q : Nat) :
    omegaLog_restrictBoundary pX B i h q =
      ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).symm
        (omegaLogPushforwardTo pX B i (i ≫ pX) rfl (restrictBoundary B i h) id
          (fun _ => rfl) q) := by
  rw [omegaLogPushforwardTo_restrictBoundary, Equiv.symm_apply_apply]
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {R : Type} [CommRing R] {X D : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]
  (i : D ⟶ X) (h : forall j, IsEffectiveCartierIdeal D ((B.component j).val.comap i))
  (iS : pullback (i ≫ pX) (Spec.map (CommRingCat.ofHom (algebraMap R S))) ⟶
    pullback pX (Spec.map (CommRingCat.ofHom (algebraMap R S))))
  (h1 : iS ≫ pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
    pullback.fst (i ≫ pX) (Spec.map (CommRingCat.ofHom (algebraMap R S))) ≫ i)
  (h2 : iS ≫ pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
    pullback.snd (i ≫ pX) (Spec.map (CommRingCat.ofHom (algebraMap R S))))

local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))

/-- The closed-boundary morphism commutes with flat base change; neither map is inverted. -/
theorem omegaLog_restrictBoundary_flatBaseChange (q : Nat) :
    (Scheme.Modules.pullbackComp iS (pullback.fst pX f)).inv.app (omegaLog pX B q) ≫
      (Scheme.Modules.pullback iS).map (omegaLog_flatBaseChange pX B S q).hom ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction iS).homEquiv _ _).symm
          (omegaLogPushforwardTo (pullback.snd pX f)
            (flatPullbackBoundary B (pullback.fst pX f)) iS (pullback.snd (i ≫ pX) f) h2
            (flatPullbackBoundary (restrictBoundary B i h) (pullback.fst (i ≫ pX) f)) id
            (flatPullbackBoundary_comap_baseChange pX B S i (i ≫ pX)
              (restrictBoundary B i h) id (fun _ => rfl) iS h1) q) =
    (Scheme.Modules.pullbackCongr h1).hom.app (omegaLog pX B q) ≫
      (Scheme.Modules.pullbackComp (pullback.fst (i ≫ pX) f) i).inv.app (omegaLog pX B q) ≫
        (Scheme.Modules.pullback (pullback.fst (i ≫ pX) f)).map
          (omegaLog_restrictBoundary pX B i h q) ≫
          (omegaLog_flatBaseChange (i ≫ pX) (restrictBoundary B i h) S q).hom := by
  rw [omegaLog_restrictBoundary_eq_pullbackTo]
  exact omegaLogBaseChangeHom_natural pX B S i (i ≫ pX) rfl (restrictBoundary B i h) id
    (fun _ => rfl) iS h1 h2 q
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v y
variable {R : Type} [CommRing R] {X D U W : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (i : D ⟶ X) (h : forall j, IsEffectiveCartierIdeal D ((B.component j).val.comap i))
  (j : U ⟶ X) [IsOpenImmersion j]
  (a : W ⟶ D) (b : W ⟶ U) (pW : W ⟶ Spec (CommRingCat.of R))
  (hpa : a ≫ (i ≫ pX) = pW) (hpb : b ≫ (j ≫ pX) = pW)
  (E : LabelledCartierBoundary.{0, y} W) (l : B.J -> E.J)
  (hEa : forall c, (E.component (l c)).val = ((restrictBoundary B i h).component c).val.comap a)
  (hEb : forall c, (E.component (l c)).val = ((flatPullbackBoundary B j).component c).val.comap b)

/-- The closed-boundary morphism commutes with restriction to an open subscheme. -/
theorem omegaLog_restrictBoundary_open (hab : a ≫ i = b ≫ j) (q : Nat) :
    (Scheme.Modules.pullbackComp a i).inv.app (omegaLog pX B q) ≫
      (Scheme.Modules.pullback a).map (omegaLog_restrictBoundary pX B i h q) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction a).homEquiv _ _).symm
          (omegaLogPushforwardTo (i ≫ pX) (restrictBoundary B i h) a pW hpa E l hEa q) =
    (Scheme.Modules.pullbackCongr hab).hom.app (omegaLog pX B q) ≫
      (Scheme.Modules.pullbackComp b j).inv.app (omegaLog pX B q) ≫
        (Scheme.Modules.pullback b).map
          ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app (omegaLog pX B q) ≫
            (omegaLogRestrictIso pX B j q).hom) ≫
          ((Scheme.Modules.pullbackPushforwardAdjunction b).homEquiv _ _).symm
            (omegaLogPushforwardTo (j ≫ pX) (flatPullbackBoundary B j) b pW hpb E l hEb q) := by
  rw [omegaLog_restrictBoundary_eq_pullbackTo, ← omegaLogPullbackTo_open]
  exact omegaLogPullbackTo_square pX B i (i ≫ pX) rfl (restrictBoundary B i h) id
    (fun _ => rfl) j (j ≫ pX) rfl (flatPullbackBoundary B j) id (fun _ => rfl) a b pW hpa hpb
    E l l hEa hEb hab rfl q
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {R : Type} (S T : Type) [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  [Module.Flat R S] [Module.Flat S T] [Module.Flat R T] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)

local notation "fRS" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "fST" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "fRT" => Spec.map (CommRingCat.ofHom (algebraMap R T))
local notation "prS" => pullback.fst pX fRS
local notation "psS" => pullback.snd pX fRS
local notation "prST" => pullback.fst psS fST
local notation "psST" => pullback.snd psS fST
local notation "prT" => pullback.fst pX fRT
local notation "psT" => pullback.snd pX fRT

set_option backward.isDefEq.respectTransparency true in
/-- In every degree, successive flat base changes agree with the direct one. -/
theorem omegaLogBaseChangeHom_comp (q : Nat) :
    (Scheme.Modules.pullbackComp prST prS).inv.app (omegaLog pX B q) ≫
      (Scheme.Modules.pullback prST).map (omegaLogBaseChangeHom pX B S q) ≫
        omegaLogBaseChangeHom psS (flatPullbackBoundary B prS) T q =
    (Scheme.Modules.pullbackCongr (omegaBaseChangeCompSpecIso_fst S T pX).symm).hom.app
        (omegaLog pX B q) ≫
      (Scheme.Modules.pullbackComp (omegaBaseChangeCompSpecIso S T pX).hom prT).inv.app
        (omegaLog pX B q) ≫
        (Scheme.Modules.pullback (omegaBaseChangeCompSpecIso S T pX).hom).map
          (omegaLogBaseChangeHom pX B T q) ≫
          ((Scheme.Modules.pullbackPushforwardAdjunction
            (omegaBaseChangeCompSpecIso S T pX).hom).homEquiv _ _).symm
            (omegaLogPushforwardTo psT (flatPullbackBoundary B prT)
              (omegaBaseChangeCompSpecIso S T pX).hom psST
              (omegaBaseChangeCompSpecIso_snd S T pX)
              (flatPullbackBoundary (flatPullbackBoundary B prS) prST) id
              (flatPullbackBoundary_baseChangeComp S T pX B) q) := by
  let c := (omegaBaseChangeCompSpecIso S T pX).hom
  let BS := flatPullbackBoundary B prS
  let BT := flatPullbackBoundary B prT
  let BST := flatPullbackBoundary BS prST
  have hfST : fST ≫ fRS = fRT := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have hpq : (prST ≫ prS) ≫ pX = psST ≫ fRT := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
      Category.assoc, hfST]
  have hBE : forall a, (BST.component (id a)).val = (B.component a).val.comap (prST ≫ prS) := by
    intro a
    change ((B.component a).val.comap prS).comap prST = _
    rw [Scheme.IdealSheafData.comap_comp]
  have hpq' : (c ≫ prT) ≫ pX = psST ≫ fRT := by
    rw [omegaBaseChangeCompSpecIso_fst]
    exact hpq
  have hBE' : forall a, (BST.component (id a)).val = (B.component a).val.comap (c ≫ prT) := by
    intro a
    rw [omegaBaseChangeCompSpecIso_fst]
    exact hBE a
  have hCc := flatPullbackBoundary_baseChangeComp S T pX B
  have e1 := logCotangentScalarPushforwardTo_eq_comp pX B prS psS BS id (fun _ => rfl) prST
      psST BST id (fun _ => rfl) hpq hBE _ _
      (logCotangentScalarPushforwardTo_d pX B prS psS pullback.condition BS id (fun _ => rfl))
      (logCotangentScalarPushforwardTo_dlog_affine pX B prS psS pullback.condition BS id
        (fun _ => rfl))
      (logCotangentScalarPushforwardTo_d psS BS prST psST pullback.condition BST id
        (fun _ => rfl))
      (logCotangentScalarPushforwardTo_dlog_affine psS BS prST psST pullback.condition BST id
        (fun _ => rfl))
  have e2 := logCotangentScalarPushforwardTo_eq_comp pX B prT psT BT id (fun _ => rfl) c psST
      BST id hCc hpq' hBE' _ _
      (logCotangentScalarPushforwardTo_d pX B prT psT pullback.condition BT id (fun _ => rfl))
      (logCotangentScalarPushforwardTo_dlog_affine pX B prT psT pullback.condition BT id
        (fun _ => rfl))
      (logCotangentPushforwardTo_d psT BT c psST (omegaBaseChangeCompSpecIso_snd S T pX)
        BST id hCc)
      (logCotangentPushforwardTo_dlog_affine psT BT c psST
        (omegaBaseChangeCompSpecIso_snd S T pX) BST id hCc)
  have hL : (Scheme.Modules.pullbackComp prST prS).inv.app (omegaLog pX B q) ≫
      (Scheme.Modules.pullback prST).map (omegaLogBaseChangeHom pX B S q) ≫
        omegaLogBaseChangeHom psS BS T q =
      ((Scheme.Modules.pullbackPushforwardAdjunction (prST ≫ prS)).homEquiv _ _).symm
        (omegaLogScalarPushforwardTo pX B (prST ≫ prS) psST hpq BST id hBE q) := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction (prST ≫ prS)).homEquiv _ _).injective
    rw [logAdjoint_pullbackComp, Equiv.apply_symm_apply,
      omegaLogBaseChangeHom_adjoint_scalar, omegaLogBaseChangeHom_adjoint_scalar]
    unfold omegaLogScalarPushforwardTo
    exact (sheafExteriorPushforward_comp prST prS _ _ q).symm.trans
      (congrArg (fun m => sheafExteriorPushforward (prST ≫ prS) m q) e1)
  have hR : ((Scheme.Modules.pullbackPushforwardAdjunction (c ≫ prT)).homEquiv _ _).symm
        (omegaLogScalarPushforwardTo pX B (c ≫ prT) psST hpq' BST id hBE' q) =
      (Scheme.Modules.pullbackComp c prT).inv.app (omegaLog pX B q) ≫
        (Scheme.Modules.pullback c).map (omegaLogBaseChangeHom pX B T q) ≫
          ((Scheme.Modules.pullbackPushforwardAdjunction c).homEquiv _ _).symm
            (omegaLogPushforwardTo psT BT c psST (omegaBaseChangeCompSpecIso_snd S T pX)
              BST id hCc q) := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction (c ≫ prT)).homEquiv _ _).injective
    rw [Equiv.apply_symm_apply, logAdjoint_pullbackComp, Equiv.apply_symm_apply,
      omegaLogBaseChangeHom_adjoint_scalar]
    unfold omegaLogScalarPushforwardTo omegaLogPushforwardTo
    exact ((sheafExteriorPushforward_comp c prT _ _ q).symm.trans
      (congrArg (fun m => sheafExteriorPushforward (c ≫ prT) m q) e2)).symm
  rw [hL, omegaLogScalarPullbackTo_congr pX B psST BST id
    (omegaBaseChangeCompSpecIso_fst S T pX).symm hpq hpq' hBE hBE' q, hR]
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
universe v
variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]

private local instance logBaseChangeSectionModule {Z : Scheme} (M : Z.Modules)
    (U : Z.Opensᵒᵖ) : Module (Z.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => pullback.fst pX f
local notation "ps" => pullback.snd pX f
local notation "BS" => flatPullbackBoundary B pr

/-- Flat base change carries the unit-frame relation to the relation for the pulled-back unit. -/
theorem logCotangentBaseChangeHom_adjoint_unitFrame (U : X.Opensᵒᵖ) (t t' : LogFrame B U.unop)
    (hl : t.label = t'.label) (u : (X.presheaf.obj U)ˣ)
    (he : t.value = (u : X.presheaf.obj U) * t'.value) :
    ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
      (logCotangentBaseChangeHom pX B S)).val.app U (logCotangentDlog pX B U t) =
      ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
        (logCotangentBaseChangeHom pX B S)).val.app U (logCotangentDlog pX B U t') +
        (show ((Scheme.Modules.pushforward pr).obj (logCotangentSheaf ps BS)).val.obj U from
          (pr).app U.unop (↑u⁻¹ : X.presheaf.obj U) •
            logCotangentD ps BS (op (pr ⁻¹ᵁ U.unop))
              ((pr).app U.unop (u : X.presheaf.obj U))) := by
  let φ := (Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
    (logCotangentBaseChangeHom pX B S)
  have hu : logCotangentDlog pX B U t = logCotangentDlog pX B U t' +
      (↑u⁻¹ : X.presheaf.obj U) • logCotangentD pX B U (u : X.presheaf.obj U) :=
    (logCotangentDerivation pX B).unitChange U t t' hl u he
  have h1 : φ.val.app U (logCotangentDlog pX B U t) =
      φ.val.app U (logCotangentDlog pX B U t') +
        φ.val.app U ((↑u⁻¹ : X.presheaf.obj U) • logCotangentD pX B U (u : X.presheaf.obj U)) := by
    rw [hu, map_add]
  have h2 : φ.val.app U ((↑u⁻¹ : X.presheaf.obj U) •
      logCotangentD pX B U (u : X.presheaf.obj U)) =
      (show ((Scheme.Modules.pushforward pr).obj (logCotangentSheaf ps BS)).val.obj U from
        (pr).app U.unop (↑u⁻¹ : X.presheaf.obj U) •
          logCotangentD ps BS (op (pr ⁻¹ᵁ U.unop)) ((pr).app U.unop (u : X.presheaf.obj U))) := by
    refine ((φ.val.app U).hom.map_smul (↑u⁻¹ : X.presheaf.obj U)
      (logCotangentD pX B U (u : X.presheaf.obj U))).trans ?_
    change (pr).app U.unop (↑u⁻¹ : X.presheaf.obj U) •
      (show (logCotangentSheaf ps BS).val.obj (op (pr ⁻¹ᵁ U.unop)) from
        φ.val.app U (logCotangentD pX B U (u : X.presheaf.obj U))) = _
    rw [show (show (logCotangentSheaf ps BS).val.obj (op (pr ⁻¹ᵁ U.unop)) from
        φ.val.app U (logCotangentD pX B U (u : X.presheaf.obj U))) =
          logCotangentD ps BS (op (pr ⁻¹ᵁ U.unop)) ((pr).app U.unop (u : X.presheaf.obj U)) from
      logCotangentBaseChangeHom_adjoint_d pX B S U (u : X.presheaf.obj U)]
  exact h1.trans (congrArg (fun z => φ.val.app U (logCotangentDlog pX B U t') + z) h2)
end Projective.GeometricCohomology
