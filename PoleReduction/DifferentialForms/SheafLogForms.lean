import PoleReduction.DifferentialForms.SheafLogBoundary
import PoleReduction.DifferentialForms.SheafExteriorOperations
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.SetTheory.Cardinal.NatCard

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

local instance (M : X.Modules) (U : X.Opensᵒᵖ) :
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

end Projective.GeometricCohomology
