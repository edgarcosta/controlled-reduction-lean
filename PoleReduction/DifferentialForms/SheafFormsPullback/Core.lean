import PoleReduction.DifferentialForms.SheafExteriorOperations.Core
import PoleReduction.DifferentialForms.RelativeFormBaseChange
import PoleReduction.DifferentialForms.ExteriorBaseChange
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Scalar comparisons for actual module sheaves and relative forms. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace Projective.GeometricCohomology

theorem baseScalarMap_restrictScalars {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] {Z : Scheme}
    (pR : Z ⟶ Spec (CommRingCat.of R)) (pS : Z ⟶ Spec (CommRingCat.of S))
    (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) :
    baseScalarMap pR = (baseScalarMap pS).comp (algebraMap R S) := by
  subst h
  unfold baseScalarMap
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

instance restrictScalarsSheaf_additive (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] (T : TopCat) :
    (sheafCompose (Opens.grothendieckTopology T)
      (ModuleCat.restrictScalars (algebraMap R S))).Additive where
  map_add := by intros; rfl

theorem restrictScalarsSheaf_preservesZeroMorphisms (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] (T : TopCat) :
    (sheafCompose (Opens.grothendieckTopology T)
      (ModuleCat.restrictScalars (algebraMap R S))).PreservesZeroMorphisms :=
  inferInstance

def baseLinearRestrictScalarsIso {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {Z : Scheme}
    (pR : Quiver.Hom Z (Spec (CommRingCat.of R)))
    (pS : Quiver.Hom Z (Spec (CommRingCat.of S)))
    (h : pR = CategoryTheory.CategoryStruct.comp pS
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) (N : Z.Modules) :
    CategoryTheory.Iso ((baseLinear pR).obj N)
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of Z))
        (ModuleCat.restrictScalars (algebraMap R S))).obj ((baseLinear pS).obj N)) := by
  refine ObjectProperty.isoMk _ (NatIso.ofComponents (fun U => ?_) ?_)
  · refine LinearEquiv.toModuleIso (show
      (((baseLinear pR).obj N).obj.obj U) ≃ₗ[R]
        (((sheafCompose (Opens.grothendieckTopology (TopCat.of Z))
          (ModuleCat.restrictScalars (algebraMap R S))).obj ((baseLinear pS).obj N)).obj.obj U)
      from { toFun := fun x => x
             invFun := fun x => x
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl
             map_add' := fun _ _ => rfl
             map_smul' := ?_ })
    intro r x
    cases U using Opposite.rec with | op V => ?_
    rw [RingHom.id_apply, baseLinear_smul, baseScalarMap_restrictScalars pR pS h]
    rfl
  · intros
    rfl

theorem baseLinearRestrictScalarsIso_natural {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] {Z : Scheme}
    (pR : Z ⟶ Spec (CommRingCat.of R)) (pS : Z ⟶ Spec (CommRingCat.of S))
    (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    {N N' : Z.Modules} (φ : N ⟶ N') :
    (baseLinear pR).map φ ≫ (baseLinearRestrictScalarsIso pR pS h N').hom =
      (baseLinearRestrictScalarsIso pR pS h N).hom ≫
        (sheafCompose (Opens.grothendieckTopology (TopCat.of Z))
          (ModuleCat.restrictScalars (algebraMap R S))).map ((baseLinear pS).map φ) := by
  rfl

theorem baseLinearRestrictScalarsIso_hom_apply {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] {Z : Scheme} (pR : Z ⟶ Spec (CommRingCat.of R))
    (pS : Z ⟶ Spec (CommRingCat.of S))
    (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (N : Z.Modules) (U : Z.Opensᵒᵖ) (x : ((baseLinear pR).obj N).obj.obj U) :
    ((baseLinearRestrictScalarsIso pR pS h N).hom.hom.app U) x = x := rfl

theorem baseLinearRestrictScalarsIso_inv_apply {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] {Z : Scheme} (pR : Z ⟶ Spec (CommRingCat.of R))
    (pS : Z ⟶ Spec (CommRingCat.of S))
    (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (N : Z.Modules) (U : Z.Opensᵒᵖ) (x : ((baseLinear pS).obj N).obj.obj U) :
    ((baseLinearRestrictScalarsIso pR pS h N).inv.hom.app U) x = x := rfl

section Geometry

local instance {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule
variable {R : Type} [CommRing R] {X Y : Scheme}
  (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
  (g : X ⟶ Y) (h : g ≫ pY = pX)
theorem baseScalarMap_pushforward (h : g ≫ pY = pX) :
    baseScalarMap pX = g.appTop.hom.comp (baseScalarMap pY) := by
  subst h
  rfl

theorem baseScalars_pushforward (h : g ≫ pY = pX) (U : Y.Opens) (r : R) :
    (g.app U) ((baseScalars pY).app (op U) r) =
      (baseScalars pX).app (op (g ⁻¹ᵁ U)) r := by
  change (g.app U) (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
    (baseScalarMap pY r)) =
      X.presheaf.map (homOfLE (le_top : g ⁻¹ᵁ U ≤ ⊤)).op (baseScalarMap pX r)
  rw [baseScalarMap_pushforward pY pX g h]
  exact congrArg (fun f => f (baseScalarMap pY r))
    (g.naturality (homOfLE (le_top : U ≤ ⊤)).op)

def baseLinearPushforwardIso (h : g ≫ pY = pX) (M : X.Modules) :
    (baseLinear pY).obj ((Scheme.Modules.pushforward g).obj M) ≅
      (TopCat.Sheaf.pushforward (ModuleCat R) g.base).obj ((baseLinear pX).obj M) := by
  refine ObjectProperty.isoMk _ (NatIso.ofComponents (fun U => ?_) ?_)
  · refine LinearEquiv.toModuleIso (show
      (((baseLinear pY).obj ((Scheme.Modules.pushforward g).obj M)).obj.obj U) ≃ₗ[R]
        (((TopCat.Sheaf.pushforward (ModuleCat R) g.base).obj
          ((baseLinear pX).obj M)).obj.obj U) from
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := ?_ })
    intro r x
    cases U using Opposite.rec with | op V => ?_
    change (g.app V ((baseScalars pY).app (op V) r)) •
        (show M.val.obj (op (g ⁻¹ᵁ V)) from x) =
      ((baseScalars pX).app (op (g ⁻¹ᵁ V)) r) •
        (show M.val.obj (op (g ⁻¹ᵁ V)) from x)
    rw [baseScalars_pushforward pY pX g h]
  · intros
    rfl

theorem baseLinearPushforwardIso_hom_apply (M : X.Modules) (U : Y.Opensᵒᵖ)
    (x : ((baseLinear pY).obj ((Scheme.Modules.pushforward g).obj M)).obj.obj U) :
    ((baseLinearPushforwardIso pY pX g h M).hom.hom.app U) x = x := rfl

theorem baseLinearPushforwardIso_inv_apply (M : X.Modules) (U : Y.Opensᵒᵖ)
    (x : (((TopCat.Sheaf.pushforward (ModuleCat R) g.base).obj
      ((baseLinear pX).obj M)).obj.obj U)) :
    ((baseLinearPushforwardIso pY pX g h M).inv.hom.app U) x = x := rfl

theorem baseLinearPushforwardIso_natural {M N : X.Modules} (f : M ⟶ N) :
    (baseLinear pY).map ((Scheme.Modules.pushforward g).map f) ≫
        (baseLinearPushforwardIso pY pX g h N).hom =
      (baseLinearPushforwardIso pY pX g h M).hom ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g.base).map ((baseLinear pX).map f) := rfl

private def cotangentPushforwardDerivation (h : g ≫ pY = pX) :
    PresheafOfModulesOfCommRing.Derivation'
      ((Scheme.Modules.pushforward g).obj (cotangentSheaf pX)).val (baseScalars pY) where
  d {U} := (cotangentDerivation pX).d.comp (g.app U.unop).hom.toAddMonoidHom
  d_mul {U} a b := by
    change (cotangentDerivation pX).d (g.app U.unop (a * b)) = _
    rw [map_mul, (cotangentDerivation pX).d_mul]
    rfl
  d_map {U V} i a := by
    change (cotangentDerivation pX).d (g.app V.unop (Y.presheaf.map i a)) = _
    rw [show g.app V.unop (Y.presheaf.map i a) =
        X.presheaf.map ((TopologicalSpace.Opens.map g.base).map i.unop).op (g.app U.unop a) from
      congrArg (fun f => f a) (g.naturality i)]
    exact (cotangentDerivation pX).d_map _ _
  d_app {U} r := by
    change (cotangentDerivation pX).d (g.app U.unop ((baseScalars pY).app U r)) = 0
    rw [baseScalars_pushforward pY pX g h]
    exact (cotangentDerivation pX).d_app r

def cotangentPushforward (h : g ≫ pY = pX) :
    cotangentSheaf pY ⟶ (Scheme.Modules.pushforward g).obj (cotangentSheaf pX) :=
  (cotangentHomEquiv pY _).symm (cotangentPushforwardDerivation pY pX g h)

theorem cotangentPushforward_d (h : g ≫ pY = pX) (U : Y.Opensᵒᵖ)
    (a : Y.presheaf.obj U) :
    (cotangentPushforward pY pX g h).val.app U ((cotangentDerivation pY).d a) =
      (cotangentDerivation pX).d (g.app U.unop a) := by
  rw [← cotangentHomEquiv_apply]
  unfold cotangentPushforward
  rw [Equiv.apply_symm_apply]
  rfl

private def exteriorPushforwardAlternating {M : Y.Modules} {N : X.Modules}
    (f : M ⟶ (Scheme.Modules.pushforward g).obj N) (q : Nat) (U : Y.Opensᵒᵖ) :
    (M.val.obj U) [⋀^Fin q]→ₗ[Y.presheaf.obj U]
      (((Scheme.Modules.pushforward g).obj (sheafExterior N q)).val.obj U) := by
  letI := (g.app U.unop).hom.toAlgebra
  letI : Module (Y.presheaf.obj U) (N.val.obj (op (g ⁻¹ᵁ U.unop))) :=
    (((Scheme.Modules.pushforward g).obj N).val.obj U).isModule
  letI : Module (Y.presheaf.obj U) ((sheafExterior N q).val.obj (op (g ⁻¹ᵁ U.unop))) :=
    (((Scheme.Modules.pushforward g).obj (sheafExterior N q)).val.obj U).isModule
  letI : IsScalarTower (Y.presheaf.obj U) (X.presheaf.obj (op (g ⁻¹ᵁ U.unop)))
      (N.val.obj (op (g ⁻¹ᵁ U.unop))) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower (Y.presheaf.obj U) (X.presheaf.obj (op (g ⁻¹ᵁ U.unop)))
      ((sheafExterior N q).val.obj (op (g ⁻¹ᵁ U.unop))) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let a := (sheafExteriorAlternatingEquiv N (sheafExterior N q) q (𝟙 _)).1
    (op (g ⁻¹ᵁ U.unop))
  exact
    { toMultilinearMap := (a.toMultilinearMap.restrictScalars (Y.presheaf.obj U)).compLinearMap
        (fun _ => (f.val.app U).hom)
      map_eq_zero_of_eq' := fun v i j hv hij =>
        a.map_eq_zero_of_eq _ (congrArg (f.val.app U) hv) hij }

private def exteriorPushforward {M : Y.Modules} {N : X.Modules}
    (f : M ⟶ (Scheme.Modules.pushforward g).obj N) (q : Nat) :
    sheafExterior M q ⟶ (Scheme.Modules.pushforward g).obj (sheafExterior N q) :=
  (sheafExteriorAlternatingEquiv M _ q).symm
    ⟨exteriorPushforwardAlternating g f q, fun {U V} i v => by
      change (sheafExterior N q).val.map ((TopologicalSpace.Opens.map g.base).map i.unop).op
          (sheafExteriorSection N q (op (g ⁻¹ᵁ U.unop)) (fun j => f.val.app U (v j))) =
        sheafExteriorSection N q (op (g ⁻¹ᵁ V.unop))
          (fun j => f.val.app V (M.val.map i (v j)))
      rw [sheafExteriorSection_restrict]
      congr 1
      funext j
      exact (PresheafOfModules.naturality_apply f.val i (v j)).symm⟩

def sheafExteriorPushforward {M : Y.Modules} {N : X.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward g).obj N) (q : Nat) :
    sheafExterior M q ⟶ (Scheme.Modules.pushforward g).obj (sheafExterior N q) :=
  exteriorPushforward g a q

def omegaPushforward (h : g ≫ pY = pX) (q : Nat) :
    omega pY q ⟶ (Scheme.Modules.pushforward g).obj (omega pX q) :=
  exteriorPushforward g (cotangentPushforward pY pX g h) q

def omegaPullback (h : g ≫ pY = pX) (q : Nat) :
    (Scheme.Modules.pullback g).obj (omega pY q) ⟶ omega pX q :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
    (omegaPushforward pY pX g h q)

variable {R : Type} [CommRing R] {X Y : Scheme}
  (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
  (g : X ⟶ Y) (h : g ≫ pY = pX)

theorem omegaPushforward_section (q : Nat) (U : Y.Opensᵒᵖ)
    (v : Fin q → (cotangentSheaf pY).val.obj U) :
    (omegaPushforward pY pX g h q).val.app U
      (sheafExteriorSection (cotangentSheaf pY) q U v) =
      sheafExteriorSection (cotangentSheaf pX) q (op (g ⁻¹ᵁ U.unop))
        (fun i => (cotangentPushforward pY pX g h).val.app U (v i)) := by
  erw [← sheafExteriorAlternatingEquiv_apply (cotangentSheaf pY)
    ((Scheme.Modules.pushforward g).obj (omega pX q)) q
    (omegaPushforward pY pX g h q) U v]
  change (sheafExteriorAlternatingEquiv (cotangentSheaf pY) _ q
    ((sheafExteriorAlternatingEquiv (cotangentSheaf pY) _ q).symm _)).1 U v = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem omegaPullback_adjoint (q : Nat) :
    (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (omega pY q) ≫
        (Scheme.Modules.pushforward g).map (omegaPullback pY pX g h q) =
      omegaPushforward pY pX g h q := by
  change (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
    (omegaPullback pY pX g h q) = _
  exact Equiv.apply_symm_apply _ _

theorem omegaPushforward_generator (q : Nat) (U : Y.Opensᵒᵖ)
    (a : Y.presheaf.obj U) (t : Fin q → Y.presheaf.obj U) :
    (omegaPushforward pY pX g h q).val.app U
      (a • sheafExteriorSection (cotangentSheaf pY) q U
        (fun i => (cotangentDerivation pY).d (t i))) =
      (g.app U.unop a) • sheafExteriorSection (cotangentSheaf pX) q
        (op (g ⁻¹ᵁ U.unop)) (fun i => (cotangentDerivation pX).d (g.app U.unop (t i))) := by
  erw [(omegaPushforward pY pX g h q).val.app U |>.hom.map_smul, omegaPushforward_section]
  change g.app U.unop a • sheafExteriorSection (cotangentSheaf pX) q
    (op (g ⁻¹ᵁ U.unop)) (fun i =>
      (cotangentPushforward pY pX g h).val.app U ((cotangentDerivation pY).d (t i))) = _
  congr 2
  funext i
  exact cotangentPushforward_d pY pX g h U (t i)

def omegaPullbackTopSections (q : Nat) :
    SecR pY (omega pY q) ⊤ →ₗ[R] SecR pX (omega pX q) ⊤ :=
  (((baseLinear pY).map
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (omega pY q) ≫
      (Scheme.Modules.pushforward g).map (omegaPullback pY pX g h q)) ≫
    (baseLinearPushforwardIso pY pX g h (omega pX q)).hom).hom.app (op ⊤)).hom

theorem omegaPullbackTopSections_apply (q : Nat) (s : SecR pY (omega pY q) ⊤) :
    omegaPullbackTopSections pY pX g h q s =
      (omegaPushforward pY pX g h q).val.app (op ⊤) s := by
  unfold omegaPullbackTopSections
  rw [omegaPullback_adjoint]
  rfl

theorem cotangentPushforward_id :
    cotangentPushforward pX pX (𝟙 X) (by simp) =
      (Scheme.Modules.pushforwardId X).inv.app (cotangentSheaf pX) := by
  apply (cotangentHomEquiv pX _).injective
  ext U a
  rw [cotangentHomEquiv_apply, cotangentHomEquiv_apply, cotangentPushforward_d]
  rfl

theorem omegaPushforward_id (q : Nat) :
    omegaPushforward pX pX (𝟙 X) (by simp) q =
      (Scheme.Modules.pushforwardId X).inv.app (omega pX q) := by
  apply sheafExterior_hom_ext
  intro U v
  erw [omegaPushforward_section, cotangentPushforward_id]
  rfl

variable {R : Type} [CommRing R] {X Y Z : Scheme}
  (pZ : Z ⟶ Spec (CommRingCat.of R)) (pY : Y ⟶ Spec (CommRingCat.of R))
  (pX : X ⟶ Spec (CommRingCat.of R)) (g : X ⟶ Y) (f : Y ⟶ Z)
  (hg : g ≫ pY = pX) (hf : f ≫ pZ = pY)

theorem cotangentPushforward_comp :
    cotangentPushforward pZ pX (g ≫ f) (by rw [Category.assoc, hf, hg]) =
      cotangentPushforward pZ pY f hf ≫
        (Scheme.Modules.pushforward f).map (cotangentPushforward pY pX g hg) ≫
        (Scheme.Modules.pushforwardComp g f).hom.app (cotangentSheaf pX) := by
  apply (cotangentHomEquiv pZ _).injective
  ext U a
  rw [cotangentHomEquiv_apply, cotangentHomEquiv_apply]
  change (cotangentPushforward pZ pX (g ≫ f) _).val.app U ((cotangentDerivation pZ).d a) =
    (cotangentPushforward pY pX g hg).val.app (op (f ⁻¹ᵁ U.unop))
      ((cotangentPushforward pZ pY f hf).val.app U ((cotangentDerivation pZ).d a))
  rw [cotangentPushforward_d, cotangentPushforward_d, cotangentPushforward_d]
  rfl

variable {R : Type} [CommRing R] {X Y Z : Scheme}
  (pZ : Z ⟶ Spec (CommRingCat.of R)) (pY : Y ⟶ Spec (CommRingCat.of R))
  (pX : X ⟶ Spec (CommRingCat.of R)) (g : X ⟶ Y) (f : Y ⟶ Z)
  (hg : g ≫ pY = pX) (hf : f ≫ pZ = pY)

theorem omegaPushforward_comp (q : Nat) :
    omegaPushforward pZ pX (g ≫ f) (by rw [Category.assoc, hf, hg]) q =
      omegaPushforward pZ pY f hf q ≫
        (Scheme.Modules.pushforward f).map (omegaPushforward pY pX g hg q) ≫
        (Scheme.Modules.pushforwardComp g f).hom.app (omega pX q) := by
  apply sheafExterior_hom_ext
  intro U v
  change (omegaPushforward pZ pX (g ≫ f) _ q).val.app U
      (sheafExteriorSection (cotangentSheaf pZ) q U v) =
    (omegaPushforward pY pX g hg q).val.app (op (f ⁻¹ᵁ U.unop))
      ((omegaPushforward pZ pY f hf q).val.app U
        (sheafExteriorSection (cotangentSheaf pZ) q U v))
  erw [omegaPushforward_section, omegaPushforward_section, omegaPushforward_section]
  congr 1
  funext i
  exact congrArg (fun k => k.val.app U (v i))
    (cotangentPushforward_comp pZ pY pX g f hg hf)

variable {R : Type} [CommRing R] {X : Scheme} (pX : X ⟶ Spec (CommRingCat.of R))
theorem omegaPullback_id (q : Nat) :
    omegaPullback pX pX (𝟙 X) (by simp) q =
      (Scheme.Modules.pullbackId X).hom.app (omega pX q) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _).injective
  rw [show (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _
      (omegaPullback pX pX (𝟙 X) (by simp) q) = _ from
    omegaPullback_adjoint pX pX (𝟙 X) (by simp) q]
  rw [omegaPushforward_id]
  have h := congrArg (fun k => k.app (omega pX q))
    (Scheme.Modules.conjugateEquiv_pullbackId_hom X)
  exact h.symm

variable {R : Type} [CommRing R] {X Y Z : Scheme}
  (pZ : Z ⟶ Spec (CommRingCat.of R)) (pY : Y ⟶ Spec (CommRingCat.of R))
  (pX : X ⟶ Spec (CommRingCat.of R)) (g : X ⟶ Y) (f : Y ⟶ Z)
  (hg : g ≫ pY = pX) (hf : f ≫ pZ = pY)
theorem omegaPullback_comp (q : Nat) :
    omegaPullback pZ pX (g ≫ f) (by rw [Category.assoc, hf, hg]) q =
      (Scheme.Modules.pullbackComp g f).inv.app (omega pZ q) ≫
        (Scheme.Modules.pullback g).map (omegaPullback pZ pY f hf q) ≫
          omegaPullback pY pX g hg q := by
  let adj₁ := (Scheme.Modules.pullbackPushforwardAdjunction f).comp
    (Scheme.Modules.pullbackPushforwardAdjunction g)
  let adj₂ := Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)
  let m := (Scheme.Modules.pullback g).map (omegaPullback pZ pY f hf q) ≫
    omegaPullback pY pX g hg q
  have hu := unit_conjugateEquiv adj₁ adj₂ (Scheme.Modules.pullbackComp g f).inv (omega pZ q)
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at hu
  have hm : adj₂.homEquiv _ _ ((Scheme.Modules.pullbackComp g f).inv.app (omega pZ q) ≫ m) =
      adj₁.homEquiv _ _ m ≫ (Scheme.Modules.pushforwardComp g f).hom.app (omega pX q) := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, ← hu, Category.assoc,
      ← NatTrans.naturality, ← Category.assoc]
    rfl
  apply (adj₂.homEquiv _ _).injective
  change adj₂.homEquiv _ _ (omegaPullback pZ pX (g ≫ f) _ q) =
    adj₂.homEquiv _ _ ((Scheme.Modules.pullbackComp g f).inv.app (omega pZ q) ≫ m)
  rw [hm]
  rw [show adj₂.homEquiv _ _ (omegaPullback pZ pX (g ≫ f) _ q) =
    omegaPushforward pZ pX (g ≫ f) _ q from omegaPullback_adjoint pZ pX (g ≫ f) _ q]
  dsimp only [adj₁]
  rw [Adjunction.comp_homEquiv]
  change omegaPushforward pZ pX (g ≫ f) _ q =
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ m) ≫ _
  dsimp [m]
  rw [Adjunction.homEquiv_naturality_left]
  rw [show (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
    (omegaPullback pY pX g hg q) = omegaPushforward pY pX g hg q from
      omegaPullback_adjoint pY pX g hg q]
  rw [Adjunction.homEquiv_naturality_right]
  rw [show (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
    (omegaPullback pZ pY f hf q) = omegaPushforward pZ pY f hf q from
      omegaPullback_adjoint pZ pY f hf q]
  exact omegaPushforward_comp pZ pY pX g f hg hf q

variable {R : Type} [CommRing R] {X Y Z : Scheme}
  (pZ : Z ⟶ Spec (CommRingCat.of R)) (pY : Y ⟶ Spec (CommRingCat.of R))
  (pX : X ⟶ Spec (CommRingCat.of R)) (g : X ⟶ Y) (f : Y ⟶ Z)
  (hg : g ≫ pY = pX) (hf : f ≫ pZ = pY)
theorem omegaPullbackTopSections_generator (q : Nat) (a : Y.presheaf.obj (op ⊤))
    (t : Fin q → Y.presheaf.obj (op ⊤)) :
    omegaPullbackTopSections pY pX g hg q
      (a • sheafExteriorSection (cotangentSheaf pY) q (op ⊤)
        (fun i => (cotangentDerivation pY).d (t i))) =
      g.appTop a • sheafExteriorSection (cotangentSheaf pX) q (op ⊤)
        (fun i => (cotangentDerivation pX).d (g.appTop (t i))) := by
  rw [omegaPullbackTopSections_apply]
  exact omegaPushforward_generator pY pX g hg q (op ⊤) a t

theorem omegaPullbackTopSections_id (q : Nat) :
    omegaPullbackTopSections pX pX (𝟙 X) (by simp) q = LinearMap.id := by
  ext s
  rw [omegaPullbackTopSections_apply, omegaPushforward_id]
  rfl

theorem omegaPullbackTopSections_comp (q : Nat) :
    (omegaPullbackTopSections pY pX g hg q).comp (omegaPullbackTopSections pZ pY f hf q) =
      omegaPullbackTopSections pZ pX (g ≫ f) (by rw [Category.assoc, hf, hg]) q := by
  ext s
  rw [LinearMap.comp_apply, omegaPullbackTopSections_apply, omegaPullbackTopSections_apply,
    omegaPullbackTopSections_apply]
  exact congrArg (fun k => k.val.app (op ⊤) s)
    (omegaPushforward_comp pZ pY pX g f hg hf q).symm

end Geometry

section ScalarCoherence

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  {Z : Scheme} (pR : Z ⟶ Spec (CommRingCat.of R))
  (pS : Z ⟶ Spec (CommRingCat.of S)) (pT : Z ⟶ Spec (CommRingCat.of T))
  (hRS : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
  (hST : pS = pT ≫ Spec.map (CommRingCat.ofHom (algebraMap S T)))
theorem baseLinearRestrictScalarsIso_comp_apply (N : Z.Modules) (U : Z.Opensᵒᵖ)
    (x : ((baseLinear pR).obj N).obj.obj U) :
    ((baseLinearRestrictScalarsIso pS pT hST N).hom.hom.app U)
        (((baseLinearRestrictScalarsIso pR pS hRS N).hom.hom.app U) x) =
      ((baseLinearRestrictScalarsIso pR pT (by
        rw [hRS, hST, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← IsScalarTower.algebraMap_eq]) N).hom.hom.app U) x := rfl

variable {X Y : Scheme} (pY : Y ⟶ Spec (CommRingCat.of R))
  (pX : X ⟶ Spec (CommRingCat.of R)) (g : X ⟶ Y) (h : g ≫ pY = pX)
  (pXS : X ⟶ Spec (CommRingCat.of S))
  (hS : pX = pXS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
theorem baseLinearRestrictScalarsIso_pushforward_apply (N : X.Modules)
    (U : Y.Opensᵒᵖ)
    (x : ((baseLinear pY).obj ((Scheme.Modules.pushforward g).obj N)).obj.obj U) :
    ((baseLinearRestrictScalarsIso pX pXS hS N).hom.hom.app (op (g ⁻¹ᵁ U.unop)))
        (((baseLinearPushforwardIso pY pX g h N).hom.hom.app U) x) = x := rfl

end ScalarCoherence

section Algebra

set_option backward.isDefEq.respectTransparency true

open Projective.DifferentialForms KaehlerDifferential
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable (R S A B : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B]
  [Algebra.IsPushout R S A B]

def kaehlerExterior (q : Nat) :
    (⋀[B]^q (B ⊗[A] Ω[A⁄R])) ≃ₗ[B] Forms S B q :=
  LinearEquiv.ofLinearMap
    (exteriorPower.map q (tensorKaehlerEquiv R S A B).toLinearMap)
    (exteriorPower.map q (tensorKaehlerEquiv R S A B).symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
          LinearEquiv.refl_toLinearMap, exteriorPower.map_id])

def relativeFormsBaseChangeEquiv (q : Nat) :
    B ⊗[A] Forms R A q ≃ₗ[B] Forms S B q :=
  (Projective.ExteriorBaseChange.equiv A B Ω[A⁄R] q).symm.trans
    (kaehlerExterior R S A B q)

theorem relativeFormsBaseChangeEquiv_tmul (q : Nat) (b : B) (a : A) (t : Fin q → A) :
    relativeFormsBaseChangeEquiv R S A B q
      (b ⊗ₜ[A] (a • exteriorPower.ιMulti A q (fun i => D R A (t i)))) =
      (b * algebraMap A B a) • exteriorPower.ιMulti B q
        (fun i => D S B (algebraMap A B (t i))) := by
  change exteriorPower.map q (KaehlerDifferential.tensorKaehlerEquiv R S A B).toLinearMap
    ((Projective.ExteriorBaseChange.equiv A B Ω[A⁄R] q).symm
      (b ⊗ₜ[A] (a • exteriorPower.ιMulti A q (fun i => D R A (t i))))) = _
  have hs : b ⊗ₜ[A] (a • exteriorPower.ιMulti A q (fun i => D R A (t i))) =
      (b * algebraMap A B a) ⊗ₜ[A] exteriorPower.ιMulti A q (fun i => D R A (t i)) := by
    simpa only [TensorProduct.smul_tmul', Algebra.smul_def, mul_comm] using
      (TensorProduct.tmul_smul (R := A) a b
        (exteriorPower.ιMulti A q (fun i => D R A (t i))))
  rw [hs, Projective.ExteriorBaseChange.equiv_symm_tmul_ιMulti, map_smul,
    exteriorPower.map_apply_ιMulti]
  congr 2
  funext i
  change KaehlerDifferential.tensorKaehlerEquiv R S A B (1 ⊗ₜ[A] D R A (t i)) = _
  rw [KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]

variable [SMulCommClass S A B]

theorem relativeFormsBaseChangeEquiv_tmul_eq (q : Nat) (b : B) (w : Forms R A q) :
    relativeFormsBaseChangeEquiv R S A B q (b ⊗ₜ[A] w) =
      b • relativeFormMap R S A B q w := by
  have hw : w ∈ Submodule.span A (Set.range (fun t : Fin q → A =>
      exteriorPower.ιMulti A q (fun i => D R A (t i)))) := by
    rw [span_exactWedges R A]
    trivial
  have hw' : ∀ a : A, relativeFormsBaseChangeEquiv R S A B q (b ⊗ₜ[A] (a • w)) =
      b • relativeFormMap R S A B q (a • w) := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨t, rfl⟩ := hw
      intro a
      rw [relativeFormsBaseChangeEquiv_tmul, relativeFormMap_smul,
        relativeFormMap_exact_wedge, mul_smul]
    | zero => intro a; simp only [smul_zero, TensorProduct.tmul_zero, map_zero]
    | add x y _ _ hx hy =>
      intro a
      simp only [smul_add, TensorProduct.tmul_add, map_add, hx, hy]
    | smul a w _ hw => intro c; simpa only [smul_smul] using hw (c * a)
  simpa only [one_smul] using hw' 1

end Algebra

end Projective.GeometricCohomology
