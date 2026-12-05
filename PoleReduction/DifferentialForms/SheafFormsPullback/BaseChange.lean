import PoleReduction.DifferentialForms.SheafFormsAffine.Comparisons
import PoleReduction.DifferentialForms.SheafExteriorOperations.Wedge
import Mathlib.RingTheory.Flat.Localization

/-! Coefficient change and coherence for relative form sheaves. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace Projective.GeometricCohomology

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X Y : Scheme}

local instance (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

section ScalarCoherence

variable (pX : X ⟶ Spec (CommRingCat.of R))

theorem baseLinearPushforwardIso_id (N : X.Modules) :
    (baseLinearPushforwardIso pX pX (𝟙 X) (by simp) N).hom =
      (baseLinear pX).map ((Scheme.Modules.pushforwardId X).hom.app N) := rfl

theorem baseLinearPushforwardIso_id_inv (N : X.Modules) :
    (baseLinearPushforwardIso pX pX (𝟙 X) (by simp) N).inv =
      (baseLinear pX).map ((Scheme.Modules.pushforwardId X).inv.app N) := rfl

theorem baseLinearPushforwardIso_comp {Z : Scheme}
    (pY : Y ⟶ Spec (CommRingCat.of R)) (pZ : Z ⟶ Spec (CommRingCat.of R))
    (g : X ⟶ Y) (f : Y ⟶ Z) (hg : g ≫ pY = pX) (hf : f ≫ pZ = pY)
    (N : X.Modules) :
    (baseLinearPushforwardIso pZ pX (g ≫ f) (by rw [Category.assoc, hf, hg]) N).hom =
      (baseLinear pZ).map ((Scheme.Modules.pushforwardComp g f).hom.app N) ≫
        (baseLinearPushforwardIso pZ pY f hf ((Scheme.Modules.pushforward g).obj N)).hom ≫
          (TopCat.Sheaf.pushforward (ModuleCat R) f.base).map
            (baseLinearPushforwardIso pY pX g hg N).hom := rfl

theorem baseLinearPushforwardIso_comp_inv {Z : Scheme}
    (pY : Y ⟶ Spec (CommRingCat.of R)) (pZ : Z ⟶ Spec (CommRingCat.of R))
    (g : X ⟶ Y) (f : Y ⟶ Z) (hg : g ≫ pY = pX) (hf : f ≫ pZ = pY)
    (N : X.Modules) :
    (baseLinearPushforwardIso pZ pX (g ≫ f) (by rw [Category.assoc, hf, hg]) N).inv =
      (TopCat.Sheaf.pushforward (ModuleCat R) f.base).map
          (baseLinearPushforwardIso pY pX g hg N).inv ≫
        (baseLinearPushforwardIso pZ pY f hf ((Scheme.Modules.pushforward g).obj N)).inv ≫
          (baseLinear pZ).map ((Scheme.Modules.pushforwardComp g f).inv.app N) := rfl

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] {X Y : Scheme}

theorem baseLinearRestrictScalarsIso_id (pR : X ⟶ Spec (CommRingCat.of R)) (N : X.Modules) :
    (baseLinearRestrictScalarsIso pR pR (by simp) N).hom ≫
      (sheafCompose_map (Opens.grothendieckTopology (TopCat.of X))
        (ModuleCat.restrictScalarsId' (algebraMap R R) (by ext; simp)).hom).app
          ((baseLinear pR).obj N) = 𝟙 _ := rfl

theorem baseLinearRestrictScalarsIso_comp
    (pR : X ⟶ Spec (CommRingCat.of R)) (pS : X ⟶ Spec (CommRingCat.of S))
    (pT : X ⟶ Spec (CommRingCat.of T))
    (hRS : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (hST : pS = pT ≫ Spec.map (CommRingCat.ofHom (algebraMap S T))) (N : X.Modules) :
    (baseLinearRestrictScalarsIso pR pS hRS N).hom ≫
      (sheafCompose (Opens.grothendieckTopology (TopCat.of X))
        (ModuleCat.restrictScalars (algebraMap R S))).map
          (baseLinearRestrictScalarsIso pS pT hST N).hom =
    (baseLinearRestrictScalarsIso pR pT (by
      rw [hRS, hST, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← IsScalarTower.algebraMap_eq]) N).hom ≫
      (sheafCompose_map (Opens.grothendieckTopology (TopCat.of X))
        (ModuleCat.restrictScalarsComp' (algebraMap R S) (algebraMap S T) (algebraMap R T)
          (IsScalarTower.algebraMap_eq R S T)).hom).app ((baseLinear pT).obj N) := rfl

theorem baseLinearRestrictScalarsIso_pushforward
    (pYR : Y ⟶ Spec (CommRingCat.of R)) (pYS : Y ⟶ Spec (CommRingCat.of S))
    (pXR : X ⟶ Spec (CommRingCat.of R)) (pXS : X ⟶ Spec (CommRingCat.of S))
    (g : X ⟶ Y) (hR : g ≫ pYR = pXR) (hS : g ≫ pYS = pXS)
    (hY : pYR = pYS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (hX : pXR = pXS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) (N : X.Modules) :
    (baseLinearPushforwardIso pYR pXR g hR N).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g.base).map
        (baseLinearRestrictScalarsIso pXR pXS hX N).hom =
    (baseLinearRestrictScalarsIso pYR pYS hY ((Scheme.Modules.pushforward g).obj N)).hom ≫
      (sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (ModuleCat.restrictScalars (algebraMap R S))).map
          (baseLinearPushforwardIso pYS pXS g hS N).hom := rfl

end ScalarCoherence

section CoefficientChange

variable (pR : X ⟶ Spec (CommRingCat.of R)) (pS : X ⟶ Spec (CommRingCat.of S))
  (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))

private def cotangentRestrictBaseDerivation :
    PresheafOfModulesOfCommRing.Derivation' (cotangentSheaf pS).val (baseScalars pR) where
  d := (cotangentDerivation pS).d
  d_mul := (cotangentDerivation pS).d_mul
  d_map := (cotangentDerivation pS).d_map
  d_app {U} r := by
    have he : (baseScalars pR).app U r = (baseScalars pS).app U (algebraMap R S r) := by
      change X.presheaf.map _ (baseScalarMap pR r) =
        X.presheaf.map _ (baseScalarMap pS (algebraMap R S r))
      rw [baseScalarMap_restrictScalars pR pS h]
      rfl
    exact (congrArg (fun z : X.presheaf.obj U => (cotangentDerivation pS).d z) he).trans
      ((cotangentDerivation pS).d_app _)

def cotangentRestrictBase : cotangentSheaf pR ⟶ cotangentSheaf pS :=
  (cotangentHomEquiv pR _).symm (cotangentRestrictBaseDerivation pR pS h)

theorem cotangentRestrictBase_d (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (cotangentRestrictBase pR pS h).val.app U ((cotangentDerivation pR).d a) =
      (cotangentDerivation pS).d a := by
  rw [← cotangentHomEquiv_apply]
  unfold cotangentRestrictBase
  rw [Equiv.apply_symm_apply]
  rfl

def omegaRestrictBase (q : Nat) : omega pR q ⟶ omega pS q :=
  sheafExteriorMap (cotangentRestrictBase pR pS h) q

theorem omegaRestrictBase_generator (q : Nat) (U : X.Opensᵒᵖ)
    (a : X.presheaf.obj U) (t : Fin q → X.presheaf.obj U) :
    (omegaRestrictBase pR pS h q).val.app U
      (a • sheafExteriorSection (cotangentSheaf pR) q U
        (fun i => (cotangentDerivation pR).d (t i))) =
      a • sheafExteriorSection (cotangentSheaf pS) q U
        (fun i => (cotangentDerivation pS).d (t i)) := by
  rw [(omegaRestrictBase pR pS h q).val.app U |>.hom.map_smul]
  change a • (sheafExteriorMap _ q).val.app U _ = _
  rw [sheafExteriorMap_section]
  congr 2
  funext i
  exact cotangentRestrictBase_d pR pS h U (t i)

theorem omegaRestrictBase_wedge (p q : Nat) :
    sheafTensorMap (omegaRestrictBase pR pS h p) (omegaRestrictBase pR pS h q) ≫
        omegaWedge pS p q =
      omegaWedge pR p q ≫ omegaRestrictBase pR pS h (p + q) :=
  sheafExteriorWedge_naturality (cotangentRestrictBase pR pS h) p q

theorem omegaRestrictBase_zero :
    omegaRestrictBase pR pS h 0 ≫ (omegaZeroIso pS).hom = (omegaZeroIso pR).hom := by
  apply sheafExterior_hom_ext
  intro U v
  change (sheafExteriorZeroIso _).hom.val.app U
    ((sheafExteriorMap _ 0).val.app U (sheafExteriorSection _ 0 U v)) = _
  rw [sheafExteriorMap_section, sheafExteriorZeroIso_section]
  exact (sheafExteriorZeroIso_section (cotangentSheaf pR) U v).symm

end CoefficientChange

theorem omegaPullback_restrictBase_adjoint_generator
    (pY : Y ⟶ Spec (CommRingCat.of R)) (pS : X ⟶ Spec (CommRingCat.of S))
    (g : X ⟶ Y) (h : g ≫ pY = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (q : Nat) (U : Y.Opensᵒᵖ) (a : Y.presheaf.obj U) (t : Fin q → Y.presheaf.obj U) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (omegaPullback pY (g ≫ pY) g rfl q ≫ omegaRestrictBase (g ≫ pY) pS h q)).val.app U
        (a • sheafExteriorSection (cotangentSheaf pY) q U
          (fun i => (cotangentDerivation pY).d (t i))) =
      g.app U.unop a • sheafExteriorSection (cotangentSheaf pS) q
        (op (g ⁻¹ᵁ U.unop)) (fun i => (cotangentDerivation pS).d (g.app U.unop (t i))) := by
  rw [Adjunction.homEquiv_naturality_right]
  rw [show (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (omegaPullback pY (g ≫ pY) g rfl q) = omegaPushforward pY (g ≫ pY) g rfl q from
    omegaPullback_adjoint pY (g ≫ pY) g rfl q]
  change (omegaRestrictBase (g ≫ pY) pS h q).val.app (op (g ⁻¹ᵁ U.unop))
    ((omegaPushforward pY (g ≫ pY) g rfl q).val.app U _) = _
  rw [omegaPushforward_generator, omegaRestrictBase_generator]

section BaseChange

variable (pX : X ⟶ Spec (CommRingCat.of R)) (S : Type) [CommRing S] [Algebra R S]

set_option backward.isDefEq.respectTransparency true in
def omegaBaseChangeHom (q : Nat) :
    (Scheme.Modules.pullback
      (pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S))))).obj (omega pX q) ⟶
      omega (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R S)))) q :=
  omegaPullback pX _ _ rfl q ≫
    omegaRestrictBase _ _ (pullback.condition (f := pX)
      (g := Spec.map (CommRingCat.ofHom (algebraMap R S)))) q

set_option backward.isDefEq.respectTransparency true in
theorem omegaBaseChangeHom_adjoint_generator (q : Nat) (U : X.Opensᵒᵖ)
    (a : X.presheaf.obj U) (t : Fin q → X.presheaf.obj U) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
      (omegaBaseChangeHom pX S q)).val.app U
        (a • sheafExteriorSection (cotangentSheaf pX) q U
          (fun i => (cotangentDerivation pX).d (t i))) =
      pr.app U.unop a • sheafExteriorSection (cotangentSheaf ps) q
        (op (pr ⁻¹ᵁ U.unop)) (fun i => (cotangentDerivation ps).d (pr.app U.unop (t i))) :=
  omegaPullback_restrictBase_adjoint_generator pX _ _ (pullback.condition (f := pX)
    (g := Spec.map (CommRingCat.ofHom (algebraMap R S)))) q U a t

end BaseChange

end Projective.GeometricCohomology

set_option backward.isDefEq.respectTransparency true

namespace Projective.GeometricCohomology
variable (A B : CommRingCat.{0}) (phi : A ⟶ B)
local instance (M : (Spec B).Modules) (U : (Spec B).Opensᵒᵖ) :
    Module ((Spec B).presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule
private def tildePushforwardTopIso :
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

private def tildePullbackIso (M : ModuleCat A) :
    (Scheme.Modules.pullback (Spec.map phi)).obj (tilde M) ≅
      tilde ((ModuleCat.extendScalars phi.hom).obj M) := by
  let adj1 := (tilde.adjunction (R := A)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map phi))
  let adj2 := (ModuleCat.extendRestrictScalarsAdj phi.hom).comp (tilde.adjunction (R := B))
  exact (Adjunction.leftAdjointUniq
    (adj1.ofNatIsoRight (tildePushforwardTopIso A B phi)) adj2).app M
private theorem tildePullbackIso_unit_top (M : ModuleCat A) (m : M) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map phi)).homEquiv _ _
      (tildePullbackIso A B phi M).hom).val.app (op ⊤) ((tilde.isoTop M).hom m) =
      (tilde.isoTop ((ModuleCat.extendScalars phi.hom).obj M)).hom
        ((ModuleCat.extendRestrictScalarsAdj phi.hom).unit.app M m) := by
  let adj1 := (tilde.adjunction (R := A)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map phi))
  let adj2 := (ModuleCat.extendRestrictScalarsAdj phi.hom).comp (tilde.adjunction (R := B))
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (adj1.ofNatIsoRight (tildePushforwardTopIso A B phi)) adj2 M
  exact congrArg (fun f => f m) h
end Projective.GeometricCohomology
namespace Projective.GeometricCohomology
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
private def tildeAlgebraPullbackIso (M : ModuleCat A) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
      (tilde (R := CommRingCat.of A) M) ≅
        tilde (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M)) := by
  let OB := (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)
  letI : IsScalarTower A B OB := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e : OB ≃ₗ[B] B := LinearEquiv.refl B B
  exact tildePullbackIso (CommRingCat.of A) (CommRingCat.of B)
    (CommRingCat.ofHom (algebraMap A B)) M ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (TensorProduct.AlgebraTensorModule.congr e (LinearEquiv.refl A M)).toModuleIso
end Projective.GeometricCohomology
namespace Projective.GeometricCohomology
open Projective.DifferentialForms
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
def omegaAffineBaseChangeIso (q : Nat) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
      (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q) ≅
        omega (Spec.map (CommRingCat.ofHom (algebraMap S B))) q :=
  (Scheme.Modules.pullback _).mapIso (omega_affine_iso R A q) ≪≫
    tildeAlgebraPullbackIso A B (ModuleCat.of A (Forms R A q)) ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (relativeFormsBaseChangeEquiv R S A B q).toModuleIso ≪≫ (omega_affine_iso S B q).symm
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{0}}
private theorem exterior_bilinear_ext {A V P : Type} [CommRing A]
    [AddCommGroup V] [Module A V] [AddCommGroup P] [Module A P] (p q : Nat)
    (a b : (⋀[A]^p V) →ₗ[A] (⋀[A]^q V) →ₗ[A] P)
    (h : ∀ v w, a (exteriorPower.ιMulti A p v) (exteriorPower.ιMulti A q w) =
      b (exteriorPower.ιMulti A p v) (exteriorPower.ιMulti A q w)) : a = b := by
  apply LinearMap.ext_on (exteriorPower.ιMulti_span A p (M := V))
  rintro _ ⟨v, rfl⟩
  apply LinearMap.ext_on (exteriorPower.ιMulti_span A q (M := V))
  rintro _ ⟨w, rfl⟩
  exact h v w

private theorem tensorExterior_hom_ext (M : X.Modules) (p q : Nat) {P : X.Modules}
    (a b : sheafTensor (sheafExterior M p) (sheafExterior M q) ⟶ P)
    (h : ∀ U v w, a.val.app U
      (sheafTensorSection _ _ U (sheafExteriorSection M p U v)
        (sheafExteriorSection M q U w)) = b.val.app U
      (sheafTensorSection _ _ U (sheafExteriorSection M p U v)
        (sheafExteriorSection M q U w))) : a = b := by
  let e : (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj
        (exteriorPresheaf M.val p) (exteriorPresheaf M.val q)) ≅
      sheafTensor (sheafExterior M p) (sheafExterior M q) :=
    sheafTensorSheafificationIso (exteriorPresheaf M.val p) (exteriorPresheaf M.val q)
  apply (Iso.cancel_iso_hom_left e a b).mp
  apply (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).injective
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  let eta := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit
  let fa := ((sheafTensorBilinearEquiv _ _ _ a).1 U).compl₁₂
    ((eta.app (exteriorPresheaf M.val p)).app U).hom
    ((eta.app (exteriorPresheaf M.val q)).app U).hom
  let fb := ((sheafTensorBilinearEquiv _ _ _ b).1 U).compl₁₂
    ((eta.app (exteriorPresheaf M.val p)).app U).hom
    ((eta.app (exteriorPresheaf M.val q)).app U).hom
  have hf : fa = fb := exterior_bilinear_ext p q fa fb (fun v w => h U v w)
  have hh := congrArg (fun f => f x y) hf
  change a.val.app U (e.hom.val.app U _) = b.val.app U (e.hom.val.app U _)
  have hu := sheafTensorSheafificationIso_hom_unit_section
    (exteriorPresheaf M.val p) (exteriorPresheaf M.val q) U x y
  exact (congrArg (fun z => a.val.app U z) hu).trans
    (hh.trans (congrArg (fun z => b.val.app U z) hu).symm)

theorem sheafExteriorPullbackIso_wedge (g : Y ⟶ X) (M : X.Modules) (p q : Nat) :
    (Scheme.Modules.pullback g).map (sheafExteriorWedge M p q) ≫
        (sheafExteriorPullbackIso g M (p + q)).hom =
      (sheafTensorPullbackIso g (sheafExterior M p) (sheafExterior M q)).hom ≫
        sheafTensorMap (sheafExteriorPullbackIso g M p).hom
          (sheafExteriorPullbackIso g M q).hom ≫
            sheafExteriorWedge ((Scheme.Modules.pullback g).obj M) p q := by
  change (Scheme.Modules.pullback g).map (sheafExteriorWedge M p q) ≫
    sheafExteriorPullbackHom g M (p + q) =
      sheafTensorPullbackHom g _ _ ≫
        sheafTensorMap (sheafExteriorPullbackHom g M p)
          (sheafExteriorPullbackHom g M q) ≫ sheafExteriorWedge _ p q
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  rw [← Category.assoc, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, homEquiv_sheafTensorPullbackHom_comp]
  simp only [Adjunction.homEquiv_unit, sheafExteriorPullbackHom_adjoint]
  apply tensorExterior_hom_ext M p q
  intro U v w
  change (sheafExteriorPushforward g _ (p + q)).val.app U
    ((sheafExteriorWedge M p q).val.app U _) =
      (sheafExteriorWedge ((Scheme.Modules.pullback g).obj M) p q).val.app
        (op (g ⁻¹ᵁ U.unop)) ((sheafTensorPushforward g _ _).val.app U _)
  rw [sheafExteriorWedge_section, sheafExteriorPushforward_section,
    sheafTensorPushforward_section]
  change _ = (sheafExteriorWedge _ p q).val.app _
    (sheafTensorSection _ _ _
      ((sheafExteriorPushforward g _ p).val.app U (sheafExteriorSection M p U v))
      ((sheafExteriorPushforward g _ q).val.app U (sheafExteriorSection M q U w)))
  rw [sheafExteriorPushforward_section, sheafExteriorPushforward_section]
  change _ = (sheafExteriorWedge ((Scheme.Modules.pullback g).obj M) p q).val.app
    (op (g ⁻¹ᵁ U.unop)) (sheafTensorSection _ _ _
      (sheafExteriorSection _ p _ _) (sheafExteriorSection _ q _ _))
  rw [sheafExteriorWedge_section]
  congr 1
  ext i
  exact Fin.addCases (fun j => by simp) (fun j => by simp) i
theorem sheafExteriorRestrictIso_wedge (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (p q : Nat) :
    (Scheme.Modules.restrictFunctor j).map (sheafExteriorWedge M p q) ≫
        (sheafExteriorRestrictIso j M (p + q)).hom =
      (sheafTensorRestrictIso j (sheafExterior M p) (sheafExterior M q)).hom ≫
        sheafTensorMap (sheafExteriorRestrictIso j M p).hom
          (sheafExteriorRestrictIso j M q).hom ≫ sheafExteriorWedge (M.restrict j) p q := by
  let e := Scheme.Modules.restrictFunctorIsoPullback j
  simp only [sheafExteriorRestrictIso_hom_pullback, sheafTensorRestrictIso_hom_pullback]
  rw [← Category.assoc, ← Category.assoc, e.hom.naturality]
  have hw := sheafExteriorPullbackIso_wedge j M p q
  change (Scheme.Modules.pullback j).map (sheafExteriorWedge M p q) ≫
      sheafExteriorPullbackHom j M (p + q) = _ at hw
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullback j).map _) _ _, hw]
  simp only [Category.assoc]
  rw [← sheafExteriorWedge_naturality (e.inv.app M) p q]
  simp only [sheafTensorMap_comp, Category.assoc]
  have ht : sheafTensorMap (e.inv.app (sheafExterior M p)) (e.inv.app (sheafExterior M q)) ≫
      sheafTensorMap (e.hom.app (sheafExterior M p)) (e.hom.app (sheafExterior M q)) = 𝟙 _ := by
    rw [← sheafTensorMap_comp]
    simp only [Iso.inv_hom_id_app, sheafTensorMap_id]
  rw [← Category.assoc (sheafTensorMap (e.inv.app (sheafExterior M p))
      (e.inv.app (sheafExterior M q))) _, ht, Category.id_comp]
  rfl

variable {R : Type} [CommRing R]
theorem omegaPullback_wedge
    (pX : X ⟶ Spec (CommRingCat.of R)) (pY : Y ⟶ Spec (CommRingCat.of R))
    (g : Y ⟶ X) (h : g ≫ pX = pY) (p q : Nat) :
    (Scheme.Modules.pullback g).map (omegaWedge pX p q) ≫
        omegaPullback pX pY g h (p + q) =
      (sheafTensorPullbackIso g (omega pX p) (omega pX q)).hom ≫
        sheafTensorMap (omegaPullback pX pY g h p) (omegaPullback pX pY g h q) ≫
          omegaWedge pY p q := by
  dsimp only [omegaWedge, omega]
  simp only [omegaPullback_eq_exteriorPullback, sheafTensorMap_comp, Category.assoc]
  rw [← Category.assoc, sheafExteriorPullbackIso_wedge]
  simp only [Category.assoc]
  rw [sheafExteriorWedge_naturality]

theorem omegaPullback_zero
    (pX : X ⟶ Spec (CommRingCat.of R)) (pY : Y ⟶ Spec (CommRingCat.of R))
    (g : Y ⟶ X) (h : g ≫ pX = pY) :
    omegaPullback pX pY g h 0 ≫ (omegaZeroIso pY).hom =
      (Scheme.Modules.pullback g).map (omegaZeroIso pX).hom ≫ (sheafUnitPullbackIso g).hom := by
  rw [omegaPullback_eq_exteriorPullback]
  dsimp only [omegaZeroIso]
  rw [Category.assoc, sheafExteriorMap_zero]
  exact sheafExteriorPullbackHom_zero g (cotangentSheaf pX)
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme}
theorem sheafExteriorPullbackIso_inv_wedge (g : Y ⟶ X) (M : X.Modules) (p q : Nat) :
    sheafTensorMap (sheafExteriorPullbackIso g M p).inv
        (sheafExteriorPullbackIso g M q).inv ≫
      (sheafTensorPullbackIso g (sheafExterior M p) (sheafExterior M q)).inv ≫
        (Scheme.Modules.pullback g).map (sheafExteriorWedge M p q) =
      sheafExteriorWedge ((Scheme.Modules.pullback g).obj M) p q ≫
        (sheafExteriorPullbackIso g M (p + q)).inv := by
  apply (Iso.eq_comp_inv (sheafExteriorPullbackIso g M (p + q))).mpr
  simp only [Category.assoc]
  rw [sheafExteriorPullbackIso_wedge]
  simp only [Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← sheafTensorMap_comp]
  simp only [Iso.inv_hom_id, sheafTensorMap_id, Category.id_comp]

theorem sheafExteriorRestrictIso_inv_wedge (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (p q : Nat) :
    sheafTensorMap (sheafExteriorRestrictIso j M p).inv
        (sheafExteriorRestrictIso j M q).inv ≫
      (sheafTensorRestrictIso j (sheafExterior M p) (sheafExterior M q)).inv ≫
        (Scheme.Modules.restrictFunctor j).map (sheafExteriorWedge M p q) =
      sheafExteriorWedge (M.restrict j) p q ≫
        (sheafExteriorRestrictIso j M (p + q)).inv := by
  apply (Iso.eq_comp_inv (sheafExteriorRestrictIso j M (p + q))).mpr
  simp only [Category.assoc]
  rw [sheafExteriorRestrictIso_wedge]
  simp only [Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← sheafTensorMap_comp]
  simp only [Iso.inv_hom_id, sheafTensorMap_id, Category.id_comp]

variable {R : Type} [CommRing R]
theorem omegaRestrictIso_wedge (pX : X ⟶ Spec (CommRingCat.of R))
    (j : Y ⟶ X) [IsOpenImmersion j] (p q : Nat) :
    (Scheme.Modules.restrictFunctor j).map (omegaWedge pX p q) ≫
        (omegaRestrictIso pX j (p + q)).hom =
      (sheafTensorRestrictIso j (omega pX p) (omega pX q)).hom ≫
        sheafTensorMap (omegaRestrictIso pX j p).hom (omegaRestrictIso pX j q).hom ≫
          omegaWedge (j ≫ pX) p q := by
  dsimp only [omegaRestrictIso, Iso.trans_hom, sheafExteriorMapIso, omegaWedge, omega]
  simp only [sheafTensorMap_comp, Category.assoc]
  rw [← Category.assoc, sheafExteriorRestrictIso_wedge]
  simp only [Category.assoc]
  rw [sheafExteriorWedge_naturality]

theorem omegaBaseChangeHom_wedge (pX : X ⟶ Spec (CommRingCat.of R))
    (S : Type) [CommRing S] [Algebra R S] (p q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    (Scheme.Modules.pullback pr).map (omegaWedge pX p q) ≫
        omegaBaseChangeHom pX S (p + q) =
      (sheafTensorPullbackIso pr (omega pX p) (omega pX q)).hom ≫
        sheafTensorMap (omegaBaseChangeHom pX S p) (omegaBaseChangeHom pX S q) ≫
          omegaWedge ps p q := by
  dsimp only [omegaBaseChangeHom]
  rw [← Category.assoc, omegaPullback_wedge]
  simp only [Category.assoc, sheafTensorMap_comp]
  rw [omegaRestrictBase_wedge]

theorem omegaBaseChangeHom_zero (pX : X ⟶ Spec (CommRingCat.of R))
    (S : Type) [CommRing S] [Algebra R S] :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    omegaBaseChangeHom pX S 0 ≫ (omegaZeroIso ps).hom =
      (Scheme.Modules.pullback pr).map (omegaZeroIso pX).hom ≫ (sheafUnitPullbackIso pr).hom := by
  dsimp only [omegaBaseChangeHom]
  rw [Category.assoc, omegaRestrictBase_zero, omegaPullback_zero]
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
open Projective.DifferentialForms
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction
variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
set_option backward.isDefEq.respectTransparency true in
private theorem forms_addHom_ext {P : Type} [AddCommGroup P] (q : Nat)
    (f g : Forms R A q →+ P)
    (h : ∀ (a : A) (t : Fin q → A),
      f (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i))) =
      g (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i)))) : f = g := by
  apply AddMonoidHom.ext
  intro w
  have hw : w ∈ Submodule.span A (Set.range (fun t : Fin q → A =>
      exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i)))) := by
    rw [span_exactWedges R A]; trivial
  have hh : ∀ a : A, f (a • w) = g (a • w) := by
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨t, rfl⟩ := hw; exact fun a => h a t
    | zero => intro a; simp only [smul_zero, map_zero]
    | add x y _ _ hx hy => intro a; simp only [smul_add, map_add, hx, hy]
    | smul b x _ hx => intro a; simpa only [smul_smul] using hx (a * b)
  simpa only [one_smul] using hh 1

private theorem affine_wedge_generator (p q : Nat) (a b : A)
    (t : Fin p → A) (u : Fin q → A) :
    omega_affine_sections R A (p + q)
      (sheafExteriorWedgeBilinear (cotangentSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))) p q (op ⊤)
        ((omega_affine_sections R A p).symm
          (a • exteriorPower.ιMulti A p (fun i => KaehlerDifferential.D R A (t i))))
        ((omega_affine_sections R A q).symm
          (b • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (u i))))) =
      GradedMonoid.GMul.mul (A := fun n => Forms R A n)
        (a • exteriorPower.ιMulti A p (fun i => KaehlerDifferential.D R A (t i)))
        (b • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (u i))) := by
  rw [omega_affine_sections_symm_generator, omega_affine_sections_symm_generator]
  rw [LinearMap.map_smul₂, LinearMap.map_smul, smul_smul, ← map_mul]
  rw [← sheafExteriorWedge_tmul, sheafExteriorWedge_section]
  have ha : Fin.append
      (fun i => (cotangentDerivation (Spec.map (CommRingCat.ofHom (algebraMap R A)))).d
        (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) (t i)))
      (fun i => (cotangentDerivation (Spec.map (CommRingCat.ofHom (algebraMap R A)))).d
        (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) (u i))) =
      (fun i => (cotangentDerivation (Spec.map (CommRingCat.ofHom (algebraMap R A)))).d
        (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) (Fin.append t u i))) := by
    funext i; exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  rw [ha, omega_affine_sections_generator]
  apply Subtype.ext
  simp only [SetLike.val_smul, SetLike.coe_gMul]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  apply congrArg (fun z : ExteriorAlgebra A (KaehlerDifferential R A) => (a * b) • z)
  have hh : (fun i => KaehlerDifferential.D R A (Fin.append t u i)) =
      Fin.append (fun i => KaehlerDifferential.D R A (t i))
        (fun i => KaehlerDifferential.D R A (u i)) := by
    funext i; exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  rw [hh]
  exact (ExteriorAlgebra.ιMulti_mul_ιMulti _ _).symm

theorem omega_affine_sections_wedge (p q : Nat)
    (x : SecR (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) p) ⊤)
    (y : SecR (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q) ⊤) :
    omega_affine_sections R A (p + q)
      (sheafExteriorWedgeBilinear (cotangentSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))) p q (op ⊤) x y) =
      GradedMonoid.GMul.mul (A := fun n => Forms R A n)
        (omega_affine_sections R A p x) (omega_affine_sections R A q y) := by
  let W := sheafExteriorWedgeBilinear (cotangentSheaf
    (Spec.map (CommRingCat.ofHom (algebraMap R A)))) p q (op ⊤)
  let ep := omega_affine_sections R A p
  let eq := omega_affine_sections R A q
  let es := omega_affine_sections R A (p + q)
  let F : Forms R A p →+ Forms R A q →+ Forms R A (p + q) :=
    { toFun := fun u =>
        { toFun := fun v => es (W (ep.symm u) (eq.symm v))
          map_zero' := by simp only [map_zero]
          map_add' := by intros; simp only [map_add] }
      map_zero' := by
        apply AddMonoidHom.ext; intro v
        change es (W (ep.symm 0) (eq.symm v)) = 0
        simp only [map_zero, LinearMap.zero_apply]
      map_add' := by
        intro u v; apply AddMonoidHom.ext; intro w
        change es (W (ep.symm (u + v)) (eq.symm w)) = _
        simp only [map_add, LinearMap.add_apply, AddMonoidHom.add_apply]
        rfl }
  let G : Forms R A p →+ Forms R A q →+ Forms R A (p + q) :=
    { toFun := fun u =>
        { toFun := fun v => GradedMonoid.GMul.mul (A := fun n => Forms R A n) u v
          map_zero' := Subtype.ext (mul_zero _)
          map_add' := fun _ _ => Subtype.ext (mul_add _ _ _) }
      map_zero' := by
        apply AddMonoidHom.ext; intro v
        change GradedMonoid.GMul.mul (A := fun n => Forms R A n) 0 v = 0
        exact Subtype.ext (zero_mul _)
      map_add' := by
        intro u v; apply AddMonoidHom.ext; intro w
        change GradedMonoid.GMul.mul (A := fun n => Forms R A n) (u + v) w = _
        exact Subtype.ext (add_mul _ _ _) }
  have hFG : F = G := by
    apply forms_addHom_ext R A p
    intro a t
    apply forms_addHom_ext R A q
    intro b u
    exact affine_wedge_generator R A p q a b t u
  have hh := congrArg (fun f => f (ep x) (eq y)) hFG
  change es (W (ep.symm (ep x)) (eq.symm (eq y))) = _ at hh
  change es (W x y) = G (ep x) (eq y)
  simpa only [LinearEquiv.symm_apply_apply] using hh

theorem omega_affine_sections_symm_wedge (p q : Nat) (u : Forms R A p) (v : Forms R A q) :
    (omega_affine_sections R A (p + q)).symm
        (GradedMonoid.GMul.mul (A := fun n => Forms R A n) u v) =
      sheafExteriorWedgeBilinear (cotangentSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))) p q (op ⊤)
        ((omega_affine_sections R A p).symm u) ((omega_affine_sections R A q).symm v) := by
  apply (omega_affine_sections R A (p + q)).injective
  rw [LinearEquiv.apply_symm_apply, omega_affine_sections_wedge,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

set_option backward.isDefEq.respectTransparency false in
private theorem tildeAlgebraPullbackIso_unit_top (M : ModuleCat A) (m : M) :
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).homEquiv _ _
      (tildeAlgebraPullbackIso A B M).hom).val.app (op ⊤)
        ((tilde.isoTop (R := CommRingCat.of A) M).hom m) =
      (tilde.isoTop (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M))).hom
        ((1 : B) ⊗ₜ[A] m) := by
  let phi := CommRingCat.ofHom (algebraMap A B)
  let OB := (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)
  let : IsScalarTower A B OB := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e : OB ≃ₗ[B] B := LinearEquiv.refl B B
  let f : (ModuleCat.extendScalars phi.hom).obj M ⟶ ModuleCat.of B (B ⊗[A] M) :=
    (TensorProduct.AlgebraTensorModule.congr e (LinearEquiv.refl A M)).toModuleIso.hom
  have hf : (tildeAlgebraPullbackIso A B M).hom =
      (tildePullbackIso (CommRingCat.of A) (CommRingCat.of B) phi M).hom ≫
        tilde.map f := rfl
  rw [hf, Adjunction.homEquiv_naturality_right]
  change (tilde.map f).val.app (op ⊤)
    (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map phi)).homEquiv _ _
      (tildePullbackIso (CommRingCat.of A) (CommRingCat.of B) phi M).hom).val.app (op ⊤)
        ((tilde.isoTop (R := CommRingCat.of A) M).hom m)) = _
  rw [tildePullbackIso_unit_top (CommRingCat.of A) (CommRingCat.of B) phi M m]
  exact ConcreteCategory.congr_hom (tilde.toOpen_map_app f ⊤) _
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
open Projective.DifferentialForms
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
local instance (M : (Spec (CommRingCat.of B)).Modules)
    (U : (Spec (CommRingCat.of B)).Opensᵒᵖ) :
    Module ((Spec (CommRingCat.of B)).presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule
attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap S B))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))

set_option backward.isDefEq.respectTransparency true in
private def affineBaseChangeAdjoint (q : Nat) :
    omega pA q ⟶ (Scheme.Modules.pushforward g).obj (omega pB q) :=
  (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv (omega pA q) (omega pB q)
    (omegaAffineBaseChangeIso R S A B q).hom

set_option backward.isDefEq.respectTransparency true in
private theorem affineBaseChangeAdjoint_apply (q : Nat) (s : (omega pA q).val.obj (op ⊤)) :
    (affineBaseChangeAdjoint R S A B q).val.app (op ⊤) s =
      (omega_affine_iso S B q).inv.val.app (op ⊤)
        ((tilde.map (R := CommRingCat.of B)
          (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.hom).val.app (op ⊤)
            (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv
              (tilde (R := CommRingCat.of A) (ModuleCat.of A (Forms R A q)))
              (tilde (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] Forms R A q)))
              (tildeAlgebraPullbackIso A B (ModuleCat.of A (Forms R A q))).hom).val.app
                (op ⊤) ((omega_affine_iso R A q).hom.val.app (op ⊤) s))) := by
  let M : ModuleCat A := ModuleCat.of A (Forms R A q)
  let N : ModuleCat B := ModuleCat.of B (Forms S B q)
  let f : ModuleCat.of B (B ⊗[A] M) ⟶ N :=
    (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.hom
  have hf : (omegaAffineBaseChangeIso R S A B q).hom =
      (Scheme.Modules.pullback g).map (omega_affine_iso R A q).hom ≫
        ((tildeAlgebraPullbackIso A B M).hom ≫ tilde.map (R := CommRingCat.of B) f) ≫
          (omega_affine_iso S B q).inv := rfl
  unfold affineBaseChangeAdjoint
  rw [hf, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
  rfl

end Projective.GeometricCohomology


namespace Projective.GeometricCohomology
open Projective.DifferentialForms
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
local instance (M : (Spec (CommRingCat.of B)).Modules)
    (U : (Spec (CommRingCat.of B)).Opensᵒᵖ) :
    Module ((Spec (CommRingCat.of B)).presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule
set_option backward.isDefEq.respectTransparency true in
private theorem affine_inv_top (q : Nat) (w : Forms S B q) :
    (omega_affine_iso S B q).inv.val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of B) (ModuleCat.of B (Forms S B q))).hom w) =
      (omega_affine_sections S B q).symm w := rfl
set_option backward.isDefEq.respectTransparency true in
theorem omegaAffineBaseChangeIso_adjoint_generator (q : Nat) (a : A) (t : Fin q → A) :
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).homEquiv _ _
        (omegaAffineBaseChangeIso R S A B q).hom).val.app (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
        sheafExteriorSection (cotangentSheaf
          (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q (op ⊤)
          (fun i => (cotangentDerivation _).d
            ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (t i)))) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap A B a) •
        sheafExteriorSection (cotangentSheaf
          (Spec.map (CommRingCat.ofHom (algebraMap S B)))) q (op ⊤)
          (fun i => (cotangentDerivation _).d
            ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap A B (t i)))) := by
  let M : ModuleCat A := ModuleCat.of A (Forms R A q)
  let N : ModuleCat B := ModuleCat.of B (Forms S B q)
  let w : Forms R A q := a • exteriorPower.ιMulti A q
    (fun i => KaehlerDifferential.D R A (t i))
  let f : ModuleCat.of B (B ⊗[A] Forms R A q) ⟶ N :=
    (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.hom
  have hu := tildeAlgebraPullbackIso_unit_top A B M w
  have hm : (tilde.map (R := CommRingCat.of B) f).val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of B)
        (ModuleCat.of B (B ⊗[A] Forms R A q))).hom ((1 : B) ⊗ₜ[A] w)) =
      (tilde.isoTop (R := CommRingCat.of B) N).hom (f ((1 : B) ⊗ₜ[A] w)) :=
    ConcreteCategory.congr_hom (tilde.toOpen_map_app (R := CommRingCat.of B) f ⊤) _
  change (affineBaseChangeAdjoint R S A B q).val.app (op ⊤) _ = _
  refine (affineBaseChangeAdjoint_apply R S A B q _).trans ?_
  erw [omega_affine_iso_top_generator R A q a t]
  change (omega_affine_iso S B q).inv.val.app (op ⊤)
    ((tilde.map (R := CommRingCat.of B) f).val.app (op ⊤)
      (((Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map (CommRingCat.ofHom (algebraMap A B)))).homEquiv _ _
          (tildeAlgebraPullbackIso A B M).hom).val.app (op ⊤)
            ((tilde.isoTop (R := CommRingCat.of A) M).hom w))) = _
  rw [hu, hm, affine_inv_top S B q]
  change (omega_affine_sections S B q).symm
    (relativeFormsBaseChangeEquiv R S A B q (1 ⊗ₜ[A] w)) = _
  dsimp only [w]
  rw [relativeFormsBaseChangeEquiv_tmul, one_mul]
  exact omega_affine_sections_symm_top_generator S B q (algebraMap A B a)
    (fun i => algebraMap A B (t i))


end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
open Projective.DifferentialForms
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
private local instance canonicalAffineSectionModule {Z : Scheme} (M : Z.Modules) (U : Z.Opensᵒᵖ) :
    Module (Z.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule
theorem omegaAffineBaseChangeIso_hom_generator (q : Nat) (b : B) (a : A) (t : Fin q → A) :
    (omegaAffineBaseChangeIso R S A B q).hom.val.app (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b •
    (show ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
      (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q)).val.obj (op ⊤) from
      ((Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map (CommRingCat.ofHom (algebraMap A B)))).unit.app
          (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q)).val.app (op ⊤)
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
          sheafExteriorSection (cotangentSheaf
            (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q (op ⊤)
            (fun i => (cotangentDerivation _).d
              ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (t i)))))) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (b * algebraMap A B a) •
      sheafExteriorSection (cotangentSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap S B)))) q (op ⊤)
        (fun i => (cotangentDerivation _).d
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap A B (t i)))) := by
  rw [map_smul]
  have h := omegaAffineBaseChangeIso_adjoint_generator R S A B q a t
  change (omegaAffineBaseChangeIso R S A B q).hom.val.app (op ⊤)
    (((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).unit.app _).val.app (op ⊤) _) = _ at h
  rw [h, smul_smul, ← map_mul]

theorem omegaAffineBaseChangeIso_inv_generator (q : Nat) (b : B) (a : A) (t : Fin q → A) :
    (omegaAffineBaseChangeIso R S A B q).inv.val.app (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (b * algebraMap A B a) •
      sheafExteriorSection (cotangentSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap S B)))) q (op ⊤)
        (fun i => (cotangentDerivation _).d
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap A B (t i))))) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv b •
    (show ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
      (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q)).val.obj (op ⊤) from
      ((Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map (CommRingCat.ofHom (algebraMap A B)))).unit.app
          (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q)).val.app (op ⊤)
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
          sheafExteriorSection (cotangentSheaf
            (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q (op ⊤)
            (fun i => (cotangentDerivation _).d
              ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (t i))))) := by
  rw [← omegaAffineBaseChangeIso_hom_generator R S A B q b a t]
  exact congrArg (fun f : ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
        (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q)) ⟶
      ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
        (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q)) =>
    f.val.app (op ⊤) _) (omegaAffineBaseChangeIso R S A B q).hom_inv_id


end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
open Projective.DifferentialForms
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance] canonicalAffineSectionModule
section ContExt
variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))

set_option backward.isDefEq.respectTransparency true in
private theorem affineOmega_hom_ext (q : Nat) {N : (Spec (CommRingCat.of A)).Modules}
    (f k : omega pA q ⟶ N)
    (h : ∀ (a : A) (t : Fin q → A),
      f.val.app (op ⊤) (((Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
      sheafExteriorSection
        (cotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q (op ⊤)
        (fun i => (cotangentDerivation _).d ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (t i))))) =
        k.val.app (op ⊤) (((Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
      sheafExteriorSection
        (cotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q (op ⊤)
        (fun i => (cotangentDerivation _).d
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (t i)))))) : f = k := by
  apply (cancel_epi (omega_affine_iso R A q).inv).mp
  apply ((tilde.adjunction (R := CommRingCat.of A)).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext_on_range (span_exactWedges R A q)
  intro t
  change f.val.app (op ⊤) ((omega_affine_iso R A q).inv.val.app (op ⊤)
    (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (Forms R A q)) ⊤
      (exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i))))) =
    k.val.app (op ⊤) ((omega_affine_iso R A q).inv.val.app (op ⊤)
      (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (Forms R A q)) ⊤
        (exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i)))))
  have hi := omega_affine_sections_symm_top_generator R A q 1 t
  change (omega_affine_iso R A q).inv.val.app (op ⊤)
    (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (Forms R A q)) ⊤
      (1 • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i)))) =
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv 1 •
      sheafExteriorSection
        (cotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q (op ⊤)
        (fun i => (cotangentDerivation _).d ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (t i)))) at hi
  simp only [one_smul] at hi
  rw [hi]
  exact h 1 t
end ContExt

section ContGeom
variable (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap S B))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))

omit [Algebra.IsPushout R S A B] in
private theorem affineBase_compat :
    g ≫ pA = pB ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq,
    ← IsScalarTower.algebraMap_eq]

omit [Algebra.IsPushout R S A B] in
set_option backward.isDefEq.respectTransparency false in
private theorem affineGeometric_adjoint_generator
    (q : Nat) (a : A) (t : Fin q → A) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (omegaPullback pA (g ≫ pA) g rfl q ≫
        omegaRestrictBase (g ≫ pA) pB (affineBase_compat R S A B) q)).val.app (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
      sheafExteriorSection
        (cotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q (op ⊤)
        (fun i => (cotangentDerivation _).d
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (t i)))) =
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap A B a) •
      sheafExteriorSection
        (cotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap S B)))) q (op ⊤)
        (fun i => (cotangentDerivation _).d
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap A B (t i))))) := by
  have hn (x : A) : (g).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv x) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap A B x) :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap A B))).symm x
  have h := omegaPullback_restrictBase_adjoint_generator pA pB g
    (affineBase_compat R S A B) q (op ⊤)
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
    (fun i => (Scheme.ΓSpecIso (CommRingCat.of A)).inv (t i))
  simp only [hn] at h
  exact h

set_option backward.isDefEq.respectTransparency true in
theorem omegaAffineBaseChangeIso_hom (q : Nat) :
    (omegaAffineBaseChangeIso R S A B q).hom =
      omegaPullback pA (g ≫ pA) g rfl q ≫
        omegaRestrictBase (g ≫ pA) pB (affineBase_compat R S A B) q := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  apply affineOmega_hom_ext R A q
  intro a t
  exact (omegaAffineBaseChangeIso_adjoint_generator R S A B q a t).trans
    (affineGeometric_adjoint_generator R S A B q a t).symm
end ContGeom

section ContAdjunction
variable {X Y Z : Scheme} (e : X ⟶ Y) (f : Y ⟶ Z)

private theorem baseChange_adjoint_comp (M : Z.Modules) (N : Y.Modules) (P : X.Modules)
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

private theorem baseChange_adjointCongr_top
    {f k : X ⟶ Y} (h : f = k) (M : Y.Modules) (N : X.Modules)
    (m : (Scheme.Modules.pullback k).obj M ⟶ N) (s : M.val.obj (op ⊤)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      ((Scheme.Modules.pullbackCongr h).hom.app M ≫ m)).val.app (op ⊤) s =
      ((Scheme.Modules.pullbackPushforwardAdjunction k).homEquiv _ _ m).val.app (op ⊤) s := by
  subst k
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp]
end ContAdjunction

section ContCartesian
open Projective.DifferentialForms
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap S B))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => pullback.fst pA f
local notation "ps" => pullback.snd pA f

private theorem affineBaseChangeSquare : IsPullback g pB pA f :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout R S A B)).flip

def omegaAffineBaseChangeSpecIso : Spec (CommRingCat.of B) ≅ pullback pA f :=
  (affineBaseChangeSquare R S A B).isoPullback

theorem omegaAffineBaseChangeSpecIso_fst : (omegaAffineBaseChangeSpecIso R S A B).hom ≫ pr = g :=
  (affineBaseChangeSquare R S A B).isoPullback_hom_fst

theorem omegaAffineBaseChangeSpecIso_snd : (omegaAffineBaseChangeSpecIso R S A B).hom ≫ ps = pB :=
  (affineBaseChangeSquare R S A B).isoPullback_hom_snd

local notation "e" => Iso.hom (omegaAffineBaseChangeSpecIso R S A B)

set_option backward.isDefEq.respectTransparency true in
private theorem affineCartesian_adjoint_generator (q : Nat) (a : A) (t : Fin q → A) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (e ≫ pr)).homEquiv _ _
      (((Scheme.Modules.pullbackComp e pr).inv.app (omega pA q) ≫
    (Scheme.Modules.pullback e).map (omegaBaseChangeHom pA S q) ≫
      omegaPullback ps pB e (omegaAffineBaseChangeSpecIso_snd R S A B) q))).val.app (op ⊤)
      (((Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
      sheafExteriorSection
        (cotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q (op ⊤)
        (fun i => (cotangentDerivation _).d ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (t i))))) =
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap A B a) •
      sheafExteriorSection
        (cotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap S B)))) q (op ⊤)
        (fun i => (cotangentDerivation _).d
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap A B (t i))))) := by
  rw [baseChange_adjoint_comp]
  rw [show (Scheme.Modules.pullbackPushforwardAdjunction e).homEquiv _ _
    (omegaPullback ps pB e (omegaAffineBaseChangeSpecIso_snd R S A B) q) =
      omegaPushforward ps pB e (omegaAffineBaseChangeSpecIso_snd R S A B) q from
        omegaPullback_adjoint ps pB e (omegaAffineBaseChangeSpecIso_snd R S A B) q]
  change (omegaPushforward ps pB e (omegaAffineBaseChangeSpecIso_snd R S A B) q).val.app (op ⊤)
    (((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
      (omegaBaseChangeHom pA S q)).val.app (op ⊤) (((Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
      sheafExteriorSection
        (cotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q (op ⊤)
        (fun i => (cotangentDerivation _).d ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (t i)))))) = _
  rw [omegaBaseChangeHom_adjoint_generator]
  erw [omegaPushforward_generator]
  have hn (x : A) : (e).app ⊤ ((pr).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv x)) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap A B x) := by
    change (e).appTop ((pr).appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv x)) = _
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, omegaAffineBaseChangeSpecIso_fst]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap A B))).symm x
  simp only [Scheme.Hom.preimage_top]
  erw [hn]
  congr 2
  funext i
  exact congrArg (fun x => (cotangentDerivation pB).d x) (hn (t i))

set_option backward.isDefEq.respectTransparency true in
theorem omegaAffineBaseChangeIso_cartesian (q : Nat) :
    (Scheme.Modules.pullbackCongr (omegaAffineBaseChangeSpecIso_fst R S A B)).hom.app (omega pA q) ≫
      (omegaAffineBaseChangeIso R S A B q).hom =
    ((Scheme.Modules.pullbackComp e pr).inv.app (omega pA q) ≫
    (Scheme.Modules.pullback e).map (omegaBaseChangeHom pA S q) ≫
      omegaPullback ps pB e (omegaAffineBaseChangeSpecIso_snd R S A B) q) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (e ≫ pr)).homEquiv _ _).injective
  apply affineOmega_hom_ext R A q
  intro a t
  erw [baseChange_adjointCongr_top]
  exact (omegaAffineBaseChangeIso_adjoint_generator R S A B q a t).trans
    (affineCartesian_adjoint_generator R S A B q a t).symm
end ContCartesian
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
private theorem omegaPullback_open_isIso {R : Type} [CommRing R] {X Y : Scheme}
    (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
    (g : X ⟶ Y) [IsOpenImmersion g] (h : g ≫ pY = pX) (q : Nat) :
    IsIso (omegaPullback pY pX g h q) := by
  subst pX
  have he : omegaPullback pY (g ≫ pY) g rfl q =
      (Scheme.Modules.restrictFunctorIsoPullback g).inv.app (omega pY q) ≫
        (omegaRestrictIso pY g q).hom := by
    rw [omegaRestrictIso_hom]
    simp
  rw [he]
  infer_instance

set_option backward.isDefEq.respectTransparency true in
theorem omegaBaseChangeHom_affine_isIso (R S A : Type)
    [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A] (q : Nat) :
    IsIso (omegaBaseChangeHom (Spec.map (CommRingCat.ofHom (algebraMap R A))) S q) := by
  let B := S ⊗[R] A
  let : Algebra A B := Algebra.TensorProduct.rightAlgebra
  let pA := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let pr := pullback.fst pA f
  let ps := pullback.snd pA f
  let pB := Spec.map (CommRingCat.ofHom (algebraMap S B))
  let e := omegaAffineBaseChangeSpecIso R S A B
  have := omegaPullback_open_isIso ps pB e.hom (omegaAffineBaseChangeSpecIso_snd R S A B) q
  have hi := omegaAffineBaseChangeIso_cartesian R S A B q
  have ht : IsIso ((Scheme.Modules.pullbackComp e.hom pr).inv.app (omega pA q) ≫
      (Scheme.Modules.pullback e.hom).map (omegaBaseChangeHom pA S q) ≫
        omegaPullback ps pB e.hom (omegaAffineBaseChangeSpecIso_snd R S A B) q) := by
    rw [← hi]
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
