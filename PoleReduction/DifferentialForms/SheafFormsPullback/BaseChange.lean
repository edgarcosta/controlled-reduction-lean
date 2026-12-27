import PoleReduction.DifferentialForms.SheafFormsAffine.Comparisons
import PoleReduction.DifferentialForms.SheafExteriorOperations.Wedge
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.AlgebraicGeometry.PullbackCarrier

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

namespace Projective.GeometricCohomology
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X Y : Scheme}
variable (pYR : Y ⟶ Spec (CommRingCat.of R)) (pYS : Y ⟶ Spec (CommRingCat.of S))
  (pXR : X ⟶ Spec (CommRingCat.of R)) (pXS : X ⟶ Spec (CommRingCat.of S))
  (g : X ⟶ Y) (hR : g ≫ pYR = pXR) (hS : g ≫ pYS = pXS)
  (hY : pYR = pYS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
  (hX : pXR = pXS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
private theorem cotangentRestrictBase_pullback :
    cotangentPullback pYR pXR g hR ≫ cotangentRestrictBase pXR pXS hX =
      (Scheme.Modules.pullback g).map (cotangentRestrictBase pYR pYS hY) ≫
        cotangentPullback pYS pXS g hS := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left]
  rw [show (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (cotangentPullback pYR pXR g hR) = cotangentPushforward pYR pXR g hR from
        cotangentPullback_adjoint pYR pXR g hR,
    show (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (cotangentPullback pYS pXS g hS) = cotangentPushforward pYS pXS g hS from
        cotangentPullback_adjoint pYS pXS g hS]
  apply (cotangentHomEquiv pYR _).injective
  ext U a
  rw [cotangentHomEquiv_apply, cotangentHomEquiv_apply]
  change (cotangentRestrictBase pXR pXS hX).val.app (op (g ⁻¹ᵁ U.unop))
    ((cotangentPushforward pYR pXR g hR).val.app U ((cotangentDerivation pYR).d a)) =
      (cotangentPushforward pYS pXS g hS).val.app U
        ((cotangentRestrictBase pYR pYS hY).val.app U ((cotangentDerivation pYR).d a))
  rw [cotangentPushforward_d, cotangentRestrictBase_d,
    cotangentRestrictBase_d, cotangentPushforward_d]

theorem omegaRestrictBase_pullback (q : Nat) :
    omegaPullback pYR pXR g hR q ≫ omegaRestrictBase pXR pXS hX q =
      (Scheme.Modules.pullback g).map (omegaRestrictBase pYR pYS hY q) ≫
        omegaPullback pYS pXS g hS q := by
  rw [omegaPullback_eq_exteriorPullback, omegaPullback_eq_exteriorPullback]
  change _ ≫ sheafExteriorMap _ q ≫ sheafExteriorMap _ q =
    (Scheme.Modules.pullback g).map (sheafExteriorMap _ q) ≫
      sheafExteriorPullbackHom g _ q ≫ sheafExteriorMap _ q
  simp only [← Category.assoc]
  rw [sheafExteriorPullbackHom_natural]
  simp only [Category.assoc, ← sheafExteriorMap_comp]
  rw [cotangentRestrictBase_pullback pYR pYS pXR pXS g hR hS hY hX]
  rfl
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency true
private theorem omegaPullback_congr {R : Type} [CommRing R] {X Y : Scheme}
    (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
    {g k : X ⟶ Y} (e : g = k) (hg : g ≫ pY = pX) (hk : k ≫ pY = pX) (q : Nat) :
    omegaPullback pY pX g hg q = (Scheme.Modules.pullbackCongr e).hom.app (omega pY q) ≫
      omegaPullback pY pX k hk q := by
  subst k
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp]

variable {R : Type} [CommRing R] {X Y : Scheme}
variable (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
  (g : X ⟶ Y) (h : g ≫ pY = pX) (S : Type) [CommRing S] [Algebra R S]
theorem omegaBaseChangeHom_natural (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let prY := pullback.fst pY f
    let prX := pullback.fst pX f
    let psY := pullback.snd pY f
    let psX := pullback.snd pX f
    let gS := pullback.lift (prX ≫ g) psX (by rw [Category.assoc, h, pullback.condition])
    let hS : gS ≫ psY = psX := pullback.lift_snd _ _ _
    let hp : gS ≫ prY = prX ≫ g := pullback.lift_fst _ _ _
    (Scheme.Modules.pullback gS).map (omegaBaseChangeHom pY S q) ≫
        omegaPullback psY psX gS hS q =
      (Scheme.Modules.pullbackComp gS prY).hom.app (omega pY q) ≫
        (Scheme.Modules.pullbackCongr hp).hom.app (omega pY q) ≫
          (Scheme.Modules.pullbackComp prX g).inv.app (omega pY q) ≫
            (Scheme.Modules.pullback prX).map (omegaPullback pY pX g h q) ≫
              omegaBaseChangeHom pX S q := by
  dsimp only
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let prY := pullback.fst pY f
  let prX := pullback.fst pX f
  let psY := pullback.snd pY f
  let psX := pullback.snd pX f
  let gS := pullback.lift (prX ≫ g) psX (by rw [Category.assoc, h, pullback.condition])
  have hp : gS ≫ prY = prX ≫ g := pullback.lift_fst _ _ _
  have hs : gS ≫ psY = psX := pullback.lift_snd _ _ _
  have hr : gS ≫ (prY ≫ pY) = prX ≫ pX := by rw [← Category.assoc, hp, Category.assoc, h]
  change (Scheme.Modules.pullback gS).map (omegaBaseChangeHom pY S q) ≫
      omegaPullback psY psX gS hs q = _
  unfold omegaBaseChangeHom
  rw [Functor.map_comp, Category.assoc,
    ← omegaRestrictBase_pullback (prY ≫ pY) psY (prX ≫ pX) psX gS hr hs
      (pullback.condition (f := pY) (g := f)) (pullback.condition (f := pX) (g := f)) q]
  have hy : (Scheme.Modules.pullback gS).map (omegaPullback pY (prY ≫ pY) prY rfl q) ≫
      omegaPullback (prY ≫ pY) (prX ≫ pX) gS hr q =
      (Scheme.Modules.pullbackComp gS prY).hom.app (omega pY q) ≫
        omegaPullback pY (prX ≫ pX) (gS ≫ prY) (by rw [Category.assoc, hr]) q := by
    rw [omegaPullback_comp pY (prY ≫ pY) (prX ≫ pX) gS prY hr rfl q]
    simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  simp only [← Category.assoc]
  erw [hy]
  have hc : omegaPullback pY (prX ≫ pX) (gS ≫ prY)
      (by rw [Category.assoc, hr]) q =
      (Scheme.Modules.pullbackCongr hp).hom.app (omega pY q) ≫
        omegaPullback pY (prX ≫ pX) (prX ≫ g) (by rw [Category.assoc, h]) q :=
    omegaPullback_congr pY (prX ≫ pX) hp _ _ q
  rw [hc, omegaPullback_comp pY pX (prX ≫ pX) prX g rfl h q]
  simp only [Category.assoc]
  rfl
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency true in
private theorem omegaBaseChangeHom_isAffine_isIso {R : Type} [CommRing R] {X : Scheme}
    [IsAffine X] (pX : X ⟶ Spec (CommRingCat.of R)) (S : Type) [CommRing S] [Algebra R S]
    (q : Nat) : IsIso (omegaBaseChangeHom pX S q) := by
  let A := Γ(X, ⊤)
  let e := X.isoSpec
  let : Algebra R A := (Spec.preimage (e.inv ≫ pX)).hom.toAlgebra
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let pA := e.inv ≫ pX
  have ha : pA = Spec.map (CommRingCat.ofHom (algebraMap R A)) :=
    (Spec.map_preimage (e.inv ≫ pX)).symm
  have : IsIso (omegaBaseChangeHom pA S q) := by
    rw [ha]
    exact omegaBaseChangeHom_affine_isIso R S A q
  let gS : pullback pA f ⟶ pullback pX f :=
    pullback.lift (pullback.fst pA f ≫ e.inv) (pullback.snd pA f)
      (by change pullback.fst pA f ≫ pA = pullback.snd pA f ≫ f; exact pullback.condition)
  have hp : gS ≫ pullback.fst pX f = pullback.fst pA f ≫ e.inv := pullback.lift_fst _ _ _
  have hs : gS ≫ pullback.snd pX f = pullback.snd pA f := pullback.lift_snd _ _ _
  have : IsIso gS := by
    have hg : gS = pullback.map pA f pX f e.inv (𝟙 _) (𝟙 _)
        (by simp [pA]) (by simp) := by
      apply pullback.hom_ext <;> simp [gS, pullback.map]
    rw [hg]
    infer_instance
  have := omegaPullback_open_isIso (pullback.snd pX f) (pullback.snd pA f) gS hs q
  have := omegaPullback_open_isIso pX pA e.inv rfl q
  have hn := omegaBaseChangeHom_natural pX pA e.inv rfl S q
  change (Scheme.Modules.pullback gS).map (omegaBaseChangeHom pX S q) ≫
      omegaPullback _ _ gS hs q = _ at hn
  have ht : IsIso ((Scheme.Modules.pullback gS).map (omegaBaseChangeHom pX S q) ≫
      omegaPullback _ _ gS hs q) := by
    rw [hn]
    infer_instance
  rw [isIso_comp_right_iff] at ht
  let es := asIso gS
  let c : Scheme.Modules.pullback es.hom ⋙ Scheme.Modules.pullback es.inv ≅ 𝟭 _ :=
    Scheme.Modules.pullbackComp es.inv es.hom ≪≫
      Scheme.Modules.pullbackCongr es.inv_hom_id ≪≫ Scheme.Modules.pullbackId _
  have : (Scheme.Modules.pullback es.hom ⋙ Scheme.Modules.pullback es.inv).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso c.symm
  have : (Scheme.Modules.pullback es.hom).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_comp _ (Scheme.Modules.pullback es.inv)
  have : IsIso ((Scheme.Modules.pullback es.hom).map (omegaBaseChangeHom pX S q)) := ht
  exact isIso_of_reflects_iso _ (Scheme.Modules.pullback es.hom)
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency true
variable {R : Type} [CommRing R] {X Y : Scheme}
private theorem baseChange_open_square
    (pX : X ⟶ Spec (CommRingCat.of R)) (j : Y ⟶ X) (S : Type) [CommRing S] [Algebra R S] :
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

private theorem baseChange_open_isIso (j : Y ⟶ X) [IsOpenImmersion j] [IsAffine Y]
    (pX : X ⟶ Spec (CommRingCat.of R)) (S : Type) [CommRing S] [Algebra R S] (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let prY := pullback.fst (j ≫ pX) f
    let jS : pullback (j ≫ pX) f ⟶ pullback pX f :=
      pullback.lift (prY ≫ j) (pullback.snd (j ≫ pX) f)
        (by rw [Category.assoc]; exact pullback.condition)
    IsIso ((Scheme.Modules.pullback jS).map (omegaBaseChangeHom pX S q)) := by
  dsimp only
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let pY := j ≫ pX
  let prY := pullback.fst pY f
  let jS : pullback pY f ⟶ pullback pX f :=
    pullback.lift (prY ≫ j) (pullback.snd pY f)
      (by rw [Category.assoc]; exact pullback.condition)
  have sq := baseChange_open_square pX j S
  have : IsOpenImmersion jS := MorphismProperty.of_isPullback sq.flip inferInstance
  have hs : jS ≫ pullback.snd pX f = pullback.snd pY f := pullback.lift_snd _ _ _
  have := omegaPullback_open_isIso (pullback.snd pX f) (pullback.snd pY f) jS hs q
  have := omegaPullback_open_isIso pX pY j rfl q
  have := omegaBaseChangeHom_isAffine_isIso pY S q
  have hn := omegaBaseChangeHom_natural pX pY j rfl S q
  have ht : IsIso ((Scheme.Modules.pullback jS).map (omegaBaseChangeHom pX S q) ≫
      omegaPullback _ _ jS hs q) := by
    rw [show (Scheme.Modules.pullback jS).map (omegaBaseChangeHom pX S q) ≫
      omegaPullback _ _ jS hs q = _ from hn]
    infer_instance
  exact (isIso_comp_right_iff _ _).mp ht
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency true
variable {R : Type} [CommRing R] {X : Scheme}
theorem omegaBaseChangeHom_isIso (pX : X ⟶ Spec (CommRingCat.of R))
    (S : Type) [CommRing S] [Algebra R S] (q : Nat) : IsIso (omegaBaseChangeHom pX S q) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let XS := pullback pX f
  let pr := pullback.fst pX f
  let m := omegaBaseChangeHom pX S q
  have hs : ∀ y : XS, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map
      ((Scheme.Modules.toPresheaf XS).map m)) := by
    intro y
    obtain ⟨i, z, hz⟩ := X.affineCover.exists_eq (pr y)
    let j := X.affineCover.f i
    let pY := j ≫ pX
    let prY := pullback.fst pY f
    let jS : pullback pY f ⟶ XS := pullback.lift (prY ≫ j) (pullback.snd pY f)
      (by rw [Category.assoc]; exact pullback.condition)
    have sq : IsPullback jS prY pr j := baseChange_open_square pX j S
    have : IsOpenImmersion jS := MorphismProperty.of_isPullback sq.flip inferInstance
    have hRange : Set.range jS = pr ⁻¹' Set.range j := by
      have he : Function.Surjective sq.isoPullback.hom := sq.isoPullback.hom.homeomorph.surjective
      rw [← sq.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
        Set.range_eq_univ.mpr he, Set.image_univ,
        Scheme.Pullback.range_fst]
    obtain ⟨v, hv⟩ : y ∈ Set.range jS := by rw [hRange]; exact ⟨z, hz⟩
    have : IsIso ((Scheme.Modules.pullback jS).map m) := baseChange_open_isIso j pX S q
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

set_option backward.isDefEq.respectTransparency true in
def omegaFlatBaseChange (pX : X ⟶ Spec (CommRingCat.of R)) (S : Type)
    [CommRing S] [Algebra R S] [Module.Flat R S] (q : Nat) :
    (Scheme.Modules.pullback
      (pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S))))).obj (omega pX q) ≅
      omega (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R S)))) q := by
  have := omegaBaseChangeHom_isIso pX S q
  exact asIso (omegaBaseChangeHom pX S q)
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency true
variable {R : Type} [CommRing R] {X Y : Scheme}
variable (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
  (g : X ⟶ Y) (h : g ≫ pY = pX) (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]
theorem omegaFlatBaseChange_inv_natural (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let prY := pullback.fst pY f
    let prX := pullback.fst pX f
    let psY := pullback.snd pY f
    let psX := pullback.snd pX f
    let gS := pullback.lift (prX ≫ g) psX (by rw [Category.assoc, h, pullback.condition])
    let hS : gS ≫ psY = psX := pullback.lift_snd _ _ _
    let hp : gS ≫ prY = prX ≫ g := pullback.lift_fst _ _ _
    omegaPullback psY psX gS hS q ≫ (omegaFlatBaseChange pX S q).inv =
      (Scheme.Modules.pullback gS).map (omegaFlatBaseChange pY S q).inv ≫
        (Scheme.Modules.pullbackComp gS prY).hom.app (omega pY q) ≫
          (Scheme.Modules.pullbackCongr hp).hom.app (omega pY q) ≫
            (Scheme.Modules.pullbackComp prX g).inv.app (omega pY q) ≫
              (Scheme.Modules.pullback prX).map (omegaPullback pY pX g h q) := by
  dsimp only
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let prY := pullback.fst pY f
  let prX := pullback.fst pX f
  let psY := pullback.snd pY f
  let psX := pullback.snd pX f
  let gS := pullback.lift (prX ≫ g) psX (by rw [Category.assoc, h, pullback.condition])
  apply (cancel_epi ((Scheme.Modules.pullback gS).map (omegaFlatBaseChange pY S q).hom)).mp
  simp only [← Category.assoc]
  erw [omegaBaseChangeHom_natural pY pX g h S q]
  rw [show omegaBaseChangeHom pX S q = (omegaFlatBaseChange pX S q).hom from rfl]
  simp only [gS, prX, psX, f]
  simp only [Category.assoc, ← Functor.map_comp_assoc,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency true
variable (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B] [Module.Flat R S]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap S B))
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => pullback.fst pA f
local notation "ps" => pullback.snd pA f
local notation "e" => omegaAffineBaseChangeSpecIso R S A B
theorem omegaFlatBaseChange_affine_inv (q : Nat) :
    omegaPullback ps pB (e).hom (omegaAffineBaseChangeSpecIso_snd R S A B) q ≫
      (omegaAffineBaseChangeIso R S A B q).inv ≫
        (Scheme.Modules.pullbackCongr (omegaAffineBaseChangeSpecIso_fst R S A B)).inv.app
          (omega pA q) =
      (Scheme.Modules.pullback (e).hom).map (omegaFlatBaseChange pA S q).inv ≫
        (Scheme.Modules.pullbackComp (e).hom pr).hom.app (omega pA q) := by
  let C := Scheme.Modules.pullbackCongr (omegaAffineBaseChangeSpecIso_fst R S A B)
  let D := Scheme.Modules.pullbackComp (e).hom pr
  let Aiso := omegaAffineBaseChangeIso R S A B q
  have hi := omegaAffineBaseChangeIso_cartesian R S A B q
  apply (cancel_mono (C.hom.app (omega pA q) ≫ Aiso.hom)).mp
  change (omegaPullback ps pB (e).hom (omegaAffineBaseChangeSpecIso_snd R S A B) q ≫
      Aiso.inv ≫ C.inv.app (omega pA q)) ≫ (C.hom.app (omega pA q) ≫ Aiso.hom) =
    ((Scheme.Modules.pullback (e).hom).map (omegaFlatBaseChange pA S q).inv ≫
      D.hom.app (omega pA q)) ≫ (C.hom.app (omega pA q) ≫ Aiso.hom)
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id, Category.comp_id]
  change C.hom.app (omega pA q) ≫ Aiso.hom = D.inv.app (omega pA q) ≫
    (Scheme.Modules.pullback (e).hom).map (omegaBaseChangeHom pA S q) ≫
      omegaPullback ps pB (e).hom (omegaAffineBaseChangeSpecIso_snd R S A B) q at hi
  rw [hi]
  rw [show omegaBaseChangeHom pA S q = (omegaFlatBaseChange pA S q).hom from rfl]
  simp only [← Category.assoc, Iso.hom_inv_id_app]
  erw [Category.comp_id, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency true
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] {X : Scheme}
variable (pR : X ⟶ Spec (CommRingCat.of R)) (pS : X ⟶ Spec (CommRingCat.of S))
  (pT : X ⟶ Spec (CommRingCat.of T))
  (hRS : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
  (hST : pS = pT ≫ Spec.map (CommRingCat.ofHom (algebraMap S T)))
private theorem cotangentRestrictBase_comp :
    cotangentRestrictBase pR pS hRS ≫ cotangentRestrictBase pS pT hST =
      cotangentRestrictBase pR pT (by
        rw [hRS, hST, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← IsScalarTower.algebraMap_eq]) := by
  apply (cotangentHomEquiv pR _).injective
  ext U a
  rw [cotangentHomEquiv_apply, cotangentHomEquiv_apply]
  change (cotangentRestrictBase pS pT hST).val.app U
    ((cotangentRestrictBase pR pS hRS).val.app U ((cotangentDerivation pR).d a)) =
      (cotangentRestrictBase pR pT _).val.app U ((cotangentDerivation pR).d a)
  rw [cotangentRestrictBase_d, cotangentRestrictBase_d, cotangentRestrictBase_d]

theorem omegaRestrictBase_comp (q : Nat) :
    omegaRestrictBase pR pS hRS q ≫ omegaRestrictBase pS pT hST q =
      omegaRestrictBase pR pT (by
        rw [hRS, hST, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← IsScalarTower.algebraMap_eq]) q := by
  change sheafExteriorMap _ q ≫ sheafExteriorMap _ q = sheafExteriorMap _ q
  rw [← sheafExteriorMap_comp, cotangentRestrictBase_comp pR pS pT hRS hST]

private theorem cotangentRestrictBase_id : cotangentRestrictBase pR pR (by simp) = 𝟙 _ := by
  apply (cotangentHomEquiv pR _).injective
  ext U a
  rw [cotangentHomEquiv_apply, cotangentHomEquiv_apply, cotangentRestrictBase_d]
  rfl

theorem omegaRestrictBase_id (q : Nat) : omegaRestrictBase pR pR (by simp) q = 𝟙 _ := by
  unfold omegaRestrictBase
  rw [cotangentRestrictBase_id, sheafExteriorMap_id]
  rfl
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency true
variable {R : Type} [CommRing R] {X : Scheme}
variable (pX : X ⟶ Spec (CommRingCat.of R)) (S : Type) [CommRing S] [Algebra R S]
  [Module.Flat R S]
theorem omegaFlatBaseChange_inv_wedge (p q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    sheafTensorMap (omegaFlatBaseChange pX S p).inv (omegaFlatBaseChange pX S q).inv ≫
      (sheafTensorPullbackIso pr (omega pX p) (omega pX q)).inv ≫
        (Scheme.Modules.pullback pr).map (omegaWedge pX p q) =
      omegaWedge ps p q ≫ (omegaFlatBaseChange pX S (p + q)).inv :=
by
  apply (Iso.eq_comp_inv (omegaFlatBaseChange pX S (p + q))).mpr
  simp only [Category.assoc]
  erw [omegaBaseChangeHom_wedge pX S p q]
  rw [show omegaBaseChangeHom pX S p = (omegaFlatBaseChange pX S p).hom from rfl,
    show omegaBaseChangeHom pX S q = (omegaFlatBaseChange pX S q).hom from rfl]
  simp only [Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← sheafTensorMap_comp]
  simp only [Iso.inv_hom_id, sheafTensorMap_id, Category.id_comp]
theorem omegaFlatBaseChange_inv_zero :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    (omegaZeroIso ps).inv ≫ (omegaFlatBaseChange pX S 0).inv =
      (sheafUnitPullbackIso pr).inv ≫ (Scheme.Modules.pullback pr).map (omegaZeroIso pX).inv :=
by
  dsimp only
  let pr := pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S)))
  let ps := pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R S)))
  have hi : omegaFlatBaseChange pX S 0 ≪≫ omegaZeroIso ps =
      (Scheme.Modules.pullback pr).mapIso (omegaZeroIso pX) ≪≫ sheafUnitPullbackIso pr := by
    apply Iso.ext
    exact omegaBaseChangeHom_zero pX S
  exact congrArg Iso.inv hi
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency true
variable {R : Type} (S T : Type) [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] {X : Scheme}
variable (pX : X ⟶ Spec (CommRingCat.of R))
local notation "fRS" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "fST" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "fRT" => Spec.map (CommRingCat.ofHom (algebraMap R T))
local notation "prS" => pullback.fst pX fRS
local notation "psS" => pullback.snd pX fRS
local notation "prST" => pullback.fst psS fST
local notation "psST" => pullback.snd psS fST
local notation "prT" => pullback.fst pX fRT
local notation "psT" => pullback.snd pX fRT
private theorem baseChangeSpec_comp : fST ≫ fRS = fRT := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
def omegaBaseChangeCompSpecIso : pullback psS fST ≅ pullback pX fRT :=
  pullbackLeftPullbackSndIso pX fRS fST ≪≫ pullback.congrHom rfl (baseChangeSpec_comp S T)

theorem omegaBaseChangeCompSpecIso_fst :
    (omegaBaseChangeCompSpecIso S T pX).hom ≫ prT = prST ≫ prS := by
  simp only [omegaBaseChangeCompSpecIso, Iso.trans_hom, Category.assoc,
    pullback.congrHom, asIso_hom, pullback.map, pullback.lift_fst, Category.comp_id,
    pullbackLeftPullbackSndIso_hom_fst]

theorem omegaBaseChangeCompSpecIso_snd :
    (omegaBaseChangeCompSpecIso S T pX).hom ≫ psT = psST := by
  simp only [omegaBaseChangeCompSpecIso, Iso.trans_hom, Category.assoc,
    pullback.congrHom, asIso_hom, pullback.map, pullback.lift_snd, Category.comp_id,
    pullbackLeftPullbackSndIso_hom_snd]

private theorem omegaRestrictBase_pullback_comp
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X Y Z : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R))
    (pYR : Y ⟶ Spec (CommRingCat.of R)) (pYS : Y ⟶ Spec (CommRingCat.of S))
    (pZR : Z ⟶ Spec (CommRingCat.of R)) (pZS : Z ⟶ Spec (CommRingCat.of S))
    (f : Y ⟶ X) (g : Z ⟶ Y) (hf : f ≫ pX = pYR)
    (hgR : g ≫ pYR = pZR) (hgS : g ≫ pYS = pZS)
    (hY : pYR = pYS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (hZ : pZR = pZS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) (q : Nat) :
    (Scheme.Modules.pullback g).map
      (omegaPullback pX pYR f hf q ≫ omegaRestrictBase pYR pYS hY q) ≫
        omegaPullback pYS pZS g hgS q =
    (Scheme.Modules.pullbackComp g f).hom.app (omega pX q) ≫
      omegaPullback pX pZR (g ≫ f) (by rw [Category.assoc, hf, hgR]) q ≫
        omegaRestrictBase pZR pZS hZ q := by
  rw [Functor.map_comp, Category.assoc,
    ← omegaRestrictBase_pullback pYR pYS pZR pZS g hgR hgS hY hZ q]
  rw [omegaPullback_comp pX pYR pZR g f hgR hf q]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

private theorem omegaRestrictBase_pullback_comp_congr
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X Y Z : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R))
    (pYR : Y ⟶ Spec (CommRingCat.of R)) (pYS : Y ⟶ Spec (CommRingCat.of S))
    (pZR : Z ⟶ Spec (CommRingCat.of R)) (pZS : Z ⟶ Spec (CommRingCat.of S))
    (f : Y ⟶ X) (g : Z ⟶ Y) (k : Z ⟶ X) (hp : g ≫ f = k)
    (hf : f ≫ pX = pYR) (hgR : g ≫ pYR = pZR) (hgS : g ≫ pYS = pZS)
    (hY : pYR = pYS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (hZ : pZR = pZS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) (q : Nat) :
    (Scheme.Modules.pullbackCongr hp.symm).hom.app (omega pX q) ≫
      (Scheme.Modules.pullbackComp g f).inv.app (omega pX q) ≫
      (Scheme.Modules.pullback g).map
        (omegaPullback pX pYR f hf q ≫ omegaRestrictBase pYR pYS hY q) ≫
      omegaPullback pYS pZS g hgS q =
    omegaPullback pX pZR k (by rw [← hp, Category.assoc, hf, hgR]) q ≫
      omegaRestrictBase pZR pZS hZ q := by
  rw [omegaRestrictBase_pullback_comp pX pYR pYS pZR pZS f g hf hgR hgS hY hZ q]
  simp only [← Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [omegaPullback_congr pX pZR hp (by rw [Category.assoc, hf, hgR])
    (by rw [← hp, Category.assoc, hf, hgR]) q]
  have hC : (Scheme.Modules.pullbackCongr hp.symm).hom.app (omega pX q) ≫
      (Scheme.Modules.pullbackCongr hp).hom.app (omega pX q) = 𝟙 _ :=
    (Scheme.Modules.pullbackCongr hp).inv_hom_id_app _
  simp only [← Category.assoc]
  rw [hC, Category.id_comp]

private theorem omegaCoefficientChange_comp
    {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] {X Y Z : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (pY : Y ⟶ Spec (CommRingCat.of S))
    (pZ : Z ⟶ Spec (CommRingCat.of T)) (f : Y ⟶ X) (g : Z ⟶ Y)
    (hY : f ≫ pX = pY ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (hZ : g ≫ pY = pZ ≫ Spec.map (CommRingCat.ofHom (algebraMap S T))) (q : Nat) :
    (Scheme.Modules.pullback g).map
      (omegaPullback pX (f ≫ pX) f rfl q ≫ omegaRestrictBase (f ≫ pX) pY hY q) ≫
      (omegaPullback pY (g ≫ pY) g rfl q ≫ omegaRestrictBase (g ≫ pY) pZ hZ q) =
    (Scheme.Modules.pullbackComp g f).hom.app (omega pX q) ≫
      omegaPullback pX (g ≫ (f ≫ pX)) (g ≫ f) (Category.assoc _ _ _) q ≫
      omegaRestrictBase (g ≫ (f ≫ pX)) pZ (by
        rw [hY, ← Category.assoc, hZ, Category.assoc, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]) q := by
  have hRS : g ≫ (f ≫ pX) = (g ≫ pY) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R S)) := by rw [hY, Category.assoc]
  rw [← Category.assoc, omegaRestrictBase_pullback_comp pX (f ≫ pX) pY
    (g ≫ (f ≫ pX)) (g ≫ pY) f g rfl rfl rfl hY hRS q]
  simp only [Category.assoc]
  rw [omegaRestrictBase_comp _ _ _ hRS hZ q]

private theorem omegaBaseChangeHom_comp_of_projections
    (e : pullback psS fST ≅ pullback pX fRT)
    (hp : e.hom ≫ prT = prST ≫ prS) (hs : e.hom ≫ psT = psST) (q : Nat) :
    (Scheme.Modules.pullback prST).map (omegaBaseChangeHom pX S q) ≫
      omegaBaseChangeHom psS T q =
    (Scheme.Modules.pullbackComp prST prS).hom.app (omega pX q) ≫
      (Scheme.Modules.pullbackCongr hp.symm).hom.app
        (omega pX q) ≫
      (Scheme.Modules.pullbackComp e.hom prT).inv.app
        (omega pX q) ≫
      (Scheme.Modules.pullback e.hom).map
        (omegaBaseChangeHom pX T q) ≫
      omegaPullback psT psST e.hom
        hs q := by
  let pR := prST ≫ (prS ≫ pX)
  have hRS : pR = (prST ≫ psS) ≫ fRS := by
    dsimp only [pR]
    rw [Category.assoc, pullback.condition]
  have hRT : pR = psST ≫ fRT := by
    rw [hRS, pullback.condition, Category.assoc, baseChangeSpec_comp S T]
  have hr : e.hom ≫ (prT ≫ pX) = pR := by
    rw [← Category.assoc, hp, Category.assoc]
  have hl := omegaCoefficientChange_comp pX psS psST prS prST
    pullback.condition pullback.condition q
  change (Scheme.Modules.pullback prST).map (omegaBaseChangeHom pX S q) ≫
    omegaBaseChangeHom psS T q = _ at hl
  have ht := omegaRestrictBase_pullback_comp_congr pX (prT ≫ pX) psT pR psST
    prT e.hom (prST ≫ prS) hp rfl hr hs pullback.condition hRT q
  change (Scheme.Modules.pullbackCongr hp.symm).hom.app (omega pX q) ≫
    (Scheme.Modules.pullbackComp e.hom prT).inv.app (omega pX q) ≫
    (Scheme.Modules.pullback e.hom).map (omegaBaseChangeHom pX T q) ≫
    omegaPullback psT psST e.hom hs q = _ at ht
  calc
    _ = (Scheme.Modules.pullbackComp prST prS).hom.app (omega pX q) ≫
        omegaPullback pX pR (prST ≫ prS) (by simp only [Category.assoc]; rfl) q ≫
          omegaRestrictBase pR psST hRT q := hl
    _ = _ := by rw [← ht]


theorem omegaBaseChangeHom_comp (q : Nat) :
    (Scheme.Modules.pullback prST).map (omegaBaseChangeHom pX S q) ≫
      omegaBaseChangeHom psS T q =
    (Scheme.Modules.pullbackComp prST prS).hom.app (omega pX q) ≫
      (Scheme.Modules.pullbackCongr (omegaBaseChangeCompSpecIso_fst S T pX).symm).hom.app
        (omega pX q) ≫
      (Scheme.Modules.pullbackComp (omegaBaseChangeCompSpecIso S T pX).hom prT).inv.app
        (omega pX q) ≫
      (Scheme.Modules.pullback (omegaBaseChangeCompSpecIso S T pX).hom).map
        (omegaBaseChangeHom pX T q) ≫
      omegaPullback psT psST (omegaBaseChangeCompSpecIso S T pX).hom
        (omegaBaseChangeCompSpecIso_snd S T pX) q :=
  omegaBaseChangeHom_comp_of_projections S T pX (omegaBaseChangeCompSpecIso S T pX)
    (omegaBaseChangeCompSpecIso_fst S T pX) (omegaBaseChangeCompSpecIso_snd S T pX) q
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency true
variable {R : Type} [CommRing R] {X : Scheme} (pX : X ⟶ Spec (CommRingCat.of R))
private theorem baseChangeSpec_self :
    Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (CommRingCat.of R)) := by
  change Spec.map (𝟙 (CommRingCat.of R)) = 𝟙 _
  exact Spec.map_id _

private theorem omegaPullback_restrictBase_self {Y : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R))
    (pR pS : Y ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ X) (hg : g ≫ pX = pR)
    (h : pR = pS) (q : Nat) :
    omegaPullback pX pR g hg q ≫ omegaRestrictBase pR pS
      (by rw [baseChangeSpec_self, Category.comp_id]; exact h) q =
      omegaPullback pX pS g (hg.trans h) q := by
  subst pS
  rw [omegaRestrictBase_id, Category.comp_id]

def omegaBaseChangeSelfSpecIso :
    pullback pX (Spec.map (CommRingCat.ofHom (algebraMap R R))) ≅ X := by
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
    rw [baseChangeSpec_self]
    infer_instance
  exact asIso (pullback.fst pX _)

theorem omegaBaseChangeSelfSpecIso_fst :
    (omegaBaseChangeSelfSpecIso pX).hom =
      pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R R))) := rfl

theorem omegaBaseChangeHom_self (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R R))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    omegaBaseChangeHom pX R q = omegaPullback pX ps pr
      (by
        have hid : f = 𝟙 _ := by
          change Spec.map (𝟙 (CommRingCat.of R)) = 𝟙 _
          exact Spec.map_id _
        simpa only [hid, Category.comp_id] using (pullback.condition (f := pX) (g := f))) q :=
by
  dsimp only
  unfold omegaBaseChangeHom
  exact omegaPullback_restrictBase_self pX _ _ _ rfl (by
    simpa only [baseChangeSpec_self, Category.comp_id] using
      (pullback.condition (f := pX)
        (g := Spec.map (CommRingCat.ofHom (algebraMap R R))))) q

theorem omegaBaseChangeSelfSpecIso_inv_snd :
    (omegaBaseChangeSelfSpecIso pX).inv ≫
      pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R R))) = pX :=
by
  have hpr : pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R R))) ≫ pX =
      pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
    simpa only [baseChangeSpec_self, Category.comp_id] using
      (pullback.condition (f := pX)
        (g := Spec.map (CommRingCat.ofHom (algebraMap R R))))
  rw [← hpr, ← Category.assoc]
  change ((omegaBaseChangeSelfSpecIso pX).inv ≫ (omegaBaseChangeSelfSpecIso pX).hom) ≫
    pX = pX
  rw [Iso.inv_hom_id, Category.id_comp]
theorem omegaBaseChangeHom_self_unit (q : Nat) :
    let e := omegaBaseChangeSelfSpecIso pX
    let pr := pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R R)))
    let ps := pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R R)))
    (Scheme.Modules.pullback e.inv).map (omegaBaseChangeHom pX R q) ≫
      omegaPullback ps pX e.inv (omegaBaseChangeSelfSpecIso_inv_snd pX) q =
    (Scheme.Modules.pullbackComp e.inv pr).hom.app (omega pX q) ≫
      (Scheme.Modules.pullbackCongr e.inv_hom_id).hom.app (omega pX q) ≫
      (Scheme.Modules.pullbackId X).hom.app (omega pX q) :=
by
  dsimp only
  let e := omegaBaseChangeSelfSpecIso pX
  let pr := pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R R)))
  let ps := pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R R)))
  have hpr : pr ≫ pX = ps := by
    simpa only [baseChangeSpec_self, Category.comp_id] using
      (pullback.condition (f := pX)
        (g := Spec.map (CommRingCat.ofHom (algebraMap R R))))
  have hc := omegaPullback_comp pX ps pX e.inv pr
    (omegaBaseChangeSelfSpecIso_inv_snd pX) hpr q
  rw [omegaBaseChangeHom_self]
  calc
    _ = (Scheme.Modules.pullbackComp e.inv pr).hom.app (omega pX q) ≫
        omegaPullback pX pX (e.inv ≫ pr) (by
          rw [Category.assoc, hpr, omegaBaseChangeSelfSpecIso_inv_snd]) q := by
      rw [hc]
      simp only [Iso.hom_inv_id_app_assoc]
      rfl
    _ = _ := by
      rw [omegaPullback_congr pX pX (show e.inv ≫ pr = 𝟙 X from e.inv_hom_id)
        (by rw [Category.assoc, hpr, omegaBaseChangeSelfSpecIso_inv_snd]) (by simp) q,
        omegaPullback_id]
      rfl

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X : Scheme} (pX : X ⟶ Spec (CommRingCat.of R))
variable [IsDomain R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
def omegaFractionFieldBaseChange (q : Nat) :
    (Scheme.Modules.pullback (pullback.fst pX
      (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj (omega pX q) ≅
        omega (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R K)))) q := by
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  exact omegaFlatBaseChange pX K q
end Projective.GeometricCohomology

open Projective.DifferentialForms
set_option backward.isDefEq.respectTransparency false
namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X Y : Scheme}
local instance (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

private theorem chartWedge_restrict_wedge (pX : X ⟶ Spec (CommRingCat.of R))
    (j : Y ⟶ X) [IsOpenImmersion j] (q r : Nat) (U : Y.Opens)
    (x : (omega pX q).val.obj (op (j ''ᵁ U)))
    (y : (omega pX r).val.obj (op (j ''ᵁ U))) :
    (omegaRestrictIso pX j (q+r)).hom.val.app (op U)
        (sheafExteriorWedgeBilinear (cotangentSheaf pX) q r (op (j ''ᵁ U)) x y) =
      sheafExteriorWedgeBilinear (cotangentSheaf (j ≫ pX)) q r (op U)
        ((omegaRestrictIso pX j q).hom.val.app (op U) x)
        ((omegaRestrictIso pX j r).hom.val.app (op U) y) := by
  have hh := congrArg (fun f => f.val.app (op U)
    (((sheafTensor (omega pX q) (omega pX r)).restrictAppIso j U).inv
      (sheafTensorSection _ _ (op (j ''ᵁ U)) x y)))
    (omegaRestrictIso_wedge pX j q r)
  change (omegaRestrictIso pX j (q+r)).hom.val.app (op U)
      ((omegaWedge pX q r).val.app (op (j ''ᵁ U))
        (sheafTensorSection _ _ (op (j ''ᵁ U)) x y)) =
    (omegaWedge (j ≫ pX) q r).val.app (op U)
      ((sheafTensorMap (omegaRestrictIso pX j q).hom
        (omegaRestrictIso pX j r).hom).val.app (op U)
        ((sheafTensorRestrictIso j (omega pX q) (omega pX r)).hom.val.app (op U)
          (((sheafTensor (omega pX q) (omega pX r)).restrictAppIso j U).inv
            (sheafTensorSection _ _ (op (j ''ᵁ U)) x y)))) at hh
  rw [sheafTensorRestrictIso_hom_section, sheafTensorMap_section] at hh
  change (omegaRestrictIso pX j (q+r)).hom.val.app (op U)
    ((sheafExteriorWedge (cotangentSheaf pX) q r).val.app (op (j ''ᵁ U))
      (sheafTensorSection _ _ (op (j ''ᵁ U)) x y)) =
    (sheafExteriorWedge (cotangentSheaf (j ≫ pX)) q r).val.app (op U)
      (sheafTensorSection _ _ (op U)
        ((omegaRestrictIso pX j q).hom.val.app (op U) x)
        ((omegaRestrictIso pX j r).hom.val.app (op U) y)) at hh
  exact (congrArg ((omegaRestrictIso pX j (q+r)).hom.val.app (op U))
    (sheafExteriorWedge_tmul (cotangentSheaf pX) q r (op (j ''ᵁ U)) x y)).symm.trans
    (hh.trans (sheafExteriorWedge_tmul (cotangentSheaf (j ≫ pX)) q r (op U)
      ((omegaRestrictIso pX j q).hom.val.app (op U) x)
      ((omegaRestrictIso pX j r).hom.val.app (op U) y)))

private theorem chartWedge_open_wedge (pX : X ⟶ Spec (CommRingCat.of R))
    (j : Y ⟶ X) [IsOpenImmersion j] (q r : Nat)
    (x : SecR pX (omega pX q) j.opensRange)
    (y : SecR pX (omega pX r) j.opensRange) :
    omegaOpenSections pX j (q+r)
        (sheafExteriorWedgeBilinear (cotangentSheaf pX) q r (op j.opensRange) x y) =
      sheafExteriorWedgeBilinear (cotangentSheaf (j ≫ pX)) q r (op ⊤)
        (omegaOpenSections pX j q x) (omegaOpenSections pX j r y) := by
  change (omegaRestrictIso pX j (q+r)).hom.val.app (op ⊤)
    ((omega pX (q+r)).val.map (eqToHom j.image_top_eq_opensRange).op
      (sheafExteriorWedgeBilinear (cotangentSheaf pX) q r (op j.opensRange) x y)) = _
  erw [sheafExteriorWedge_restrict, chartWedge_restrict_wedge]
  rfl

private theorem chartWedge_openOver_wedge (pX : X ⟶ Spec (CommRingCat.of R))
    (j : Y ⟶ X) [IsOpenImmersion j] (pY : Y ⟶ Spec (CommRingCat.of R))
    (h : j ≫ pX = pY) (q r : Nat)
    (x : SecR pX (omega pX q) j.opensRange)
    (y : SecR pX (omega pX r) j.opensRange) :
    omegaOpenSectionsOver pX j pY h (q+r)
        (sheafExteriorWedgeBilinear (cotangentSheaf pX) q r (op j.opensRange) x y) =
      sheafExteriorWedgeBilinear (cotangentSheaf pY) q r (op ⊤)
        (omegaOpenSectionsOver pX j pY h q x)
        (omegaOpenSectionsOver pX j pY h r y) := by
  subst pY
  exact chartWedge_open_wedge pX j q r x y
variable {A : Type} [CommRing A] [Algebra R A]
private theorem chartWedge_composed_wedge (pX : X ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (h : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q r : Nat) (x : SecR pX (omega pX q) j.opensRange)
    (y : SecR pX (omega pX r) j.opensRange) :
    omega_affine_sections R A (q + r)
      (omegaOpenSectionsOver pX j (Spec.map (CommRingCat.ofHom (algebraMap R A))) h (q + r)
        (sheafExteriorWedgeBilinear (cotangentSheaf pX) q r (op j.opensRange) x y)) =
    GradedMonoid.GMul.mul (A := fun n => Forms R A n)
      (omega_affine_sections R A q
        (omegaOpenSectionsOver pX j (Spec.map (CommRingCat.ofHom (algebraMap R A))) h q x))
      (omega_affine_sections R A r
        (omegaOpenSectionsOver pX j (Spec.map (CommRingCat.ofHom (algebraMap R A))) h r y)) := by
  have result :=
    (congrArg (omega_affine_sections R A (q+r))
      (chartWedge_openOver_wedge pX j
        (Spec.map (CommRingCat.ofHom (algebraMap R A))) h q r x y)).trans
      (omega_affine_sections_wedge R A q r
        (omegaOpenSectionsOver pX j (Spec.map (CommRingCat.ofHom (algebraMap R A))) h q x)
        (omegaOpenSectionsOver pX j (Spec.map (CommRingCat.ofHom (algebraMap R A))) h r y))
  exact result

set_option backward.isDefEq.respectTransparency true in
private theorem chartWedge_chart_def (pX : X ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (h : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))) (q : Nat) :
    omegaChartSections (R := R) (A := A) pX j h q =
      (omegaOpenSectionsOver (R := R) (X := X) (Y := Spec (CommRingCat.of A))
        pX j (Spec.map (CommRingCat.ofHom (algebraMap R A))) h q).trans
          (omega_affine_sections R A q) := rfl
set_option backward.isDefEq.respectTransparency true in
private theorem chartWedge_chart_function (pX : X ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (h : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))) (q : Nat) :
    ⇑(omegaChartSections pX j h q) =
      ⇑(omegaOpenSectionsOver pX j (Spec.map (CommRingCat.ofHom (algebraMap R A))) h q ≪≫ₗ
        omega_affine_sections R A q) :=
  congrArg DFunLike.coe (chartWedge_chart_def pX j h q)

private theorem chartWedge_trans_apply {V W Z : Type}
    [AddCommMonoid V] [AddCommMonoid W] [AddCommMonoid Z]
    [Module R V] [Module R W] [Module R Z]
    (e : V ≃ₗ[R] W) (f : W ≃ₗ[R] Z) (x : V) :
    (e.trans f) x = f (e x) := rfl

set_option backward.isDefEq.respectTransparency true in
private theorem chartWedge_chart_apply (pX : X ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (h : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q : Nat) (x : SecR pX (omega pX q) j.opensRange) :
    (omegaChartSections pX j h q) x =
      (omega_affine_sections R A q) ((omegaOpenSectionsOver pX j (Spec.map (CommRingCat.ofHom
        (algebraMap R A))) h q) x) :=
  (congrFun (chartWedge_chart_function pX j h q) x).trans
    (chartWedge_trans_apply
      (omegaOpenSectionsOver pX j (Spec.map (CommRingCat.ofHom (algebraMap R A))) h q)
      (omega_affine_sections R A q) x)
set_option backward.isDefEq.respectTransparency false in
private theorem chartWedge_first_step (pX : X ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (h : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q r : Nat) (x : SecR pX (omega pX q) j.opensRange)
    (y : SecR pX (omega pX r) j.opensRange) :
    omegaChartSections pX j h (q + r)
      (sheafExteriorWedgeBilinear (cotangentSheaf pX) q r (op j.opensRange) x y) =
    omega_affine_sections R A (q + r)
      (omegaOpenSectionsOver pX j (Spec.map (CommRingCat.ofHom (algebraMap R A))) h (q + r)
        (sheafExteriorWedgeBilinear (cotangentSheaf pX) q r (op j.opensRange) x y)) :=
  chartWedge_chart_apply pX j h (q+r)
    (sheafExteriorWedgeBilinear (cotangentSheaf pX) q r (op j.opensRange) x y)

set_option backward.isDefEq.respectTransparency true in
private theorem chartWedge_last_step (pX : X ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (h : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q r : Nat) (x : SecR pX (omega pX q) j.opensRange)
    (y : SecR pX (omega pX r) j.opensRange) :
    GradedMonoid.GMul.mul (A := fun n => Forms R A n)
        (omega_affine_sections R A q
          (omegaOpenSectionsOver pX j (Spec.map (CommRingCat.ofHom (algebraMap R A))) h q x))
        (omega_affine_sections R A r
          (omegaOpenSectionsOver pX j (Spec.map (CommRingCat.ofHom (algebraMap R A))) h r y)) =
      GradedMonoid.GMul.mul (A := fun n => Forms R A n)
        (omegaChartSections pX j h q x) (omegaChartSections pX j h r y) := by
  have result :=
    congrArg₂ (GradedMonoid.GMul.mul (A := fun n => Forms R A n) (i := q) (j := r))
      (chartWedge_chart_apply pX j h q x).symm (chartWedge_chart_apply pX j h r y).symm
  exact result
private theorem chartWedge_chart_wedge_proof (pX : X ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (h : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q r : Nat) (x : SecR pX (omega pX q) j.opensRange)
    (y : SecR pX (omega pX r) j.opensRange) :
    omegaChartSections pX j h (q + r)
      (sheafExteriorWedgeBilinear (cotangentSheaf pX) q r (op j.opensRange) x y) =
    GradedMonoid.GMul.mul (A := fun n => Forms R A n)
      (omegaChartSections pX j h q x) (omegaChartSections pX j h r y) :=
  (chartWedge_first_step pX j h q r x y).trans
    ((chartWedge_composed_wedge pX j h q r x y).trans (chartWedge_last_step pX j h q r x y))
private theorem chartWedge_apply_symm {V W : Type} [AddCommMonoid V] [AddCommMonoid W]
    [Module R V] [Module R W] (e : V ≃ₗ[R] W) (x : W) : e (e.symm x) = x :=
  e.apply_symm_apply x

private theorem chartWedge_cancel {V W : Type} [AddCommMonoid V] [AddCommMonoid W]
    [Module R V] [Module R W] (e : V ≃ₗ[R] W) {x y : V} (h : e x = e y) : x = y :=
  e.injective h

private theorem chartWedge_chart_symm_wedge_proof (pX : X ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (h : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q r : Nat) (u : Forms R A q) (v : Forms R A r) :
    (omegaChartSections pX j h (q + r)).symm
      (GradedMonoid.GMul.mul (A := fun n => Forms R A n) u v) =
    sheafExteriorWedgeBilinear (cotangentSheaf pX) q r (op j.opensRange)
      ((omegaChartSections pX j h q).symm u) ((omegaChartSections pX j h r).symm v) :=
  chartWedge_cancel (omegaChartSections pX j h (q+r))
    ((chartWedge_apply_symm (omegaChartSections pX j h (q+r))
      (GradedMonoid.GMul.mul (A := fun n => Forms R A n) u v)).trans
      ((chartWedge_chart_wedge_proof pX j h q r
        ((omegaChartSections pX j h q).symm u) ((omegaChartSections pX j h r).symm v)).trans
        (congrArg₂ (GradedMonoid.GMul.mul (A := fun n => Forms R A n) (i := q) (j := r))
          (chartWedge_apply_symm (omegaChartSections pX j h q) u)
          (chartWedge_apply_symm (omegaChartSections pX j h r) v))).symm)
theorem omegaChartSections_wedge (pX : X ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (h : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q r : Nat) (x : SecR pX (omega pX q) j.opensRange)
    (y : SecR pX (omega pX r) j.opensRange) :
    omegaChartSections pX j h (q + r)
        (sheafExteriorWedgeBilinear (cotangentSheaf pX) q r (op j.opensRange) x y) =
      GradedMonoid.GMul.mul (A := fun n => Forms R A n)
        (omegaChartSections pX j h q x) (omegaChartSections pX j h r y) :=
  chartWedge_chart_wedge_proof pX j h q r x y
theorem omegaChartSections_symm_wedge (pX : X ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (h : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q r : Nat) (u : Forms R A q) (v : Forms R A r) :
    (omegaChartSections pX j h (q+r)).symm
        (GradedMonoid.GMul.mul (A := fun n => Forms R A n) u v) =
      sheafExteriorWedgeBilinear (cotangentSheaf pX) q r (op j.opensRange)
        ((omegaChartSections pX j h q).symm u) ((omegaChartSections pX j h r).symm v) :=
  chartWedge_chart_symm_wedge_proof pX j h q r u v

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X : Scheme}
variable (pX : X ⟶ Spec (CommRingCat.of R)) (S : Type) [CommRing S] [Algebra R S]
theorem omegaBaseChangeHom_eq_exterior (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    omegaBaseChangeHom pX S q =
      sheafExteriorPullbackHom pr (cotangentSheaf pX) q ≫
        sheafExteriorMap (cotangentPullback pX (pr ≫ pX) pr rfl ≫
          cotangentRestrictBase (pr ≫ pX) ps pullback.condition) q :=
by
  dsimp only [omegaBaseChangeHom]
  rw [omegaPullback_eq_exteriorPullback]
  change _ ≫ sheafExteriorMap _ q ≫ sheafExteriorMap _ q = _
  rw [← sheafExteriorMap_comp]
  rfl

end Projective.GeometricCohomology

set_option backward.isDefEq.respectTransparency true
namespace Projective.GeometricCohomology
variable {R : Type} (S T : Type) [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  [Module.Flat R S] [Module.Flat S T] {X : Scheme}
variable (pX : X ⟶ Spec (CommRingCat.of R))
local notation "fRS" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "fST" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "fRT" => Spec.map (CommRingCat.ofHom (algebraMap R T))
local notation "prS" => pullback.fst pX fRS
local notation "psS" => pullback.snd pX fRS
local notation "prST" => pullback.fst psS fST
local notation "psST" => pullback.snd psS fST
local notation "prT" => pullback.fst pX fRT
local notation "psT" => pullback.snd pX fRT
theorem omegaFlatBaseChange_inv_comp (q : Nat) :
    letI : Module.Flat R T := Module.Flat.trans R S T
    let e := omegaBaseChangeCompSpecIso S T pX
    omegaPullback psT psST e.hom (omegaBaseChangeCompSpecIso_snd S T pX) q ≫
      (omegaFlatBaseChange psS T q).inv ≫
      (Scheme.Modules.pullback prST).map (omegaFlatBaseChange pX S q).inv =
    (Scheme.Modules.pullback e.hom).map (omegaFlatBaseChange pX T q).inv ≫
      (Scheme.Modules.pullbackComp e.hom prT).hom.app (omega pX q) ≫
      (Scheme.Modules.pullbackCongr (omegaBaseChangeCompSpecIso_fst S T pX).symm).inv.app
        (omega pX q) ≫
      (Scheme.Modules.pullbackComp prST prS).inv.app (omega pX q) :=
by
  let : Module.Flat R T := Module.Flat.trans R S T
  let e := omegaBaseChangeCompSpecIso S T pX
  let U := (Scheme.Modules.pullbackComp prST prS).hom.app (omega pX q) ≫
    (Scheme.Modules.pullbackCongr (omegaBaseChangeCompSpecIso_fst S T pX).symm).hom.app
      (omega pX q) ≫
    (Scheme.Modules.pullbackComp e.hom prT).inv.app (omega pX q) ≫
    (Scheme.Modules.pullback e.hom).map (omegaFlatBaseChange pX T q).hom
  have : IsIso U := by dsimp only [U, e]; infer_instance
  apply (cancel_epi U).mp
  have h := omegaBaseChangeHom_comp S T pX q
  change (Scheme.Modules.pullback prST).map (omegaFlatBaseChange pX S q).hom ≫
    (omegaFlatBaseChange psS T q).hom = U ≫
      omegaPullback psT psST e.hom (omegaBaseChangeCompSpecIso_snd S T pX) q at h
  calc
    _ = ((Scheme.Modules.pullback prST).map (omegaFlatBaseChange pX S q).hom ≫
        (omegaFlatBaseChange psS T q).hom) ≫ (omegaFlatBaseChange psS T q).inv ≫
          (Scheme.Modules.pullback prST).map (omegaFlatBaseChange pX S q).inv := by
      rw [h]; simp only [Category.assoc, e]
    _ = 𝟙 _ := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp,
        Iso.hom_inv_id]
      exact (Scheme.Modules.pullback prST).map_id _
    _ = _ := by
      dsimp only [U, e]
      simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc,
        Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc]
      rfl
end Projective.GeometricCohomology

set_option backward.isDefEq.respectTransparency true
namespace Projective.GeometricCohomology
open Projective.DifferentialForms
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable (R S T A B C : Type*) [CommRing R] [CommRing S] [CommRing T]
  [CommRing A] [CommRing B] [CommRing C]
  [Algebra R S] [Algebra S T] [Algebra R T]
  [Algebra R A] [Algebra R B] [Algebra R C]
  [Algebra S B] [Algebra S C] [Algebra T C]
  [Algebra A B] [Algebra B C] [Algebra A C]
  [IsScalarTower R A B] [IsScalarTower R S B]
  [IsScalarTower S B C] [IsScalarTower S T C]
  [IsScalarTower R A C] [IsScalarTower R T C] [IsScalarTower A B C]
  [Algebra.IsPushout R S A B] [Algebra.IsPushout S T B C]
include S B in
private theorem formsCompositePushout [IsScalarTower R S T] : Algebra.IsPushout R T A C := by
  let : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq (fun r => by
    rw [IsScalarTower.algebraMap_apply R A B,
      ← IsScalarTower.algebraMap_apply A B C, ← IsScalarTower.algebraMap_apply R A C])
  exact (Algebra.IsPushout.comp_iff R S A B (T := T) (T' := C)).mpr inferInstance

theorem relativeFormsBaseChangeEquiv_comp [IsScalarTower R S T]
    (q : Nat) (c : C) (b : B) (w : Forms R A q) :
    letI : Algebra.IsPushout R T A C := formsCompositePushout R S T A B C
    relativeFormsBaseChangeEquiv S T B C q
      (c ⊗ₜ[B] relativeFormsBaseChangeEquiv R S A B q (b ⊗ₜ[A] w)) =
    relativeFormsBaseChangeEquiv R T A C q
      ((c * algebraMap B C b) ⊗ₜ[A] w) :=
by
  let : Algebra.IsPushout R T A C := formsCompositePushout R S T A B C
  have hw : w ∈ Submodule.span A (Set.range (fun t : Fin q → A =>
      exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i)))) := by
    rw [span_exactWedges R A]; trivial
  have h : ∀ (a : A) (c : C) (b : B),
      relativeFormsBaseChangeEquiv S T B C q
        (c ⊗ₜ[B] relativeFormsBaseChangeEquiv R S A B q (b ⊗ₜ[A] (a • w))) =
      relativeFormsBaseChangeEquiv R T A C q
        ((c * algebraMap B C b) ⊗ₜ[A] (a • w)) := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨t, rfl⟩ := hw
      intro a c b
      rw [relativeFormsBaseChangeEquiv_tmul, relativeFormsBaseChangeEquiv_tmul,
        relativeFormsBaseChangeEquiv_tmul]
      simp only [map_mul, ← IsScalarTower.algebraMap_apply A B C, mul_assoc]
    | zero => intro a c b; simp only [smul_zero, TensorProduct.tmul_zero, map_zero]
    | add x y _ _ hx hy =>
      intro a c b
      simp only [smul_add, TensorProduct.tmul_add, map_add, hx, hy]
    | smul d x _ hx => intro a c b; simpa only [smul_smul] using hx (a * d) c b
  simpa only [one_smul] using h 1 c b

theorem relativeFormsBaseChangeEquiv_comp_iso [IsScalarTower R S T] (q : Nat) :
    letI : Algebra.IsPushout R T A C := formsCompositePushout R S T A B C
    ((relativeFormsBaseChangeEquiv R S A B q).baseChange B C _ _).trans
      (relativeFormsBaseChangeEquiv S T B C q) =
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C (Forms R A q)).trans
      (relativeFormsBaseChangeEquiv R T A C q) :=
by
  let : Algebra.IsPushout R T A C := formsCompositePushout R S T A B C
  apply LinearEquiv.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul c v =>
    induction v using TensorProduct.inductionOn with
    | add x y hx hy =>
      simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) hx hy
    | tmul b w =>
      simpa only [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def,
        mul_comm] using relativeFormsBaseChangeEquiv_comp R S T A B C q c b w
end Projective.GeometricCohomology

set_option backward.isDefEq.respectTransparency false
namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X : Scheme} (pX : X ⟶ Spec (CommRingCat.of R))
theorem omegaFlatBaseChange_inv_self_unit (q : Nat) :
    let e := omegaBaseChangeSelfSpecIso pX
    let pr := pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R R)))
    let ps := pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R R)))
    omegaPullback ps pX e.inv (omegaBaseChangeSelfSpecIso_inv_snd pX) q ≫
      (Scheme.Modules.pullbackId X).inv.app (omega pX q) ≫
      (Scheme.Modules.pullbackCongr e.inv_hom_id).inv.app (omega pX q) ≫
      (Scheme.Modules.pullbackComp e.inv pr).inv.app (omega pX q) =
    (Scheme.Modules.pullback e.inv).map (omegaFlatBaseChange pX R q).inv :=
by
  dsimp only
  let e := omegaBaseChangeSelfSpecIso pX
  let pr := pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R R)))
  let ps := pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R R)))
  apply (cancel_epi ((Scheme.Modules.pullback e.inv).map
    (omegaFlatBaseChange pX R q).hom)).mp
  have h := omegaBaseChangeHom_self_unit pX q
  dsimp only at h
  change (Scheme.Modules.pullback e.inv).map (omegaFlatBaseChange pX R q).hom ≫
    omegaPullback ps pX e.inv (omegaBaseChangeSelfSpecIso_inv_snd pX) q = _ at h
  simp only [← Category.assoc]
  rw [h]
  simp only [Category.assoc, Category.comp_id, Iso.hom_inv_id_app]
  change (Scheme.Modules.pullbackComp e.inv pr).hom.app (omega pX q) ≫
    𝟙 ((Scheme.Modules.pullback (e.inv ≫ pr)).obj (omega pX q)) ≫
    (Scheme.Modules.pullbackComp e.inv pr).inv.app (omega pX q) = _
  rw [Category.id_comp, Iso.hom_inv_id_app]
  dsimp only [e]
  rw [← Functor.map_comp, Iso.hom_inv_id]
  exact ((Scheme.Modules.pullback (omegaBaseChangeSelfSpecIso pX).inv).map_id _).symm
end Projective.GeometricCohomology


noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Projective.DifferentialForms Projective.GeometricCohomology
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency true
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

namespace Projective.GeometricCohomology
variable (R S T A B C : Type)
  [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  [Algebra R A] [Algebra R B] [Algebra R C]
  [Algebra S B] [Algebra S C] [Algebra T C]
  [Algebra A B] [Algebra A C] [Algebra B C]
  [IsScalarTower R A B] [IsScalarTower R S B]
  [IsScalarTower S B C] [IsScalarTower S T C]
  [IsScalarTower R A C] [IsScalarTower R T C]
  [IsScalarTower A B C]
  [Algebra.IsPushout R S A B] [Algebra.IsPushout S T B C]

local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))
local notation "k" => Spec.map (CommRingCat.ofHom (algebraMap B C))
local notation "j" => Spec.map (CommRingCat.ofHom (algebraMap A C))
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))

private theorem affineCoefficient_congr {R T : Type} [CommRing R] [CommRing T]
    [Algebra R T] {X Z : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (pZ : Z ⟶ Spec (CommRingCat.of T))
    (pR : Z ⟶ Spec (CommRingCat.of R)) (u v : Z ⟶ X) (e : u = v)
    (hu : u ≫ pX = pR)
    (hR : pR = pZ ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)))
    (hv : v ≫ pX = pZ ≫ Spec.map (CommRingCat.ofHom (algebraMap R T))) (q : Nat) :
    omegaPullback pX pR u hu q ≫ omegaRestrictBase pR pZ hR q =
      (Scheme.Modules.pullbackCongr e).hom.app (omega pX q) ≫
        omegaPullback pX (v ≫ pX) v rfl q ≫ omegaRestrictBase (v ≫ pX) pZ hv q := by
  subst v
  subst pR
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp]

private theorem omegaAffineBaseChangeIso_comp_expand (q : Nat) :
    (Scheme.Modules.pullback k).map (omegaAffineBaseChangeIso R S A B q).hom ≫
      (omegaAffineBaseChangeIso S T B C q).hom =
    (Scheme.Modules.pullbackComp k g).hom.app (omega pA q) ≫
      omegaPullback pA (k ≫ (g ≫ pA)) (k ≫ g) (Category.assoc _ _ _) q ≫
        omegaRestrictBase (k ≫ (g ≫ pA))
          (Spec.map (CommRingCat.ofHom (algebraMap T C)))
          (by rw [affineBase_compat R S A B, ← Category.assoc,
            affineBase_compat S T B C, Category.assoc, ← Spec.map_comp,
            ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]) q := by
  rw [omegaAffineBaseChangeIso_hom, omegaAffineBaseChangeIso_hom]
  exact omegaCoefficientChange_comp pA
    (Spec.map (CommRingCat.ofHom (algebraMap S B)))
    (Spec.map (CommRingCat.ofHom (algebraMap T C))) g k
    (affineBase_compat R S A B) (affineBase_compat S T B C) q

private theorem omegaAffineBaseChangeIso_comp_transport
    [Algebra.IsPushout R T A C] (q : Nat) :
    omegaPullback pA (k ≫ (g ≫ pA)) (k ≫ g) (Category.assoc _ _ _) q ≫
      omegaRestrictBase (k ≫ (g ≫ pA))
        (Spec.map (CommRingCat.ofHom (algebraMap T C)))
        (by rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← IsScalarTower.algebraMap_eq]; exact affineBase_compat R T A C) q =
    (Scheme.Modules.pullbackCongr (by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← IsScalarTower.algebraMap_eq] : k ≫ g = j)).hom.app (omega pA q) ≫
      (omegaAffineBaseChangeIso R T A C q).hom := by
  rw [omegaAffineBaseChangeIso_hom]
  exact affineCoefficient_congr pA
    (Spec.map (CommRingCat.ofHom (algebraMap T C))) (k ≫ (g ≫ pA)) (k ≫ g) j
    (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])
    (Category.assoc _ _ _)
    (by rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]; exact affineBase_compat R T A C)
    (affineBase_compat R T A C) q

theorem omegaAffineBaseChangeIso_comp (q : Nat) :
    letI : Algebra.IsPushout R T A C := formsCompositePushout R S T A B C
    (Scheme.Modules.pullback k).map (omegaAffineBaseChangeIso R S A B q).hom ≫
      (omegaAffineBaseChangeIso S T B C q).hom =
    (Scheme.Modules.pullbackComp k g).hom.app (omega pA q) ≫
      (Scheme.Modules.pullbackCongr (by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← IsScalarTower.algebraMap_eq] : k ≫ g = j)).hom.app (omega pA q) ≫
        (omegaAffineBaseChangeIso R T A C q).hom := by
  let : Algebra.IsPushout R T A C := formsCompositePushout R S T A B C
  rw [omegaAffineBaseChangeIso_comp_expand R S T A B C q]
  rw [omegaAffineBaseChangeIso_comp_transport (R := R) (T := T) (A := A) (B := B) (C := C) q]

theorem omegaAffineBaseChangeIso_inv_comp (q : Nat) :
    letI : Algebra.IsPushout R T A C := formsCompositePushout R S T A B C
    (omegaAffineBaseChangeIso S T B C q).inv ≫
      (Scheme.Modules.pullback k).map (omegaAffineBaseChangeIso R S A B q).inv =
    (omegaAffineBaseChangeIso R T A C q).inv ≫
      (Scheme.Modules.pullbackCongr (by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← IsScalarTower.algebraMap_eq] : k ≫ g = j)).inv.app (omega pA q) ≫
        (Scheme.Modules.pullbackComp k g).inv.app (omega pA q) := by
  let : Algebra.IsPushout R T A C := formsCompositePushout R S T A B C
  apply (cancel_mono ((Scheme.Modules.pullback k).map
    (omegaAffineBaseChangeIso R S A B q).hom ≫
      (omegaAffineBaseChangeIso S T B C q).hom)).mp
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rw [omegaAffineBaseChangeIso_comp R S T A B C q]
  simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp, Iso.inv_hom_id]

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable (R S T A B C : Type)
  [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  [Algebra R A] [Algebra R B] [Algebra R C]
  [Algebra S B] [Algebra S C] [Algebra T C]
  [Algebra A B] [Algebra A C] [Algebra B C]
  [IsScalarTower R A B] [IsScalarTower R S B]
  [IsScalarTower S B C] [IsScalarTower S T C]
  [IsScalarTower R A C] [IsScalarTower R T C]
  [IsScalarTower A B C]
  [Algebra.IsPushout R S A B] [Algebra.IsPushout S T B C]
theorem omegaAffineBaseChangeSpecIso_comp :
    letI : Algebra.IsPushout R T A C := formsCompositePushout R S T A B C
    let pA := Spec.map (CommRingCat.ofHom (algebraMap R A))
    let pB := Spec.map (CommRingCat.ofHom (algebraMap S B))
    let fRS := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let fST := Spec.map (CommRingCat.ofHom (algebraMap S T))
    let psS := pullback.snd pA fRS
    let eAB := omegaAffineBaseChangeSpecIso R S A B
    let eBC := omegaAffineBaseChangeSpecIso S T B C
    let eAC := omegaAffineBaseChangeSpecIso R T A C
    let u : pullback pB fST ⟶ pullback psS fST :=
      pullback.lift (pullback.fst pB fST ≫ eAB.hom) (pullback.snd pB fST)
        (by rw [Category.assoc, omegaAffineBaseChangeSpecIso_snd, pullback.condition])
    eBC.hom ≫ u ≫ (omegaBaseChangeCompSpecIso S T pA).hom = eAC.hom := by
  let : Algebra.IsPushout R T A C := formsCompositePushout R S T A B C
  dsimp only
  apply pullback.hom_ext
  · simp only [Category.assoc, omegaBaseChangeCompSpecIso_fst,
      pullback.lift_fst_assoc, omegaAffineBaseChangeSpecIso_fst]
    rw [← Category.assoc, omegaAffineBaseChangeSpecIso_fst,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  · simp only [Category.assoc, omegaBaseChangeCompSpecIso_snd,
      pullback.lift_snd, omegaAffineBaseChangeSpecIso_snd]
end Projective.GeometricCohomology

attribute [reassoc] Projective.GeometricCohomology.baseChange_adjoint_comp



noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency true
namespace Projective.GeometricCohomology
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X Y : Scheme}


private theorem scalarCartesian_adjoint_congr {X Y : Scheme}
    {f k : X ⟶ Y} (h : f = k) (M : Y.Modules) (N : X.Modules)
    (m : (Scheme.Modules.pullback f).obj M ⟶ N) :
    (Scheme.Modules.pullbackPushforwardAdjunction k).homEquiv _ _
        ((Scheme.Modules.pullbackCongr h.symm).hom.app M ≫ m) =
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ m ≫
        (Scheme.Modules.pushforwardCongr h).hom.app N := by
  subst k
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp]
  ext U x
  change _ = N.val.map (𝟙 _) _
  simp
  rfl

@[reassoc]
private theorem scalarCartesian_adjoint_congr_cancel {X Y : Scheme}
    {f k : X ⟶ Y} (h : f = k) (M : Y.Modules) (N : X.Modules)
    (m : (Scheme.Modules.pullback k).obj M ⟶ N) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        ((Scheme.Modules.pullbackCongr h).hom.app M ≫ m) ≫
      (Scheme.Modules.pushforwardCongr h).hom.app N =
    (Scheme.Modules.pullbackPushforwardAdjunction k).homEquiv _ _ m := by
  subst k
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp]
  ext U y
  change N.val.map (𝟙 _) _ = _
  simp
  rfl

theorem omegaBaseChangeScalar_factorization (pX : X ⟶ Spec (CommRingCat.of R))
    (S : Type) [CommRing S] [Algebra R S] (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    (baseLinear pX).map ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
        (omegaBaseChangeHom pX S q)) ≫
      (baseLinearPushforwardIso pX (pr ≫ pX) pr rfl (omega ps q)).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) pr.base).map
        (baseLinearRestrictScalarsIso (pr ≫ pX) ps pullback.condition (omega ps q)).hom =
    (baseLinear pX).map (omegaPushforward pX (pr ≫ pX) pr rfl q) ≫
      (baseLinearPushforwardIso pX (pr ≫ pX) pr rfl (omega (pr ≫ pX) q)).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) pr.base).map
        ((baseLinear (pr ≫ pX)).map (omegaRestrictBase (pr ≫ pX) ps pullback.condition q) ≫
          (baseLinearRestrictScalarsIso (pr ≫ pX) ps pullback.condition (omega ps q)).hom) := by
  dsimp only
  let pr := pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S)))
  let ps := pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R S)))
  have ha : (Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
      (omegaBaseChangeHom pX S q) =
    omegaPushforward pX (pr ≫ pX) pr rfl q ≫ (Scheme.Modules.pushforward pr).map
      (omegaRestrictBase (pr ≫ pX) ps pullback.condition q) := by
    unfold omegaBaseChangeHom
    rw [Adjunction.homEquiv_naturality_right]
    rw [show (Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
        (omegaPullback pX (pr ≫ pX) pr rfl q) =
      omegaPushforward pX (pr ≫ pX) pr rfl q from
        omegaPullback_adjoint pX (pr ≫ pX) pr rfl q]
  apply Sheaf.hom_ext
  ext U y
  exact congrArg (fun m => m.val.app U y) ha


theorem omegaRestrictBase_open (pR : X ⟶ Spec (CommRingCat.of R)) (pS : X ⟶ Spec (CommRingCat.of S))
    (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (j : Y ⟶ X) [IsOpenImmersion j] (q : Nat) :
    (Scheme.Modules.restrictFunctor j).map (omegaRestrictBase pR pS h q) ≫
      (omegaRestrictIso pS j q).hom =
    (omegaRestrictIso pR j q).hom ≫ omegaRestrictBase (j ≫ pR) (j ≫ pS)
      (by rw [Category.assoc, ← h]) q := by
  rw [omegaRestrictIso_hom, omegaRestrictIso_hom]
  rw [← Category.assoc, (Scheme.Modules.restrictFunctorIsoPullback j).hom.naturality]
  rw [Category.assoc, ← omegaRestrictBase_pullback pR pS (j ≫ pR) (j ≫ pS)
    j rfl rfl h (by rw [Category.assoc, ← h])]
  exact (Category.assoc _ _ _).symm

section
variable (S T : Type) [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (pX : X ⟶ Spec (CommRingCat.of R))
local notation "fRS" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "fST" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "fRT" => Spec.map (CommRingCat.ofHom (algebraMap R T))
local notation "prS" => pullback.fst pX fRS
local notation "psS" => pullback.snd pX fRS
local notation "prST" => pullback.fst psS fST
local notation "psST" => pullback.snd psS fST
local notation "prT" => pullback.fst pX fRT
local notation "psT" => pullback.snd pX fRT
local notation "e" => omegaBaseChangeCompSpecIso S T pX

private theorem scalarCartesian_forwardNormalized (q : Nat) :
    (Scheme.Modules.pullbackComp prST prS).inv.app (omega pX q) ≫
      (Scheme.Modules.pullback prST).map (omegaBaseChangeHom pX S q) ≫
        omegaBaseChangeHom psS T q =
      (Scheme.Modules.pullbackCongr (omegaBaseChangeCompSpecIso_fst S T pX).symm).hom.app
        (omega pX q) ≫
      (Scheme.Modules.pullbackComp (e).hom prT).inv.app (omega pX q) ≫
      (Scheme.Modules.pullback (e).hom).map (omegaBaseChangeHom pX T q) ≫
      omegaPullback psT psST (e).hom (omegaBaseChangeCompSpecIso_snd S T pX) q := by
  exact (Iso.inv_comp_eq ((Scheme.Modules.pullbackComp prST prS).app (omega pX q))).mpr
    (omegaBaseChangeHom_comp S T pX q)

theorem omegaBaseChangeAdjoint_comp (q : Nat) :
    (Scheme.Modules.pullbackPushforwardAdjunction prS).homEquiv _ _
        (omegaBaseChangeHom pX S q) ≫
      (Scheme.Modules.pushforward prS).map
        ((Scheme.Modules.pullbackPushforwardAdjunction prST).homEquiv _ _
          (omegaBaseChangeHom psS T q)) ≫
      (Scheme.Modules.pushforwardComp prST prS).hom.app (omega psST q) =
    (Scheme.Modules.pullbackPushforwardAdjunction prT).homEquiv _ _
        (omegaBaseChangeHom pX T q) ≫
      (Scheme.Modules.pushforward prT).map
        (omegaPushforward psT psST (e).hom (omegaBaseChangeCompSpecIso_snd S T pX) q) ≫
      (Scheme.Modules.pushforwardComp (e).hom prT).hom.app (omega psST q) ≫
      (Scheme.Modules.pushforwardCongr (omegaBaseChangeCompSpecIso_fst S T pX)).hom.app
        (omega psST q) := by
  rw [← baseChange_adjoint_comp prST prS]
  rw [scalarCartesian_forwardNormalized S T pX q]
  erw [scalarCartesian_adjoint_congr (omegaBaseChangeCompSpecIso_fst S T pX)
    (omega pX q) (omega psST q)
    ((Scheme.Modules.pullbackComp (e).hom prT).inv.app (omega pX q) ≫
      (Scheme.Modules.pullback (e).hom).map (omegaBaseChangeHom pX T q) ≫
      omegaPullback psT psST (e).hom (omegaBaseChangeCompSpecIso_snd S T pX) q)]
  rw [baseChange_adjoint_comp (e).hom prT]
  rw [show (Scheme.Modules.pullbackPushforwardAdjunction (e).hom).homEquiv _ _
      (omegaPullback psT psST (e).hom (omegaBaseChangeCompSpecIso_snd S T pX) q) =
        omegaPushforward psT psST (e).hom (omegaBaseChangeCompSpecIso_snd S T pX) q from
      omegaPullback_adjoint psT psST (e).hom (omegaBaseChangeCompSpecIso_snd S T pX) q]
  simp only [Category.assoc]
end

theorem omegaBaseChangeAdjoint_self (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) :
    letI : Algebra R R := Algebra.id R
    let f := Spec.map (CommRingCat.ofHom (algebraMap R R))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    let e := omegaBaseChangeSelfSpecIso pX
    (Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
        (omegaBaseChangeHom pX R q) ≫
      (Scheme.Modules.pushforward pr).map
        (omegaPushforward ps pX e.inv (omegaBaseChangeSelfSpecIso_inv_snd pX) q) ≫
      (Scheme.Modules.pushforwardComp e.inv pr).hom.app (omega pX q) ≫
      (Scheme.Modules.pushforwardCongr e.inv_hom_id).hom.app (omega pX q) ≫
      (Scheme.Modules.pushforwardId X).hom.app (omega pX q) = 𝟙 _ := by
  dsimp only
  let pr := pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R R)))
  let ps := pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R R)))
  let e := omegaBaseChangeSelfSpecIso pX
  rw [show omegaPushforward ps pX e.inv (omegaBaseChangeSelfSpecIso_inv_snd pX) q =
      (Scheme.Modules.pullbackPushforwardAdjunction e.inv).homEquiv _ _
        (omegaPullback ps pX e.inv (omegaBaseChangeSelfSpecIso_inv_snd pX) q) from
      (omegaPullback_adjoint ps pX e.inv (omegaBaseChangeSelfSpecIso_inv_snd pX) q).symm,
    ← baseChange_adjoint_comp_assoc e.inv pr]
  have hf := congrArg (fun m => (Scheme.Modules.pullbackComp e.inv pr).inv.app
    (omega pX q) ≫ m) (omegaBaseChangeHom_self_unit pX q)
  dsimp only [e, pr] at hf
  simp only [Iso.inv_hom_id_app_assoc] at hf
  rw [hf]
  change (Scheme.Modules.pullbackPushforwardAdjunction (e.inv ≫ e.hom)).homEquiv _ _
      ((Scheme.Modules.pullbackCongr e.inv_hom_id).hom.app (omega pX q) ≫
        (Scheme.Modules.pullbackId X).hom.app (omega pX q)) ≫
      (Scheme.Modules.pushforwardCongr e.inv_hom_id).hom.app (omega pX q) ≫
      (Scheme.Modules.pushforwardId X).hom.app (omega pX q) = 𝟙 _
  erw [scalarCartesian_adjoint_congr_cancel_assoc e.inv_hom_id
    (omega pX q) (omega pX q) ((Scheme.Modules.pullbackId X).hom.app (omega pX q))]
  rw [← omegaPullback_id pX q]
  rw [show (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _
      (omegaPullback pX pX (𝟙 X) (by simp) q) =
      omegaPushforward pX pX (𝟙 X) (by simp) q from
        omegaPullback_adjoint pX pX (𝟙 X) (by simp) q]
  rw [omegaPushforward_id, Iso.inv_hom_id_app]
  rfl


end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X : Scheme}

def omegaBaseChangeScalarComponent (pX : X ⟶ Spec (CommRingCat.of R))
    (S : Type) [CommRing S] [Algebra R S] (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    (baseLinear pX).obj (omega pX q) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat R) pr.base).obj
        ((sheafCompose (Opens.grothendieckTopology (TopCat.of (pullback pX f : Scheme)))
          (ModuleCat.restrictScalars (algebraMap R S))).obj ((baseLinear ps).obj (omega ps q))) :=
  (baseLinear pX).map ((Scheme.Modules.pullbackPushforwardAdjunction _).homEquiv _ _
    (omegaBaseChangeHom pX S q)) ≫
      (baseLinearPushforwardIso pX _ _ rfl _).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) _).map
        (baseLinearRestrictScalarsIso _ _ pullback.condition _).hom

section
variable (S T : Type) [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
  [Algebra R T] [IsScalarTower R S T] (pX : X ⟶ Spec (CommRingCat.of R))
local notation "fRS" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "fST" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "fRT" => Spec.map (CommRingCat.ofHom (algebraMap R T))
local notation "prS" => pullback.fst pX fRS
local notation "psS" => pullback.snd pX fRS
local notation "prST" => pullback.fst psS fST
local notation "psST" => pullback.snd psS fST
local notation "prT" => pullback.fst pX fRT
local notation "psT" => pullback.snd pX fRT
local notation "e" => omegaBaseChangeCompSpecIso S T pX

theorem omegaBaseChangeScalar_comp (q : Nat) :
    omegaBaseChangeScalarComponent pX S q ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (prS).base).map
        ((sheafCompose (Opens.grothendieckTopology (TopCat.of (pullback pX fRS : Scheme)))
          (ModuleCat.restrictScalars (algebraMap R S))).map
            (omegaBaseChangeScalarComponent psS T q)) =
    (baseLinear pX).map
      ((Scheme.Modules.pullbackPushforwardAdjunction prT).homEquiv _ _
          (omegaBaseChangeHom pX T q) ≫
        (Scheme.Modules.pushforward prT).map
          (omegaPushforward psT psST (e).hom (omegaBaseChangeCompSpecIso_snd S T pX) q) ≫
        (Scheme.Modules.pushforwardComp (e).hom prT).hom.app (omega psST q) ≫
        (Scheme.Modules.pushforwardCongr (omegaBaseChangeCompSpecIso_fst S T pX)).hom.app
          (omega psST q)) ≫
      (baseLinearPushforwardIso pX ((prST ≫ prS) ≫ pX) (prST ≫ prS) rfl _).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (prST ≫ prS).base).map
        ((baseLinearRestrictScalarsIso ((prST ≫ prS) ≫ pX) psST (by
          rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
            Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            ← IsScalarTower.algebraMap_eq]) (omega psST q)).hom ≫
          (sheafCompose_map (Opens.grothendieckTopology (TopCat.of (pullback psS fST : Scheme)))
            (ModuleCat.restrictScalarsComp' (algebraMap R S) (algebraMap S T) (algebraMap R T)
              (IsScalarTower.algebraMap_eq R S T)).hom).app
                ((baseLinear psST).obj (omega psST q))) :=
by
  apply Sheaf.hom_ext
  ext U z
  exact congrArg (fun m => m.val.app U z) (omegaBaseChangeAdjoint_comp S T pX q)
end

theorem omegaBaseChangeScalar_self (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) :
    letI : Algebra R R := Algebra.id R
    let f := Spec.map (CommRingCat.ofHom (algebraMap R R))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    let e := omegaBaseChangeSelfSpecIso pX
    omegaBaseChangeScalarComponent pX R q ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) pr.base).map
        ((sheafCompose_map (Opens.grothendieckTopology (TopCat.of (pullback pX f : Scheme)))
          (ModuleCat.restrictScalarsId' (algebraMap R R) (by ext; simp)).hom).app
            ((baseLinear ps).obj (omega ps q))) ≫
      (baseLinearPushforwardIso pX ps pr (by
        have hf : f = 𝟙 (Spec (CommRingCat.of R)) := by
          change Spec.map (𝟙 (CommRingCat.of R)) = 𝟙 _
          exact Spec.map_id _
        simpa only [hf, Category.comp_id] using (pullback.condition (f := pX) (g := f)))
    (omega ps q)).inv ≫
      (baseLinear pX).map
        ((Scheme.Modules.pushforward pr).map
          (omegaPushforward ps pX e.inv (omegaBaseChangeSelfSpecIso_inv_snd pX) q) ≫
          (Scheme.Modules.pushforwardComp e.inv pr).hom.app (omega pX q) ≫
          (Scheme.Modules.pushforwardCongr e.inv_hom_id).hom.app (omega pX q) ≫
          (Scheme.Modules.pushforwardId X).hom.app (omega pX q)) = 𝟙 _ :=
by
  dsimp only
  apply Sheaf.hom_ext
  ext U z
  exact congrArg (fun m => m.val.app U z) (omegaBaseChangeAdjoint_self pX q)
end Projective.GeometricCohomology


namespace Projective.GeometricCohomology
section ScalarNatural
variable {R : Type} [CommRing R] {X Y : Scheme}
    (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
    (g : X ⟶ Y) (h : g ≫ pY = pX) (S : Type) [CommRing S] [Algebra R S]
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "prY" => pullback.fst pY f
local notation "prX" => pullback.fst pX f
local notation "psY" => pullback.snd pY f
local notation "psX" => pullback.snd pX f
local notation "gS" => pullback.lift (prX ≫ g) psX (Eq.trans (Category.assoc prX g pY)
    (Eq.trans (congrArg (fun k => prX ≫ k) h) pullback.condition))
local notation "hS" => pullback.lift_snd (prX ≫ g) psX (Eq.trans (Category.assoc prX g pY)
    (Eq.trans (congrArg (fun k => prX ≫ k) h) pullback.condition))
local notation "hp" => pullback.lift_fst (prX ≫ g) psX (Eq.trans (Category.assoc prX g pY)
    (Eq.trans (congrArg (fun k => prX ≫ k) h) pullback.condition))


private theorem scalarCartesian_naturalNormalized (q : Nat) :
    (Scheme.Modules.pullbackComp (gS) prY).inv.app (omega pY q) ≫
      (Scheme.Modules.pullback (gS)).map (omegaBaseChangeHom pY S q) ≫
        omegaPullback psY psX (gS) hS q =
      (Scheme.Modules.pullbackCongr hp).hom.app (omega pY q) ≫
      (Scheme.Modules.pullbackComp prX g).inv.app (omega pY q) ≫
      (Scheme.Modules.pullback prX).map (omegaPullback pY pX g h q) ≫
        omegaBaseChangeHom pX S q := by
  exact (Iso.inv_comp_eq ((Scheme.Modules.pullbackComp (gS) prY).app (omega pY q))).mpr
    (omegaBaseChangeHom_natural pY pX g h S q)

theorem omegaBaseChangeAdjoint_natural (q : Nat) :
    (Scheme.Modules.pullbackPushforwardAdjunction prY).homEquiv _ _
        (omegaBaseChangeHom pY S q) ≫
      (Scheme.Modules.pushforward prY).map (omegaPushforward psY psX (gS) hS q) ≫
      (Scheme.Modules.pushforwardComp (gS) prY).hom.app (omega psX q) ≫
      (Scheme.Modules.pushforwardCongr hp).hom.app (omega psX q) =
    omegaPushforward pY pX g h q ≫
      (Scheme.Modules.pushforward g).map
        ((Scheme.Modules.pullbackPushforwardAdjunction prX).homEquiv _ _
          (omegaBaseChangeHom pX S q)) ≫
      (Scheme.Modules.pushforwardComp prX g).hom.app (omega psX q) := by
  rw [show omegaPushforward psY psX (gS) hS q =
      (Scheme.Modules.pullbackPushforwardAdjunction (gS)).homEquiv _ _
        (omegaPullback psY psX (gS) hS q) from
      (omegaPullback_adjoint psY psX (gS) hS q).symm,
    ← baseChange_adjoint_comp_assoc (gS) prY]
  rw [scalarCartesian_naturalNormalized pY pX g h S q]
  erw [scalarCartesian_adjoint_congr_cancel hp (omega pY q) (omega psX q)
    ((Scheme.Modules.pullbackComp prX g).inv.app (omega pY q) ≫
      (Scheme.Modules.pullback prX).map (omegaPullback pY pX g h q) ≫
        omegaBaseChangeHom pX S q)]
  rw [baseChange_adjoint_comp prX g]
  rw [show (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (omegaPullback pY pX g h q) = omegaPushforward pY pX g h q from
      omegaPullback_adjoint pY pX g h q]

theorem omegaBaseChangeScalar_natural (q : Nat) :
    (baseLinear pY).map
      ((Scheme.Modules.pullbackPushforwardAdjunction prY).homEquiv _ _
          (omegaBaseChangeHom pY S q) ≫
        (Scheme.Modules.pushforward prY).map (omegaPushforward psY psX (gS) hS q) ≫
        (Scheme.Modules.pushforwardComp (gS) prY).hom.app (omega psX q) ≫
        (Scheme.Modules.pushforwardCongr hp).hom.app (omega psX q)) ≫
      (baseLinearPushforwardIso pY ((prX ≫ g) ≫ pY) (prX ≫ g) rfl (omega psX q)).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (prX ≫ g).base).map
        (baseLinearRestrictScalarsIso ((prX ≫ g) ≫ pY) psX (by
          rw [Category.assoc, h, pullback.condition]) (omega psX q)).hom =
    ((baseLinear pY).map (omegaPushforward pY pX g h q) ≫
      (baseLinearPushforwardIso pY pX g h (omega pX q)).hom) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g.base).map
        (omegaBaseChangeScalarComponent pX S q) := by
  apply Sheaf.hom_ext
  ext U z
  exact congrArg (fun m => m.val.app U z) (omegaBaseChangeAdjoint_natural pY pX g h S q)
end ScalarNatural

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X Y : Scheme}
theorem omegaPullback_open_transport (pY : Y ⟶ Spec (CommRingCat.of R))
    (pX : X ⟶ Spec (CommRingCat.of R))
    (j : X ⟶ Y) [IsOpenImmersion j] (h : j ≫ pY = pX) (q : Nat) :
    omegaPullback pY pX j h q =
      (Scheme.Modules.restrictFunctorIsoPullback j).inv.app (omega pY q) ≫
        (omegaRestrictIso pY j q).hom ≫ eqToHom (congrArg (fun p => omega p q) h) := by
  subst pX
  rw [omegaRestrictIso_hom]
  simp only [eqToHom_refl, Category.comp_id, Iso.inv_hom_id_app_assoc]

theorem omegaRestrictBase_open_inv (pR : X ⟶ Spec (CommRingCat.of R))
    (pS : X ⟶ Spec (CommRingCat.of S))
    (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (j : Y ⟶ X) [IsOpenImmersion j] (q : Nat) :
    omegaRestrictBase (j ≫ pR) (j ≫ pS) (by rw [Category.assoc, ← h]) q ≫
      (omegaRestrictIso pS j q).inv =
    (omegaRestrictIso pR j q).inv ≫ (Scheme.Modules.restrictFunctor j).map
      (omegaRestrictBase pR pS h q) := by
  apply (cancel_mono (omegaRestrictIso pS j q).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [omegaRestrictBase_open pR pS h j q, Iso.inv_hom_id_assoc]

theorem baseLinearRestrictScalarsIso_open (pR : X ⟶ Spec (CommRingCat.of R))
    (pS : X ⟶ Spec (CommRingCat.of S))
    (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (j : Y ⟶ X) [IsOpenImmersion j] (N : X.Modules) (U : Y.Opens)
    (z : SecR pR N (j ''ᵁ U)) :
    ((baseLinearRestrictScalarsIso (j ≫ pR) (j ≫ pS)
      (by rw [Category.assoc, ← h]) (N.restrict j)).hom.hom.app (op U))
        (baseLinearRestrictSections pR j N U z) =
    baseLinearRestrictSections pS j N U
      (((baseLinearRestrictScalarsIso pR pS h N).hom.hom.app (op (j ''ᵁ U))) z) := by rfl

theorem omegaScalarRestriction_open (pR : X ⟶ Spec (CommRingCat.of R))
    (pS : X ⟶ Spec (CommRingCat.of S))
    (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (j : Y ⟶ X) [IsOpenImmersion j] (q : Nat) (U : Y.Opens)
    (z : SecR pR (omega pR q) (j ''ᵁ U)) :
    (((baseLinear (j ≫ pR)).map
        (omegaRestrictBase (j ≫ pR) (j ≫ pS) (by rw [Category.assoc, ← h]) q) ≫
      (baseLinearRestrictScalarsIso (j ≫ pR) (j ≫ pS)
        (by rw [Category.assoc, ← h]) (omega (j ≫ pS) q)).hom).hom.app (op U))
      ((((baseLinear (j ≫ pR)).map (omegaRestrictIso pR j q).hom).hom.app (op U))
        (baseLinearRestrictSections pR j (omega pR q) U z)) =
    (((baseLinear (j ≫ pS)).map (omegaRestrictIso pS j q).hom).hom.app (op U))
      (baseLinearRestrictSections pS j (omega pS q) U
        ((((baseLinear pR).map (omegaRestrictBase pR pS h q) ≫
          (baseLinearRestrictScalarsIso pR pS h (omega pS q)).hom).hom.app
            (op (j ''ᵁ U))) z)) := by
  exact (congrArg (fun m => m.val.app (op U)
    (((omega pR q).restrictAppIso j U).inv z))
      (omegaRestrictBase_open pR pS h j q)).symm

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X Y : Scheme}
theorem omegaBaseChangeScalar_open
    (pX : X ⟶ Spec (CommRingCat.of R)) (j : Y ⟶ X) [IsOpenImmersion j]
    (S : Type) [CommRing S] [Algebra R S] (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let prX := pullback.fst pX f
    let prY := pullback.fst (j ≫ pX) f
    let psX := pullback.snd pX f
    let psY := pullback.snd (j ≫ pX) f
    let jS := pullback.lift (prY ≫ j) psY (by rw [Category.assoc]; exact pullback.condition)
    let sq : IsPullback jS prY prX j := by
      apply IsPullback.of_right (t := (IsPullback.of_hasPullback pX f).flip)
        (s := ?_) (pullback.lift_fst _ _ _)
      rw [pullback.lift_snd]
      exact (IsPullback.of_hasPullback (j ≫ pX) f).flip
    haveI : IsOpenImmersion jS := MorphismProperty.of_isPullback sq.flip inferInstance
    let hs : jS ≫ psX = psY := pullback.lift_snd _ _ _
    let hp : jS ≫ prX = prY ≫ j := pullback.lift_fst _ _ _
    (baseLinear pX).map
      ((Scheme.Modules.pullbackPushforwardAdjunction prX).homEquiv _ _
          (omegaBaseChangeHom pX S q) ≫
        (Scheme.Modules.pushforward prX).map
          ((Scheme.Modules.pullbackPushforwardAdjunction jS).homEquiv _ _
            ((Scheme.Modules.restrictFunctorIsoPullback jS).inv.app (omega psX q) ≫
              (omegaRestrictIso psX jS q).hom ≫
              eqToHom (congrArg (fun p => omega p q) hs))) ≫
        (Scheme.Modules.pushforwardComp jS prX).hom.app (omega psY q) ≫
        (Scheme.Modules.pushforwardCongr hp).hom.app (omega psY q)) ≫
      (baseLinearPushforwardIso pX ((prY ≫ j) ≫ pX) (prY ≫ j) rfl (omega psY q)).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (prY ≫ j).base).map
        (baseLinearRestrictScalarsIso ((prY ≫ j) ≫ pX) psY (by
          rw [Category.assoc, pullback.condition]) (omega psY q)).hom =
    ((baseLinear pX).map
      ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
        ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app (omega pX q) ≫
          (omegaRestrictIso pX j q).hom)) ≫
      (baseLinearPushforwardIso pX (j ≫ pX) j rfl (omega (j ≫ pX) q)).hom) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) j.base).map
        (omegaBaseChangeScalarComponent (j ≫ pX) S q) := by
  dsimp only
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let prX := pullback.fst pX f
  let prY := pullback.fst (j ≫ pX) f
  let psX := pullback.snd pX f
  let psY := pullback.snd (j ≫ pX) f
  let jS := pullback.lift (prY ≫ j) psY (by rw [Category.assoc]; exact pullback.condition)
  have sq : IsPullback jS prY prX j := by
    apply IsPullback.of_right (t := (IsPullback.of_hasPullback pX f).flip)
      (s := ?_) (pullback.lift_fst _ _ _)
    rw [pullback.lift_snd]
    exact (IsPullback.of_hasPullback (j ≫ pX) f).flip
  have : IsOpenImmersion jS := MorphismProperty.of_isPullback sq.flip inferInstance
  have hs : jS ≫ psX = psY := pullback.lift_snd _ _ _
  have hr := (omegaPullback_adjoint pX (j ≫ pX) j rfl q).symm.trans
    (congrArg ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _)
      (omegaPullback_open_transport pX (j ≫ pX) j rfl q))
  simp only [eqToHom_refl, Category.comp_id] at hr
  have ht := (omegaPullback_adjoint psX psY jS hs q).symm.trans
    (congrArg ((Scheme.Modules.pullbackPushforwardAdjunction jS).homEquiv _ _)
      (omegaPullback_open_transport psX psY jS hs q))
  have hn := omegaBaseChangeScalar_natural pX (j ≫ pX) j rfl S q
  erw [hr, ht] at hn
  exact hn
end Projective.GeometricCohomology


namespace Projective.GeometricCohomology
open Projective.DifferentialForms
set_option backward.isDefEq.respectTransparency true
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance] canonicalAffineSectionModule
variable (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap S B))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))
private theorem affineBaseChangeAdjoint_forms (q : Nat) (w : Forms R A q) :
    (affineBaseChangeAdjoint R S A B q).val.app (op ⊤)
      ((omega_affine_sections R A q).symm w) =
    (omega_affine_sections S B q).symm
      (relativeFormsBaseChangeEquiv R S A B q (1 ⊗ₜ[A] w)) := by
  let M : ModuleCat A := ModuleCat.of A (Forms R A q)
  let N : ModuleCat B := ModuleCat.of B (Forms S B q)
  let f : ModuleCat.of B (B ⊗[A] Forms R A q) ⟶ N :=
    (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.hom
  have hu := tildeAlgebraPullbackIso_unit_top A B M w
  have hm : (tilde.map (R := CommRingCat.of B) f).val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of B)
        (ModuleCat.of B (B ⊗[A] Forms R A q))).hom (1 ⊗ₜ[A] w)) =
      (tilde.isoTop (R := CommRingCat.of B) N).hom (f (1 ⊗ₜ[A] w)) :=
    ConcreteCategory.congr_hom (tilde.toOpen_map_app (R := CommRingCat.of B) f ⊤) _
  have hs : (omega_affine_iso R A q).hom.val.app (op ⊤)
      ((omega_affine_sections R A q).symm w) =
      (tilde.isoTop (R := CommRingCat.of A) M).hom w := by
    rw [← affine_inv_top R A q]
    exact congrArg (fun m : tilde (R := CommRingCat.of A) M ⟶ tilde (R := CommRingCat.of A) M =>
      m.val.app (op ⊤) ((tilde.isoTop (R := CommRingCat.of A) M).hom w))
        (omega_affine_iso R A q).inv_hom_id
  refine (affineBaseChangeAdjoint_apply R S A B q _).trans ?_
  erw [hs]
  rw [hu, hm, affine_inv_top S B q]
  rfl

theorem omegaAffineBaseChangeIso_tmul (q : Nat) (b : B) (w : Forms R A q) :
    (omegaAffineBaseChangeIso R S A B q).hom.val.app (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b •
        (show ((Scheme.Modules.pullback g).obj (omega pA q)).val.obj (op ⊤) from
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
            (omega pA q)).val.app (op ⊤) ((omega_affine_sections R A q).symm w))) =
    (omega_affine_sections S B q).symm
      (relativeFormsBaseChangeEquiv R S A B q (b ⊗ₜ[A] w)) := by
  rw [map_smul]
  have h := affineBaseChangeAdjoint_forms R S A B q w
  change (omegaAffineBaseChangeIso R S A B q).hom.val.app (op ⊤)
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app _).val.app (op ⊤) _) = _ at h
  rw [h]
  have ht : b ⊗ₜ[A] w = b • ((1 : B) ⊗ₜ[A] w) := by
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ht, map_smul]
  rw [← affine_inv_top S B q, ← affine_inv_top S B q, map_smul]
  change (Scheme.ΓSpecIso (CommRingCat.of B)).inv b • _ =
    (omega_affine_iso S B q).inv.val.app (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b • _)
  exact (((omega_affine_iso S B q).inv.val.app (op ⊤)).hom.map_smul _ _).symm

local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => pullback.fst pA f
local notation "ps" => pullback.snd pA f
local notation "e" => omegaAffineBaseChangeSpecIso R S A B

theorem omegaBaseChangeHom_affine_tmul (q : Nat) (b : B) (w : Forms R A q) :
    let G := (
      (Scheme.Modules.pullbackCongr (omegaAffineBaseChangeSpecIso_fst R S A B)).inv.app
      (omega pA q) ≫
      (Scheme.Modules.pullbackComp (e).hom pr).inv.app (omega pA q) ≫
      (Scheme.Modules.pullback (e).hom).map (omegaBaseChangeHom pA S q) ≫
      omegaPullback ps pB (e).hom (omegaAffineBaseChangeSpecIso_snd R S A B) q
    )
    G.val.app (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b •
        (show ((Scheme.Modules.pullback g).obj (omega pA q)).val.obj (op ⊤) from
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
            (omega pA q)).val.app (op ⊤) ((omega_affine_sections R A q).symm w))) =
    (omega_affine_sections S B q).symm
      (relativeFormsBaseChangeEquiv R S A B q (b ⊗ₜ[A] w)) := by
  dsimp only
  rw [← omegaAffineBaseChangeIso_cartesian R S A B q]
  simp only [Iso.inv_hom_id_app_assoc]
  exact omegaAffineBaseChangeIso_tmul R S A B q b w
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
attribute [local instance] canonicalAffineSectionModule
variable (R S T A B C : Type)
  [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  [Algebra R A] [Algebra R B] [Algebra R C]
  [Algebra S B] [Algebra S C] [Algebra T C]
  [Algebra A B] [Algebra A C] [Algebra B C]
  [IsScalarTower R A B] [IsScalarTower R S B]
  [IsScalarTower S B C] [IsScalarTower S T C]
  [IsScalarTower R A C] [IsScalarTower R T C]
  [IsScalarTower A B C]
  [Algebra.IsPushout R S A B] [Algebra.IsPushout S T B C]




local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap S B))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))
local notation "k" => Spec.map (CommRingCat.ofHom (algebraMap B C))
theorem omegaBaseChangeHom_comp_affine_tmul (q : Nat) (c : C) (b : B) (w : Forms R A q) :
    letI : Algebra.IsPushout R T A C := formsCompositePushout R S T A B C
    let GBC := (
      (Scheme.Modules.pullbackCongr (omegaAffineBaseChangeSpecIso_fst S T B C)).inv.app
      (omega (Spec.map (CommRingCat.ofHom (algebraMap S B))) q) ≫
      (Scheme.Modules.pullbackComp (omegaAffineBaseChangeSpecIso S T B C).hom
        (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap S B)))
        (Spec.map (CommRingCat.ofHom (algebraMap S T))))).inv.app
        (omega (Spec.map (CommRingCat.ofHom (algebraMap S B))) q) ≫
      (Scheme.Modules.pullback (omegaAffineBaseChangeSpecIso S T B C).hom).map
      (omegaBaseChangeHom (Spec.map (CommRingCat.ofHom (algebraMap S B))) T q) ≫
      omegaPullback (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap S B)))
        (Spec.map (CommRingCat.ofHom (algebraMap S T))))
        (Spec.map (CommRingCat.ofHom (algebraMap T C))) (omegaAffineBaseChangeSpecIso S T B C).hom
      (omegaAffineBaseChangeSpecIso_snd S T B C) q
    )
    let GAB := (
      (Scheme.Modules.pullbackCongr (omegaAffineBaseChangeSpecIso_fst R S A B)).inv.app
      (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q) ≫
      (Scheme.Modules.pullbackComp (omegaAffineBaseChangeSpecIso R S A B).hom
        (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))))).inv.app
        (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q) ≫
      (Scheme.Modules.pullback (omegaAffineBaseChangeSpecIso R S A B).hom).map
      (omegaBaseChangeHom (Spec.map (CommRingCat.ofHom (algebraMap R A))) S q) ≫
      omegaPullback (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))))
        (Spec.map (CommRingCat.ofHom (algebraMap S B))) (omegaAffineBaseChangeSpecIso R S A B).hom
      (omegaAffineBaseChangeSpecIso_snd R S A B) q
    )
    GBC.val.app (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of C)).inv c •
        (show ((Scheme.Modules.pullback k).obj (omega pB q)).val.obj (op ⊤) from
          ((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app
            (omega pB q)).val.app (op ⊤)
            (GAB.val.app (op ⊤)
              ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b •
                (show ((Scheme.Modules.pullback g).obj (omega pA q)).val.obj (op ⊤) from
                  ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
                    (omega pA q)).val.app (op ⊤) ((omega_affine_sections R A q).symm w)))))) =
    (omega_affine_sections T C q).symm
      (relativeFormsBaseChangeEquiv R T A C q ((c * algebraMap B C b) ⊗ₜ[A] w)) := by
  let : Algebra.IsPushout R T A C := formsCompositePushout R S T A B C
  dsimp only
  rw [omegaBaseChangeHom_affine_tmul R S A B q b w,
    omegaBaseChangeHom_affine_tmul S T B C q c,
    relativeFormsBaseChangeEquiv_comp R S T A B C q c b w]
end Projective.GeometricCohomology


namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency true
variable {R : Type} [CommRing R] {X Y : Scheme}
variable (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
  (j : X ⟶ Y) [IsOpenImmersion j] (h : j ≫ pY = pX)
  (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]
theorem omegaFlatBaseChange_open (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let prY := pullback.fst pY f
    let prX := pullback.fst pX f
    let psY := pullback.snd pY f
    let psX := pullback.snd pX f
    let jS := pullback.lift (prX ≫ j) psX (by rw [Category.assoc, h, pullback.condition])
    let sq : IsPullback jS prX prY j := by
      apply IsPullback.of_right (t := (IsPullback.of_hasPullback pY f).flip)
        (s := ?_) (pullback.lift_fst _ _ _)
      rw [pullback.lift_snd]
      simpa only [h] using (IsPullback.of_hasPullback pX f).flip
    letI : IsOpenImmersion jS := MorphismProperty.of_isPullback sq.flip inferInstance
    let hS : jS ≫ psY = psX := pullback.lift_snd _ _ _
    let hp : jS ≫ prY = prX ≫ j := pullback.lift_fst _ _ _
    (Scheme.Modules.pullback jS).map (omegaFlatBaseChange pY S q).hom ≫
        ((Scheme.Modules.restrictFunctorIsoPullback jS).inv.app (omega psY q) ≫
      (omegaRestrictIso psY jS q).hom ≫ eqToHom (congrArg (fun p => omega p q) hS)) =
      (Scheme.Modules.pullbackComp jS prY).hom.app (omega pY q) ≫
        (Scheme.Modules.pullbackCongr hp).hom.app (omega pY q) ≫
          (Scheme.Modules.pullbackComp prX j).inv.app (omega pY q) ≫
            (Scheme.Modules.pullback prX).map
            (((Scheme.Modules.restrictFunctorIsoPullback j).inv.app (omega pY q) ≫
                (omegaRestrictIso pY j q).hom ≫ eqToHom (congrArg (fun p => omega p q) h))) ≫
              (omegaFlatBaseChange pX S q).hom := by
  dsimp only
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let prY := pullback.fst pY f
  let prX := pullback.fst pX f
  let psY := pullback.snd pY f
  let psX := pullback.snd pX f
  let jS := pullback.lift (prX ≫ j) psX (by rw [Category.assoc, h, pullback.condition])
  have sq : IsPullback jS prX prY j := by
    apply IsPullback.of_right (t := (IsPullback.of_hasPullback pY f).flip)
      (s := ?_) (pullback.lift_fst _ _ _)
    rw [pullback.lift_snd]
    simpa only [h] using (IsPullback.of_hasPullback pX f).flip
  let : IsOpenImmersion jS := MorphismProperty.of_isPullback sq.flip inferInstance
  have hn := omegaBaseChangeHom_natural pY pX j h S q
  dsimp only at hn
  rw [omegaPullback_open_transport pY pX j h q,
    omegaPullback_open_transport psY psX jS (pullback.lift_snd _ _ _) q] at hn
  exact hn
theorem omegaFlatBaseChange_inv_open (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let prY := pullback.fst pY f
    let prX := pullback.fst pX f
    let psY := pullback.snd pY f
    let psX := pullback.snd pX f
    let jS := pullback.lift (prX ≫ j) psX (by rw [Category.assoc, h, pullback.condition])
    let sq : IsPullback jS prX prY j := by
      apply IsPullback.of_right (t := (IsPullback.of_hasPullback pY f).flip)
        (s := ?_) (pullback.lift_fst _ _ _)
      rw [pullback.lift_snd]
      simpa only [h] using (IsPullback.of_hasPullback pX f).flip
    letI : IsOpenImmersion jS := MorphismProperty.of_isPullback sq.flip inferInstance
    let hS : jS ≫ psY = psX := pullback.lift_snd _ _ _
    let hp : jS ≫ prY = prX ≫ j := pullback.lift_fst _ _ _
    ((Scheme.Modules.restrictFunctorIsoPullback jS).inv.app (omega psY q) ≫
      (omegaRestrictIso psY jS q).hom ≫ eqToHom (congrArg (fun p => omega p q) hS)) ≫
        (omegaFlatBaseChange pX S q).inv =
      (Scheme.Modules.pullback jS).map (omegaFlatBaseChange pY S q).inv ≫
        (Scheme.Modules.pullbackComp jS prY).hom.app (omega pY q) ≫
          (Scheme.Modules.pullbackCongr hp).hom.app (omega pY q) ≫
            (Scheme.Modules.pullbackComp prX j).inv.app (omega pY q) ≫
              (Scheme.Modules.pullback prX).map
              (((Scheme.Modules.restrictFunctorIsoPullback j).inv.app (omega pY q) ≫
                (omegaRestrictIso pY j q).hom ≫ eqToHom (congrArg (fun p => omega p q) h))) := by
  dsimp only
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let prY := pullback.fst pY f
  let prX := pullback.fst pX f
  let psY := pullback.snd pY f
  let psX := pullback.snd pX f
  let jS := pullback.lift (prX ≫ j) psX (by rw [Category.assoc, h, pullback.condition])
  have sq : IsPullback jS prX prY j := by
    apply IsPullback.of_right (t := (IsPullback.of_hasPullback pY f).flip)
      (s := ?_) (pullback.lift_fst _ _ _)
    rw [pullback.lift_snd]
    simpa only [h] using (IsPullback.of_hasPullback pX f).flip
  let : IsOpenImmersion jS := MorphismProperty.of_isPullback sq.flip inferInstance
  have hn := omegaFlatBaseChange_inv_natural pY pX j h S q
  dsimp only at hn
  rw [omegaPullback_open_transport pY pX j h q,
    omegaPullback_open_transport psY psX jS (pullback.lift_snd _ _ _) q] at hn
  exact hn
end Projective.GeometricCohomology


namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [CommRing A]
attribute [local instance] canonicalAffineSectionModule
local instance (U : (Spec (CommRingCat.of A)).Opens) :
    Algebra A ((Spec (CommRingCat.of A)).presheaf.obj (op U)) :=
  inferInstanceAs (Algebra A ((Spec.structureSheaf A).obj.obj (op U)))
local instance (P : (Spec (CommRingCat.of A)).Modules)
    (U : (Spec (CommRingCat.of A)).Opens) : Module A (P.val.obj (op U)) :=
  inferInstanceAs (Module A ((modulesSpecToSheaf.obj P).obj.obj (op U)))
local instance (P : (Spec (CommRingCat.of A)).Modules)
    (U : (Spec (CommRingCat.of A)).Opens) :
    IsScalarTower A ((Spec (CommRingCat.of A)).presheaf.obj (op U)) (P.val.obj (op U)) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

private theorem tildeWedge_conjugate (M : ModuleCat A) (p q : Nat) :
    sheafTensorMap (sheafExteriorTildeIso M p).inv (sheafExteriorTildeIso M q).inv ≫
      sheafExteriorWedge (tilde (R := CommRingCat.of A) M) p q ≫
        (sheafExteriorTildeIso M (p + q)).hom =
    (sheafTensorTildeIso (M.exteriorPower p) (M.exteriorPower q)).hom ≫
      tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.lift
        (DirectSum.gMulLHom A (fun i : Nat => ⋀[A]^i M)))) := by
  let left := sheafTensorMap (sheafExteriorTildeIso M p).inv
    (sheafExteriorTildeIso M q).inv ≫
      sheafExteriorWedge (tilde (R := CommRingCat.of A) M) p q ≫
        (sheafExteriorTildeIso M (p + q)).hom
  let right := (sheafTensorTildeIso (M.exteriorPower p) (M.exteriorPower q)).hom ≫
    tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.lift
      (DirectSum.gMulLHom A (fun i : Nat => ⋀[A]^i M))))
  apply sheafTensorTilde_hom_ext (M.exteriorPower p) (M.exteriorPower q)
  intro f x y
  let U := PrimeSpectrum.basicOpen f
  let la := (((sheafTensorBilinearEquiv _ _ _ left).1 (op U)).restrictScalars₁₂ A A).compl₁₂
    (tilde.toOpen (R := CommRingCat.of A) (M.exteriorPower p) U).hom
    (tilde.toOpen (R := CommRingCat.of A) (M.exteriorPower q) U).hom
  let lb := (((sheafTensorBilinearEquiv _ _ _ right).1 (op U)).restrictScalars₁₂ A A).compl₁₂
    (tilde.toOpen (R := CommRingCat.of A) (M.exteriorPower p) U).hom
    (tilde.toOpen (R := CommRingCat.of A) (M.exteriorPower q) U).hom
  have he : la = lb := by
    apply exterior_bilinear_ext p q
    intro v w
    change (sheafExteriorTildeIso M (p + q)).hom.val.app (op U)
      ((sheafExteriorWedge (tilde (R := CommRingCat.of A) M) p q).val.app (op U)
        ((sheafTensorMap (sheafExteriorTildeIso M p).inv (sheafExteriorTildeIso M q).inv).val.app
          (op U) (sheafTensorSection
            (tilde (R := CommRingCat.of A) (M.exteriorPower p))
            (tilde (R := CommRingCat.of A) (M.exteriorPower q)) (op U)
            (tilde.toOpen (R := CommRingCat.of A) (M.exteriorPower p) U
              (exteriorPower.ιMulti A p v))
            (tilde.toOpen (R := CommRingCat.of A) (M.exteriorPower q) U
              (exteriorPower.ιMulti A q w))))) =
      (tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.lift
        (DirectSum.gMulLHom A (fun i : Nat => ⋀[A]^i M))))).val.app (op U)
        ((sheafTensorTildeIso (M.exteriorPower p) (M.exteriorPower q)).hom.val.app (op U)
          (sheafTensorSection
            (tilde (R := CommRingCat.of A) (M.exteriorPower p))
            (tilde (R := CommRingCat.of A) (M.exteriorPower q)) (op U)
            (tilde.toOpen (R := CommRingCat.of A) (M.exteriorPower p) U
              (exteriorPower.ιMulti A p v))
            (tilde.toOpen (R := CommRingCat.of A) (M.exteriorPower q) U
              (exteriorPower.ιMulti A q w))))
    rw [sheafTensorMap_section, sheafExteriorTildeIso_inv_section,
      sheafExteriorTildeIso_inv_section, sheafExteriorWedge_section]
    have hvw : Fin.append
        (fun i => tilde.toOpen (R := CommRingCat.of A) M U (v i))
        (fun i => tilde.toOpen (R := CommRingCat.of A) M U (w i)) =
        fun i => tilde.toOpen (R := CommRingCat.of A) M U (Fin.append v w i) := by
      funext i
      exact Fin.addCases (fun j => by simp) (fun j => by simp) i
    rw [hvw, sheafExteriorTildeIso_hom_section, sheafTensorTildeIso_hom_section]
    erw [ConcreteCategory.congr_hom (tilde.toOpen_map_app (R := CommRingCat.of A)
      (ModuleCat.ofHom (TensorProduct.lift
        (DirectSum.gMulLHom A (fun i : Nat => ⋀[A]^i M)))) U)
      ((exteriorPower.ιMulti A p v) ⊗ₜ[A] (exteriorPower.ιMulti A q w))]
    exact congrArg (tilde.toOpen (R := CommRingCat.of A) (M.exteriorPower (p + q)) U)
      (Subtype.ext (ExteriorAlgebra.ιMulti_mul_ιMulti v w)).symm
  exact congrArg (fun z => z x y) he

theorem sheafExteriorTildeIso_wedge (M : ModuleCat A) (p q : Nat) :
    sheafExteriorWedge (tilde (R := CommRingCat.of A) M) p q ≫
      (sheafExteriorTildeIso M (p + q)).hom =
    sheafTensorMap (sheafExteriorTildeIso M p).hom (sheafExteriorTildeIso M q).hom ≫
      (sheafTensorTildeIso (M.exteriorPower p) (M.exteriorPower q)).hom ≫
        tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.lift
          (DirectSum.gMulLHom A (fun i : Nat => ⋀[A]^i M)))) := by
  have h := congrArg (fun z => sheafTensorMap
    (sheafExteriorTildeIso M p).hom (sheafExteriorTildeIso M q).hom ≫ z)
      (tildeWedge_conjugate M p q)
  simpa only [← Category.assoc, ← sheafTensorMap_comp, Iso.hom_inv_id,
    sheafTensorMap_id, Category.id_comp] using h

theorem sheafExteriorTildeIso_inv_wedge (M : ModuleCat A) (p q : Nat) :
    sheafTensorMap (sheafExteriorTildeIso M p).inv (sheafExteriorTildeIso M q).inv ≫
      sheafExteriorWedge (tilde (R := CommRingCat.of A) M) p q =
    (sheafTensorTildeIso (M.exteriorPower p) (M.exteriorPower q)).hom ≫
      tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.lift
        (DirectSum.gMulLHom A (fun i : Nat => ⋀[A]^i M)))) ≫
          (sheafExteriorTildeIso M (p + q)).inv := by
  have h := congrArg (fun z => z ≫ (sheafExteriorTildeIso M (p + q)).inv)
    (tildeWedge_conjugate M p q)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
end Projective.GeometricCohomology




noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
namespace Projective.GeometricCohomology
variable {X Y : Scheme}
private theorem globalTensor_comparison_one (g : Y ⟶ X) (M : X.Modules)
    (N : Y.Modules) (c : (Scheme.Modules.pullback g).obj M ⟶ N) :
    (sheafExteriorPullbackHom g M 1 ≫ sheafExteriorMap c 1) ≫
        (sheafExteriorOneIso N).hom =
      (Scheme.Modules.pullback g).map (sheafExteriorOneIso M).hom ≫ c := by
  rw [Category.assoc, sheafExteriorMap_one, ← Category.assoc,
    sheafExteriorPullbackHom_one]

variable {R : Type} [CommRing R]
variable (pX : X ⟶ Spec (CommRingCat.of R)) (S : Type) [CommRing S] [Algebra R S]

theorem omegaBaseChangeHom_one [Module.Flat R S] :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    omegaBaseChangeHom pX S 1 ≫ (omegaOneIso ps).hom =
      (Scheme.Modules.pullback pr).map (omegaOneIso pX).hom ≫
        (cotangentPullback pX (pr ≫ pX) pr rfl ≫
          cotangentRestrictBase (pr ≫ pX) ps pullback.condition) := by
  dsimp only
  rw [omegaBaseChangeHom_eq_exterior]
  exact globalTensor_comparison_one _ _ _ _

variable [Module.Flat R S]

theorem omegaBaseChangeHom_exterior_one (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    (Scheme.Modules.pullback pr).map (sheafExteriorMap (omegaOneIso pX).hom q) ≫
        omegaBaseChangeHom pX S q =
      (sheafExteriorPullbackIso pr (omega pX 1) q).hom ≫
        sheafExteriorMap (omegaBaseChangeHom pX S 1) q ≫
          sheafExteriorMap (omegaOneIso ps).hom q := by
  dsimp only
  rw [omegaBaseChangeHom_eq_exterior]
  simp only [← Category.assoc]
  rw [sheafExteriorPullbackHom_natural]
  simp only [Category.assoc, ← sheafExteriorMap_comp]
  rw [omegaBaseChangeHom_one]
  rfl

theorem omegaFlatBaseChange_inv_exterior_one (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    sheafExteriorMap (omegaFlatBaseChange pX S 1).inv q ≫
        (sheafExteriorPullbackIso pr (omega pX 1) q).inv ≫
          (Scheme.Modules.pullback pr).map (sheafExteriorMap (omegaOneIso pX).hom q) =
      sheafExteriorMap (omegaOneIso ps).hom q ≫ (omegaFlatBaseChange pX S q).inv := by
  apply (Iso.eq_comp_inv (omegaFlatBaseChange pX S q)).mpr
  simp only [Category.assoc]
  change _ ≫ _ ≫ _ ≫ omegaBaseChangeHom pX S q = _
  rw [omegaBaseChangeHom_exterior_one pX S q]
  simp only [Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← sheafExteriorMap_comp]
  have hc : (omegaFlatBaseChange pX S 1).inv ≫ omegaBaseChangeHom pX S 1 = 𝟙 _ :=
    (omegaFlatBaseChange pX S 1).inv_hom_id
  rw [hc, sheafExteriorMap_id, Category.id_comp]
end Projective.GeometricCohomology


namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))

private theorem tildeAlgebraPullbackIso_adjoint_toOpen (M : ModuleCat A)
    (U : (Spec (CommRingCat.of A)).Opens) (m : M) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv
      (tilde (R := CommRingCat.of A) M)
      (tilde (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M)))
      (tildeAlgebraPullbackIso A B M).hom).val.app (op U)
        (tilde.toOpen (R := CommRingCat.of A) M U m) =
      tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M))
        (g ⁻¹ᵁ U) (1 ⊗ₜ[A] m) := by
  let MB : ModuleCat B := ModuleCat.of B (B ⊗[A] M)
  let a : tilde (R := CommRingCat.of A) M ⟶
      (Scheme.Modules.pushforward g).obj (tilde (R := CommRingCat.of B) MB) :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (tildeAlgebraPullbackIso A B M).hom
  have hn := PresheafOfModules.naturality_apply a.val (homOfLE (show U ≤ ⊤ from le_top)).op
    (tilde.toOpen (R := CommRingCat.of A) M ⊤ m)
  have ht := tildeAlgebraPullbackIso_unit_top A B M m
  change a.val.app (op ⊤) (tilde.toOpen (R := CommRingCat.of A) M ⊤ m) =
    tilde.toOpen (R := CommRingCat.of B) MB ⊤ (1 ⊗ₜ[A] m) at ht
  have hs := ConcreteCategory.congr_hom
    (tilde.toOpen_res (R := CommRingCat.of A) M ⊤ U (homOfLE (show U ≤ ⊤ from le_top))) m
  change (tilde (R := CommRingCat.of A) M).val.map (homOfLE (show U ≤ ⊤ from le_top)).op
    (tilde.toOpen (R := CommRingCat.of A) M ⊤ m) =
      tilde.toOpen (R := CommRingCat.of A) M U m at hs
  rw [hs, ht] at hn
  change a.val.app (op U) (tilde.toOpen (R := CommRingCat.of A) M U m) =
    (tilde (R := CommRingCat.of B) MB).val.map (homOfLE (show g ⁻¹ᵁ U ≤ ⊤ from le_top)).op
      (tilde.toOpen (R := CommRingCat.of B) MB ⊤ (1 ⊗ₜ[A] m)) at hn
  exact hn.trans (ConcreteCategory.congr_hom
    (tilde.toOpen_res (R := CommRingCat.of B) MB ⊤ (g ⁻¹ᵁ U) (homOfLE le_top)) _)

def sheafTildeRestrictIso (M : ModuleCat A) [IsOpenImmersion g] :
    (tilde (R := CommRingCat.of A) M).restrict g ≅
      tilde (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M)) :=
  (Scheme.Modules.restrictFunctorIsoPullback g).app (tilde (R := CommRingCat.of A) M) ≪≫
    tildeAlgebraPullbackIso A B M

theorem sheafTildeRestrictIso_hom_toOpen (M : ModuleCat A) [IsOpenImmersion g]
    (U : (Spec (CommRingCat.of B)).Opens) (m : M) :
    (sheafTildeRestrictIso A B M).hom.val.app (op U)
      (((tilde (R := CommRingCat.of A) M).restrictAppIso g U).inv
        (tilde.toOpen (R := CommRingCat.of A) M (g ''ᵁ U) m)) =
    tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M)) U (1 ⊗ₜ[A] m) := by
  let MB : ModuleCat B := ModuleCat.of B (B ⊗[A] M)
  let a : tilde (R := CommRingCat.of A) M ⟶
      (Scheme.Modules.pushforward g).obj (tilde (R := CommRingCat.of B) MB) :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (tildeAlgebraPullbackIso A B M).hom
  have hc : (Scheme.Modules.restrictAdjunction g).homEquiv _ _
      (sheafTildeRestrictIso A B M).hom = a := by
    rw [sheafTildeRestrictIso, Iso.trans_hom, Adjunction.homEquiv_naturality_right]
    change (Scheme.Modules.restrictAdjunction g).homEquiv _ _
      ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app
        (tilde (R := CommRingCat.of A) M)) ≫
      (Scheme.Modules.pushforward g).map (tildeAlgebraPullbackIso A B M).hom = a
    rw [show (Scheme.Modules.restrictAdjunction g).homEquiv _ _
      ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app
        (tilde (R := CommRingCat.of A) M)) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        (tilde (R := CommRingCat.of A) M) from
        Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ _]
    simp only [a, Adjunction.homEquiv_unit]
  have hi := congrArg ((Scheme.Modules.restrictAdjunction g).homEquiv _ _).symm hc
  simp only [Equiv.symm_apply_apply] at hi
  rw [hi]
  change (tilde (R := CommRingCat.of B) MB).val.map
    (eqToHom ((g).preimage_image_eq U).symm).op
      (a.val.app (op (g ''ᵁ U)) (tilde.toOpen (R := CommRingCat.of A) M (g ''ᵁ U) m)) = _
  rw [tildeAlgebraPullbackIso_adjoint_toOpen A B M (g ''ᵁ U) m]
  exact ConcreteCategory.congr_hom
    (tilde.toOpen_res (R := CommRingCat.of B) MB (g ⁻¹ᵁ (g ''ᵁ U)) U
      (eqToHom ((g).preimage_image_eq U).symm)) _

theorem sheafTildeRestrictIso_inv_toOpen (M : ModuleCat A) [IsOpenImmersion g]
    (U : (Spec (CommRingCat.of B)).Opens) (m : M) :
    (sheafTildeRestrictIso A B M).inv.val.app (op U)
      (tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M)) U (1 ⊗ₜ[A] m)) =
    ((tilde (R := CommRingCat.of A) M).restrictAppIso g U).inv
      (tilde.toOpen (R := CommRingCat.of A) M (g ''ᵁ U) m) := by
  rw [← sheafTildeRestrictIso_hom_toOpen A B M U m]
  exact congrArg (fun z : (tilde (R := CommRingCat.of A) M).restrict g ⟶
      (tilde (R := CommRingCat.of A) M).restrict g => z.val.app (op U) _)
    (sheafTildeRestrictIso A B M).hom_inv_id
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))
private theorem tildeBaseChange_hom_ext (M : ModuleCat A)
    {P : (Spec (CommRingCat.of B)).Modules}
    (f k : tilde (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M)) ⟶ P)
    (h : ∀ m : M, f.val.app (op ⊤)
      (tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M)) ⊤ (1 ⊗ₜ[A] m)) =
      k.val.app (op ⊤)
      (tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M)) ⊤ (1 ⊗ₜ[A] m))) :
    f = k := by
  apply ((tilde.adjunction (R := CommRingCat.of B)).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  let fl := ((tilde.adjunction (R := CommRingCat.of B)).homEquiv _ _ f).hom
  let kl := ((tilde.adjunction (R := CommRingCat.of B)).homEquiv _ _ k).hom
  change fl = kl
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [fl.map_add, kl.map_add, hx, hy]
  | tmul b m =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, fl.map_smul, kl.map_smul]
    exact congrArg (b • ·) (h m)
private def tensorRestrictTildeLeft (M N : ModuleCat A) [IsOpenImmersion g] :=
    (sheafTildeRestrictIso A B (ModuleCat.of A (M ⊗[A] N))).inv ≫
      (Scheme.Modules.restrictFunctor g).map (sheafTensorTildeIso M N).inv ≫
      (sheafTensorRestrictIso g (tilde (R := CommRingCat.of A) M)
        (tilde (R := CommRingCat.of A) N)).hom ≫
      sheafTensorMap (sheafTildeRestrictIso A B M).hom
        (sheafTildeRestrictIso A B N).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] M))
        (ModuleCat.of B (B ⊗[A] N))).hom
private theorem tensorRestrictTildeLeft_generator (M N : ModuleCat A)
    [IsOpenImmersion g] (U : (Spec (CommRingCat.of B)).Opens) (m : M) (n : N) :
    (tensorRestrictTildeLeft A B M N).val.app (op U)
      (tilde.toOpen (R := CommRingCat.of B)
        (ModuleCat.of B (B ⊗[A] (M ⊗[A] N))) U (1 ⊗ₜ[A] (m ⊗ₜ[A] n))) =
    tilde.toOpen (R := CommRingCat.of B)
      (ModuleCat.of B ((B ⊗[A] M) ⊗[B] (B ⊗[A] N))) U
      ((1 ⊗ₜ[A] m) ⊗ₜ[B] (1 ⊗ₜ[A] n)) := by
  change (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] M))
      (ModuleCat.of B (B ⊗[A] N))).hom.val.app (op U)
    ((sheafTensorMap (sheafTildeRestrictIso A B M).hom
      (sheafTildeRestrictIso A B N).hom).val.app (op U)
    ((sheafTensorRestrictIso g (tilde (R := CommRingCat.of A) M)
      (tilde (R := CommRingCat.of A) N)).hom.val.app (op U)
    (((Scheme.Modules.restrictFunctor g).map (sheafTensorTildeIso M N).inv).val.app (op U)
    ((sheafTildeRestrictIso A B (ModuleCat.of A (M ⊗[A] N))).inv.val.app (op U)
    (tilde.toOpen (R := CommRingCat.of B)
      (ModuleCat.of B (B ⊗[A] (M ⊗[A] N))) U (1 ⊗ₜ[A] (m ⊗ₜ[A] n))))))) = _
  rw [sheafTildeRestrictIso_inv_toOpen]
  change (sheafTensorTildeIso _ _).hom.val.app (op U)
    ((sheafTensorMap _ _).val.app (op U)
    ((sheafTensorRestrictIso g _ _).hom.val.app (op U)
    (((sheafTensor _ _).restrictAppIso g U).inv
    ((sheafTensorTildeIso M N).inv.val.app (op (g ''ᵁ U))
    (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N))
      (g ''ᵁ U) (m ⊗ₜ[A] n)))))) = _
  rw [sheafTensorTildeIso_inv_section, sheafTensorRestrictIso_hom_section,
    sheafTensorMap_section, sheafTildeRestrictIso_hom_toOpen,
    sheafTildeRestrictIso_hom_toOpen, sheafTensorTildeIso_hom_section]
private theorem tensorRestrictTilde_conjugate (M N : ModuleCat A) [IsOpenImmersion g] :
    (sheafTildeRestrictIso A B (ModuleCat.of A (M ⊗[A] N))).inv ≫
      (Scheme.Modules.restrictFunctor g).map (sheafTensorTildeIso M N).inv ≫
      (sheafTensorRestrictIso g (tilde (R := CommRingCat.of A) M)
        (tilde (R := CommRingCat.of A) N)).hom ≫
      sheafTensorMap (sheafTildeRestrictIso A B M).hom
        (sheafTildeRestrictIso A B N).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] M))
        (ModuleCat.of B (B ⊗[A] N))).hom =
    tilde.map (R := CommRingCat.of B)
      (TensorProduct.AlgebraTensorModule.distribBaseChange A B M N).toModuleIso.hom := by
  change tensorRestrictTildeLeft A B M N = _
  apply tildeBaseChange_hom_ext A B (ModuleCat.of A (M ⊗[A] N))
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul m n =>
    rw [tensorRestrictTildeLeft_generator]
    exact (ConcreteCategory.congr_hom
      (tilde.toOpen_map_app (R := CommRingCat.of B)
        (M := ModuleCat.of B (B ⊗[A] (M ⊗[A] N)))
        (N := ModuleCat.of B ((B ⊗[A] M) ⊗[B] (B ⊗[A] N)))
        (TensorProduct.AlgebraTensorModule.distribBaseChange A B M N).toModuleIso.hom ⊤)
      (1 ⊗ₜ[A] (m ⊗ₜ[A] n))).symm
theorem sheafTensorTildeIso_open (M N : ModuleCat A) [IsOpenImmersion g] :
    (Scheme.Modules.restrictFunctor g).map (sheafTensorTildeIso M N).hom ≫
      (sheafTildeRestrictIso A B (ModuleCat.of A (M ⊗[A] N))).hom =
    (sheafTensorRestrictIso g (tilde (R := CommRingCat.of A) M)
      (tilde (R := CommRingCat.of A) N)).hom ≫
    sheafTensorMap (sheafTildeRestrictIso A B M).hom (sheafTildeRestrictIso A B N).hom ≫
    (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] M))
      (ModuleCat.of B (B ⊗[A] N))).hom ≫
    tilde.map (R := CommRingCat.of B)
      (TensorProduct.AlgebraTensorModule.distribBaseChange A B M N).symm.toModuleIso.hom := by
  let D := (tilde.functor (CommRingCat.of B)).mapIso
    (show ModuleCat.of B (B ⊗[A] (M ⊗[A] N)) ≅
      ModuleCat.of B ((B ⊗[A] M) ⊗[B] (B ⊗[A] N)) from
      (TensorProduct.AlgebraTensorModule.distribBaseChange A B M N).toModuleIso)
  let E := (Scheme.Modules.restrictFunctor g).mapIso (sheafTensorTildeIso M N)
  let C := sheafTildeRestrictIso A B (ModuleCat.of A (M ⊗[A] N))
  let H := (sheafTensorRestrictIso g (tilde (R := CommRingCat.of A) M)
      (tilde (R := CommRingCat.of A) N)).hom ≫
    sheafTensorMap (sheafTildeRestrictIso A B M).hom (sheafTildeRestrictIso A B N).hom ≫
    (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] M))
      (ModuleCat.of B (B ⊗[A] N))).hom
  have h : C.inv ≫ E.inv ≫ H = D.hom := tensorRestrictTilde_conjugate A B M N
  have h1 : E.inv ≫ H = C.hom ≫ D.hom := (Iso.inv_comp_eq C).mp h
  have h2 : H = E.hom ≫ C.hom ≫ D.hom := (Iso.inv_comp_eq E).mp h1
  change E.hom ≫ C.hom = H ≫ D.inv
  apply (Iso.eq_comp_inv D).mpr
  simpa only [Category.assoc] using h2.symm
theorem sheafTensorTildeIso_inv_open (M N : ModuleCat A) [IsOpenImmersion g] :
    (sheafTildeRestrictIso A B (ModuleCat.of A (M ⊗[A] N))).inv ≫
      (Scheme.Modules.restrictFunctor g).map (sheafTensorTildeIso M N).inv =
    tilde.map (R := CommRingCat.of B)
      (TensorProduct.AlgebraTensorModule.distribBaseChange A B M N).toModuleIso.hom ≫
    (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] M))
      (ModuleCat.of B (B ⊗[A] N))).inv ≫
    sheafTensorMap (sheafTildeRestrictIso A B M).inv (sheafTildeRestrictIso A B N).inv ≫
    (sheafTensorRestrictIso g (tilde (R := CommRingCat.of A) M)
      (tilde (R := CommRingCat.of A) N)).inv := by
  let Rj := sheafTensorRestrictIso g (tilde (R := CommRingCat.of A) M)
    (tilde (R := CommRingCat.of A) N)
  let TB := sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] M))
    (ModuleCat.of B (B ⊗[A] N))
  have h := congrArg (fun z => z ≫ TB.inv ≫
    sheafTensorMap (sheafTildeRestrictIso A B M).inv
      (sheafTildeRestrictIso A B N).inv ≫ Rj.inv)
    (tensorRestrictTilde_conjugate A B M N)
  simp only [TB, Rj, Category.assoc, Iso.hom_inv_id_assoc] at h
  simp only [← Category.assoc, ← sheafTensorMap_comp, Iso.hom_inv_id,
    sheafTensorMap_id, Category.comp_id] at h
  simpa only [Category.assoc] using h
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))
private def exteriorRestrictTildeLeft (M : ModuleCat A) [IsOpenImmersion g] (q : Nat) :=
    (sheafTildeRestrictIso A B (M.exteriorPower q)).inv ≫
      (Scheme.Modules.restrictFunctor g).map (sheafExteriorTildeIso M q).inv ≫
      (sheafExteriorRestrictIso g (tilde (R := CommRingCat.of A) M) q).hom ≫
      sheafExteriorMap (sheafTildeRestrictIso A B M).hom q ≫
      (sheafExteriorTildeIso (ModuleCat.of B (B ⊗[A] M)) q).hom
private theorem exteriorRestrictTildeLeft_generator (M : ModuleCat A)
    [IsOpenImmersion g] (q : Nat) (U : (Spec (CommRingCat.of B)).Opens) (v : Fin q → M) :
    (exteriorRestrictTildeLeft A B M q).val.app (op U)
      (tilde.toOpen (R := CommRingCat.of B)
        (ModuleCat.of B (B ⊗[A] (M.exteriorPower q))) U (1 ⊗ₜ[A] (exteriorPower.ιMulti A q v))) =
    tilde.toOpen (R := CommRingCat.of B)
      ((ModuleCat.of B (B ⊗[A] M)).exteriorPower q) U
      (exteriorPower.ιMulti B q (fun i => 1 ⊗ₜ[A] v i)) := by
  change (sheafExteriorTildeIso (ModuleCat.of B (B ⊗[A] M)) q).hom.val.app (op U)
    ((sheafExteriorMap (sheafTildeRestrictIso A B M).hom q).val.app (op U)
    ((sheafExteriorRestrictIso g (tilde (R := CommRingCat.of A) M) q).hom.val.app (op U)
    (((Scheme.Modules.restrictFunctor g).map (sheafExteriorTildeIso M q).inv).val.app (op U)
    ((sheafTildeRestrictIso A B (M.exteriorPower q)).inv.val.app (op U)
    (tilde.toOpen (R := CommRingCat.of B)
      (ModuleCat.of B (B ⊗[A] (M.exteriorPower q))) U
        (1 ⊗ₜ[A] (exteriorPower.ιMulti A q v))))))) = _
  rw [sheafTildeRestrictIso_inv_toOpen A B (M.exteriorPower q) U (exteriorPower.ιMulti A q v)]
  change (sheafExteriorTildeIso _ q).hom.val.app (op U)
    ((sheafExteriorMap _ q).val.app (op U)
    ((sheafExteriorRestrictIso g _ q).hom.val.app (op U)
    (((sheafExterior _ q).restrictAppIso g U).inv
    ((sheafExteriorTildeIso M q).inv.val.app (op (g ''ᵁ U))
    (tilde.toOpen (R := CommRingCat.of A) (M.exteriorPower q)
      (g ''ᵁ U) (exteriorPower.ιMulti A q v)))))) = _
  rw [sheafExteriorTildeIso_inv_section, sheafExteriorRestrictIso_hom_section,
    sheafExteriorMap_section]
  refine (congrArg (fun z => (sheafExteriorTildeIso
    (ModuleCat.of B (B ⊗[A] M)) q).hom.val.app (op U) z) ?_).trans
    (sheafExteriorTildeIso_hom_section (ModuleCat.of B (B ⊗[A] M)) q U
      (fun i => 1 ⊗ₜ[A] v i))
  exact congrArg (sheafExteriorSection
    (tilde (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M))) q (op U))
    (funext fun i => sheafTildeRestrictIso_hom_toOpen A B M U (v i))
private theorem exteriorRestrictTilde_conjugate (M : ModuleCat A) [IsOpenImmersion g]
    (q : Nat) : exteriorRestrictTildeLeft A B M q =
    tilde.map (R := CommRingCat.of B)
      (ExteriorBaseChange.equiv A B M q).symm.toModuleIso.hom := by
  let P := tilde (R := CommRingCat.of B) ((ModuleCat.of B (B ⊗[A] M)).exteriorPower q)
  let : Module A (moduleSpecΓFunctor.obj P) :=
    Module.compHom (moduleSpecΓFunctor.obj P) (algebraMap A B)
  let : IsScalarTower A B (moduleSpecΓFunctor.obj P) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let l := ((tilde.adjunction (R := CommRingCat.of B)).homEquiv _ P
    (exteriorRestrictTildeLeft A B M q)).hom
  let k := ((tilde.adjunction (R := CommRingCat.of B)).homEquiv _ P
    (tilde.map (R := CommRingCat.of B)
      (ExteriorBaseChange.equiv A B M q).symm.toModuleIso.hom)).hom
  let lt := (l.restrictScalars A).comp (TensorProduct.mk A B (M.exteriorPower q) 1)
  let kt := (k.restrictScalars A).comp (TensorProduct.mk A B (M.exteriorPower q) 1)
  have he : lt = kt := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span A q (M := M))
    rintro z ⟨v, rfl⟩
    change (exteriorRestrictTildeLeft A B M q).val.app (op ⊤)
      (tilde.toOpen (R := CommRingCat.of B)
        (ModuleCat.of B (B ⊗[A] (M.exteriorPower q))) ⊤
        (1 ⊗ₜ[A] (exteriorPower.ιMulti A q v))) =
      (tilde.map (R := CommRingCat.of B)
        (ExteriorBaseChange.equiv A B M q).symm.toModuleIso.hom).val.app (op ⊤)
      (tilde.toOpen (R := CommRingCat.of B)
        (ModuleCat.of B (B ⊗[A] (M.exteriorPower q))) ⊤
        (1 ⊗ₜ[A] (exteriorPower.ιMulti A q v)))
    rw [exteriorRestrictTildeLeft_generator]
    have ht := ConcreteCategory.congr_hom
      (tilde.toOpen_map_app (R := CommRingCat.of B)
        (M := ModuleCat.of B (B ⊗[A] (M.exteriorPower q)))
        (N := (ModuleCat.of B (B ⊗[A] M)).exteriorPower q)
        (ExteriorBaseChange.equiv A B M q).symm.toModuleIso.hom ⊤)
      (1 ⊗ₜ[A] (exteriorPower.ιMulti A q v))
    change _ = tilde.toOpen (R := CommRingCat.of B)
      ((ModuleCat.of B (B ⊗[A] M)).exteriorPower q) ⊤
      ((ExteriorBaseChange.equiv A B M q).symm (1 ⊗ₜ[A] exteriorPower.ιMulti A q v)) at ht
    rw [ExteriorBaseChange.equiv_symm_tmul_ιMulti, one_smul] at ht
    exact ht.symm
  apply tildeBaseChange_hom_ext A B (M.exteriorPower q)
  intro z
  exact LinearMap.congr_fun he z
theorem sheafExteriorTildeIso_open (M : ModuleCat A) [IsOpenImmersion g] (q : Nat) :
    (Scheme.Modules.restrictFunctor g).map (sheafExteriorTildeIso M q).hom ≫
      (sheafTildeRestrictIso A B (M.exteriorPower q)).hom =
    (sheafExteriorRestrictIso g (tilde (R := CommRingCat.of A) M) q).hom ≫
    sheafExteriorMap (sheafTildeRestrictIso A B M).hom q ≫
    (sheafExteriorTildeIso (ModuleCat.of B (B ⊗[A] M)) q).hom ≫
    tilde.map (R := CommRingCat.of B) (ExteriorBaseChange.equiv A B M q).toModuleIso.hom := by
  let D := (tilde.functor (CommRingCat.of B)).mapIso
    (show ModuleCat.of B (B ⊗[A] (M.exteriorPower q)) ≅
      (ModuleCat.of B (B ⊗[A] M)).exteriorPower q from
      (ExteriorBaseChange.equiv A B M q).symm.toModuleIso)
  let E := (Scheme.Modules.restrictFunctor g).mapIso (sheafExteriorTildeIso M q)
  let C := sheafTildeRestrictIso A B (M.exteriorPower q)
  let H := (sheafExteriorRestrictIso g (tilde (R := CommRingCat.of A) M) q).hom ≫
    sheafExteriorMap (sheafTildeRestrictIso A B M).hom q ≫
    (sheafExteriorTildeIso (ModuleCat.of B (B ⊗[A] M)) q).hom
  have h : C.inv ≫ E.inv ≫ H = D.hom := exteriorRestrictTilde_conjugate A B M q
  have h1 : E.inv ≫ H = C.hom ≫ D.hom := (Iso.inv_comp_eq C).mp h
  have h2 : H = E.hom ≫ C.hom ≫ D.hom := (Iso.inv_comp_eq E).mp h1
  change E.hom ≫ C.hom = H ≫ D.inv
  apply (Iso.eq_comp_inv D).mpr
  simpa only [Category.assoc] using h2.symm

theorem sheafExteriorTildeIso_inv_open (M : ModuleCat A) [IsOpenImmersion g] (q : Nat) :
    (sheafTildeRestrictIso A B (M.exteriorPower q)).inv ≫
      (Scheme.Modules.restrictFunctor g).map (sheafExteriorTildeIso M q).inv =
    tilde.map (R := CommRingCat.of B)
      (ExteriorBaseChange.equiv A B M q).symm.toModuleIso.hom ≫
    (sheafExteriorTildeIso (ModuleCat.of B (B ⊗[A] M)) q).inv ≫
    sheafExteriorMap (sheafTildeRestrictIso A B M).inv q ≫
    (sheafExteriorRestrictIso g (tilde (R := CommRingCat.of A) M) q).inv := by
  let Rj := sheafExteriorRestrictIso g (tilde (R := CommRingCat.of A) M) q
  let TB := sheafExteriorTildeIso (ModuleCat.of B (B ⊗[A] M)) q
  have h := congrArg (fun z => z ≫ TB.inv ≫
    sheafExteriorMap (sheafTildeRestrictIso A B M).inv q ≫ Rj.inv)
    (exteriorRestrictTilde_conjugate A B M q)
  simp only [exteriorRestrictTildeLeft, TB, Rj, Category.assoc, Iso.hom_inv_id_assoc] at h
  simp only [← Category.assoc, ← sheafExteriorMap_comp, Iso.hom_inv_id,
    sheafExteriorMap_id, Category.comp_id] at h
  simpa only [Category.assoc] using h
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))
theorem sheafTildeRestrictIso_natural {M N : ModuleCat A} [IsOpenImmersion g]
    (a : M ⟶ N) :
    (Scheme.Modules.restrictFunctor g).map (tilde.map (R := CommRingCat.of A) a) ≫
      (sheafTildeRestrictIso A B N).hom =
    (sheafTildeRestrictIso A B M).hom ≫
      tilde.map (R := CommRingCat.of B) (ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B) a.hom)) := by
  apply (cancel_epi (sheafTildeRestrictIso A B M).inv).mp
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  apply tildeBaseChange_hom_ext A B M
  intro m
  change (sheafTildeRestrictIso A B N).hom.val.app (op ⊤)
    (((Scheme.Modules.restrictFunctor g).map (tilde.map (R := CommRingCat.of A) a)).val.app (op ⊤)
    ((sheafTildeRestrictIso A B M).inv.val.app (op ⊤)
      (tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M)) ⊤ (1 ⊗ₜ[A] m)))) = _
  rw [sheafTildeRestrictIso_inv_toOpen]
  change (sheafTildeRestrictIso A B N).hom.val.app (op ⊤)
    (((tilde (R := CommRingCat.of A) N).restrictAppIso g ⊤).inv
      ((tilde.map (R := CommRingCat.of A) a).val.app (op (g ''ᵁ ⊤))
        (tilde.toOpen (R := CommRingCat.of A) M (g ''ᵁ ⊤) m))) = _
  rw [show (tilde.map (R := CommRingCat.of A) a).val.app (op (g ''ᵁ ⊤))
      (tilde.toOpen (R := CommRingCat.of A) M (g ''ᵁ ⊤) m) =
      tilde.toOpen (R := CommRingCat.of A) N (g ''ᵁ ⊤) (a m) from
    ConcreteCategory.congr_hom (tilde.toOpen_map_app (R := CommRingCat.of A) a (g ''ᵁ ⊤)) m]
  rw [sheafTildeRestrictIso_hom_toOpen]
  exact (ConcreteCategory.congr_hom (tilde.toOpen_map_app (R := CommRingCat.of B)
    (ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.map
      (LinearMap.id : B →ₗ[B] B) a.hom)) ⊤) (1 ⊗ₜ[A] m)).symm
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))
private theorem tildeRestrictIso_adjoint_top (M : ModuleCat A) [IsOpenImmersion g]
    (m : M) :
    ((Scheme.Modules.restrictAdjunction g).homEquiv _ _
      (sheafTildeRestrictIso A B M).hom).val.app (op ⊤)
        ((tilde.isoTop (R := CommRingCat.of A) M).hom m) =
    (tilde.isoTop (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M))).hom
      (1 ⊗ₜ[A] m) := by
  rw [Adjunction.homEquiv_unit]
  change (sheafTildeRestrictIso A B M).hom.val.app (op ⊤)
    (((tilde (R := CommRingCat.of A) M).restrictAppIso g ⊤).inv
      ((tilde (R := CommRingCat.of A) M).val.map
        (homOfLE (show g ''ᵁ ⊤ ≤ ⊤ from le_top)).op
        (tilde.toOpen (R := CommRingCat.of A) M ⊤ m))) = _
  rw [show (tilde (R := CommRingCat.of A) M).val.map
      (homOfLE (show g ''ᵁ ⊤ ≤ ⊤ from le_top)).op
      (tilde.toOpen (R := CommRingCat.of A) M ⊤ m) =
      tilde.toOpen (R := CommRingCat.of A) M (g ''ᵁ ⊤) m from
    ConcreteCategory.congr_hom (tilde.toOpen_res (R := CommRingCat.of A) M ⊤
      (g ''ᵁ ⊤) (homOfLE le_top)) m]
  exact sheafTildeRestrictIso_hom_toOpen A B M ⊤ m
private theorem restrictUnitIso_adjoint_app {X Y : Scheme} (f : Y ⟶ X)
    [IsOpenImmersion f] (U : X.Opens) (a : X.presheaf.obj (op U)) :
    ((Scheme.Modules.restrictAdjunction f).homEquiv _ _
      (Scheme.Modules.restrictUnitIso f).hom).val.app (op U) a = f.app U a := by
  change (f.appIso (f ⁻¹ᵁ U)).hom
    (X.presheaf.map (homOfLE (f.image_preimage_le U)).op a) = f.app U a
  apply (ConcreteCategory.bijective_of_isIso (f.appIso (f ⁻¹ᵁ U)).inv).injective
  exact (ConcreteCategory.congr_hom (f.appIso (f ⁻¹ᵁ U)).hom_inv_id _).trans
    (ConcreteCategory.congr_hom (f.app_appIso_inv U) a).symm

private theorem tildeSelf_top {C : Type} [CommRing C] (a : C) :
    (tildeSelf (R := CommRingCat.of C)).hom.val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of C) (ModuleCat.of C C)).hom a) =
      (Scheme.ΓSpecIso (CommRingCat.of C)).inv a := rfl


theorem sheafTildeRestrictIso_unit [IsOpenImmersion g] :
    (sheafTildeRestrictIso A B (ModuleCat.of A A)).hom ≫
      tilde.map (R := CommRingCat.of B)
        (TensorProduct.AlgebraTensorModule.rid A B B).toModuleIso.hom ≫
      (tildeSelf (R := CommRingCat.of B)).hom =
    (Scheme.Modules.restrictFunctor g).map (tildeSelf (R := CommRingCat.of A)).hom ≫
      (Scheme.Modules.restrictUnitIso g).hom := by
  symm
  apply ((Scheme.Modules.restrictAdjunction
    (Spec.map (CommRingCat.ofHom (algebraMap A B)))).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  apply ((tilde.adjunction (R := CommRingCat.of A)).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change ((Scheme.Modules.restrictAdjunction
    (Spec.map (CommRingCat.ofHom (algebraMap A B)))).homEquiv _ _
      (Scheme.Modules.restrictUnitIso
        (Spec.map (CommRingCat.ofHom (algebraMap A B)))).hom).val.app (op ⊤)
      ((tildeSelf (R := CommRingCat.of A)).hom.val.app (op ⊤)
        ((tilde.isoTop (R := CommRingCat.of A) (ModuleCat.of A A)).hom a)) =
    (tildeSelf (R := CommRingCat.of B)).hom.val.app (op ⊤)
      ((tilde.map (R := CommRingCat.of B)
        (TensorProduct.AlgebraTensorModule.rid A B B).toModuleIso.hom).val.app (op ⊤)
        (((Scheme.Modules.restrictAdjunction g).homEquiv _ _
          (sheafTildeRestrictIso A B (ModuleCat.of A A)).hom).val.app (op ⊤)
          ((tilde.isoTop (R := CommRingCat.of A) (ModuleCat.of A A)).hom a)))
  have hl :=
    (congrArg
    (fun z =>
    ((Scheme.Modules.restrictAdjunction
    (Spec.map (CommRingCat.ofHom (algebraMap A B)))).homEquiv _ _
    (Scheme.Modules.restrictUnitIso
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).hom).val.app (op ⊤) z)
      (tildeSelf_top a)).trans
        (restrictUnitIso_adjoint_app (Spec.map (CommRingCat.ofHom (algebraMap A B))) ⊤
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a))
  have hr := (congrArg (fun z => (tilde.map (R := CommRingCat.of B)
    (TensorProduct.AlgebraTensorModule.rid A B B).toModuleIso.hom).val.app (op ⊤) z)
      (tildeRestrictIso_adjoint_top A B (ModuleCat.of A A) a)).trans
    (congrArg (fun f => f ((1 : B) ⊗ₜ[A] a))
      (tilde.toOpen_map_app (R := CommRingCat.of B)
        (TensorProduct.AlgebraTensorModule.rid A B B).toModuleIso.hom ⊤))
  have hr := congrArg (fun z => (tildeSelf (R := CommRingCat.of B)).hom.val.app (op ⊤) z) hr
  have he : (TensorProduct.AlgebraTensorModule.rid A B B) ((1 : B) ⊗ₜ[A] a) =
      algebraMap A B a := by simp [Algebra.smul_def]
  have hr := hr.trans (congrArg (fun b =>
    (tildeSelf (R := CommRingCat.of B)).hom.val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of B) (ModuleCat.of B B)).hom b)) he)
  have hr := hr.trans (tildeSelf_top (algebraMap A B a))
  have hn := (congrArg (fun f => f a)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap A B)))).symm
  exact hl.trans (hn.trans hr.symm)


theorem sheafTildeRestrictIso_inv_natural {M N : ModuleCat A} (a : M ⟶ N)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    (sheafTildeRestrictIso A B M).inv ≫
      (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
      (tilde.map (R := CommRingCat.of A) a) =
    tilde.map (R := CommRingCat.of B)
      (ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B) a.hom)) ≫
      (sheafTildeRestrictIso A B N).inv := by
  apply (Iso.cancel_iso_hom_left (sheafTildeRestrictIso A B M) _ _).mp
  apply (cancel_mono (sheafTildeRestrictIso A B N).hom).1
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
    using sheafTildeRestrictIso_natural A B a

theorem sheafTildeRestrictIso_inv_unit
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    (tildeSelf (R := CommRingCat.of B)).inv ≫
      tilde.map (R := CommRingCat.of B)
        (TensorProduct.AlgebraTensorModule.rid A B B).toModuleIso.inv ≫
      (sheafTildeRestrictIso A B (ModuleCat.of A A)).inv =
    (Scheme.Modules.restrictUnitIso
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).inv ≫
      (Scheme.Modules.restrictFunctor
        (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (tildeSelf (R := CommRingCat.of A)).inv := by
  let l := sheafTildeRestrictIso A B (ModuleCat.of A A) ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso
      (TensorProduct.AlgebraTensorModule.rid A B B).toModuleIso ≪≫
    tildeSelf (R := CommRingCat.of B)
  let r := (Scheme.Modules.restrictFunctor g).mapIso (tildeSelf (R := CommRingCat.of A)) ≪≫
    Scheme.Modules.restrictUnitIso g
  have h : l = r := Iso.ext (sheafTildeRestrictIso_unit A B)
  exact congrArg Iso.inv h

private theorem tildeRestrict_hom_ext (M : ModuleCat A)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    {P : (Spec (CommRingCat.of B)).Modules}
    (a b : (tilde (R := CommRingCat.of A) M).restrict
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) ⟶ P)
    (h : ∀ m, a.val.app (op ⊤)
        (((tilde (R := CommRingCat.of A) M).restrictAppIso
          (Spec.map (CommRingCat.ofHom (algebraMap A B))) ⊤).inv
          (tilde.toOpen (R := CommRingCat.of A) M
            ((Spec.map (CommRingCat.ofHom (algebraMap A B))) ''ᵁ ⊤) m)) =
      b.val.app (op ⊤)
        (((tilde (R := CommRingCat.of A) M).restrictAppIso
          (Spec.map (CommRingCat.ofHom (algebraMap A B))) ⊤).inv
          (tilde.toOpen (R := CommRingCat.of A) M
            ((Spec.map (CommRingCat.ofHom (algebraMap A B))) ''ᵁ ⊤) m))) : a = b := by
  apply (cancel_epi (sheafTildeRestrictIso A B M).inv).mp
  apply tildeBaseChange_hom_ext A B M
  intro m
  change a.val.app (op ⊤) ((sheafTildeRestrictIso A B M).inv.val.app (op ⊤)
      (tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M)) ⊤
        (1 ⊗ₜ[A] m))) =
    b.val.app (op ⊤) ((sheafTildeRestrictIso A B M).inv.val.app (op ⊤)
      (tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M)) ⊤
        (1 ⊗ₜ[A] m)))
  rw [sheafTildeRestrictIso_inv_toOpen A B M ⊤ m]
  exact h m

private theorem tildeRestrict_self_map (C : Type) [CommRing C] :
    Spec.map (CommRingCat.ofHom (algebraMap C C)) = 𝟙 (Spec (CommRingCat.of C)) := by
  change Spec.map (𝟙 (CommRingCat.of C)) = _
  exact Spec.map_id _

local instance tildeRestrict_self_open (C : Type) [CommRing C] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap C C))) := by
  rw [tildeRestrict_self_map C]
  infer_instance


theorem sheafTildeRestrictIso_id (M : ModuleCat A) :
    (sheafTildeRestrictIso A A M).hom ≫
      tilde.map (R := CommRingCat.of A) (TensorProduct.lid A M).toModuleIso.hom =
    ((Scheme.Modules.restrictFunctorCongr (tildeRestrict_self_map A)).app
      (tilde (R := CommRingCat.of A) M)).hom ≫
      Scheme.Modules.restrictFunctorId.hom.app (tilde (R := CommRingCat.of A) M) := by
  apply tildeRestrict_hom_ext A A M
  intro m
  have hg := congrArg (fun z => (tilde.map (R := CommRingCat.of A)
    (TensorProduct.lid A M).toModuleIso.hom).val.app (op ⊤) z)
      (sheafTildeRestrictIso_hom_toOpen A A M ⊤ m)
  have hm := congrArg (fun f => f ((1 : A) ⊗ₜ[A] m))
    (tilde.toOpen_map_app (R := CommRingCat.of A) (TensorProduct.lid A M).toModuleIso.hom ⊤)
  have hz : (TensorProduct.lid A M) ((1 : A) ⊗ₜ[A] m) = m := one_smul A m
  have hl := (hg.trans hm).trans
    (congrArg (fun z => tilde.toOpen (R := CommRingCat.of A) M ⊤ z) hz)
  refine hl.trans ?_
  symm
  let h0 : (⊤ : (Spec (CommRingCat.of A)).Opens) = 𝟙 (Spec (CommRingCat.of A)) ''ᵁ ⊤ := by simp
  let h1 : 𝟙 (Spec (CommRingCat.of A)) ''ᵁ ⊤ =
      Spec.map (CommRingCat.ofHom (algebraMap A A)) ''ᵁ ⊤ := by simp only [tildeRestrict_self_map A]
  change (tilde (R := CommRingCat.of A) M).val.map (eqToHom h0).op
    ((tilde (R := CommRingCat.of A) M).val.map (eqToHom h1).op
      (tilde.toOpen (R := CommRingCat.of A) M
        (Spec.map (CommRingCat.ofHom (algebraMap A A)) ''ᵁ ⊤) m)) =
      tilde.toOpen (R := CommRingCat.of A) M ⊤ m
  have hr1 := congrArg (fun f => f m) (tilde.toOpen_res (R := CommRingCat.of A) M
    (Spec.map (CommRingCat.ofHom (algebraMap A A)) ''ᵁ ⊤)
    (𝟙 (Spec (CommRingCat.of A)) ''ᵁ ⊤) (eqToHom h1))
  have hr2 := congrArg (fun f => f m) (tilde.toOpen_res (R := CommRingCat.of A) M
    (𝟙 (Spec (CommRingCat.of A)) ''ᵁ ⊤) ⊤ (eqToHom h0))
  exact (congrArg (fun z => (tilde (R := CommRingCat.of A) M).val.map
    (eqToHom h0).op z) hr1).trans hr2


theorem sheafTildeRestrictIso_inv_id (M : ModuleCat A) :
    tilde.map (R := CommRingCat.of A) (TensorProduct.lid A M).toModuleIso.inv ≫
      (sheafTildeRestrictIso A A M).inv =
    Scheme.Modules.restrictFunctorId.inv.app (tilde (R := CommRingCat.of A) M) ≫
      ((Scheme.Modules.restrictFunctorCongr (tildeRestrict_self_map A)).app
        (tilde (R := CommRingCat.of A) M)).inv := by
  let a := sheafTildeRestrictIso A A M ≪≫
    (tilde.functor (CommRingCat.of A)).mapIso (TensorProduct.lid A M).toModuleIso
  let b := (Scheme.Modules.restrictFunctorCongr (tildeRestrict_self_map A)).app
    (tilde (R := CommRingCat.of A) M) ≪≫ Scheme.Modules.restrictFunctorId.app
      (tilde (R := CommRingCat.of A) M)
  have h : a = b := Iso.ext (sheafTildeRestrictIso_id A M)
  exact congrArg Iso.inv h
variable (C : Type) [CommRing C] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

private theorem tildeRestrict_comp_map : (Spec.map (CommRingCat.ofHom (algebraMap B C))) ≫
    (Spec.map (CommRingCat.ofHom (algebraMap A B))) =
    (Spec.map (CommRingCat.ofHom (algebraMap A C))) := by
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact (IsScalarTower.algebraMap_apply A B C a).symm

private theorem tildeRestrict_comp_open [IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B C)))] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A C))) := by
  rw [← tildeRestrict_comp_map A B C]
  infer_instance

theorem sheafTildeRestrictIso_comp (M : ModuleCat A) [IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B C)))] :
    letI := tildeRestrict_comp_open A B C
    ((Scheme.Modules.restrictFunctorCongr (tildeRestrict_comp_map A B C).symm).app
      (tilde (R := CommRingCat.of A) M)).hom ≫
    (Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap B C)))
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).hom.app (tilde (R := CommRingCat.of A) M) ≫
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap B C)))).map
    (sheafTildeRestrictIso A B M).hom ≫
    (sheafTildeRestrictIso B C (ModuleCat.of B (B ⊗[A] M))).hom ≫
    tilde.map (R := CommRingCat.of C)
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C M).toModuleIso.hom =
    (sheafTildeRestrictIso A C M).hom := by
  let := tildeRestrict_comp_open A B C
  let F := tilde (R := CommRingCat.of A) M
  let FB := tilde (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M))
  let FC := tilde (R := CommRingCat.of C) (ModuleCat.of C (C ⊗[B] (B ⊗[A] M)))
  let FT := tilde (R := CommRingCat.of C) (ModuleCat.of C (C ⊗[A] M))
  let c0 : (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A C)))).obj F ⟶
      (Scheme.Modules.restrictFunctor ((Spec.map (CommRingCat.ofHom (algebraMap B C))) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap A B))))).obj F :=
    ((Scheme.Modules.restrictFunctorCongr (tildeRestrict_comp_map A B C).symm).app F).hom
  let c1 : (Scheme.Modules.restrictFunctor ((Spec.map (CommRingCat.ofHom (algebraMap B C))) ≫
    (Spec.map (CommRingCat.ofHom (algebraMap A B))))).obj F ⟶
      (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap B C)))).obj
      ((Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj F) :=
    (Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap B C)))
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).hom.app F
  let c2 : (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap B C)))).obj
    ((Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj F) ⟶
      (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap B C)))).obj FB :=
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap B C)))).map
    (sheafTildeRestrictIso A B M).hom
  let c3 : (Scheme.Modules.restrictFunctor
    (Spec.map (CommRingCat.ofHom (algebraMap B C)))).obj FB ⟶ FC :=
    (sheafTildeRestrictIso B C (ModuleCat.of B (B ⊗[A] M))).hom
  let c4 : FC ⟶ FT := tilde.map (R := CommRingCat.of C)
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C M).toModuleIso.hom
  change c0 ≫ c1 ≫ c2 ≫ c3 ≫ c4 = (sheafTildeRestrictIso A C M).hom
  apply tildeRestrict_hom_ext A C M
  intro m
  change c4.val.app (op ⊤) (c3.val.app (op ⊤) (c2.val.app (op ⊤)
    (c1.val.app (op ⊤) (c0.val.app (op ⊤)
      (((tilde (R := CommRingCat.of A) M).restrictAppIso
        (Spec.map (CommRingCat.ofHom (algebraMap A C))) ⊤).inv
        (tilde.toOpen (R := CommRingCat.of A) M
          ((Spec.map (CommRingCat.ofHom (algebraMap A C))) ''ᵁ ⊤) m)))))) =
    (sheafTildeRestrictIso A C M).hom.val.app (op ⊤)
      (((tilde (R := CommRingCat.of A) M).restrictAppIso
        (Spec.map (CommRingCat.ofHom (algebraMap A C))) ⊤).inv
        (tilde.toOpen (R := CommRingCat.of A) M
          ((Spec.map (CommRingCat.ofHom (algebraMap A C))) ''ᵁ ⊤) m))
  let h0 : ((Spec.map (CommRingCat.ofHom (algebraMap B C))) ≫
    (Spec.map (CommRingCat.ofHom (algebraMap A B)))) ''ᵁ (⊤ : (Spec (CommRingCat.of C)).Opens) =
    (Spec.map (CommRingCat.ofHom (algebraMap A C))) ''ᵁ ⊤ := by
    simp only [tildeRestrict_comp_map A B C]
  let h1 : (Spec.map (CommRingCat.ofHom (algebraMap A B))) ''ᵁ
    (Spec.map (CommRingCat.ofHom (algebraMap B C))) ''ᵁ (⊤ : (Spec (CommRingCat.of C)).Opens) =
    ((Spec.map (CommRingCat.ofHom (algebraMap B C))) ≫
    (Spec.map (CommRingCat.ofHom (algebraMap A B)))) ''ᵁ ⊤ :=
    (Scheme.Hom.comp_image (Spec.map (CommRingCat.ofHom (algebraMap B C)))
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) ⊤).symm
  have hs : c1.val.app (op ⊤) (c0.val.app (op ⊤)
    (((tilde (R := CommRingCat.of A) M).restrictAppIso
      (Spec.map (CommRingCat.ofHom (algebraMap A C))) ⊤).inv
      (tilde.toOpen (R := CommRingCat.of A) M
        ((Spec.map (CommRingCat.ofHom (algebraMap A C))) ''ᵁ ⊤) m))) =
      ((tilde (R := CommRingCat.of A) M).restrictAppIso
        (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        ((Spec.map (CommRingCat.ofHom (algebraMap B C))) ''ᵁ ⊤)).inv
        (tilde.toOpen (R := CommRingCat.of A) M ((Spec.map (CommRingCat.ofHom (algebraMap A B))) ''ᵁ
          (Spec.map (CommRingCat.ofHom (algebraMap B C))) ''ᵁ ⊤) m) := by
    change (tilde (R := CommRingCat.of A) M).val.map (eqToHom h1).op
      ((tilde (R := CommRingCat.of A) M).val.map (eqToHom h0).op
        (tilde.toOpen (R := CommRingCat.of A) M
          ((Spec.map (CommRingCat.ofHom (algebraMap A C))) ''ᵁ ⊤) m)) =
      tilde.toOpen (R := CommRingCat.of A) M ((Spec.map (CommRingCat.ofHom (algebraMap A B))) ''ᵁ
        (Spec.map (CommRingCat.ofHom (algebraMap B C))) ''ᵁ ⊤) m
    have hs0 := congrArg (fun a => a m) (tilde.toOpen_res (R := CommRingCat.of A) M
      ((Spec.map (CommRingCat.ofHom (algebraMap A C))) ''ᵁ ⊤)
      (((Spec.map (CommRingCat.ofHom (algebraMap B C))) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))) ''ᵁ ⊤) (eqToHom h0))
    have hs1 := congrArg (fun a => a m) (tilde.toOpen_res (R := CommRingCat.of A) M
      (((Spec.map (CommRingCat.ofHom (algebraMap B C))) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap A B)))) ''ᵁ ⊤)
        ((Spec.map (CommRingCat.ofHom (algebraMap A B))) ''ᵁ
        (Spec.map (CommRingCat.ofHom (algebraMap B C))) ''ᵁ ⊤) (eqToHom h1))
    exact (congrArg (fun z => (tilde (R := CommRingCat.of A) M).val.map
      (eqToHom h1).op z) hs0).trans hs1
  have hab := (congrArg (fun z => c2.val.app (op ⊤) z) hs).trans
      (sheafTildeRestrictIso_hom_toOpen A B M
        ((Spec.map (CommRingCat.ofHom (algebraMap B C))) ''ᵁ ⊤) m)
  have hbc := (congrArg (fun z => c3.val.app (op ⊤) z) hab).trans
      (sheafTildeRestrictIso_hom_toOpen B C (ModuleCat.of B (B ⊗[A] M)) ⊤
        ((1 : B) ⊗ₜ[A] m))
  have hmap := congrArg (fun a => a ((1 : C) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m)))
    (tilde.toOpen_map_app (R := CommRingCat.of C)
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C M).toModuleIso.hom ⊤)
  have hc : TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C M
      ((1 : C) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m)) = (1 : C) ⊗ₜ[A] m := by
    change ((1 : B) • (1 : C)) ⊗ₜ[A] m = _
    rw [one_smul]
  have hl := ((congrArg (fun z => c4.val.app (op ⊤) z) hbc).trans hmap).trans
        (congrArg (fun z => tilde.toOpen (R := CommRingCat.of C)
          (ModuleCat.of C (C ⊗[A] M)) ⊤ z) hc)
  exact hl.trans (sheafTildeRestrictIso_hom_toOpen A C M ⊤ m).symm


theorem sheafTildeRestrictIso_inv_comp (M : ModuleCat A)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B C)))] :
    letI := tildeRestrict_comp_open A B C
    (sheafTildeRestrictIso A C M).inv =
    tilde.map (R := CommRingCat.of C)
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C M).toModuleIso.inv ≫
    (sheafTildeRestrictIso B C (ModuleCat.of B (B ⊗[A] M))).inv ≫
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap B C)))).map
    (sheafTildeRestrictIso A B M).inv ≫
    (Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap B C)))
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).inv.app (tilde (R := CommRingCat.of A) M) ≫
    ((Scheme.Modules.restrictFunctorCongr (tildeRestrict_comp_map A B C).symm).app
      (tilde (R := CommRingCat.of A) M)).inv := by
  let := tildeRestrict_comp_open A B C
  let e := (Scheme.Modules.restrictFunctorCongr (tildeRestrict_comp_map A B C).symm).app
      (tilde (R := CommRingCat.of A) M) ≪≫
    (Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap B C)))
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).app (tilde (R := CommRingCat.of A) M) ≪≫
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap B C)))).mapIso
    (sheafTildeRestrictIso A B M) ≪≫
    sheafTildeRestrictIso B C (ModuleCat.of B (B ⊗[A] M)) ≪≫
    (tilde.functor (CommRingCat.of C)).mapIso
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C M).toModuleIso
  have h : e = sheafTildeRestrictIso A C M := Iso.ext (sheafTildeRestrictIso_comp A B C M)
  exact (congrArg Iso.inv h).symm

end Projective.GeometricCohomology


noncomputable section
open CategoryTheory AlgebraicGeometry Opposite ExteriorAlgebra
open scoped TensorProduct
namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

theorem sheafTensorTildeIso_chart {X : Scheme} (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] (F G : X.Modules)
    (M N : ModuleCat A)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M)
    (eG : G.restrict i ≅ tilde (R := CommRingCat.of A) N) :
    (Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) i).hom.app
    (sheafTensor F G) ≫
      (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        ((sheafTensorRestrictIso i F G).hom ≫ sheafTensorMap eF.hom eG.hom ≫
          (sheafTensorTildeIso M N).hom) ≫
      (sheafTildeRestrictIso A B (ModuleCat.of A (M ⊗[A] N))).hom =
    (sheafTensorRestrictIso ((Spec.map (CommRingCat.ofHom (algebraMap A B))) ≫ i) F G).hom ≫
      sheafTensorMap
        ((Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap A B)))
          i).hom.app F ≫
          (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
          eF.hom ≫ (sheafTildeRestrictIso A B M).hom)
        ((Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap A B)))
          i).hom.app G ≫
          (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
          eG.hom ≫ (sheafTildeRestrictIso A B N).hom) ≫
      (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] M)) (ModuleCat.of B (B ⊗[A] N))).hom ≫
      tilde.map (R := CommRingCat.of B)
        (TensorProduct.AlgebraTensorModule.distribBaseChange A B M N).symm.toModuleIso.hom := by
  rw [Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [sheafTensorTildeIso_open]
  rw [← Category.assoc ((Scheme.Modules.restrictFunctor
    (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map (sheafTensorMap eF.hom eG.hom)),
    sheafTensorRestrictIso_natural]
  simp only [← Category.assoc]
  have hc := sheafTensorRestrictIso_comp
    (Spec.map (CommRingCat.ofHom (algebraMap A B))) i F G
  simp only [← Category.assoc] at hc
  rw [hc]
  simp only [Category.assoc, sheafTensorMap_comp]

theorem sheafExteriorTildeIso_chart {X : Scheme} (i : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion i]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] (F : X.Modules)
    (M : ModuleCat A) (q : Nat)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :
    (Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) i).hom.app
    (sheafExterior F q) ≫
      (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        ((sheafExteriorRestrictIso i F q).hom ≫ sheafExteriorMap eF.hom q ≫
          (sheafExteriorTildeIso M q).hom) ≫
      (sheafTildeRestrictIso A B (M.exteriorPower q)).hom =
    (sheafExteriorRestrictIso ((Spec.map (CommRingCat.ofHom (algebraMap A B))) ≫ i) F q).hom ≫
      sheafExteriorMap
        ((Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap A B)))
          i).hom.app F ≫
          (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
          eF.hom ≫ (sheafTildeRestrictIso A B M).hom) q ≫
      (sheafExteriorTildeIso (ModuleCat.of B (B ⊗[A] M)) q).hom ≫
      tilde.map (R := CommRingCat.of B)
        (Projective.ExteriorBaseChange.equiv A B M q).toModuleIso.hom := by
  rw [Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [sheafExteriorTildeIso_open]
  rw [← Category.assoc ((Scheme.Modules.restrictFunctor
    (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map (sheafExteriorMap eF.hom q)),
    sheafExteriorRestrictIso_natural]
  simp only [← Category.assoc]
  have hc := sheafExteriorRestrictIso_comp
    (Spec.map (CommRingCat.ofHom (algebraMap A B))) i F q
  simp only [← Category.assoc] at hc
  rw [hc]
  simp only [Category.assoc, sheafExteriorMap_comp]


def sheafTensorMapIso {Y : Scheme} {F F' G G' : Y.Modules}
    (a : F ≅ F') (b : G ≅ G') : sheafTensor F G ≅ sheafTensor F' G' where
  hom := sheafTensorMap a.hom b.hom
  inv := sheafTensorMap a.inv b.inv
  hom_inv_id := by
    rw [← sheafTensorMap_comp, Iso.hom_inv_id, Iso.hom_inv_id, sheafTensorMap_id]
  inv_hom_id := by
    rw [← sheafTensorMap_comp, Iso.inv_hom_id, Iso.inv_hom_id, sheafTensorMap_id]

def sheafTensorAffineChartIso {X : Scheme} (i : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion i] (F G : X.Modules) (M N : ModuleCat A)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M)
    (eG : G.restrict i ≅ tilde (R := CommRingCat.of A) N) :=
  sheafTensorRestrictIso i F G ≪≫ sheafTensorMapIso eF eG ≪≫ sheafTensorTildeIso M N

def sheafExteriorAffineChartIso {X : Scheme} (i : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion i] (F : X.Modules) (M : ModuleCat A) (q : Nat)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :=
  sheafExteriorRestrictIso i F q ≪≫ sheafExteriorMapIso eF q ≪≫ sheafExteriorTildeIso M q

def sheafTildeRefinedChartIso {X : Scheme} (i : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    (F : X.Modules) (M : ModuleCat A)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :=
  (Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) i).app F ≪≫
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso eF ≪≫
      sheafTildeRestrictIso A B M

theorem sheafTensorTildeIso_chart_iso {X : Scheme} (i : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    (F G : X.Modules) (M N : ModuleCat A)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M)
    (eG : G.restrict i ≅ tilde (R := CommRingCat.of A) N) :
    (Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) i).app
        (sheafTensor F G) ≪≫
      (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (sheafTensorAffineChartIso A i F G M N eF eG) ≪≫
      sheafTildeRestrictIso A B (ModuleCat.of A (M ⊗[A] N)) =
    sheafTensorAffineChartIso B ((Spec.map (CommRingCat.ofHom (algebraMap A B))) ≫ i) F G
      (ModuleCat.of B (B ⊗[A] M)) (ModuleCat.of B (B ⊗[A] N))
      (sheafTildeRefinedChartIso A B i F M eF) (sheafTildeRefinedChartIso A B i G N eG) ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso
      (TensorProduct.AlgebraTensorModule.distribBaseChange A B M N).symm.toModuleIso := by
  apply Iso.ext
  exact sheafTensorTildeIso_chart A B i F G M N eF eG

theorem sheafExteriorTildeIso_chart_iso {X : Scheme} (i : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    (F : X.Modules) (M : ModuleCat A) (q : Nat)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :
    (Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) i).app
        (sheafExterior F q) ≪≫
      (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (sheafExteriorAffineChartIso A i F M q eF) ≪≫
      sheafTildeRestrictIso A B (M.exteriorPower q) =
    sheafExteriorAffineChartIso B ((Spec.map (CommRingCat.ofHom (algebraMap A B))) ≫ i) F
      (ModuleCat.of B (B ⊗[A] M)) q (sheafTildeRefinedChartIso A B i F M eF) ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso
      (Projective.ExteriorBaseChange.equiv A B M q).toModuleIso := by
  apply Iso.ext
  exact sheafExteriorTildeIso_chart A B i F M q eF


private theorem restrictFunctorCongr_refl_hom {X Y : Scheme} (u : Y ⟶ X) [IsOpenImmersion u]
    (F : X.Modules) : (Scheme.Modules.restrictFunctorCongr (rfl : u = u)).hom.app F = 𝟙 _ := by
  ext U m
  change F.val.map (𝟙 (op (u ''ᵁ U))) m = m
  simp

theorem sheafTensorTildeIso_common_chart {X : Scheme} (u v : Spec (CommRingCat.of B) ⟶ X)
    [IsOpenImmersion u] [IsOpenImmersion v] (h : u = v)
    (F G : X.Modules) (M N M' N' : ModuleCat B)
    (aF : F.restrict u ≅ tilde (R := CommRingCat.of B) M)
    (aG : G.restrict u ≅ tilde (R := CommRingCat.of B) N)
    (bF : F.restrict v ≅ tilde (R := CommRingCat.of B) M')
    (bG : G.restrict v ≅ tilde (R := CommRingCat.of B) N') :
    sheafTensorAffineChartIso B u F G M N aF aG ≪≫ (sheafTensorTildeIso M N).symm ≪≫
      sheafTensorMapIso (aF.symm ≪≫ (Scheme.Modules.restrictFunctorCongr h).app F ≪≫ bF)
        (aG.symm ≪≫ (Scheme.Modules.restrictFunctorCongr h).app G ≪≫ bG) ≪≫
      sheafTensorTildeIso M' N' =
    (Scheme.Modules.restrictFunctorCongr h).app (sheafTensor F G) ≪≫
      sheafTensorAffineChartIso B v F G M' N' bF bG := by
  subst v
  apply Iso.ext
  simp only [sheafTensorAffineChartIso, Iso.trans_hom, Iso.symm_hom, sheafTensorMapIso,
    Iso.app_hom, restrictFunctorCongr_refl_hom, Category.id_comp,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (sheafTensorMap aF.hom aG.hom), ← sheafTensorMap_comp]
  simp only [Iso.hom_inv_id_assoc]

theorem sheafExteriorTildeIso_common_chart {X : Scheme} (u v : Spec (CommRingCat.of B) ⟶ X)
    [IsOpenImmersion u] [IsOpenImmersion v] (h : u = v)
    (F : X.Modules) (M M' : ModuleCat B) (q : Nat)
    (aF : F.restrict u ≅ tilde (R := CommRingCat.of B) M)
    (bF : F.restrict v ≅ tilde (R := CommRingCat.of B) M') :
    sheafExteriorAffineChartIso B u F M q aF ≪≫ (sheafExteriorTildeIso M q).symm ≪≫
      sheafExteriorMapIso (aF.symm ≪≫ (Scheme.Modules.restrictFunctorCongr h).app F ≪≫ bF) q ≪≫
      sheafExteriorTildeIso M' q =
    (Scheme.Modules.restrictFunctorCongr h).app (sheafExterior F q) ≪≫
      sheafExteriorAffineChartIso B v F M' q bF := by
  subst v
  apply Iso.ext
  simp only [sheafExteriorAffineChartIso, Iso.trans_hom, Iso.symm_hom, sheafExteriorMapIso,
    Iso.app_hom, restrictFunctorCongr_refl_hom, Category.id_comp,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (sheafExteriorMap aF.hom q), ← sheafExteriorMap_comp]
  simp only [Iso.hom_inv_id_assoc]

theorem sheafTensorTildeIso_chart_iso_inv {X : Scheme} (i : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    (F G : X.Modules) (M N : ModuleCat A)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M)
    (eG : G.restrict i ≅ tilde (R := CommRingCat.of A) N) :
    ((Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) i).app
        (sheafTensor F G) ≪≫
      (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (sheafTensorAffineChartIso A i F G M N eF eG) ≪≫
      sheafTildeRestrictIso A B (ModuleCat.of A (M ⊗[A] N))).inv =
    (sheafTensorAffineChartIso B ((Spec.map (CommRingCat.ofHom (algebraMap A B))) ≫ i) F G
      (ModuleCat.of B (B ⊗[A] M)) (ModuleCat.of B (B ⊗[A] N))
      (sheafTildeRefinedChartIso A B i F M eF) (sheafTildeRefinedChartIso A B i G N eG) ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso
      (TensorProduct.AlgebraTensorModule.distribBaseChange A B M N).symm.toModuleIso).inv := by
  exact congrArg Iso.inv (sheafTensorTildeIso_chart_iso A B i F G M N eF eG)

theorem sheafExteriorTildeIso_chart_iso_inv {X : Scheme} (i : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    (F : X.Modules) (M : ModuleCat A) (q : Nat)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :
    ((Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) i).app
        (sheafExterior F q) ≪≫
      (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (sheafExteriorAffineChartIso A i F M q eF) ≪≫
      sheafTildeRestrictIso A B (M.exteriorPower q)).inv =
    (sheafExteriorAffineChartIso B ((Spec.map (CommRingCat.ofHom (algebraMap A B))) ≫ i) F
      (ModuleCat.of B (B ⊗[A] M)) q (sheafTildeRefinedChartIso A B i F M eF) ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso
      (Projective.ExteriorBaseChange.equiv A B M q).toModuleIso).inv := by
  exact congrArg Iso.inv (sheafExteriorTildeIso_chart_iso A B i F M q eF)

theorem sheafTensorTildeIso_common_chart_inv {X : Scheme} (u v : Spec (CommRingCat.of B) ⟶ X)
    [IsOpenImmersion u] [IsOpenImmersion v] (h : u = v)
    (F G : X.Modules) (M N M' N' : ModuleCat B)
    (aF : F.restrict u ≅ tilde (R := CommRingCat.of B) M)
    (aG : G.restrict u ≅ tilde (R := CommRingCat.of B) N)
    (bF : F.restrict v ≅ tilde (R := CommRingCat.of B) M')
    (bG : G.restrict v ≅ tilde (R := CommRingCat.of B) N') :
    (sheafTensorAffineChartIso B u F G M N aF aG ≪≫ (sheafTensorTildeIso M N).symm ≪≫
      sheafTensorMapIso (aF.symm ≪≫ (Scheme.Modules.restrictFunctorCongr h).app F ≪≫ bF)
        (aG.symm ≪≫ (Scheme.Modules.restrictFunctorCongr h).app G ≪≫ bG) ≪≫
      sheafTensorTildeIso M' N').inv =
    ((Scheme.Modules.restrictFunctorCongr h).app (sheafTensor F G) ≪≫
      sheafTensorAffineChartIso B v F G M' N' bF bG).inv := by
  exact congrArg Iso.inv (sheafTensorTildeIso_common_chart B u v h F G M N M' N' aF aG bF bG)

theorem sheafExteriorTildeIso_common_chart_inv {X : Scheme} (u v : Spec (CommRingCat.of B) ⟶ X)
    [IsOpenImmersion u] [IsOpenImmersion v] (h : u = v)
    (F : X.Modules) (M M' : ModuleCat B) (q : Nat)
    (aF : F.restrict u ≅ tilde (R := CommRingCat.of B) M)
    (bF : F.restrict v ≅ tilde (R := CommRingCat.of B) M') :
    (sheafExteriorAffineChartIso B u F M q aF ≪≫ (sheafExteriorTildeIso M q).symm ≪≫
      sheafExteriorMapIso (aF.symm ≪≫ (Scheme.Modules.restrictFunctorCongr h).app F ≪≫ bF) q ≪≫
      sheafExteriorTildeIso M' q).inv =
    ((Scheme.Modules.restrictFunctorCongr h).app (sheafExterior F q) ≪≫
      sheafExteriorAffineChartIso B v F M' q bF).inv := by
  exact congrArg Iso.inv (sheafExteriorTildeIso_common_chart B u v h F M M' q aF bF)


section CommonCanonicalRefinements
omit [Algebra A B]
variable (C : Type) [CommRing C] [Algebra A C] [Algebra B C]
variable {X : Scheme} (i : Spec (CommRingCat.of A) ⟶ X)
  (j : Spec (CommRingCat.of B) ⟶ X)
variable [IsOpenImmersion i] [IsOpenImmersion j]
variable [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A C)))]
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B C)))]
variable (h : Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ i =
  Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ j)

def sheafTildeChartTransitionIso (F : X.Modules) (M : ModuleCat A) (N : ModuleCat B)
    (a : F.restrict i ≅ tilde (R := CommRingCat.of A) M)
    (b : F.restrict j ≅ tilde (R := CommRingCat.of B) N) :=
  (sheafTildeRefinedChartIso A C i F M a).symm ≪≫
    (Scheme.Modules.restrictFunctorCongr h).app F ≪≫ sheafTildeRefinedChartIso B C j F N b

theorem sheafTensorTildeIso_common_refinement (F G : X.Modules)
    (M N : ModuleCat A) (M' N' : ModuleCat B)
    (aF : F.restrict i ≅ tilde (R := CommRingCat.of A) M)
    (aG : G.restrict i ≅ tilde (R := CommRingCat.of A) N)
    (bF : F.restrict j ≅ tilde (R := CommRingCat.of B) M')
    (bG : G.restrict j ≅ tilde (R := CommRingCat.of B) N') :
    sheafTensorAffineChartIso C (Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ i) F G
      (ModuleCat.of C (C ⊗[A] M)) (ModuleCat.of C (C ⊗[A] N))
      (sheafTildeRefinedChartIso A C i F M aF) (sheafTildeRefinedChartIso A C i G N aG) ≪≫
    (sheafTensorTildeIso (ModuleCat.of C (C ⊗[A] M))
      (ModuleCat.of C (C ⊗[A] N))).symm ≪≫
    sheafTensorMapIso (sheafTildeChartTransitionIso A B C i j h F M M' aF bF)
      (sheafTildeChartTransitionIso A B C i j h G N N' aG bG) ≪≫
    sheafTensorTildeIso (ModuleCat.of C (C ⊗[B] M')) (ModuleCat.of C (C ⊗[B] N')) =
    (Scheme.Modules.restrictFunctorCongr h).app (sheafTensor F G) ≪≫
    sheafTensorAffineChartIso C (Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ j) F G
      (ModuleCat.of C (C ⊗[B] M')) (ModuleCat.of C (C ⊗[B] N'))
      (sheafTildeRefinedChartIso B C j F M' bF) (sheafTildeRefinedChartIso B C j G N' bG) := by
  exact sheafTensorTildeIso_common_chart C _ _ h F G _ _ _ _ _ _ _ _

theorem sheafExteriorTildeIso_common_refinement (F : X.Modules)
    (M : ModuleCat A) (M' : ModuleCat B) (q : Nat)
    (aF : F.restrict i ≅ tilde (R := CommRingCat.of A) M)
    (bF : F.restrict j ≅ tilde (R := CommRingCat.of B) M') :
    sheafExteriorAffineChartIso C (Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ i) F
      (ModuleCat.of C (C ⊗[A] M)) q (sheafTildeRefinedChartIso A C i F M aF) ≪≫
    (sheafExteriorTildeIso (ModuleCat.of C (C ⊗[A] M)) q).symm ≪≫
    sheafExteriorMapIso (sheafTildeChartTransitionIso A B C i j h F M M' aF bF) q ≪≫
    sheafExteriorTildeIso (ModuleCat.of C (C ⊗[B] M')) q =
    (Scheme.Modules.restrictFunctorCongr h).app (sheafExterior F q) ≪≫
    sheafExteriorAffineChartIso C (Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ j) F
      (ModuleCat.of C (C ⊗[B] M')) q (sheafTildeRefinedChartIso B C j F M' bF) := by
  exact sheafExteriorTildeIso_common_chart C _ _ h F _ _ q _ _

end CommonCanonicalRefinements

theorem exists_affine_common_refinement {X Y Z : Scheme} (i : Y ⟶ X) (j : Z ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion j] (x : X)
    (hx : x ∈ i.opensRange ⊓ j.opensRange) :
    ∃ (C : CommRingCat) (w : Spec C ⟶ X) (k : Spec C ⟶ Y) (l : Spec C ⟶ Z),
      IsOpenImmersion w ∧ IsOpenImmersion k ∧ IsOpenImmersion l ∧
      x ∈ Set.range w ∧ k ≫ i = w ∧ l ≫ j = w := by
  obtain ⟨C, w, hw, hxw, hsub⟩ := Scheme.exists_affine_mem_range_and_range_subset hx
  let := hw
  have hi : Set.range w ⊆ Set.range i := fun _ hz => (hsub hz).1
  have hj : Set.range w ⊆ Set.range j := fun _ hz => (hsub hz).2
  let k := IsOpenImmersion.lift i w hi
  let l := IsOpenImmersion.lift j w hj
  have hk : k ≫ i = w := IsOpenImmersion.lift_fac i w hi
  have hl : l ≫ j = w := IsOpenImmersion.lift_fac j w hj
  have : IsOpenImmersion (k ≫ i) := hk.symm ▸ hw
  have : IsOpenImmersion (l ≫ j) := hl.symm ▸ hw
  exact ⟨C, w, k, l, hw, IsOpenImmersion.of_comp k i,
    IsOpenImmersion.of_comp l j, hxw, hk, hl⟩
end Projective.GeometricCohomology

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite ExteriorAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Projective.GeometricCohomology
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

theorem sheafExteriorTildeIso_open_wedge (M : ModuleCat A) (p q : Nat)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    let mu := ModuleCat.ofHom (TensorProduct.lift
      (DirectSum.gMulLHom A (fun n : Nat => ⋀[A]^n M) (i := p) (j := q)))
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafExteriorWedge (tilde (R := CommRingCat.of A) M) p q) ≫
      (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafExteriorTildeIso M (p + q)).hom ≫
      (sheafTildeRestrictIso A B (M.exteriorPower (p + q))).hom =
    (sheafTensorRestrictIso (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (sheafExterior (tilde (R := CommRingCat.of A) M) p)
      (sheafExterior (tilde (R := CommRingCat.of A) M) q)).hom ≫
    sheafTensorMap
      ((Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafExteriorTildeIso M p).hom ≫ (sheafTildeRestrictIso A B (M.exteriorPower p)).hom)
      ((Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafExteriorTildeIso M q).hom ≫ (sheafTildeRestrictIso A B (M.exteriorPower q)).hom) ≫
    (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] M.exteriorPower p))
      (ModuleCat.of B (B ⊗[A] M.exteriorPower q))).hom ≫
    tilde.map (R := CommRingCat.of B)
      (TensorProduct.AlgebraTensorModule.distribBaseChange A B (M.exteriorPower p)
        (M.exteriorPower q)).symm.toModuleIso.hom ≫
    tilde.map (R := CommRingCat.of B) (ModuleCat.ofHom
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B) mu.hom)) := by
  dsimp only
  rw [← Functor.map_comp_assoc, sheafExteriorTildeIso_wedge, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  have hn := sheafTildeRestrictIso_natural A B
    (M := ModuleCat.of A (M.exteriorPower p ⊗[A] M.exteriorPower q))
    (N := M.exteriorPower (p + q)) (ModuleCat.ofHom (TensorProduct.lift
      (DirectSum.gMulLHom A (fun n : Nat => ⋀[A]^n M) (i := p) (j := q))))
  rw [hn]
  rw [← Category.assoc ((Scheme.Modules.restrictFunctor
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafTensorTildeIso (M.exteriorPower p) (M.exteriorPower q)).hom),
    sheafTensorTildeIso_open]
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.restrictFunctor
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafTensorMap (sheafExteriorTildeIso M p).hom (sheafExteriorTildeIso M q).hom)),
    sheafTensorRestrictIso_natural]
  simp only [Category.assoc, sheafTensorMap_comp]

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

def sheafExteriorTildeRestrictionIso (M : ModuleCat A) (q : Nat)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :=
  (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
    (sheafExteriorTildeIso M q) ≪≫ sheafTildeRestrictIso A B (M.exteriorPower q)

def sheafExteriorTildeWedgeRestrictionIso (M : ModuleCat A) (p q : Nat)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :=
  sheafTensorRestrictIso (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (sheafExterior (tilde (R := CommRingCat.of A) M) p)
      (sheafExterior (tilde (R := CommRingCat.of A) M) q) ≪≫
    sheafTensorMapIso (sheafExteriorTildeRestrictionIso A B M p)
      (sheafExteriorTildeRestrictionIso A B M q) ≪≫
    sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] M.exteriorPower p))
      (ModuleCat.of B (B ⊗[A] M.exteriorPower q)) ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso
      (TensorProduct.AlgebraTensorModule.distribBaseChange A B (M.exteriorPower p)
        (M.exteriorPower q)).symm.toModuleIso

theorem sheafExteriorTildeIso_inv_open_wedge (M : ModuleCat A) (p q : Nat)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    let mu := ModuleCat.ofHom (TensorProduct.lift
      (DirectSum.gMulLHom A (fun n : Nat => ⋀[A]^n M) (i := p) (j := q)))
    (sheafExteriorTildeWedgeRestrictionIso A B M p q).inv ≫
      (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafExteriorWedge (tilde (R := CommRingCat.of A) M) p q) =
    tilde.map (R := CommRingCat.of B) (ModuleCat.ofHom
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B) mu.hom)) ≫
      (sheafExteriorTildeRestrictionIso A B M (p + q)).inv := by
  dsimp only
  apply (cancel_epi (sheafExteriorTildeWedgeRestrictionIso A B M p q).hom).mp
  apply (cancel_mono (sheafExteriorTildeRestrictionIso A B M (p + q)).hom).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact sheafExteriorTildeIso_open_wedge A B M p q

variable {X : Scheme} (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]

def sheafExteriorTildeWedgeChartIso (F : X.Modules) (M : ModuleCat A) (p q : Nat)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :=
  sheafTensorRestrictIso i (sheafExterior F p) (sheafExterior F q) ≪≫
    sheafTensorMapIso (sheafExteriorAffineChartIso A i F M p eF)
      (sheafExteriorAffineChartIso A i F M q eF) ≪≫
    sheafTensorTildeIso (M.exteriorPower p) (M.exteriorPower q)

theorem sheafExteriorTildeIso_chart_wedge (F : X.Modules) (M : ModuleCat A) (p q : Nat)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :
    (Scheme.Modules.restrictFunctor i).map (sheafExteriorWedge F p q) ≫
      (sheafExteriorAffineChartIso A i F M (p + q) eF).hom =
    (sheafExteriorTildeWedgeChartIso A i F M p q eF).hom ≫
      tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.lift
        (DirectSum.gMulLHom A (fun n : Nat => ⋀[A]^n M) (i := p) (j := q)))) := by
  dsimp only [sheafExteriorAffineChartIso, sheafExteriorTildeWedgeChartIso, Iso.trans_hom,
    sheafTensorMapIso, sheafExteriorMapIso]
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.restrictFunctor i).map (sheafExteriorWedge F p q)),
    sheafExteriorRestrictIso_wedge]
  simp only [Category.assoc]
  rw [← Category.assoc (sheafExteriorWedge (F.restrict i) p q),
    ← sheafExteriorWedge_naturality eF.hom p q]
  simp only [Category.assoc]
  rw [sheafExteriorTildeIso_wedge M p q]
  simp only [sheafTensorMap_comp, Category.assoc]

theorem sheafExteriorTildeIso_inv_chart_wedge (F : X.Modules) (M : ModuleCat A) (p q : Nat)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :
    (sheafExteriorTildeWedgeChartIso A i F M p q eF).inv ≫
      (Scheme.Modules.restrictFunctor i).map (sheafExteriorWedge F p q) =
    tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.lift
      (DirectSum.gMulLHom A (fun n : Nat => ⋀[A]^n M) (i := p) (j := q)))) ≫
      (sheafExteriorAffineChartIso A i F M (p + q) eF).inv := by
  apply (cancel_epi (sheafExteriorTildeWedgeChartIso A i F M p q eF).hom).mp
  apply (cancel_mono (sheafExteriorAffineChartIso A i F M (p + q) eF).hom).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact sheafExteriorTildeIso_chart_wedge A i F M p q eF

end Projective.GeometricCohomology


noncomputable section
open CategoryTheory AlgebraicGeometry Opposite ExteriorAlgebra
open scoped TensorProduct
namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

theorem sheafExteriorTildeIso_open_zero (M : ModuleCat A)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafExteriorTildeIso M 0).hom ≫
      (sheafTildeRestrictIso A B (M.exteriorPower 0)).hom ≫
      tilde.map (R := CommRingCat.of B) (ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B)
          (exteriorPower.zeroEquiv A M).toModuleIso.hom.hom)) ≫
      tilde.map (R := CommRingCat.of B)
        (TensorProduct.AlgebraTensorModule.rid A B B).toModuleIso.hom ≫
      (tildeSelf (R := CommRingCat.of B)).hom =
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafExteriorZeroIso (tilde (R := CommRingCat.of A) M)).hom ≫
      (Scheme.Modules.restrictUnitIso (Spec.map (CommRingCat.ofHom (algebraMap A B)))).hom := by
  have hn := sheafTildeRestrictIso_natural A B
    (M := M.exteriorPower 0) (N := ModuleCat.of A A)
    (exteriorPower.zeroEquiv A M).toModuleIso.hom
  simp only
  rw [← Category.assoc (sheafTildeRestrictIso A B (M.exteriorPower 0)).hom, ← hn]
  simp only [Category.assoc]
  rw [sheafTildeRestrictIso_unit A B]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  simp only [Category.assoc]
  rw [sheafExteriorTildeIso_zero]

theorem sheafExteriorTildeIso_open_one (M : ModuleCat A)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafExteriorTildeIso M 1).hom ≫
      (sheafTildeRestrictIso A B (M.exteriorPower 1)).hom ≫
      tilde.map (R := CommRingCat.of B) (ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B)
          (exteriorPower.oneEquiv A M).toModuleIso.hom.hom)) =
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafExteriorOneIso (tilde (R := CommRingCat.of A) M)).hom ≫
      (sheafTildeRestrictIso A B M).hom := by
  have hn := sheafTildeRestrictIso_natural A B
    (M := M.exteriorPower 1) (N := M)
    (exteriorPower.oneEquiv A M).toModuleIso.hom
  rw [← hn, ← Functor.map_comp_assoc, sheafExteriorTildeIso_one]

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
set_option backward.isDefEq.respectTransparency false

theorem sheafExteriorTildeIso_open_zero_iso (M : ModuleCat A)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (sheafExteriorTildeIso M 0) ≪≫ sheafTildeRestrictIso A B (M.exteriorPower 0) ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
          (exteriorPower.zeroEquiv A M)).toModuleIso ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (TensorProduct.AlgebraTensorModule.rid A B B).toModuleIso ≪≫
      tildeSelf (R := CommRingCat.of B) =
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (sheafExteriorZeroIso (tilde (R := CommRingCat.of A) M)) ≪≫
      Scheme.Modules.restrictUnitIso (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  apply Iso.ext
  exact sheafExteriorTildeIso_open_zero A B M

theorem sheafExteriorTildeIso_open_one_iso (M : ModuleCat A)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (sheafExteriorTildeIso M 1) ≪≫ sheafTildeRestrictIso A B (M.exteriorPower 1) ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
          (exteriorPower.oneEquiv A M)).toModuleIso =
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (sheafExteriorOneIso (tilde (R := CommRingCat.of A) M)) ≪≫
      sheafTildeRestrictIso A B M := by
  apply Iso.ext
  exact sheafExteriorTildeIso_open_one A B M

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
set_option backward.isDefEq.respectTransparency false
theorem sheafExteriorTildeIso_inv_open_zero_iso (M : ModuleCat A)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    ((Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (sheafExteriorTildeIso M 0) ≪≫ sheafTildeRestrictIso A B (M.exteriorPower 0) ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
          (exteriorPower.zeroEquiv A M)).toModuleIso ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (TensorProduct.AlgebraTensorModule.rid A B B).toModuleIso ≪≫
      tildeSelf (R := CommRingCat.of B)).inv =
    ((Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (sheafExteriorZeroIso (tilde (R := CommRingCat.of A) M)) ≪≫
      Scheme.Modules.restrictUnitIso (Spec.map (CommRingCat.ofHom (algebraMap A B)))).inv := by
  exact congrArg Iso.inv (sheafExteriorTildeIso_open_zero_iso A B M)

theorem sheafExteriorTildeIso_inv_open_one_iso (M : ModuleCat A)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    ((Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (sheafExteriorTildeIso M 1) ≪≫ sheafTildeRestrictIso A B (M.exteriorPower 1) ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
          (exteriorPower.oneEquiv A M)).toModuleIso).inv =
    ((Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (sheafExteriorOneIso (tilde (R := CommRingCat.of A) M)) ≪≫
      sheafTildeRestrictIso A B M).inv := by
  exact congrArg Iso.inv (sheafExteriorTildeIso_open_one_iso A B M)

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable (A : Type) [CommRing A] {X : Scheme}
  (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
set_option backward.isDefEq.respectTransparency false

theorem sheafExteriorTildeIso_chart_zero (F : X.Modules) (M : ModuleCat A)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :
    (sheafExteriorAffineChartIso A i F M 0 eF).hom ≫
      tilde.map (R := CommRingCat.of A) (exteriorPower.zeroEquiv A M).toModuleIso.hom ≫
      (tildeSelf (R := CommRingCat.of A)).hom =
    (Scheme.Modules.restrictFunctor i).map (sheafExteriorZeroIso F).hom ≫
      (Scheme.Modules.restrictUnitIso i).hom := by
  have hz : sheafExteriorMap eF.hom 0 ≫
      (sheafExteriorZeroIso (tilde (R := CommRingCat.of A) M)).hom =
      (sheafExteriorZeroIso (F.restrict i)).hom := by
    apply sheafExterior_hom_ext
    intro U v
    change (sheafExteriorZeroIso (tilde (R := CommRingCat.of A) M)).hom.val.app U
      ((sheafExteriorMap eF.hom 0).val.app U
        (sheafExteriorSection (F.restrict i) 0 U v)) =
      (sheafExteriorZeroIso (F.restrict i)).hom.val.app U
        (sheafExteriorSection (F.restrict i) 0 U v)
    rw [sheafExteriorMap_section, sheafExteriorZeroIso_section, sheafExteriorZeroIso_section]
  dsimp only [sheafExteriorAffineChartIso, Iso.trans_hom, sheafExteriorMapIso]
  simp only [Category.assoc]
  rw [sheafExteriorTildeIso_zero, hz,
    sheafExteriorRestrictIso_zero]

theorem sheafExteriorTildeIso_chart_one (F : X.Modules) (M : ModuleCat A)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :
    (sheafExteriorAffineChartIso A i F M 1 eF).hom ≫
      tilde.map (R := CommRingCat.of A) (exteriorPower.oneEquiv A M).toModuleIso.hom =
    (Scheme.Modules.restrictFunctor i).map (sheafExteriorOneIso F).hom ≫ eF.hom := by
  have ho : sheafExteriorMap eF.hom 1 ≫
      (sheafExteriorOneIso (tilde (R := CommRingCat.of A) M)).hom =
      (sheafExteriorOneIso (F.restrict i)).hom ≫ eF.hom := by
    apply sheafExterior_hom_ext
    intro U v
    change (sheafExteriorOneIso (tilde (R := CommRingCat.of A) M)).hom.val.app U
      ((sheafExteriorMap eF.hom 1).val.app U
        (sheafExteriorSection (F.restrict i) 1 U v)) =
      eF.hom.val.app U ((sheafExteriorOneIso (F.restrict i)).hom.val.app U
        (sheafExteriorSection (F.restrict i) 1 U v))
    rw [sheafExteriorMap_section, sheafExteriorOneIso_section, sheafExteriorOneIso_section]
  dsimp only [sheafExteriorAffineChartIso, Iso.trans_hom, sheafExteriorMapIso]
  simp only [Category.assoc]
  rw [sheafExteriorTildeIso_one, ho, ← Category.assoc, sheafExteriorRestrictIso_one]

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable (A : Type) [CommRing A] {X : Scheme}
  (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
set_option backward.isDefEq.respectTransparency false

theorem sheafExteriorTildeIso_chart_zero_iso (F : X.Modules) (M : ModuleCat A)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :
    sheafExteriorAffineChartIso A i F M 0 eF ≪≫
      (tilde.functor (CommRingCat.of A)).mapIso (exteriorPower.zeroEquiv A M).toModuleIso ≪≫
      tildeSelf (R := CommRingCat.of A) =
    (Scheme.Modules.restrictFunctor i).mapIso (sheafExteriorZeroIso F) ≪≫
      Scheme.Modules.restrictUnitIso i := by
  apply Iso.ext
  exact sheafExteriorTildeIso_chart_zero A i F M eF

theorem sheafExteriorTildeIso_chart_one_iso (F : X.Modules) (M : ModuleCat A)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :
    sheafExteriorAffineChartIso A i F M 1 eF ≪≫
      (tilde.functor (CommRingCat.of A)).mapIso (exteriorPower.oneEquiv A M).toModuleIso =
    (Scheme.Modules.restrictFunctor i).mapIso (sheafExteriorOneIso F) ≪≫ eF := by
  apply Iso.ext
  exact sheafExteriorTildeIso_chart_one A i F M eF

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable (A : Type) [CommRing A] {X : Scheme}
  (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
set_option backward.isDefEq.respectTransparency false
theorem sheafExteriorTildeIso_inv_chart_zero_iso (F : X.Modules) (M : ModuleCat A)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :
    (sheafExteriorAffineChartIso A i F M 0 eF ≪≫
      (tilde.functor (CommRingCat.of A)).mapIso (exteriorPower.zeroEquiv A M).toModuleIso ≪≫
      tildeSelf (R := CommRingCat.of A)).inv =
    ((Scheme.Modules.restrictFunctor i).mapIso (sheafExteriorZeroIso F) ≪≫
      Scheme.Modules.restrictUnitIso i).inv := by
  exact congrArg Iso.inv (sheafExteriorTildeIso_chart_zero_iso A i F M eF)

theorem sheafExteriorTildeIso_inv_chart_one_iso (F : X.Modules) (M : ModuleCat A)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :
    (sheafExteriorAffineChartIso A i F M 1 eF ≪≫
      (tilde.functor (CommRingCat.of A)).mapIso (exteriorPower.oneEquiv A M).toModuleIso).inv =
    ((Scheme.Modules.restrictFunctor i).mapIso (sheafExteriorOneIso F) ≪≫ eF).inv := by
  exact congrArg Iso.inv (sheafExteriorTildeIso_chart_one_iso A i F M eF)

end Projective.GeometricCohomology

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
namespace Projective.GeometricCohomology
open Projective.DifferentialForms
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
set_option backward.isDefEq.respectTransparency true
variable (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))

omit [Algebra R S] [Algebra R B] [Algebra S B] [IsScalarTower R A B]
  [IsScalarTower R S B] [Algebra.IsPushout R S A B] in
def omegaAffinePullbackPresentation (q : Nat) :
    (Scheme.Modules.pullback g).obj (omega pA q) ≅
      tilde (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] Forms R A q)) :=
  (Scheme.Modules.pullback g).mapIso (omega_affine_iso R A q) ≪≫
    tildeAlgebraPullbackIso A B (ModuleCat.of A (Forms R A q))

theorem omegaAffineBaseChangeIso_tilde (q : Nat) :
    (omegaAffineBaseChangeIso R S A B q).hom ≫ (omega_affine_iso S B q).hom =
      (omegaAffinePullbackPresentation R A B q).hom ≫
        tilde.map (R := CommRingCat.of B)
          (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.hom := by
  let M : ModuleCat A := ModuleCat.of A (Forms R A q)
  let N : ModuleCat B := ModuleCat.of B (Forms S B q)
  let f : ModuleCat.of B (B ⊗[A] Forms R A q) ⟶ N :=
    (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.hom
  have hf : (omegaAffineBaseChangeIso R S A B q).hom =
      (Scheme.Modules.pullback g).map (omega_affine_iso R A q).hom ≫
        ((tildeAlgebraPullbackIso A B M).hom ≫ tilde.map (R := CommRingCat.of B) f) ≫
          (omega_affine_iso S B q).inv := rfl
  rw [hf]
  simp only [omegaAffinePullbackPresentation, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

theorem omegaAffineBaseChangeIso_inv_tilde (q : Nat) :
    (omegaAffineBaseChangeIso R S A B q).inv ≫ (omegaAffinePullbackPresentation R A B q).hom =
      (omega_affine_iso S B q).hom ≫
        tilde.map (R := CommRingCat.of B)
          (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.inv := by
  let e := (tilde.functor (CommRingCat.of B)).mapIso
    (relativeFormsBaseChangeEquiv R S A B q).toModuleIso
  apply (cancel_epi (omegaAffineBaseChangeIso R S A B q).hom).mp
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [omegaAffineBaseChangeIso_tilde]
  change (omegaAffinePullbackPresentation R A B q).hom =
    ((omegaAffinePullbackPresentation R A B q).hom ≫ e.hom) ≫ e.inv
  exact ((Category.assoc _ _ _).trans
    ((congrArg (fun f => (omegaAffinePullbackPresentation R A B q).hom ≫ f)
      e.hom_inv_id).trans (Category.comp_id _))).symm

theorem omegaAffineBaseChangeIso_tensor (p q : Nat) :
    sheafTensorMap (omegaAffineBaseChangeIso R S A B p).hom
        (omegaAffineBaseChangeIso R S A B q).hom ≫
      sheafTensorMap (omega_affine_iso S B p).hom (omega_affine_iso S B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (Forms S B p)) (ModuleCat.of B (Forms S B q))).hom =
    sheafTensorMap (omegaAffinePullbackPresentation R A B p).hom
        (omegaAffinePullbackPresentation R A B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] Forms R A p))
        (ModuleCat.of B (B ⊗[A] Forms R A q))).hom ≫
      tilde.map (R := CommRingCat.of B) (ModuleCat.ofHom (TensorProduct.map
        (relativeFormsBaseChangeEquiv R S A B p).toModuleIso.hom.hom
        (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.hom.hom)) := by
  rw [← Category.assoc, ← sheafTensorMap_comp,
    omegaAffineBaseChangeIso_tilde, omegaAffineBaseChangeIso_tilde,
    sheafTensorMap_comp, Category.assoc, sheafTensorTildeIso_natural]

theorem omegaAffineBaseChangeIso_inv_tensor (p q : Nat) :
    sheafTensorMap (omegaAffineBaseChangeIso R S A B p).inv
        (omegaAffineBaseChangeIso R S A B q).inv ≫
      sheafTensorMap (omegaAffinePullbackPresentation R A B p).hom
        (omegaAffinePullbackPresentation R A B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] Forms R A p))
        (ModuleCat.of B (B ⊗[A] Forms R A q))).hom =
    sheafTensorMap (omega_affine_iso S B p).hom (omega_affine_iso S B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (Forms S B p)) (ModuleCat.of B (Forms S B q))).hom ≫
      tilde.map (R := CommRingCat.of B) (ModuleCat.ofHom (TensorProduct.map
        (relativeFormsBaseChangeEquiv R S A B p).toModuleIso.inv.hom
        (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.inv.hom)) := by
  rw [← Category.assoc, ← sheafTensorMap_comp,
    omegaAffineBaseChangeIso_inv_tilde, omegaAffineBaseChangeIso_inv_tilde,
    sheafTensorMap_comp, Category.assoc, sheafTensorTildeIso_natural]

end Projective.GeometricCohomology

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
namespace Projective.GeometricCohomology
open Projective.DifferentialForms
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance] canonicalAffineSectionModule

set_option backward.isDefEq.respectTransparency true
variable (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap R B))

theorem omegaPullback_affine_tmul (phi : A →ₐ[R] B)
    (h : Spec.map (CommRingCat.ofHom phi.toRingHom) ≫ pA = pB)
    (q : Nat) (b : B) (w : Forms R A q) :
    (omegaPullback pA pB (Spec.map (CommRingCat.ofHom phi.toRingHom)) h q).val.app (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b •
        (show ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom phi.toRingHom))).obj
          (omega pA q)).val.obj (op ⊤) from
          ((Scheme.Modules.pullbackPushforwardAdjunction
            (Spec.map (CommRingCat.ofHom phi.toRingHom))).unit.app
              (omega pA q)).val.app (op ⊤) ((omega_affine_sections R A q).symm w))) =
      (omega_affine_sections R B q).symm (b • formMapOfHom R A B phi q w) := by
  have hn := omega_affine_sections_inv_natural R A B phi h q w
  rw [omegaPullbackTopSections_apply, ← omegaPullback_adjoint] at hn
  change (omegaPullback pA pB (Spec.map (CommRingCat.ofHom phi.toRingHom)) h q).val.app
    (op ⊤) (((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom phi.toRingHom))).unit.app _).val.app (op ⊤) _) = _ at hn
  rw [map_smul, hn]
  change (Scheme.ΓSpecIso (CommRingCat.of B)).inv b •
    (omega_affine_iso R B q).inv.val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of B) (ModuleCat.of B (Forms R B q))).hom _) =
    (omega_affine_iso R B q).inv.val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of B) (ModuleCat.of B (Forms R B q))).hom (b • _))
  rw [map_smul]
  exact (((omega_affine_iso R B q).inv.val.app (op ⊤)).hom.map_smul _ _).symm

end Projective.GeometricCohomology

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable {R : Type} [CommRing R] {X Y : Scheme}
variable (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
  (g : X ⟶ Y) (h : g ≫ pY = pX)

theorem omegaPullback_one :
    omegaPullback pY pX g h 1 ≫ (omegaOneIso pX).hom =
      (Scheme.Modules.pullback g).map (omegaOneIso pY).hom ≫ cotangentPullback pY pX g h := by
  rw [omegaPullback_eq_exteriorPullback]
  exact globalTensor_comparison_one _ _ _ _

theorem omegaPullback_exterior_one (q : Nat) :
    (Scheme.Modules.pullback g).map (sheafExteriorMap (omegaOneIso pY).hom q) ≫
        omegaPullback pY pX g h q =
      (sheafExteriorPullbackIso g (omega pY 1) q).hom ≫
        sheafExteriorMap (omegaPullback pY pX g h 1) q ≫
          sheafExteriorMap (omegaOneIso pX).hom q := by
  rw [omegaPullback_eq_exteriorPullback]
  change (Scheme.Modules.pullback g).map (sheafExteriorMap (omegaOneIso pY).hom q) ≫
      sheafExteriorPullbackHom g (cotangentSheaf pY) q ≫
      sheafExteriorMap (cotangentPullback pY pX g h) q =
    sheafExteriorPullbackHom g (omega pY 1) q ≫
      sheafExteriorMap (omegaPullback pY pX g h 1) q ≫
      sheafExteriorMap (omegaOneIso pX).hom q
  simp only [← Category.assoc]
  rw [sheafExteriorPullbackHom_natural]
  simp only [Category.assoc, ← sheafExteriorMap_comp]
  rw [omegaPullback_one]
end Projective.GeometricCohomology

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable {R : Type} [CommRing R] {X Y : Scheme}
variable (pX : X ⟶ Spec (CommRingCat.of R)) (j : Y ⟶ X) [IsOpenImmersion j]

theorem omegaRestrictIso_inv_wedge (p q : Nat) :
    sheafTensorMap (omegaRestrictIso pX j p).inv (omegaRestrictIso pX j q).inv ≫
      (sheafTensorRestrictIso j (omega pX p) (omega pX q)).inv ≫
        (Scheme.Modules.restrictFunctor j).map (omegaWedge pX p q) =
      omegaWedge (j ≫ pX) p q ≫ (omegaRestrictIso pX j (p + q)).inv := by
  apply (Iso.eq_comp_inv (omegaRestrictIso pX j (p + q))).mpr
  simp only [Category.assoc]
  rw [omegaRestrictIso_wedge]
  simp only [Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← sheafTensorMap_comp]
  simp only [Iso.inv_hom_id, sheafTensorMap_id, Category.id_comp]

theorem omegaRestrictIso_zero :
    (omegaRestrictIso pX j 0).hom ≫ (omegaZeroIso (j ≫ pX)).hom =
      (Scheme.Modules.restrictFunctor j).map (omegaZeroIso pX).hom ≫
        (Scheme.Modules.restrictUnitIso j).hom := by
  dsimp only [omegaRestrictIso, Iso.trans_hom, sheafExteriorMapIso, omegaZeroIso, omega]
  rw [Category.assoc, sheafExteriorMap_zero]
  exact sheafExteriorRestrictIso_zero j (cotangentSheaf pX)

theorem omegaRestrictIso_inv_zero :
    (omegaZeroIso (j ≫ pX)).inv ≫ (omegaRestrictIso pX j 0).inv =
      (Scheme.Modules.restrictUnitIso j).inv ≫
        (Scheme.Modules.restrictFunctor j).map (omegaZeroIso pX).inv := by
  have hi : omegaRestrictIso pX j 0 ≪≫ omegaZeroIso (j ≫ pX) =
      (Scheme.Modules.restrictFunctor j).mapIso (omegaZeroIso pX) ≪≫
        Scheme.Modules.restrictUnitIso j := by
    apply Iso.ext
    exact omegaRestrictIso_zero pX j
  exact congrArg Iso.inv hi

theorem omegaRestrictIso_one :
    (omegaRestrictIso pX j 1).hom ≫ (omegaOneIso (j ≫ pX)).hom =
      (Scheme.Modules.restrictFunctor j).map (omegaOneIso pX).hom ≫
        (cotangentRestrictIso pX j).hom := by
  dsimp only [omegaRestrictIso, Iso.trans_hom, sheafExteriorMapIso, omegaOneIso, omega]
  rw [Category.assoc, sheafExteriorMap_one, ← Category.assoc, sheafExteriorRestrictIso_one]

theorem omegaRestrictIso_inv_one :
    (omegaRestrictIso pX j 1).inv ≫
        (Scheme.Modules.restrictFunctor j).map (omegaOneIso pX).hom =
      (omegaOneIso (j ≫ pX)).hom ≫ (cotangentRestrictIso pX j).inv := by
  apply (cancel_epi (omegaRestrictIso pX j 1).hom).mp
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [omegaRestrictIso_one]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
end Projective.GeometricCohomology

noncomputable section
open CategoryTheory AlgebraicGeometry ExteriorAlgebra
open scoped TensorProduct
namespace Projective.GeometricCohomology
open Projective.DifferentialForms
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
set_option backward.isDefEq.respectTransparency true
variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))

theorem omega_affine_iso_wedge (p q : Nat) :
    omegaWedge pA p q ≫ (omega_affine_iso R A (p + q)).hom =
      sheafTensorMap (omega_affine_iso R A p).hom (omega_affine_iso R A q).hom ≫
        (sheafTensorTildeIso (ModuleCat.of A (Forms R A p))
          (ModuleCat.of A (Forms R A q))).hom ≫
        tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.lift
          (DirectSum.gMulLHom A (fun n : Nat => Forms R A n) (i := p) (j := q)))) := by
  let M : ModuleCat A := ModuleCat.of A (KaehlerDifferential R A)
  let a := (cotangentAffineIso R A).hom
  change sheafExteriorWedge (cotangentSheaf pA) p q ≫
      (sheafExteriorMap a (p + q) ≫ (sheafExteriorTildeIso M (p + q)).hom) =
    sheafTensorMap
      (sheafExteriorMap a p ≫ (sheafExteriorTildeIso M p).hom)
      (sheafExteriorMap a q ≫ (sheafExteriorTildeIso M q).hom) ≫
      (sheafTensorTildeIso (M.exteriorPower p) (M.exteriorPower q)).hom ≫
      tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.lift
        (DirectSum.gMulLHom A (fun n : Nat => ⋀[A]^n M) (i := p) (j := q))))
  rw [← Category.assoc, ← sheafExteriorWedge_naturality, Category.assoc,
    sheafExteriorTildeIso_wedge]
  simp only [sheafTensorMap_comp, Category.assoc]
  rfl

theorem omega_affine_iso_inv_wedge (p q : Nat) :
    (sheafTensorTildeIso (ModuleCat.of A (Forms R A p))
        (ModuleCat.of A (Forms R A q))).inv ≫
      sheafTensorMap (omega_affine_iso R A p).inv (omega_affine_iso R A q).inv ≫
        omegaWedge pA p q =
      tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.lift
        (DirectSum.gMulLHom A (fun n : Nat => Forms R A n) (i := p) (j := q)))) ≫
        (omega_affine_iso R A (p + q)).inv := by
  let t := sheafTensorMapIso (omega_affine_iso R A p) (omega_affine_iso R A q) ≪≫
    sheafTensorTildeIso (ModuleCat.of A (Forms R A p)) (ModuleCat.of A (Forms R A q))
  simp only [← Category.assoc]
  change t.inv ≫ omegaWedge pA p q = _
  apply (cancel_epi t.hom).mp
  rw [Iso.hom_inv_id_assoc, ← Category.assoc]
  apply (Iso.eq_comp_inv (omega_affine_iso R A (p + q))).mpr
  simpa only [t, Iso.trans_hom, sheafTensorMapIso, Category.assoc] using
    omega_affine_iso_wedge R A p q
end Projective.GeometricCohomology

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
namespace Projective.GeometricCohomology
open Projective.DifferentialForms
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
set_option backward.isDefEq.respectTransparency true
variable (R S A B C : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B] [Algebra B C]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
local notation "j" => Spec.map (CommRingCat.ofHom (algebraMap B C))

theorem omegaAffineBaseChangeIso_open_tilde (q : Nat) [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctor j).map (
    (omegaAffineBaseChangeIso R S A B q).hom ≫ (omega_affine_iso S B q).hom) ≫
      (sheafTildeRestrictIso B C (ModuleCat.of B (Forms S B q))).hom =
    (Scheme.Modules.restrictFunctor j).map (
      (omegaAffinePullbackPresentation R A B q).hom) ≫
      (sheafTildeRestrictIso B C (ModuleCat.of B (B ⊗[A] Forms R A q))).hom ≫
      tilde.map (R := CommRingCat.of C) (ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C)
          ((relativeFormsBaseChangeEquiv R S A B q).toModuleIso.hom).hom)) := by
  rw [omegaAffineBaseChangeIso_tilde]
  simp only [Functor.map_comp, Category.assoc]
  rw [sheafTildeRestrictIso_natural B C
    (M := ModuleCat.of B (B ⊗[A] Forms R A q)) (N := ModuleCat.of B (Forms S B q))
    ((relativeFormsBaseChangeEquiv R S A B q).toModuleIso.hom)]

theorem omegaAffineBaseChangeIso_open_tensor (p q : Nat) [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctor j).map (
    sheafTensorMap (omegaAffineBaseChangeIso R S A B p).hom
        (omegaAffineBaseChangeIso R S A B q).hom ≫
      sheafTensorMap (omega_affine_iso S B p).hom (omega_affine_iso S B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (Forms S B p)) (ModuleCat.of B (Forms S B q))).hom) ≫
      (sheafTildeRestrictIso B C (ModuleCat.of B (Forms S B p ⊗[B] Forms S B q))).hom =
    (Scheme.Modules.restrictFunctor j).map (
    sheafTensorMap (omegaAffinePullbackPresentation R A B p).hom
        (omegaAffinePullbackPresentation R A B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] Forms R A p))
        (ModuleCat.of B (B ⊗[A] Forms R A q))).hom) ≫
      (sheafTildeRestrictIso B C
        (ModuleCat.of B ((B ⊗[A] Forms R A p) ⊗[B] (B ⊗[A] Forms R A q)))).hom ≫
      tilde.map (R := CommRingCat.of C) (ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C)
          ((ModuleCat.ofHom (TensorProduct.map
        (relativeFormsBaseChangeEquiv R S A B p).toModuleIso.hom.hom
        (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.hom.hom))).hom)) := by
  rw [omegaAffineBaseChangeIso_tensor]
  simp only [Functor.map_comp, Category.assoc]
  rw [sheafTildeRestrictIso_natural B C
    (M := ModuleCat.of B ((B ⊗[A] Forms R A p) ⊗[B] (B ⊗[A] Forms R A q)))
    (N := ModuleCat.of B (Forms S B p ⊗[B] Forms S B q)) ((ModuleCat.ofHom (TensorProduct.map
        (relativeFormsBaseChangeEquiv R S A B p).toModuleIso.hom.hom
        (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.hom.hom)))]

theorem omegaAffineBaseChangeIso_inv_open_tilde (q : Nat) [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctor j).map (
    (omegaAffineBaseChangeIso R S A B q).inv ≫ (omegaAffinePullbackPresentation R A B q).hom) ≫
      (sheafTildeRestrictIso B C (ModuleCat.of B (B ⊗[A] Forms R A q))).hom =
    (Scheme.Modules.restrictFunctor j).map (
      (omega_affine_iso S B q).hom) ≫
      (sheafTildeRestrictIso B C (ModuleCat.of B (Forms S B q))).hom ≫
      tilde.map (R := CommRingCat.of C) (ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C)
          ((relativeFormsBaseChangeEquiv R S A B q).toModuleIso.inv).hom)) := by
  rw [omegaAffineBaseChangeIso_inv_tilde]
  simp only [Functor.map_comp, Category.assoc]
  rw [sheafTildeRestrictIso_natural B C
    (M := ModuleCat.of B (Forms S B q)) (N := ModuleCat.of B (B ⊗[A] Forms R A q))
    ((relativeFormsBaseChangeEquiv R S A B q).toModuleIso.inv)]

theorem omegaAffineBaseChangeIso_inv_open_tensor (p q : Nat) [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctor j).map (
    sheafTensorMap (omegaAffineBaseChangeIso R S A B p).inv
        (omegaAffineBaseChangeIso R S A B q).inv ≫
      sheafTensorMap (omegaAffinePullbackPresentation R A B p).hom
        (omegaAffinePullbackPresentation R A B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] Forms R A p))
        (ModuleCat.of B (B ⊗[A] Forms R A q))).hom) ≫
      (sheafTildeRestrictIso B C
        (ModuleCat.of B ((B ⊗[A] Forms R A p) ⊗[B] (B ⊗[A] Forms R A q)))).hom =
    (Scheme.Modules.restrictFunctor j).map (
    sheafTensorMap (omega_affine_iso S B p).hom (omega_affine_iso S B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (Forms S B p)) (ModuleCat.of B (Forms S B q))).hom) ≫
      (sheafTildeRestrictIso B C (ModuleCat.of B (Forms S B p ⊗[B] Forms S B q))).hom ≫
      tilde.map (R := CommRingCat.of C) (ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C)
          ((ModuleCat.ofHom (TensorProduct.map
        (relativeFormsBaseChangeEquiv R S A B p).toModuleIso.inv.hom
        (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.inv.hom))).hom)) := by
  rw [omegaAffineBaseChangeIso_inv_tensor]
  simp only [Functor.map_comp, Category.assoc]
  have hn := sheafTildeRestrictIso_natural B C
    (M := ModuleCat.of B (Forms S B p ⊗[B] Forms S B q))
    (N := ModuleCat.of B ((B ⊗[A] Forms R A p) ⊗[B] (B ⊗[A] Forms R A q)))
    ((ModuleCat.ofHom (TensorProduct.map
        (relativeFormsBaseChangeEquiv R S A B p).toModuleIso.inv.hom
        (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.inv.hom)))
  exact congrArg (fun f =>
    (Scheme.Modules.restrictFunctor j).map
      (sheafTensorMap (omega_affine_iso S B p).hom (omega_affine_iso S B q).hom) ≫
    (Scheme.Modules.restrictFunctor j).map
      (sheafTensorTildeIso (ModuleCat.of B (Forms S B p))
        (ModuleCat.of B (Forms S B q))).hom ≫ f) hn

end Projective.GeometricCohomology

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
namespace Projective.GeometricCohomology
open Projective.DifferentialForms
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance] canonicalAffineSectionModule

set_option backward.isDefEq.respectTransparency true
variable (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap R B))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))

private theorem formMapOfHom_algebraMap (q : Nat) :
    formMapOfHom R A B (IsScalarTower.toAlgHom R A B) q = formMap R A B q := by
  apply forms_linearMap_ext_general R A q
  intro a t
  rw [formMapOfHom_smul, formMapOfHom_exact_wedge, formMap_smul, formMap_ιMulti]
  simp only [KaehlerDifferential.map_D]
  rfl

def omegaAffineTensorMap (q : Nat) :
    ModuleCat.of B (B ⊗[A] Forms R A q) ⟶ ModuleCat.of B (Forms R B q) :=
  ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton B (Forms R A q →ₗ[A] Forms R B q)
      (formMapAlgebraLinear R A B q)))

theorem omegaAffineTensorMap_tmul (q : Nat) (b : B) (w : Forms R A q) :
    omegaAffineTensorMap R A B q (b ⊗ₜ[A] w) = b • formMap R A B q w := rfl

private theorem tildeMap_top {C : Type} [CommRing C] {M N : ModuleCat C}
    (a : M ⟶ N) (m : M) :
    (tilde.map (R := CommRingCat.of C) a).val.app (op ⊤)
        ((tilde.isoTop (R := CommRingCat.of C) M).hom m) =
      (tilde.isoTop (R := CommRingCat.of C) N).hom (a m) :=
  congrArg (fun f => f m) (tilde.toOpen_map_app (R := CommRingCat.of C) a ⊤)

private theorem omegaAffinePresentation_adjoint_forms (q : Nat) (w : Forms R A q) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      ((omegaAffinePullbackPresentation R A B q).hom ≫
        tilde.map (R := CommRingCat.of B) (omegaAffineTensorMap R A B q))).val.app (op ⊤)
          ((omega_affine_sections R A q).symm w) =
      (tilde.isoTop (R := CommRingCat.of B) (ModuleCat.of B (Forms R B q))).hom
        (formMap R A B q w) := by
  let M : ModuleCat A := ModuleCat.of A (Forms R A q)
  have hs : (omega_affine_iso R A q).hom.val.app (op ⊤)
      ((omega_affine_sections R A q).symm w) =
      (tilde.isoTop (R := CommRingCat.of A) M).hom w := by
    change (omega_affine_iso R A q).hom.val.app (op ⊤)
      ((omega_affine_iso R A q).inv.val.app (op ⊤) _) = _
    exact congrArg (fun f => f.val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of A) M).hom w)) (omega_affine_iso R A q).inv_hom_id
  have hf : (omegaAffinePullbackPresentation R A B q).hom ≫
      tilde.map (R := CommRingCat.of B) (omegaAffineTensorMap R A B q) =
    (Scheme.Modules.pullback g).map (omega_affine_iso R A q).hom ≫
      ((tildeAlgebraPullbackIso A B M).hom ≫
        tilde.map (R := CommRingCat.of B) (omegaAffineTensorMap R A B q)) := by
    simp only [M, omegaAffinePullbackPresentation, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
  rw [hf, Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  change (tilde.map (R := CommRingCat.of B) (omegaAffineTensorMap R A B q)).val.app (op ⊤)
    (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (tildeAlgebraPullbackIso A B M).hom).val.app (op ⊤)
        ((omega_affine_iso R A q).hom.val.app (op ⊤)
          ((omega_affine_sections R A q).symm w))) = _
  rw [hs, tildeAlgebraPullbackIso_unit_top]
  erw [tildeMap_top]
  rw [omegaAffineTensorMap_tmul, one_smul]

private theorem omegaPullback_adjoint_affine_forms (q : Nat) (w : Forms R A q) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (omegaPullback pA pB g (omega_affine_structure R A B) q)).val.app (op ⊤)
        ((omega_affine_sections R A q).symm w) =
      (omega_affine_sections R B q).symm (formMap R A B q w) := by
  have hn := omega_affine_sections_inv_natural R A B (IsScalarTower.toAlgHom R A B)
    (omega_affine_structure R A B) q w
  rw [formMapOfHom_algebraMap] at hn
  change omegaPullbackTopSections pA pB g (omega_affine_structure R A B) q
    ((omega_affine_sections R A q).symm w) =
      (omega_affine_sections R B q).symm (formMap R A B q w) at hn
  rw [omegaPullbackTopSections_apply, ← omegaPullback_adjoint] at hn
  exact hn


theorem omegaPullback_affine_tilde (q : Nat) :
    omegaPullback pA pB g (omega_affine_structure R A B) q ≫ (omega_affine_iso R B q).hom =
      (omegaAffinePullbackPresentation R A B q).hom ≫
        tilde.map (R := CommRingCat.of B) (omegaAffineTensorMap R A B q) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  apply (cancel_epi (omega_affine_iso R A q).inv).mp
  apply ((tilde.adjunction (R := CommRingCat.of A)).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  change ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (omegaPullback pA pB g (omega_affine_structure R A B) q ≫
        (omega_affine_iso R B q).hom)).val.app (op ⊤)
          ((omega_affine_sections R A q).symm w) =
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      ((omegaAffinePullbackPresentation R A B q).hom ≫
        tilde.map (R := CommRingCat.of B) (omegaAffineTensorMap R A B q))).val.app (op ⊤)
          ((omega_affine_sections R A q).symm w)
  rw [omegaAffinePresentation_adjoint_forms, Adjunction.homEquiv_naturality_right]
  change (omega_affine_iso R B q).hom.val.app (op ⊤)
    (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (omegaPullback pA pB g (omega_affine_structure R A B) q)).val.app (op ⊤)
        ((omega_affine_sections R A q).symm w)) = _
  rw [omegaPullback_adjoint_affine_forms]
  change (omega_affine_iso R B q).hom.val.app (op ⊤)
    ((omega_affine_iso R B q).inv.val.app (op ⊤) _) = _
  exact congrArg (fun f => f.val.app (op ⊤)
    ((tilde.isoTop (R := CommRingCat.of B) (ModuleCat.of B (Forms R B q))).hom
      (formMap R A B q w))) (omega_affine_iso R B q).inv_hom_id


theorem omegaPullback_affine_inv_tilde (q : Nat) :
    tilde.map (R := CommRingCat.of B) (omegaAffineTensorMap R A B q) ≫
        (omega_affine_iso R B q).inv =
      (omegaAffinePullbackPresentation R A B q).inv ≫
        omegaPullback pA pB g (omega_affine_structure R A B) q := by
  apply (cancel_epi (omegaAffinePullbackPresentation R A B q).hom).mp
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← omegaPullback_affine_tilde]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]


theorem omegaPullback_affine_tensor (p q : Nat) :
    sheafTensorMap (omegaPullback pA pB g (omega_affine_structure R A B) p)
        (omegaPullback pA pB g (omega_affine_structure R A B) q) ≫
      sheafTensorMap (omega_affine_iso R B p).hom (omega_affine_iso R B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (Forms R B p)) (ModuleCat.of B (Forms R B q))).hom =
    sheafTensorMap (omegaAffinePullbackPresentation R A B p).hom
        (omegaAffinePullbackPresentation R A B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] Forms R A p))
        (ModuleCat.of B (B ⊗[A] Forms R A q))).hom ≫
      tilde.map (R := CommRingCat.of B) (ModuleCat.ofHom (TensorProduct.map
        (omegaAffineTensorMap R A B p).hom (omegaAffineTensorMap R A B q).hom)) := by
  rw [← Category.assoc, ← sheafTensorMap_comp, omegaPullback_affine_tilde,
    omegaPullback_affine_tilde, sheafTensorMap_comp, Category.assoc, sheafTensorTildeIso_natural]

end Projective.GeometricCohomology
