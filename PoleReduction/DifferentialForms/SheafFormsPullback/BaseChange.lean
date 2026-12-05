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
