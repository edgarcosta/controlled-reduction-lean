import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Affine tilde pullback and its section unit

The canonical tilde comparison is determined by uniqueness of left adjoints.
Its adjunction unit sends a section to its pure tensor with one. The same
formula holds for any quasicoherent module on an affine scheme, using the
native counit from the tilde of its global sections.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry CategoryTheory Opposite

private local instance affineTildeSectionModule {X : Scheme} (F : X.Modules)
    (W : X.Opensᵒᵖ) : Module (X.presheaf.obj W) (F.val.obj W) :=
  (F.val.obj W).isModule

namespace Projective.CommonResidue.GeometricSNC

def affineTildePushforwardTopIso (A B : CommRingCat.{0}) (phi : Quiver.Hom A B) :
    Iso (Functor.comp (Scheme.Modules.pushforward (Spec.map phi)) (moduleSpecΓFunctor (R := A)))
      (Functor.comp (moduleSpecΓFunctor (R := B)) (ModuleCat.restrictScalars phi.hom)) := by
  refine NatIso.ofComponents (fun F => LinearEquiv.toModuleIso (show
    LinearEquiv (RingHom.id A)
      ((moduleSpecΓFunctor (R := A)).obj ((Scheme.Modules.pushforward (Spec.map phi)).obj F))
      ((ModuleCat.restrictScalars phi.hom).obj ((moduleSpecΓFunctor (R := B)).obj F)) from
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := ?_ })) ?_
  next =>
    intro a x
    change SMul.smul ((Spec.map phi).appTop ((Scheme.ΓSpecIso A).inv a))
      (show F.val.obj (op Top.top) from x) =
        SMul.smul ((Scheme.ΓSpecIso B).inv (phi a)) (show F.val.obj (op Top.top) from x)
    exact congrArg (fun z => SMul.smul z (show F.val.obj (op Top.top) from x))
      (congrArg (fun f => f a) (Scheme.ΓSpecIso_inv_naturality phi)).symm
  next =>
    intro F H f
    rfl

def affineTildePullbackIso (A B : CommRingCat.{0}) (phi : Quiver.Hom A B) (F : ModuleCat.{0} A) :
    Iso ((Scheme.Modules.pullback (Spec.map phi)).obj (tilde F))
      (tilde ((ModuleCat.extendScalars phi.hom).obj F)) := by
  let adj1 := (tilde.adjunction (R := A)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map phi))
  let adj2 := (ModuleCat.extendRestrictScalarsAdj phi.hom).comp (tilde.adjunction (R := B))
  exact (Adjunction.leftAdjointUniq
    (adj1.ofNatIsoRight (affineTildePushforwardTopIso A B phi)) adj2).app F

theorem affineTildePullbackIso_unit (A B : CommRingCat.{0}) (phi : Quiver.Hom A B)
    (F : ModuleCat.{0} A) (x : F) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map phi)).homEquiv _ _
      (affineTildePullbackIso A B phi F).hom).val.app (op Top.top) ((tilde.isoTop F).hom x) =
      (tilde.isoTop ((ModuleCat.extendScalars phi.hom).obj F)).hom
        ((ModuleCat.extendRestrictScalarsAdj phi.hom).unit.app F x) := by
  let adj1 := (tilde.adjunction (R := A)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map phi))
  let adj2 := (ModuleCat.extendRestrictScalarsAdj phi.hom).comp (tilde.adjunction (R := B))
  exact congrArg (fun f => f x)
    (Adjunction.homEquiv_leftAdjointUniq_hom_app
      (adj1.ofNatIsoRight (affineTildePushforwardTopIso A B phi)) adj2 F)

def affineTildeAlgebraPullbackIso (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (F : ModuleCat.{0} A) :
    Iso ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
      (tilde (R := CommRingCat.of A) F))
      (tilde (R := CommRingCat.of B) (ModuleCat.of B (TensorProduct A B F))) := by
  let OB := (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)
  letI : IsScalarTower A B OB := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e : LinearEquiv (RingHom.id B) OB B := LinearEquiv.refl B B
  exact Iso.trans
    (affineTildePullbackIso (CommRingCat.of A) (CommRingCat.of B)
      (CommRingCat.ofHom (algebraMap A B)) F)
    ((tilde.functor (CommRingCat.of B)).mapIso
      (TensorProduct.AlgebraTensorModule.congr e (LinearEquiv.refl A F)).toModuleIso)

theorem affineTildeAlgebraPullbackIso_unit (A B : Type)
    [CommRing A] [CommRing B] [Algebra A B] (F : ModuleCat.{0} A) (x : F) :
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).homEquiv _ _
      (affineTildeAlgebraPullbackIso A B F).hom).val.app (op Top.top)
        ((tilde.isoTop (R := CommRingCat.of A) F).hom x) =
      (tilde.isoTop (R := CommRingCat.of B) (ModuleCat.of B (TensorProduct A B F))).hom
        (TensorProduct.tmul A (1 : B) x) := by
  let phi := CommRingCat.ofHom (algebraMap A B)
  let OB := (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)
  let : IsScalarTower A B OB := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e : OB ≃ₗ[B] B := LinearEquiv.refl B B
  let f : (ModuleCat.extendScalars phi.hom).obj F ⟶ ModuleCat.of B (TensorProduct A B F) :=
    (TensorProduct.AlgebraTensorModule.congr e (LinearEquiv.refl A F)).toModuleIso.hom
  have hf : (affineTildeAlgebraPullbackIso A B F).hom =
      (affineTildePullbackIso (CommRingCat.of A) (CommRingCat.of B) phi F).hom ≫
        tilde.map f := rfl
  rw [hf, Adjunction.homEquiv_naturality_right]
  change (tilde.map f).val.app (op ⊤)
    (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map phi)).homEquiv _ _
      (affineTildePullbackIso (CommRingCat.of A) (CommRingCat.of B) phi F).hom).val.app (op ⊤)
        ((tilde.isoTop (R := CommRingCat.of A) F).hom x)) = _
  rw [affineTildePullbackIso_unit (CommRingCat.of A) (CommRingCat.of B) phi F x]
  exact ConcreteCategory.congr_hom (tilde.toOpen_map_app f ⊤) _

private theorem affineFromTildeΓ_inv_top (A : Type) [CommRing A]
    (M : (Spec (CommRingCat.of A)).Modules) [M.IsQuasicoherent]
    (a : (moduleSpecΓFunctor (R := CommRingCat.of A)).obj M) :
    ((asIso M.fromTildeΓ).inv).app Top.top a =
      (tilde.isoTop ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj M)).hom a := by
  let e := (moduleSpecΓFunctor (R := CommRingCat.of A)).mapIso (asIso M.fromTildeΓ)
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  change e.hom (e.inv a) =
    e.hom ((tilde.isoTop ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj M)).hom a)
  rw [Iso.inv_hom_id_apply]
  have ht := ConcreteCategory.congr_hom
    ((tilde.adjunction (R := CommRingCat.of A)).right_triangle_components M) a
  change e.hom ((tilde.isoTop ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj M)).hom a) = a at ht
  exact ht.symm

/-- The actual pullback of a quasicoherent affine module has the tensor-product presentation. -/
def affineQuasicoherentPullbackIso (A B : Type)
    [CommRing A] [CommRing B] [Algebra A B]
    (M : (Spec (CommRingCat.of A)).Modules) [M.IsQuasicoherent] :
    Iso ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj M)
      (tilde (R := CommRingCat.of B)
        (ModuleCat.of B (TensorProduct A B
          ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj M)))) :=
  Iso.trans
    ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
      (asIso M.fromTildeΓ).symm)
    (affineTildeAlgebraPullbackIso A B
      ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj M))

/-- The affine quasicoherent pullback comparison sends the geometric unit to `1 ⊗ a`. -/
theorem affineQuasicoherentPullbackIso_unit (A B : Type)
    [CommRing A] [CommRing B] [Algebra A B]
    (M : (Spec (CommRingCat.of A)).Modules) [M.IsQuasicoherent]
    (a : (moduleSpecΓFunctor (R := CommRingCat.of A)).obj M) :
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).homEquiv _ _
      (affineQuasicoherentPullbackIso A B M).hom).app Top.top a =
      (tilde.isoTop (R := CommRingCat.of B)
        (ModuleCat.of B (TensorProduct A B
          ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj M)))).hom
        (TensorProduct.tmul A (1 : B) a) := by
  change ((Scheme.Modules.pullbackPushforwardAdjunction
    (Spec.map (CommRingCat.ofHom (algebraMap A B)))).homEquiv _ _
    ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
      (asIso M.fromTildeΓ).inv ≫
      (affineTildeAlgebraPullbackIso A B
        ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj M)).hom)).app Top.top a = _
  rw [Adjunction.homEquiv_naturality_left]
  change ((Scheme.Modules.pullbackPushforwardAdjunction
    (Spec.map (CommRingCat.ofHom (algebraMap A B)))).homEquiv _ _
    (affineTildeAlgebraPullbackIso A B
      ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj M)).hom).app Top.top
        (((asIso M.fromTildeΓ).inv).app Top.top a) = _
  rw [affineFromTildeΓ_inv_top A M a]
  exact affineTildeAlgebraPullbackIso_unit A B
    ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj M) a

end Projective.CommonResidue.GeometricSNC


