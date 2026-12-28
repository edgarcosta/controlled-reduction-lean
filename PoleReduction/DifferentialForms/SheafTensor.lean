import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.ExteriorPower

/-! Tensor products of module sheaves represent compatible bilinear maps on sections. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

namespace Projective.GeometricCohomology

variable {X : Scheme}

local instance (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

/-- The tensor product is sheafified because sectionwise tensor products need not be sheaves. -/
def sheafTensor (M N : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val)

/-- Maps from the tensor sheaf are maps from the sectionwise tensor presheaf. -/
def sheafTensorHomEquiv (M N P : X.Modules) :
    (sheafTensor M N ⟶ P) ≃
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val ⟶ P.val) :=
  PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)

/-- A bilinear map on each open subset, compatible with restriction. -/
def SheafBilinear (M N P : X.Modules) :=
  { b : ∀ U : X.Opensᵒᵖ,
      M.val.obj U →ₗ[X.presheaf.obj U] N.val.obj U →ₗ[X.presheaf.obj U] P.val.obj U //
    ∀ {U V : X.Opensᵒᵖ} (i : U ⟶ V) (m : M.val.obj U) (n : N.val.obj U),
      P.val.map i (b U m n) = b V (M.val.map i m) (N.val.map i n) }

set_option backward.isDefEq.respectTransparency false in
/-- The bilinear universal property, including compatibility on every open subset. -/
def sheafTensorBilinearEquiv (M N P : X.Modules) :
    (sheafTensor M N ⟶ P) ≃ SheafBilinear M N P :=
  (sheafTensorHomEquiv M N P).trans
    { toFun := fun f => ⟨fun U => (TensorProduct.lift.equiv (RingHom.id _) _ _ _).symm
          (f.app U).hom, fun i m n => (PresheafOfModules.naturality_apply f i
          (m ⊗ₜ n)).symm⟩
      invFun := fun b =>
        { app := fun U => ModuleCat.ofHom (TensorProduct.lift (b.1 U))
          naturality := fun i => by
            apply ModuleCat.MonoidalCategory.tensor_ext
            intro m n
            exact (b.2 i m n).symm }
      left_inv := fun f => by
        apply PresheafOfModules.hom_ext
        intro U
        apply ModuleCat.MonoidalCategory.tensor_ext
        intro m n
        rfl
      right_inv := fun b => by
        apply Subtype.ext
        funext U
        ext m n
        rfl }

/-- Tensoring two morphisms is induced by their sectionwise tensor maps. -/
def sheafTensorMap {M M' N N' : X.Modules} (f : M ⟶ M') (g : N ⟶ N') :
    sheafTensor M N ⟶ sheafTensor M' N' :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (PresheafOfModulesOfCommRing.Monoidal.tensorHom f.val g.val)

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem sheafTensorMap_id (M N : X.Modules) :
    sheafTensorMap (𝟙 M) (𝟙 N) = 𝟙 (sheafTensor M N) := by
  have h : PresheafOfModulesOfCommRing.Monoidal.tensorHom (𝟙 M.val) (𝟙 N.val) =
      𝟙 (PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val) :=
    by
      apply PresheafOfModules.hom_ext
      intro U
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro m n
      rfl
  unfold sheafTensorMap
  rw [show (𝟙 M : M ⟶ M).val = 𝟙 M.val from rfl,
    show (𝟙 N : N ⟶ N).val = 𝟙 N.val from rfl, h]
  change (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (𝟙 (PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val)) = _
  apply CategoryTheory.Functor.map_id

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem sheafTensorMap_comp {M M' M'' N N' N'' : X.Modules}
    (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    sheafTensorMap (f ≫ f') (g ≫ g') = sheafTensorMap f g ≫ sheafTensorMap f' g' := by
  unfold sheafTensorMap
  rw [← Functor.map_comp]
  congr 1
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  rfl

set_option backward.isDefEq.respectTransparency false in
private def exteriorMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (M : ModuleCat A) (N : ModuleCat B)
    (g : M ⟶ (ModuleCat.restrictScalars f).obj N) (q : Nat) :
    M.exteriorPower q ⟶
      (ModuleCat.restrictScalars f).obj (N.exteriorPower q) := by
  change ModuleCat.of A (⋀[A]^q M) ⟶
    (ModuleCat.restrictScalars f).obj (ModuleCat.of B (⋀[B]^q N))
  letI := f.toAlgebra
  letI := Module.compHom N f
  letI : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI := Module.compHom (⋀[B]^q N) f
  letI : IsScalarTower A B (⋀[B]^q N) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e : N [⋀^Fin q]→ₗ[A] (⋀[B]^q N) :=
    { toMultilinearMap := (exteriorPower.ιMulti B q (M := N)).toMultilinearMap.restrictScalars A
      map_eq_zero_of_eq' := (exteriorPower.ιMulti B q (M := N)).map_eq_zero_of_eq }
  exact ModuleCat.ofHom (exteriorPower.alternatingMapLinearEquiv (e.compLinearMap g.hom))

set_option backward.isDefEq.respectTransparency false in
private theorem exteriorMap_ιMulti {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (M : ModuleCat A) (N : ModuleCat B)
    (g : M ⟶ (ModuleCat.restrictScalars f).obj N) (q : Nat) (v : Fin q → M) :
    exteriorMap f M N g q (exteriorPower.ιMulti A q v) =
      exteriorPower.ιMulti B q (M := N) (fun j => g (v j)) :=
  by
    unfold exteriorMap
    exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Exterior powers of sections, with the induced restriction maps. -/
private def exteriorPresheafOf {C : Type*} [Category* C] (O : Cᵒᵖ ⥤ CommRingCat.{0})
    (M : PresheafOfModulesOfCommRing.{0} O) (q : Nat) : PresheafOfModulesOfCommRing.{0} O :=
  PresheafOfModulesOfCommRing.mk (R := O)
    (fun U => (M.obj U).exteriorPower q)
    (fun {U V} i => exteriorMap (O.map i).hom (M.obj U) (M.obj V) (M.map i) q)
    (fun U => by
      simp only [PresheafOfModules.map_id]
      apply ModuleCat.exteriorPower.hom_ext
      apply ModuleCat.AlternatingMap.ext
      intro v
      dsimp only [ModuleCat.AlternatingMap.postcomp, ModuleCat.exteriorPower.mk]
      exact exteriorMap_ιMulti (O.map (𝟙 U)).hom (M.obj U) (M.obj U) _ q v)
    (fun {U V W} i j => by
      apply ModuleCat.exteriorPower.hom_ext
      apply ModuleCat.AlternatingMap.ext
      intro v
      change exteriorMap (O.map (i ≫ j)).hom (M.obj U) (M.obj W)
          (M.map (i ≫ j)) q (exteriorPower.ιMulti (O.obj U) q v) =
        exteriorMap (O.map j).hom (M.obj V) (M.obj W) (M.map j) q
          (exteriorMap (O.map i).hom (M.obj U) (M.obj V) (M.map i) q
            (exteriorPower.ιMulti (O.obj U) q v))
      exact (exteriorMap_ιMulti (O.map (i ≫ j)).hom (M.obj U) (M.obj W)
          (M.map (i ≫ j)) q v).trans
        ((congrArg (exteriorPower.ιMulti (O.obj W) q (M := M.obj W))
          (funext (fun k => M.map_comp_apply i j (v k)))).trans
          (((exteriorMap_ιMulti (O.map j).hom (M.obj V) (M.obj W) (M.map j) q
            (fun k => M.map i (v k))).symm).trans
              (congrArg (exteriorMap (O.map j).hom (M.obj V) (M.obj W) (M.map j) q)
                (exteriorMap_ιMulti (O.map i).hom (M.obj U) (M.obj V) (M.map i) q v).symm))))

/-- Exterior powers of sections, with the induced restriction maps. -/
def exteriorPresheaf (M : X.PresheafOfModules) (q : Nat) : X.PresheafOfModules :=
  exteriorPresheafOf X.presheaf M q

/-- Exterior powers are sheafified sectionwise exterior powers. -/
def sheafExterior (M : X.Modules) (q : Nat) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (exteriorPresheaf M.val q)

/-- An alternating map on each open subset, compatible with restriction. -/
def SheafAlternating (M P : X.Modules) (q : Nat) :=
  { a : ∀ U : X.Opensᵒᵖ,
      (M.val.obj U) [⋀^Fin q]→ₗ[X.presheaf.obj U] (P.val.obj U) //
    ∀ {U V : X.Opensᵒᵖ} (i : U ⟶ V) (v : Fin q → M.val.obj U),
      P.val.map i (a U v) = a V (fun j => M.val.map i (v j)) }

set_option backward.isDefEq.respectTransparency false in
/-- The alternating universal property on all open subsets. -/
def sheafExteriorAlternatingEquiv (M P : X.Modules) (q : Nat) :
    (sheafExterior M q ⟶ P) ≃ SheafAlternating M P q :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).trans
    { toFun := fun f => ⟨fun U => (f.app U).hom.compAlternatingMap
          (exteriorPower.ιMulti (X.presheaf.obj U) q), fun {U V} i v => by
          exact (PresheafOfModules.naturality_apply f i
            (exteriorPower.ιMulti (X.presheaf.obj U) q v)).symm.trans
              (congrArg (f.app _)
                (exteriorMap_ιMulti (X.presheaf.map i).hom (M.val.obj U) (M.val.obj V)
                  (M.val.map i) q v))⟩
      invFun := fun a =>
        { app := fun U => ModuleCat.ofHom (exteriorPower.alternatingMapLinearEquiv (a.1 U))
          naturality := fun {U V} i => by
            apply ModuleCat.exteriorPower.hom_ext
            apply ModuleCat.AlternatingMap.ext
            intro v
            change exteriorPower.alternatingMapLinearEquiv (a.1 V)
                (exteriorMap (X.presheaf.map i).hom (M.val.obj U) (M.val.obj V)
                  (M.val.map i) q (exteriorPower.ιMulti (X.presheaf.obj U) q v)) =
              P.val.map i (exteriorPower.alternatingMapLinearEquiv (a.1 U)
                (exteriorPower.ιMulti (X.presheaf.obj U) q v))
            rw [exteriorMap_ιMulti, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
              exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
            exact (a.2 i v).symm }
      left_inv := fun f => by
        apply PresheafOfModules.hom_ext
        intro U
        apply ModuleCat.exteriorPower.hom_ext
        apply ModuleCat.AlternatingMap.ext
        intro v
        exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _
      right_inv := fun a => by
        apply Subtype.ext
        funext U
        ext v
        exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _ }

set_option backward.isDefEq.respectTransparency false in
/-- The first exterior power identifies with the original sheaf. -/
def sheafExteriorOneIso (M : X.Modules) : sheafExterior M 1 ≅ M :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
      (PresheafOfModulesOfCommRing.isoMk
        (fun U => (exteriorPower.oneEquiv (X.presheaf.obj U) (M.val.obj U)).toModuleIso)
        (fun {U V} i => by
          apply ModuleCat.exteriorPower.hom_ext
          apply ModuleCat.AlternatingMap.ext
          intro v
          change exteriorPower.oneEquiv (X.presheaf.obj V) (M.val.obj V)
              (exteriorMap (X.presheaf.map i).hom (M.val.obj U) (M.val.obj V)
                (M.val.map i) 1 (exteriorPower.ιMulti (X.presheaf.obj U) 1 v)) =
            M.val.map i (exteriorPower.oneEquiv (X.presheaf.obj U) (M.val.obj U)
              (exteriorPower.ιMulti (X.presheaf.obj U) 1 v))
          rw [exteriorMap_ιMulti, exteriorPower.oneEquiv_ιMulti,
            exteriorPower.oneEquiv_ιMulti]
          rfl)) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app M

/-- The tensor of two sections, mapped into the sheafification. -/
def sheafTensorSection (M N : X.Modules) (U : X.Opensᵒᵖ)
    (m : M.val.obj U) (n : N.val.obj U) : (sheafTensor M N).val.obj U :=
  (sheafTensorBilinearEquiv M N (sheafTensor M N) (𝟙 _)).1 U m n

set_option backward.isDefEq.respectTransparency false in
theorem sheafTensorBilinearEquiv_apply (M N P : X.Modules)
    (f : sheafTensor M N ⟶ P) (U : X.Opensᵒᵖ)
    (m : M.val.obj U) (n : N.val.obj U) :
    (sheafTensorBilinearEquiv M N P f).1 U m n =
      f.val.app U (sheafTensorSection M N U m n) := rfl

theorem sheafTensorSection_restrict (M N : X.Modules) {U V : X.Opensᵒᵖ}
    (i : U ⟶ V) (m : M.val.obj U) (n : N.val.obj U) :
    (sheafTensor M N).val.map i (sheafTensorSection M N U m n) =
      sheafTensorSection M N V (M.val.map i m) (N.val.map i n) :=
  (sheafTensorBilinearEquiv M N (sheafTensor M N) (𝟙 _)).2 i m n

/-- The exterior product of a tuple of sections, mapped into the sheafification. -/
def sheafExteriorSection (M : X.Modules) (q : Nat) (U : X.Opensᵒᵖ)
    (v : Fin q → M.val.obj U) : (sheafExterior M q).val.obj U :=
  (sheafExteriorAlternatingEquiv M (sheafExterior M q) q (𝟙 _)).1 U v

set_option backward.isDefEq.respectTransparency false in
theorem sheafExteriorAlternatingEquiv_apply (M P : X.Modules) (q : Nat)
    (f : sheafExterior M q ⟶ P) (U : X.Opensᵒᵖ) (v : Fin q → M.val.obj U) :
    (sheafExteriorAlternatingEquiv M P q f).1 U v =
      f.val.app U (sheafExteriorSection M q U v) := rfl

theorem sheafExteriorSection_restrict (M : X.Modules) (q : Nat) {U V : X.Opensᵒᵖ}
    (i : U ⟶ V) (v : Fin q → M.val.obj U) :
    (sheafExterior M q).val.map i (sheafExteriorSection M q U v) =
      sheafExteriorSection M q V (fun j => M.val.map i (v j)) :=
  (sheafExteriorAlternatingEquiv M (sheafExterior M q) q (𝟙 _)).2 i v

end Projective.GeometricCohomology
