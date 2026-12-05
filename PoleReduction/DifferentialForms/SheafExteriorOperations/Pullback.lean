import PoleReduction.DifferentialForms.SheafFormsPullback.Core
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Sites.Monoidal
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-! Pullback maps induced by tensor and exterior universal properties. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace Projective.GeometricCohomology

variable {X Y : Scheme.{0}}

local instance (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

instance sheafPushforward_isRightAdjoint (g : Y ⟶ X) :
    (SheafOfModules.pushforward.{0} g.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction g).isRightAdjoint

instance sheafPullbackSite_final (g : Y ⟶ X) : (TopologicalSpace.Opens.map g.base).Final := by
  let F := TopologicalSpace.Opens.map g.base
  have : Limits.PreservesLimit (Functor.empty.{0} X.Opens) F :=
    Limits.preservesTerminal_of_iso F (eqToIso (by
      have hX : (⊤_ X.Opens) = ⊤ :=
        le_antisymm le_top (leOfHom (Limits.terminal.from ⊤))
      have hY : (⊤_ Y.Opens) = ⊤ :=
        le_antisymm le_top (leOfHom (Limits.terminal.from ⊤))
      simp [F, hX, hY]))
  infer_instance

def sheafUnitPullbackIso (g : Y ⟶ X) :
    (Scheme.Modules.pullback g).obj (SheafOfModules.unit X.ringCatSheaf) ≅
      SheafOfModules.unit Y.ringCatSheaf := by
  have : IsIso (SheafOfModules.pullbackObjUnitToUnit.{0} g.toRingCatSheafHom) := by
    infer_instance
  exact asIso (SheafOfModules.pullbackObjUnitToUnit.{0} g.toRingCatSheafHom)

theorem sheafTensor_hom_ext (M N : X.Modules) {P : X.Modules}
    (f g : sheafTensor M N ⟶ P)
    (h : ∀ U m n, f.val.app U (sheafTensorSection M N U m n) =
      g.val.app U (sheafTensorSection M N U m n)) : f = g := by
  apply (sheafTensorBilinearEquiv M N P).injective
  apply Subtype.ext
  funext U
  ext m n
  rw [sheafTensorBilinearEquiv_apply, sheafTensorBilinearEquiv_apply]
  exact h U m n

theorem sheafTensorMap_section {M M' N N' : X.Modules} (a : M ⟶ M') (b : N ⟶ N')
    (U : X.Opensᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    (sheafTensorMap a b).val.app U (sheafTensorSection M N U m n) =
      sheafTensorSection M' N' U (a.val.app U m) (b.val.app U n) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  have h := adj.unit.naturality
    (PresheafOfModulesOfCommRing.Monoidal.tensorHom a.val b.val)
  exact (congrArg (fun f => f.app U (m ⊗ₜ n)) h).symm

private def tensorPushforwardBilinear (g : Y ⟶ X)
    {M M' : X.Modules} {N N' : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward g).obj N)
    (b : M' ⟶ (Scheme.Modules.pushforward g).obj N') (U : X.Opensᵒᵖ) :
    M.val.obj U →ₗ[X.presheaf.obj U] M'.val.obj U →ₗ[X.presheaf.obj U]
      (((Scheme.Modules.pushforward g).obj (sheafTensor N N')).val.obj U) := by
  letI := (g.app U.unop).hom.toAlgebra
  letI : Module (X.presheaf.obj U) (N.val.obj (op (g ⁻¹ᵁ U.unop))) :=
    (((Scheme.Modules.pushforward g).obj N).val.obj U).isModule
  letI : Module (X.presheaf.obj U) (N'.val.obj (op (g ⁻¹ᵁ U.unop))) :=
    (((Scheme.Modules.pushforward g).obj N').val.obj U).isModule
  letI : Module (X.presheaf.obj U) ((sheafTensor N N').val.obj (op (g ⁻¹ᵁ U.unop))) :=
    (((Scheme.Modules.pushforward g).obj (sheafTensor N N')).val.obj U).isModule
  letI : IsScalarTower (X.presheaf.obj U) (Y.presheaf.obj (op (g ⁻¹ᵁ U.unop)))
      (N.val.obj (op (g ⁻¹ᵁ U.unop))) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower (X.presheaf.obj U) (Y.presheaf.obj (op (g ⁻¹ᵁ U.unop)))
      (N'.val.obj (op (g ⁻¹ᵁ U.unop))) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower (X.presheaf.obj U) (Y.presheaf.obj (op (g ⁻¹ᵁ U.unop)))
      ((sheafTensor N N').val.obj (op (g ⁻¹ᵁ U.unop))) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact (((sheafTensorBilinearEquiv N N' (sheafTensor N N') (𝟙 _)).1
    (op (g ⁻¹ᵁ U.unop))).restrictScalars₁₂ (X.presheaf.obj U) (X.presheaf.obj U)).compl₁₂
      (a.val.app U).hom (b.val.app U).hom

def sheafTensorPushforward (g : Y ⟶ X) {M M' : X.Modules} {N N' : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward g).obj N)
    (b : M' ⟶ (Scheme.Modules.pushforward g).obj N') :
    sheafTensor M M' ⟶ (Scheme.Modules.pushforward g).obj (sheafTensor N N') :=
  (sheafTensorBilinearEquiv M M' _).symm
    ⟨tensorPushforwardBilinear g a b, fun {U V} i m n => by
      change (sheafTensor N N').val.map ((TopologicalSpace.Opens.map g.base).map i.unop).op
          (sheafTensorSection N N' (op (g ⁻¹ᵁ U.unop)) (a.val.app U m) (b.val.app U n)) =
        sheafTensorSection N N' (op (g ⁻¹ᵁ V.unop))
          (a.val.app V (M.val.map i m)) (b.val.app V (M'.val.map i n))
      rw [sheafTensorSection_restrict]
      rw [PresheafOfModules.naturality_apply, PresheafOfModules.naturality_apply]
      rfl⟩

theorem sheafTensorPushforward_section (g : Y ⟶ X) {M M' : X.Modules} {N N' : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward g).obj N)
    (b : M' ⟶ (Scheme.Modules.pushforward g).obj N') (U : X.Opensᵒᵖ)
    (m : M.val.obj U) (n : M'.val.obj U) :
    (sheafTensorPushforward g a b).val.app U (sheafTensorSection M M' U m n) =
      sheafTensorSection N N' (op (g ⁻¹ᵁ U.unop)) (a.val.app U m) (b.val.app U n) := by
  rw [← sheafTensorBilinearEquiv_apply]
  unfold sheafTensorPushforward
  rw [Equiv.apply_symm_apply]
  rfl

theorem sheafExteriorPushforward_section (g : Y ⟶ X) {M : X.Modules} {N : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward g).obj N) (q : Nat) (U : X.Opensᵒᵖ)
    (v : Fin q → M.val.obj U) :
    (sheafExteriorPushforward g a q).val.app U (sheafExteriorSection M q U v) =
      sheafExteriorSection N q (op (g ⁻¹ᵁ U.unop)) (fun i => a.val.app U (v i)) := by
  rw [← sheafExteriorAlternatingEquiv_apply]
  change (sheafExteriorAlternatingEquiv M _ q
    ((sheafExteriorAlternatingEquiv M _ q).symm _)).1 U v = _
  rw [Equiv.apply_symm_apply]
  rfl

def sheafTensorPullbackHom (g : Y ⟶ X) (M N : X.Modules) :
    (Scheme.Modules.pullback g).obj (sheafTensor M N) ⟶
      sheafTensor ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
    (sheafTensorPushforward g
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M)
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N))

def sheafExteriorPullbackHom (g : Y ⟶ X) (M : X.Modules) (q : Nat) :
    (Scheme.Modules.pullback g).obj (sheafExterior M q) ⟶
      sheafExterior ((Scheme.Modules.pullback g).obj M) q :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
    (sheafExteriorPushforward g
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M) q)

theorem sheafTensorPullbackHom_adjoint (g : Y ⟶ X) (M N : X.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafTensor M N) ≫
      (Scheme.Modules.pushforward g).map (sheafTensorPullbackHom g M N) =
    sheafTensorPushforward g ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M)
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N) :=
by
  change (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ _ = _
  exact Equiv.apply_symm_apply _ _

theorem sheafExteriorPullbackHom_adjoint (g : Y ⟶ X) (M : X.Modules) (q : Nat) :
    (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafExterior M q) ≫
      (Scheme.Modules.pushforward g).map (sheafExteriorPullbackHom g M q) =
    sheafExteriorPushforward g ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M) q :=
by
  change (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ _ = _
  exact Equiv.apply_symm_apply _ _

theorem sheafTensorPullbackHom_unit_section (g : Y ⟶ X) (M N : X.Modules)
    (U : X.Opens) (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    (sheafTensorPullbackHom g M N).val.app (op (g ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafTensor M N)).val.app
          (op U) (sheafTensorSection M N (op U) m n)) =
      sheafTensorSection ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N)
        (op (g ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) m)
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op U) n) := by
  exact (congrArg (fun f => f.val.app (op U) (sheafTensorSection M N (op U) m n))
    (sheafTensorPullbackHom_adjoint g M N)).trans
      (sheafTensorPushforward_section g _ _ (op U) m n)

theorem sheafExteriorPullbackHom_unit_section (g : Y ⟶ X) (M : X.Modules) (q : Nat)
    (U : X.Opens) (v : Fin q → M.val.obj (op U)) :
    (sheafExteriorPullbackHom g M q).val.app (op (g ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafExterior M q)).val.app
          (op U) (sheafExteriorSection M q (op U) v)) =
      sheafExteriorSection ((Scheme.Modules.pullback g).obj M) q (op (g ⁻¹ᵁ U))
        (fun i => ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app
          (op U) (v i)) := by
  exact (congrArg (fun f => f.val.app (op U) (sheafExteriorSection M q (op U) v))
    (sheafExteriorPullbackHom_adjoint g M q)).trans
      (sheafExteriorPushforward_section g _ q (op U) v)

theorem sheafUnitPullbackIso_adjoint (g : Y ⟶ X) :
    (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (SheafOfModules.unit X.ringCatSheaf) ≫
        (Scheme.Modules.pushforward g).map (sheafUnitPullbackIso g).hom =
      SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom :=
  SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _

theorem sheafUnitPullbackIso_hom_unit_section (g : Y ⟶ X) (U : X.Opens)
    (a : X.presheaf.obj (op U)) :
    (sheafUnitPullbackIso g).hom.val.app (op (g ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
          (SheafOfModules.unit X.ringCatSheaf)).val.app (op U) a) = g.app U a :=
  congrArg (fun f => f.val.app (op U) a) (sheafUnitPullbackIso_adjoint g)

theorem sheafUnitPullbackIso_inv_unit_section (g : Y ⟶ X) (U : X.Opens)
    (a : X.presheaf.obj (op U)) :
    (sheafUnitPullbackIso g).inv.val.app (op (g ⁻¹ᵁ U)) (g.app U a) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        (SheafOfModules.unit X.ringCatSheaf)).val.app (op U) a := by
  rw [← sheafUnitPullbackIso_hom_unit_section]
  exact congrArg (fun f => f.val.app (op (g ⁻¹ᵁ U))
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
      (SheafOfModules.unit X.ringCatSheaf)).val.app (op U) a))
    (sheafUnitPullbackIso g).hom_inv_id

theorem sheafTensorPushforward_natural_source (g : Y ⟶ X)
    {M M' K K' : X.Modules} {N N' : Y.Modules}
    (u : K ⟶ M) (u' : K' ⟶ M')
    (a : M ⟶ (Scheme.Modules.pushforward g).obj N)
    (b : M' ⟶ (Scheme.Modules.pushforward g).obj N') :
    sheafTensorPushforward g (u ≫ a) (u' ≫ b) =
      sheafTensorMap u u' ≫ sheafTensorPushforward g a b := by
  apply sheafTensor_hom_ext
  intro U m n
  change _ = (sheafTensorPushforward g a b).val.app U
    ((sheafTensorMap u u').val.app U (sheafTensorSection K K' U m n))
  rw [sheafTensorMap_section, sheafTensorPushforward_section, sheafTensorPushforward_section]
  rfl

theorem sheafTensorPushforward_natural_target (g : Y ⟶ X)
    {M M' : X.Modules} {N N' P P' : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward g).obj N)
    (b : M' ⟶ (Scheme.Modules.pushforward g).obj N') (u : N ⟶ P) (u' : N' ⟶ P') :
    sheafTensorPushforward g (a ≫ (Scheme.Modules.pushforward g).map u)
        (b ≫ (Scheme.Modules.pushforward g).map u') =
      sheafTensorPushforward g a b ≫ (Scheme.Modules.pushforward g).map (sheafTensorMap u u') := by
  apply sheafTensor_hom_ext
  intro U m n
  change _ = (sheafTensorMap u u').val.app (op (g ⁻¹ᵁ U.unop))
    ((sheafTensorPushforward g a b).val.app U (sheafTensorSection M M' U m n))
  rw [sheafTensorPushforward_section, sheafTensorPushforward_section, sheafTensorMap_section]
  rfl

theorem sheafExteriorPushforward_natural_source (g : Y ⟶ X)
    {K M : X.Modules} {N : Y.Modules}
    (u : K ⟶ M) (a : M ⟶ (Scheme.Modules.pushforward g).obj N) (q : Nat) :
    sheafExteriorPushforward g (u ≫ a) q =
      sheafExteriorMap u q ≫ sheafExteriorPushforward g a q := by
  apply sheafExterior_hom_ext
  intro U v
  change _ = (sheafExteriorPushforward g a q).val.app U
    ((sheafExteriorMap u q).val.app U (sheafExteriorSection K q U v))
  rw [sheafExteriorMap_section, sheafExteriorPushforward_section, sheafExteriorPushforward_section]
  rfl

theorem sheafExteriorPushforward_natural_target (g : Y ⟶ X)
    {M : X.Modules} {N P : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward g).obj N)
    (u : N ⟶ P) (q : Nat) :
    sheafExteriorPushforward g (a ≫ (Scheme.Modules.pushforward g).map u) q =
      sheafExteriorPushforward g a q ≫
        (Scheme.Modules.pushforward g).map (sheafExteriorMap u q) := by
  apply sheafExterior_hom_ext
  intro U v
  change _ = (sheafExteriorMap u q).val.app (op (g ⁻¹ᵁ U.unop))
    ((sheafExteriorPushforward g a q).val.app U (sheafExteriorSection M q U v))
  rw [sheafExteriorPushforward_section, sheafExteriorPushforward_section, sheafExteriorMap_section]
  rfl

theorem sheafTensorPullbackHom_natural (g : Y ⟶ X) {M M' N N' : X.Modules}
    (a : M ⟶ M') (b : N ⟶ N') :
    (Scheme.Modules.pullback g).map (sheafTensorMap a b) ≫ sheafTensorPullbackHom g M' N' =
      sheafTensorPullbackHom g M N ≫
        sheafTensorMap ((Scheme.Modules.pullback g).map a) ((Scheme.Modules.pullback g).map b) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  unfold sheafTensorPullbackHom
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    ← sheafTensorPushforward_natural_source, ← sheafTensorPushforward_natural_target]
  congr 1
  · exact (Scheme.Modules.pullbackPushforwardAdjunction g).unit.naturality a
  · exact (Scheme.Modules.pullbackPushforwardAdjunction g).unit.naturality b

theorem sheafExteriorPullbackHom_natural (g : Y ⟶ X) {M N : X.Modules}
    (a : M ⟶ N) (q : Nat) :
    (Scheme.Modules.pullback g).map (sheafExteriorMap a q) ≫ sheafExteriorPullbackHom g N q =
      sheafExteriorPullbackHom g M q ≫ sheafExteriorMap ((Scheme.Modules.pullback g).map a) q := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  unfold sheafExteriorPullbackHom
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    ← sheafExteriorPushforward_natural_source, ← sheafExteriorPushforward_natural_target]
  congr 1
  exact (Scheme.Modules.pullbackPushforwardAdjunction g).unit.naturality a

theorem homEquiv_sheafTensorPullbackHom_comp (g : Y ⟶ X) {M M' : X.Modules}
    {N N' : Y.Modules} (a : (Scheme.Modules.pullback g).obj M ⟶ N)
    (b : (Scheme.Modules.pullback g).obj M' ⟶ N') :
    (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
        (sheafTensorPullbackHom g M M' ≫ sheafTensorMap a b) =
      sheafTensorPushforward g
        ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ a)
        ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ b) := by
  rw [Adjunction.homEquiv_naturality_right, sheafTensorPullbackHom, Equiv.apply_symm_apply,
    ← sheafTensorPushforward_natural_target, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]

theorem homEquiv_sheafExteriorPullbackHom_comp (g : Y ⟶ X) {M : X.Modules}
    {N : Y.Modules} (a : (Scheme.Modules.pullback g).obj M ⟶ N) (q : Nat) :
    (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
        (sheafExteriorPullbackHom g M q ≫ sheafExteriorMap a q) =
      sheafExteriorPushforward g
        ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ a) q := by
  rw [Adjunction.homEquiv_naturality_right, sheafExteriorPullbackHom, Equiv.apply_symm_apply,
    ← sheafExteriorPushforward_natural_target, Adjunction.homEquiv_unit]

theorem sheafTensorPullbackHom_id (M N : X.Modules) :
    sheafTensorPullbackHom (𝟙 X) M N ≫
        sheafTensorMap ((Scheme.Modules.pullbackId X).hom.app M)
          ((Scheme.Modules.pullbackId X).hom.app N) =
      (Scheme.Modules.pullbackId X).hom.app (sheafTensor M N) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _).injective
  rw [homEquiv_sheafTensorPullbackHom_comp]
  have h (P : X.Modules) :
      (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _
          ((Scheme.Modules.pullbackId X).hom.app P) =
        (Scheme.Modules.pushforwardId X).inv.app P :=
    congrArg (fun k => k.app P) (Scheme.Modules.conjugateEquiv_pullbackId_hom X)
  erw [h M, h N, h (sheafTensor M N)]
  apply sheafTensor_hom_ext
  intro U m n
  rw [sheafTensorPushforward_section]
  rfl

theorem sheafExteriorPullbackHom_id (M : X.Modules) (q : Nat) :
    sheafExteriorPullbackHom (𝟙 X) M q ≫
        sheafExteriorMap ((Scheme.Modules.pullbackId X).hom.app M) q =
      (Scheme.Modules.pullbackId X).hom.app (sheafExterior M q) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _).injective
  rw [homEquiv_sheafExteriorPullbackHom_comp]
  have h (P : X.Modules) :
      (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _
          ((Scheme.Modules.pullbackId X).hom.app P) =
        (Scheme.Modules.pushforwardId X).inv.app P :=
    congrArg (fun k => k.app P) (Scheme.Modules.conjugateEquiv_pullbackId_hom X)
  erw [h M, h (sheafExterior M q)]
  apply sheafExterior_hom_ext
  intro U v
  rw [sheafExteriorPushforward_section]
  rfl

theorem sheafExteriorPullbackHom_zero (g : Y ⟶ X) (M : X.Modules) :
    sheafExteriorPullbackHom g M 0 ≫ (sheafExteriorZeroIso _).hom =
      (Scheme.Modules.pullback g).map (sheafExteriorZeroIso M).hom ≫
        (sheafUnitPullbackIso g).hom := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left]
  unfold sheafExteriorPullbackHom
  rw [Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_unit, sheafUnitPullbackIso_adjoint]
  apply sheafExterior_hom_ext
  intro U v
  change (sheafExteriorZeroIso _).hom.val.app (op (g ⁻¹ᵁ U.unop))
      ((sheafExteriorPushforward g _ 0).val.app U (sheafExteriorSection M 0 U v)) =
    (g.app U.unop) ((sheafExteriorZeroIso M).hom.val.app U (sheafExteriorSection M 0 U v))
  rw [sheafExteriorPushforward_section, sheafExteriorZeroIso_section,
    sheafExteriorZeroIso_section, map_one]

theorem sheafExteriorPullbackHom_one (g : Y ⟶ X) (M : X.Modules) :
    sheafExteriorPullbackHom g M 1 ≫ (sheafExteriorOneIso _).hom =
      (Scheme.Modules.pullback g).map (sheafExteriorOneIso M).hom := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, sheafExteriorPullbackHom,
    Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  rw [show (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafExterior M 1) ≫
      (Scheme.Modules.pushforward g).map
        ((Scheme.Modules.pullback g).map (sheafExteriorOneIso M).hom) =
      (sheafExteriorOneIso M).hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M
    from ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.naturality _).symm]
  apply sheafExterior_hom_ext
  intro U v
  change (sheafExteriorOneIso _).hom.val.app (op (g ⁻¹ᵁ U.unop))
      ((sheafExteriorPushforward g _ 1).val.app U (sheafExteriorSection M 1 U v)) =
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app U
      ((sheafExteriorOneIso M).hom.val.app U (sheafExteriorSection M 1 U v))
  rw [sheafExteriorPushforward_section, sheafExteriorOneIso_section, sheafExteriorOneIso_section]
  rfl

instance sheafExteriorPullbackHom_zero_isIso (g : Y ⟶ X) (M : X.Modules) :
    IsIso (sheafExteriorPullbackHom g M 0) := by
  have : IsIso (sheafExteriorPullbackHom g M 0 ≫ (sheafExteriorZeroIso _).hom) := by
    rw [sheafExteriorPullbackHom_zero]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (sheafExteriorZeroIso _).hom

instance sheafExteriorPullbackHom_one_isIso (g : Y ⟶ X) (M : X.Modules) :
    IsIso (sheafExteriorPullbackHom g M 1) := by
  have : IsIso (sheafExteriorPullbackHom g M 1 ≫ (sheafExteriorOneIso _).hom) := by
    rw [sheafExteriorPullbackHom_one]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (sheafExteriorOneIso _).hom

theorem sheafTensorPushforward_comp {Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X)
    {M M' : X.Modules} {N N' : Y.Modules} {P P' : Z.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward g).obj N)
    (a' : M' ⟶ (Scheme.Modules.pushforward g).obj N')
    (b : N ⟶ (Scheme.Modules.pushforward f).obj P)
    (b' : N' ⟶ (Scheme.Modules.pushforward f).obj P') :
    sheafTensorPushforward (f ≫ g)
        (a ≫ (Scheme.Modules.pushforward g).map b ≫ (Scheme.Modules.pushforwardComp f g).hom.app P)
        (a' ≫ (Scheme.Modules.pushforward g).map b' ≫
          (Scheme.Modules.pushforwardComp f g).hom.app P') =
      sheafTensorPushforward g a a' ≫
        (Scheme.Modules.pushforward g).map (sheafTensorPushforward f b b') ≫
          (Scheme.Modules.pushforwardComp f g).hom.app (sheafTensor P P') := by
  apply sheafTensor_hom_ext
  intro U m n
  change (sheafTensorPushforward (f ≫ g) _ _).val.app U (sheafTensorSection M M' U m n) =
    (sheafTensorPushforward f b b').val.app (op (g ⁻¹ᵁ U.unop))
      ((sheafTensorPushforward g a a').val.app U (sheafTensorSection M M' U m n))
  rw [sheafTensorPushforward_section, sheafTensorPushforward_section,
    sheafTensorPushforward_section]
  rfl

theorem sheafExteriorPushforward_comp {Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X)
    {M : X.Modules} {N : Y.Modules} {P : Z.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward g).obj N)
    (b : N ⟶ (Scheme.Modules.pushforward f).obj P) (q : Nat) :
    sheafExteriorPushforward (f ≫ g)
        (a ≫ (Scheme.Modules.pushforward g).map b ≫
          (Scheme.Modules.pushforwardComp f g).hom.app P) q =
      sheafExteriorPushforward g a q ≫
        (Scheme.Modules.pushforward g).map (sheafExteriorPushforward f b q) ≫
          (Scheme.Modules.pushforwardComp f g).hom.app (sheafExterior P q) := by
  apply sheafExterior_hom_ext
  intro U v
  change (sheafExteriorPushforward (f ≫ g) _ q).val.app U (sheafExteriorSection M q U v) =
    (sheafExteriorPushforward f b q).val.app (op (g ⁻¹ᵁ U.unop))
      ((sheafExteriorPushforward g a q).val.app U (sheafExteriorSection M q U v))
  rw [sheafExteriorPushforward_section, sheafExteriorPushforward_section,
    sheafExteriorPushforward_section]
  rfl

theorem sheafExteriorPullbackHom_comp {Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X)
    (M : X.Modules) (q : Nat) :
    (Scheme.Modules.pullback f).map (sheafExteriorPullbackHom g M q) ≫
        sheafExteriorPullbackHom f ((Scheme.Modules.pullback g).obj M) q =
      (Scheme.Modules.pullbackComp f g).hom.app (sheafExterior M q) ≫
        sheafExteriorPullbackHom (f ≫ g) M q ≫
          sheafExteriorMap ((Scheme.Modules.pullbackComp f g).inv.app M) q := by
  let adj₁ := (Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (Scheme.Modules.pullbackPushforwardAdjunction f)
  let adj₂ := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  let c := (Scheme.Modules.pullback f).map (sheafExteriorPullbackHom g M q) ≫
    sheafExteriorPullbackHom f ((Scheme.Modules.pullback g).obj M) q
  have hu := unit_conjugateEquiv adj₁ adj₂ (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at hu
  have hm : adj₂.homEquiv _ _
      ((Scheme.Modules.pullbackComp f g).inv.app (sheafExterior M q) ≫ c) =
      adj₁.homEquiv _ _ c ≫ (Scheme.Modules.pushforwardComp f g).hom.app
        (sheafExterior ((Scheme.Modules.pullback f).obj
          ((Scheme.Modules.pullback g).obj M)) q) := by
    have ht := unit_conjugateEquiv adj₁ adj₂ (Scheme.Modules.pullbackComp f g).inv
      (sheafExterior M q)
    rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at ht
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, ← ht,
      Category.assoc, ← NatTrans.naturality, ← Category.assoc]
    rfl
  apply (cancel_epi ((Scheme.Modules.pullbackComp f g).inv.app (sheafExterior M q))).mp
  simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  change (Scheme.Modules.pullbackComp f g).inv.app (sheafExterior M q) ≫ c = _
  apply (adj₂.homEquiv _ _).injective
  rw [hm, homEquiv_sheafExteriorPullbackHom_comp]
  dsimp only [adj₁]
  rw [Adjunction.comp_homEquiv]
  change (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ c) ≫ _ = _
  dsimp only [c]
  rw [Adjunction.homEquiv_naturality_left]
  unfold sheafExteriorPullbackHom
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
    Category.assoc, ← sheafExteriorPushforward_comp]
  exact congrArg (fun a => sheafExteriorPushforward (f ≫ g) a q) hu

theorem sheafTensorPullbackHom_comp {Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X)
    (M N : X.Modules) :
    (Scheme.Modules.pullback f).map (sheafTensorPullbackHom g M N) ≫
        sheafTensorPullbackHom f ((Scheme.Modules.pullback g).obj M)
          ((Scheme.Modules.pullback g).obj N) =
      (Scheme.Modules.pullbackComp f g).hom.app (sheafTensor M N) ≫
        sheafTensorPullbackHom (f ≫ g) M N ≫
          sheafTensorMap ((Scheme.Modules.pullbackComp f g).inv.app M)
            ((Scheme.Modules.pullbackComp f g).inv.app N) := by
  let adj₁ := (Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (Scheme.Modules.pullbackPushforwardAdjunction f)
  let adj₂ := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  let c := (Scheme.Modules.pullback f).map (sheafTensorPullbackHom g M N) ≫
    sheafTensorPullbackHom f ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N)
  have hu (P : X.Modules) : adj₁.unit.app P ≫
      (Scheme.Modules.pushforwardComp f g).hom.app
        ((Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f).obj P) =
      adj₂.unit.app P ≫ (Scheme.Modules.pushforward (f ≫ g)).map
        ((Scheme.Modules.pullbackComp f g).inv.app P) := by
    have h := unit_conjugateEquiv adj₁ adj₂ (Scheme.Modules.pullbackComp f g).inv P
    rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
    exact h
  have hm : adj₂.homEquiv _ _
      ((Scheme.Modules.pullbackComp f g).inv.app (sheafTensor M N) ≫ c) =
      adj₁.homEquiv _ _ c ≫ (Scheme.Modules.pushforwardComp f g).hom.app
        (sheafTensor ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M))
          ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj N))) := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, ← hu,
      Category.assoc, ← NatTrans.naturality, ← Category.assoc]
    rfl
  apply (cancel_epi ((Scheme.Modules.pullbackComp f g).inv.app (sheafTensor M N))).mp
  simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  change (Scheme.Modules.pullbackComp f g).inv.app (sheafTensor M N) ≫ c = _
  apply (adj₂.homEquiv _ _).injective
  rw [hm, homEquiv_sheafTensorPullbackHom_comp]
  dsimp only [adj₁]
  rw [Adjunction.comp_homEquiv]
  change (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ c) ≫ _ = _
  dsimp only [c]
  rw [Adjunction.homEquiv_naturality_left]
  unfold sheafTensorPullbackHom
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
    Category.assoc, ← sheafTensorPushforward_comp]
  congr 1
  · exact hu M
  · exact hu N

theorem sheafUnitPullbackIso_id :
    (sheafUnitPullbackIso (𝟙 X)).hom =
      (Scheme.Modules.pullbackId X).hom.app (SheafOfModules.unit X.ringCatSheaf) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, sheafUnitPullbackIso_adjoint]
  have h : (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _
      ((Scheme.Modules.pullbackId X).hom.app (SheafOfModules.unit X.ringCatSheaf)) =
      (Scheme.Modules.pushforwardId X).inv.app (SheafOfModules.unit X.ringCatSheaf) :=
    congrArg (fun k => k.app (SheafOfModules.unit X.ringCatSheaf))
      (Scheme.Modules.conjugateEquiv_pullbackId_hom X)
  erw [h]
  rfl

theorem sheafUnitPullbackIso_comp {Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X) :
    (sheafUnitPullbackIso (f ≫ g)).hom =
      (Scheme.Modules.pullbackComp f g).inv.app (SheafOfModules.unit X.ringCatSheaf) ≫
        (Scheme.Modules.pullback f).map (sheafUnitPullbackIso g).hom ≫
          (sheafUnitPullbackIso f).hom := by
  let adj₁ := (Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (Scheme.Modules.pullbackPushforwardAdjunction f)
  let adj₂ := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  let c := (Scheme.Modules.pullback f).map (sheafUnitPullbackIso g).hom ≫
    (sheafUnitPullbackIso f).hom
  have hu := unit_conjugateEquiv adj₁ adj₂ (Scheme.Modules.pullbackComp f g).inv
    (SheafOfModules.unit X.ringCatSheaf)
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at hu
  have hm : adj₂.homEquiv _ _ ((Scheme.Modules.pullbackComp f g).inv.app
      (SheafOfModules.unit X.ringCatSheaf) ≫ c) =
      adj₁.homEquiv _ _ c ≫ (Scheme.Modules.pushforwardComp f g).hom.app
        (SheafOfModules.unit Z.ringCatSheaf) := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, ← hu,
      Category.assoc, ← NatTrans.naturality, ← Category.assoc]
    rfl
  apply (adj₂.homEquiv _ _).injective
  change adj₂.homEquiv _ _ (sheafUnitPullbackIso (f ≫ g)).hom =
    adj₂.homEquiv _ _ ((Scheme.Modules.pullbackComp f g).inv.app
      (SheafOfModules.unit X.ringCatSheaf) ≫ c)
  rw [hm]
  dsimp only [adj₁]
  rw [Adjunction.comp_homEquiv]
  change _ = (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ c) ≫ _
  dsimp only [c]
  rw [Adjunction.homEquiv_naturality_left]
  rw [show (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (sheafUnitPullbackIso f).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom from
        sheafUnitPullbackIso_adjoint f]
  rw [Adjunction.homEquiv_naturality_right]
  rw [show (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (sheafUnitPullbackIso g).hom =
      SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom from
        sheafUnitPullbackIso_adjoint g]
  rw [show adj₂.homEquiv _ _ (sheafUnitPullbackIso (f ≫ g)).hom =
      SheafOfModules.unitToPushforwardObjUnit (f ≫ g).toRingCatSheafHom from
        sheafUnitPullbackIso_adjoint (f ≫ g)]
  rfl

private def tensorRestrictBilinear (g : Y ⟶ X) [IsOpenImmersion g]
    (M N : X.Modules) (U : Y.Opensᵒᵖ) :
    (M.restrict g).val.obj U →ₗ[Y.presheaf.obj U]
      (N.restrict g).val.obj U →ₗ[Y.presheaf.obj U]
        ((sheafTensor M N).restrict g).val.obj U := by
  letI := (g.appIso U.unop).inv.hom.toAlgebra
  letI : Module (Y.presheaf.obj U) (M.val.obj (op (g ''ᵁ U.unop))) :=
    ((M.restrict g).val.obj U).isModule
  letI : Module (Y.presheaf.obj U) (N.val.obj (op (g ''ᵁ U.unop))) :=
    ((N.restrict g).val.obj U).isModule
  letI : Module (Y.presheaf.obj U) ((sheafTensor M N).val.obj (op (g ''ᵁ U.unop))) :=
    (((sheafTensor M N).restrict g).val.obj U).isModule
  letI : IsScalarTower (Y.presheaf.obj U) (X.presheaf.obj (op (g ''ᵁ U.unop)))
      (M.val.obj (op (g ''ᵁ U.unop))) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower (Y.presheaf.obj U) (X.presheaf.obj (op (g ''ᵁ U.unop)))
      (N.val.obj (op (g ''ᵁ U.unop))) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower (Y.presheaf.obj U) (X.presheaf.obj (op (g ''ᵁ U.unop)))
      ((sheafTensor M N).val.obj (op (g ''ᵁ U.unop))) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact ((sheafTensorBilinearEquiv M N (sheafTensor M N) (𝟙 _)).1
    (op (g ''ᵁ U.unop))).restrictScalars₁₂ (Y.presheaf.obj U) (Y.presheaf.obj U)

private def tensorRestrictInv (g : Y ⟶ X) [IsOpenImmersion g] (M N : X.Modules) :
    sheafTensor (M.restrict g) (N.restrict g) ⟶ (sheafTensor M N).restrict g :=
  (sheafTensorBilinearEquiv _ _ _).symm
    ⟨tensorRestrictBilinear g M N, fun {U V} i m n => by
      change (sheafTensor M N).val.map (g.opensFunctor.map i.unop).op
          (sheafTensorSection M N (op (g ''ᵁ U.unop)) m n) =
        sheafTensorSection M N (op (g ''ᵁ V.unop))
          (M.val.map (g.opensFunctor.map i.unop).op m)
          (N.val.map (g.opensFunctor.map i.unop).op n)
      exact sheafTensorSection_restrict M N _ m n⟩

private theorem tensorRestrictInv_section (g : Y ⟶ X) [IsOpenImmersion g] (M N : X.Modules)
    (U : Y.Opensᵒᵖ) (m : (M.restrict g).val.obj U) (n : (N.restrict g).val.obj U) :
    (tensorRestrictInv g M N).val.app U (sheafTensorSection _ _ U m n) =
      sheafTensorSection M N (op (g ''ᵁ U.unop)) m n := by
  rw [← sheafTensorBilinearEquiv_apply]
  unfold tensorRestrictInv
  rw [Equiv.apply_symm_apply]
  rfl

private def tensorRestrictHom (g : Y ⟶ X) [IsOpenImmersion g] (M N : X.Modules) :
    (sheafTensor M N).restrict g ⟶ sheafTensor (M.restrict g) (N.restrict g) :=
  ((Scheme.Modules.restrictAdjunction g).homEquiv _ _).symm
    (sheafTensorPushforward g ((Scheme.Modules.restrictAdjunction g).unit.app M)
      ((Scheme.Modules.restrictAdjunction g).unit.app N))

private theorem tensorRestrictHom_inv_id (g : Y ⟶ X) [IsOpenImmersion g] (M N : X.Modules) :
    tensorRestrictHom g M N ≫ tensorRestrictInv g M N = 𝟙 _ := by
  apply ((Scheme.Modules.restrictAdjunction g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, tensorRestrictHom, Equiv.apply_symm_apply,
    Adjunction.homEquiv_unit]
  apply sheafTensor_hom_ext
  intro U m n
  change (tensorRestrictInv g M N).val.app (op (g ⁻¹ᵁ U.unop))
    ((sheafTensorPushforward g _ _).val.app U (sheafTensorSection M N U m n)) = _
  rw [sheafTensorPushforward_section, tensorRestrictInv_section]
  exact (sheafTensorSection_restrict M N
    (homOfLE (g.image_preimage_le U.unop)).op m n).symm

private theorem tensorRestrictHom_section (g : Y ⟶ X) [IsOpenImmersion g] (M N : X.Modules)
    (U : Y.Opens) (m : M.val.obj (op (g ''ᵁ U))) (n : N.val.obj (op (g ''ᵁ U))) :
    (tensorRestrictHom g M N).val.app (op U)
        (sheafTensorSection M N (op (g ''ᵁ U)) m n) =
      sheafTensorSection (M.restrict g) (N.restrict g) (op U) m n := by
  unfold tensorRestrictHom
  rw [Adjunction.homEquiv_counit]
  change (sheafTensor (M.restrict g) (N.restrict g)).val.map
      (eqToHom (g.preimage_image_eq U).symm).op
      ((sheafTensorPushforward g _ _).val.app (op (g ''ᵁ U))
        (sheafTensorSection M N (op (g ''ᵁ U)) m n)) = _
  rw [sheafTensorPushforward_section, sheafTensorSection_restrict]
  congr 1
  · exact congrArg (fun k => k.val.app (op U) m)
      ((Scheme.Modules.restrictAdjunction g).left_triangle_components M)
  · exact congrArg (fun k => k.val.app (op U) n)
      ((Scheme.Modules.restrictAdjunction g).left_triangle_components N)

private theorem tensorRestrictInv_hom_id (g : Y ⟶ X) [IsOpenImmersion g] (M N : X.Modules) :
    tensorRestrictInv g M N ≫ tensorRestrictHom g M N = 𝟙 _ := by
  apply sheafTensor_hom_ext
  intro U m n
  change (tensorRestrictHom g M N).val.app U
    ((tensorRestrictInv g M N).val.app U (sheafTensorSection _ _ U m n)) = _
  rw [tensorRestrictInv_section, tensorRestrictHom_section]
  rfl

private def exteriorRestrictAlternating (g : Y ⟶ X) [IsOpenImmersion g]
    (M : X.Modules) (q : Nat) (U : Y.Opensᵒᵖ) :
    ((M.restrict g).val.obj U) [⋀^Fin q]→ₗ[Y.presheaf.obj U]
      (((sheafExterior M q).restrict g).val.obj U) := by
  letI := (g.appIso U.unop).inv.hom.toAlgebra
  letI : Module (Y.presheaf.obj U) (M.val.obj (op (g ''ᵁ U.unop))) :=
    ((M.restrict g).val.obj U).isModule
  letI : Module (Y.presheaf.obj U) ((sheafExterior M q).val.obj (op (g ''ᵁ U.unop))) :=
    (((sheafExterior M q).restrict g).val.obj U).isModule
  letI : IsScalarTower (Y.presheaf.obj U) (X.presheaf.obj (op (g ''ᵁ U.unop)))
      (M.val.obj (op (g ''ᵁ U.unop))) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower (Y.presheaf.obj U) (X.presheaf.obj (op (g ''ᵁ U.unop)))
      ((sheafExterior M q).val.obj (op (g ''ᵁ U.unop))) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let a := (sheafExteriorAlternatingEquiv M (sheafExterior M q) q (𝟙 _)).1
    (op (g ''ᵁ U.unop))
  exact
    { toMultilinearMap := a.toMultilinearMap.restrictScalars (Y.presheaf.obj U)
      map_eq_zero_of_eq' := a.map_eq_zero_of_eq }

private def exteriorRestrictInv (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules) (q : Nat) :
    sheafExterior (M.restrict g) q ⟶ (sheafExterior M q).restrict g :=
  (sheafExteriorAlternatingEquiv _ _ q).symm
    ⟨exteriorRestrictAlternating g M q, fun {U V} i v => by
      change (sheafExterior M q).val.map (g.opensFunctor.map i.unop).op
          (sheafExteriorSection M q (op (g ''ᵁ U.unop)) v) =
        sheafExteriorSection M q (op (g ''ᵁ V.unop))
          (fun j => M.val.map (g.opensFunctor.map i.unop).op (v j))
      exact sheafExteriorSection_restrict M q _ v⟩

private theorem exteriorRestrictInv_section (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules)
    (q : Nat) (U : Y.Opensᵒᵖ) (v : Fin q → (M.restrict g).val.obj U) :
    (exteriorRestrictInv g M q).val.app U (sheafExteriorSection _ q U v) =
      sheafExteriorSection M q (op (g ''ᵁ U.unop)) v := by
  rw [← sheafExteriorAlternatingEquiv_apply]
  unfold exteriorRestrictInv
  rw [Equiv.apply_symm_apply]
  rfl

private def exteriorRestrictHom (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules) (q : Nat) :
    (sheafExterior M q).restrict g ⟶ sheafExterior (M.restrict g) q :=
  ((Scheme.Modules.restrictAdjunction g).homEquiv _ _).symm
    (sheafExteriorPushforward g ((Scheme.Modules.restrictAdjunction g).unit.app M) q)

private theorem exteriorRestrictHom_inv_id (g : Y ⟶ X) [IsOpenImmersion g]
    (M : X.Modules) (q : Nat) :
    exteriorRestrictHom g M q ≫ exteriorRestrictInv g M q = 𝟙 _ := by
  apply ((Scheme.Modules.restrictAdjunction g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, exteriorRestrictHom, Equiv.apply_symm_apply,
    Adjunction.homEquiv_unit]
  apply sheafExterior_hom_ext
  intro U v
  change (exteriorRestrictInv g M q).val.app (op (g ⁻¹ᵁ U.unop))
    ((sheafExteriorPushforward g _ q).val.app U (sheafExteriorSection M q U v)) = _
  rw [sheafExteriorPushforward_section, exteriorRestrictInv_section]
  exact (sheafExteriorSection_restrict M q
    (homOfLE (g.image_preimage_le U.unop)).op v).symm

private theorem exteriorRestrictHom_section (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules)
    (q : Nat) (U : Y.Opens) (v : Fin q → M.val.obj (op (g ''ᵁ U))) :
    (exteriorRestrictHom g M q).val.app (op U)
        (sheafExteriorSection M q (op (g ''ᵁ U)) v) =
      sheafExteriorSection (M.restrict g) q (op U) v := by
  unfold exteriorRestrictHom
  rw [Adjunction.homEquiv_counit]
  change (sheafExterior (M.restrict g) q).val.map
      (eqToHom (g.preimage_image_eq U).symm).op
      ((sheafExteriorPushforward g _ q).val.app (op (g ''ᵁ U))
        (sheafExteriorSection M q (op (g ''ᵁ U)) v)) = _
  rw [sheafExteriorPushforward_section, sheafExteriorSection_restrict]
  congr 1
  funext i
  exact congrArg (fun k => k.val.app (op U) (v i))
    ((Scheme.Modules.restrictAdjunction g).left_triangle_components M)

private theorem exteriorRestrictInv_hom_id (g : Y ⟶ X) [IsOpenImmersion g]
    (M : X.Modules) (q : Nat) :
    exteriorRestrictInv g M q ≫ exteriorRestrictHom g M q = 𝟙 _ := by
  apply sheafExterior_hom_ext
  intro U v
  change (exteriorRestrictHom g M q).val.app U
    ((exteriorRestrictInv g M q).val.app U (sheafExteriorSection _ q U v)) = _
  rw [exteriorRestrictInv_section, exteriorRestrictHom_section]
  rfl

def sheafTensorRestrictIso (g : Y ⟶ X) [IsOpenImmersion g] (M N : X.Modules) :
    (sheafTensor M N).restrict g ≅ sheafTensor (M.restrict g) (N.restrict g) where
  hom := tensorRestrictHom g M N
  inv := tensorRestrictInv g M N
  hom_inv_id := tensorRestrictHom_inv_id g M N
  inv_hom_id := tensorRestrictInv_hom_id g M N

def sheafExteriorRestrictIso (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules) (q : Nat) :
    (sheafExterior M q).restrict g ≅ sheafExterior (M.restrict g) q where
  hom := exteriorRestrictHom g M q
  inv := exteriorRestrictInv g M q
  hom_inv_id := exteriorRestrictHom_inv_id g M q
  inv_hom_id := exteriorRestrictInv_hom_id g M q

private theorem restrictUnit_pullback (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M ≫
      (Scheme.Modules.pushforward g).map ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app M) =
      (Scheme.Modules.restrictAdjunction g).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app
    (Scheme.Modules.pullbackPushforwardAdjunction g) (Scheme.Modules.restrictAdjunction g) M

theorem sheafTensorRestrictIso_hom_pullback (g : Y ⟶ X) [IsOpenImmersion g] (M N : X.Modules) :
    (sheafTensorRestrictIso g M N).hom =
      (Scheme.Modules.restrictFunctorIsoPullback g).hom.app (sheafTensor M N) ≫
        sheafTensorPullbackHom g M N ≫
          sheafTensorMap ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app M)
            ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app N) := by
  apply ((Scheme.Modules.restrictAdjunction g).homEquiv _ _).injective
  change _ = (Scheme.Modules.restrictAdjunction g).homEquiv _ _
    ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app (sheafTensor M N) ≫ _)
  rw [Adjunction.homEquiv_naturality_right]
  rw [show (Scheme.Modules.restrictAdjunction g).homEquiv _ _
      ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app (sheafTensor M N)) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafTensor M N) from
        Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ _]
  simp only [sheafTensorRestrictIso, tensorRestrictHom, Equiv.apply_symm_apply]
  change sheafTensorPushforward g _ _ =
    (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (sheafTensorPullbackHom g M N ≫ _)
  rw [homEquiv_sheafTensorPullbackHom_comp]
  simp only [Adjunction.homEquiv_unit, restrictUnit_pullback]

theorem sheafExteriorRestrictIso_hom_pullback (g : Y ⟶ X) [IsOpenImmersion g]
    (M : X.Modules) (q : Nat) :
    (sheafExteriorRestrictIso g M q).hom =
      (Scheme.Modules.restrictFunctorIsoPullback g).hom.app (sheafExterior M q) ≫
        sheafExteriorPullbackHom g M q ≫
          sheafExteriorMap ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app M) q := by
  apply ((Scheme.Modules.restrictAdjunction g).homEquiv _ _).injective
  change _ = (Scheme.Modules.restrictAdjunction g).homEquiv _ _
    ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app (sheafExterior M q) ≫ _)
  rw [Adjunction.homEquiv_naturality_right]
  rw [show (Scheme.Modules.restrictAdjunction g).homEquiv _ _
      ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app (sheafExterior M q)) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafExterior M q) from
        Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ _]
  simp only [sheafExteriorRestrictIso, exteriorRestrictHom, Equiv.apply_symm_apply]
  change sheafExteriorPushforward g _ q =
    (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (sheafExteriorPullbackHom g M q ≫ _)
  rw [homEquiv_sheafExteriorPullbackHom_comp]
  simp only [Adjunction.homEquiv_unit, restrictUnit_pullback]

theorem sheafTensorRestrictIso_hom_section (g : Y ⟶ X) [IsOpenImmersion g]
    (M N : X.Modules) (U : Y.Opens)
    (m : M.val.obj (op (g ''ᵁ U))) (n : N.val.obj (op (g ''ᵁ U))) :
    (sheafTensorRestrictIso g M N).hom.val.app (op U)
      (((sheafTensor M N).restrictAppIso g U).inv
        (sheafTensorSection M N (op (g ''ᵁ U)) m n)) =
      sheafTensorSection (M.restrict g) (N.restrict g) (op U)
        ((M.restrictAppIso g U).inv m) ((N.restrictAppIso g U).inv n) :=
  tensorRestrictHom_section g M N U m n

theorem sheafTensorRestrictIso_inv_section (g : Y ⟶ X) [IsOpenImmersion g]
    (M N : X.Modules) (U : Y.Opens)
    (m : (M.restrict g).val.obj (op U)) (n : (N.restrict g).val.obj (op U)) :
    ((sheafTensor M N).restrictAppIso g U).hom
      ((sheafTensorRestrictIso g M N).inv.val.app (op U)
        (sheafTensorSection (M.restrict g) (N.restrict g) (op U) m n)) =
      sheafTensorSection M N (op (g ''ᵁ U))
        ((M.restrictAppIso g U).hom m) ((N.restrictAppIso g U).hom n) :=
  tensorRestrictInv_section g M N (op U) m n

theorem sheafExteriorRestrictIso_hom_section (g : Y ⟶ X) [IsOpenImmersion g]
    (M : X.Modules) (q : Nat) (U : Y.Opens) (v : Fin q → M.val.obj (op (g ''ᵁ U))) :
    (sheafExteriorRestrictIso g M q).hom.val.app (op U)
      (((sheafExterior M q).restrictAppIso g U).inv
        (sheafExteriorSection M q (op (g ''ᵁ U)) v)) =
      sheafExteriorSection (M.restrict g) q (op U)
        (fun i => (M.restrictAppIso g U).inv (v i)) :=
  exteriorRestrictHom_section g M q U v

theorem sheafExteriorRestrictIso_inv_section (g : Y ⟶ X) [IsOpenImmersion g]
    (M : X.Modules) (q : Nat) (U : Y.Opens)
    (v : Fin q → (M.restrict g).val.obj (op U)) :
    ((sheafExterior M q).restrictAppIso g U).hom
      ((sheafExteriorRestrictIso g M q).inv.val.app (op U)
        (sheafExteriorSection (M.restrict g) q (op U) v)) =
      sheafExteriorSection M q (op (g ''ᵁ U))
        (fun i => (M.restrictAppIso g U).hom (v i)) :=
  exteriorRestrictInv_section g M q (op U) v

theorem sheafTensorRestrictIso_inv_natural (g : Y ⟶ X) [IsOpenImmersion g]
    {M M' N N' : X.Modules} (a : M ⟶ M') (b : N ⟶ N') :
    sheafTensorMap ((Scheme.Modules.restrictFunctor g).map a)
        ((Scheme.Modules.restrictFunctor g).map b) ≫ (sheafTensorRestrictIso g M' N').inv =
      (sheafTensorRestrictIso g M N).inv ≫
        (Scheme.Modules.restrictFunctor g).map (sheafTensorMap a b) := by
  apply sheafTensor_hom_ext
  intro U m n
  change (tensorRestrictInv g M' N').val.app U
      ((sheafTensorMap _ _).val.app U (sheafTensorSection _ _ U m n)) =
    (sheafTensorMap a b).val.app (op (g ''ᵁ U.unop))
      ((tensorRestrictInv g M N).val.app U (sheafTensorSection _ _ U m n))
  rw [sheafTensorMap_section, tensorRestrictInv_section,
    tensorRestrictInv_section, sheafTensorMap_section]
  rfl

theorem sheafExteriorRestrictIso_inv_natural (g : Y ⟶ X) [IsOpenImmersion g]
    {M N : X.Modules} (a : M ⟶ N) (q : Nat) :
    sheafExteriorMap ((Scheme.Modules.restrictFunctor g).map a) q ≫
        (sheafExteriorRestrictIso g N q).inv =
      (sheafExteriorRestrictIso g M q).inv ≫
        (Scheme.Modules.restrictFunctor g).map (sheafExteriorMap a q) := by
  apply sheafExterior_hom_ext
  intro U v
  change (exteriorRestrictInv g N q).val.app U
      ((sheafExteriorMap _ q).val.app U (sheafExteriorSection _ q U v)) =
    (sheafExteriorMap a q).val.app (op (g ''ᵁ U.unop))
      ((exteriorRestrictInv g M q).val.app U (sheafExteriorSection _ q U v))
  rw [sheafExteriorMap_section, exteriorRestrictInv_section,
    exteriorRestrictInv_section, sheafExteriorMap_section]
  rfl

theorem sheafTensorRestrictIso_natural (g : Y ⟶ X) [IsOpenImmersion g]
    {M M' N N' : X.Modules} (a : M ⟶ M') (b : N ⟶ N') :
    (Scheme.Modules.restrictFunctor g).map (sheafTensorMap a b) ≫
        (sheafTensorRestrictIso g M' N').hom =
      (sheafTensorRestrictIso g M N).hom ≫
        sheafTensorMap ((Scheme.Modules.restrictFunctor g).map a)
          ((Scheme.Modules.restrictFunctor g).map b) := by
  apply (cancel_mono (sheafTensorRestrictIso g M' N').inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [sheafTensorRestrictIso_inv_natural, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

theorem sheafExteriorRestrictIso_natural (g : Y ⟶ X) [IsOpenImmersion g]
    {M N : X.Modules} (a : M ⟶ N) (q : Nat) :
    (Scheme.Modules.restrictFunctor g).map (sheafExteriorMap a q) ≫
        (sheafExteriorRestrictIso g N q).hom =
      (sheafExteriorRestrictIso g M q).hom ≫
        sheafExteriorMap ((Scheme.Modules.restrictFunctor g).map a) q := by
  apply (cancel_mono (sheafExteriorRestrictIso g N q).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [sheafExteriorRestrictIso_inv_natural, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

theorem sheafTensorRestrictIso_inv_id (M N : X.Modules) :
    (sheafTensorRestrictIso (𝟙 X) M N).inv ≫
        Scheme.Modules.restrictFunctorId.hom.app (sheafTensor M N) =
      sheafTensorMap (Scheme.Modules.restrictFunctorId.hom.app M)
        (Scheme.Modules.restrictFunctorId.hom.app N) := by
  apply sheafTensor_hom_ext
  intro U m n
  erw [sheafTensorMap_section]
  change (sheafTensor M N).val.map (eqToHom (show U.unop = 𝟙 X ''ᵁ U.unop by simp)).op
      ((tensorRestrictInv (𝟙 X) M N).val.app U (sheafTensorSection _ _ U m n)) = _
  rw [tensorRestrictInv_section, sheafTensorSection_restrict]
  rfl

theorem sheafExteriorRestrictIso_inv_id (M : X.Modules) (q : Nat) :
    (sheafExteriorRestrictIso (𝟙 X) M q).inv ≫
        Scheme.Modules.restrictFunctorId.hom.app (sheafExterior M q) =
      sheafExteriorMap (Scheme.Modules.restrictFunctorId.hom.app M) q := by
  apply sheafExterior_hom_ext
  intro U v
  erw [sheafExteriorMap_section]
  change (sheafExterior M q).val.map (eqToHom (show U.unop = 𝟙 X ''ᵁ U.unop by simp)).op
      ((exteriorRestrictInv (𝟙 X) M q).val.app U (sheafExteriorSection _ q U v)) = _
  rw [exteriorRestrictInv_section, sheafExteriorSection_restrict]
  rfl

theorem sheafTensorRestrictIso_id (M N : X.Modules) :
    (sheafTensorRestrictIso (𝟙 X) M N).hom ≫
        sheafTensorMap (Scheme.Modules.restrictFunctorId.hom.app M)
          (Scheme.Modules.restrictFunctorId.hom.app N) =
      Scheme.Modules.restrictFunctorId.hom.app (sheafTensor M N) := by
  rw [← sheafTensorRestrictIso_inv_id, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

theorem sheafExteriorRestrictIso_id (M : X.Modules) (q : Nat) :
    (sheafExteriorRestrictIso (𝟙 X) M q).hom ≫
        sheafExteriorMap (Scheme.Modules.restrictFunctorId.hom.app M) q =
      Scheme.Modules.restrictFunctorId.hom.app (sheafExterior M q) := by
  rw [← sheafExteriorRestrictIso_inv_id, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

theorem sheafTensorRestrictIso_inv_comp {Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion g] (M N : X.Modules) :
    (sheafTensorRestrictIso f (M.restrict g) (N.restrict g)).inv ≫
        (Scheme.Modules.restrictFunctor f).map (sheafTensorRestrictIso g M N).inv ≫
          (Scheme.Modules.restrictFunctorComp f g).inv.app (sheafTensor M N) =
      sheafTensorMap ((Scheme.Modules.restrictFunctorComp f g).inv.app M)
          ((Scheme.Modules.restrictFunctorComp f g).inv.app N) ≫
        (sheafTensorRestrictIso (f ≫ g) M N).inv := by
  apply sheafTensor_hom_ext
  intro U m n
  change (sheafTensor M N).val.map (eqToHom (show (f ≫ g) ''ᵁ U.unop =
        g ''ᵁ (f ''ᵁ U.unop) by simp)).op
      ((tensorRestrictInv g M N).val.app (op (f ''ᵁ U.unop))
        ((tensorRestrictInv f (M.restrict g) (N.restrict g)).val.app U
          (sheafTensorSection _ _ U m n))) =
    (tensorRestrictInv (f ≫ g) M N).val.app U
      ((sheafTensorMap _ _).val.app U (sheafTensorSection _ _ U m n))
  rw [tensorRestrictInv_section, tensorRestrictInv_section,
    sheafTensorSection_restrict, sheafTensorMap_section, tensorRestrictInv_section]
  rfl

theorem sheafExteriorRestrictIso_inv_comp {Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion g] (M : X.Modules) (q : Nat) :
    (sheafExteriorRestrictIso f (M.restrict g) q).inv ≫
        (Scheme.Modules.restrictFunctor f).map (sheafExteriorRestrictIso g M q).inv ≫
          (Scheme.Modules.restrictFunctorComp f g).inv.app (sheafExterior M q) =
      sheafExteriorMap ((Scheme.Modules.restrictFunctorComp f g).inv.app M) q ≫
        (sheafExteriorRestrictIso (f ≫ g) M q).inv := by
  apply sheafExterior_hom_ext
  intro U v
  change (sheafExterior M q).val.map (eqToHom (show (f ≫ g) ''ᵁ U.unop =
        g ''ᵁ (f ''ᵁ U.unop) by simp)).op
      ((exteriorRestrictInv g M q).val.app (op (f ''ᵁ U.unop))
        ((exteriorRestrictInv f (M.restrict g) q).val.app U
          (sheafExteriorSection _ q U v))) =
    (exteriorRestrictInv (f ≫ g) M q).val.app U
      ((sheafExteriorMap _ q).val.app U (sheafExteriorSection _ q U v))
  rw [exteriorRestrictInv_section, exteriorRestrictInv_section,
    sheafExteriorSection_restrict, sheafExteriorMap_section, exteriorRestrictInv_section]
  rfl

theorem sheafTensorRestrictIso_comp {Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion g] (M N : X.Modules) :
    (Scheme.Modules.restrictFunctorComp f g).hom.app (sheafTensor M N) ≫
        (Scheme.Modules.restrictFunctor f).map (sheafTensorRestrictIso g M N).hom ≫
          (sheafTensorRestrictIso f (M.restrict g) (N.restrict g)).hom =
      (sheafTensorRestrictIso (f ≫ g) M N).hom ≫
        sheafTensorMap ((Scheme.Modules.restrictFunctorComp f g).hom.app M)
          ((Scheme.Modules.restrictFunctorComp f g).hom.app N) := by
  have h := sheafTensorRestrictIso_inv_comp f g M N
  apply (cancel_epi (sheafTensorRestrictIso (f ≫ g) M N).inv).mp
  apply (cancel_mono ((sheafTensorRestrictIso f (M.restrict g) (N.restrict g)).inv ≫
    (Scheme.Modules.restrictFunctor f).map (sheafTensorRestrictIso g M N).inv ≫
      (Scheme.Modules.restrictFunctorComp f g).inv.app (sheafTensor M N))).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.hom_inv_id_app, Category.comp_id, h, ← Category.assoc,
    ← sheafTensorMap_comp]
  simp

theorem sheafExteriorRestrictIso_comp {Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion g] (M : X.Modules) (q : Nat) :
    (Scheme.Modules.restrictFunctorComp f g).hom.app (sheafExterior M q) ≫
        (Scheme.Modules.restrictFunctor f).map (sheafExteriorRestrictIso g M q).hom ≫
          (sheafExteriorRestrictIso f (M.restrict g) q).hom =
      (sheafExteriorRestrictIso (f ≫ g) M q).hom ≫
        sheafExteriorMap ((Scheme.Modules.restrictFunctorComp f g).hom.app M) q := by
  have h := sheafExteriorRestrictIso_inv_comp f g M q
  apply (cancel_epi (sheafExteriorRestrictIso (f ≫ g) M q).inv).mp
  apply (cancel_mono ((sheafExteriorRestrictIso f (M.restrict g) q).inv ≫
    (Scheme.Modules.restrictFunctor f).map (sheafExteriorRestrictIso g M q).inv ≫
      (Scheme.Modules.restrictFunctorComp f g).inv.app (sheafExterior M q))).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.hom_inv_id_app, Category.comp_id, h, ← Category.assoc,
    ← sheafExteriorMap_comp]
  simp [sheafExteriorMap_id]

theorem sheafExteriorRestrictIso_inv_zero (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules) :
    (sheafExteriorRestrictIso g M 0).inv ≫
        (Scheme.Modules.restrictFunctor g).map (sheafExteriorZeroIso M).hom ≫
          (Scheme.Modules.restrictUnitIso g).hom =
      (sheafExteriorZeroIso (M.restrict g)).hom := by
  apply sheafExterior_hom_ext
  intro U v
  change (g.appIso U.unop).hom
      ((sheafExteriorZeroIso M).hom.val.app (op (g ''ᵁ U.unop))
        ((exteriorRestrictInv g M 0).val.app U (sheafExteriorSection _ 0 U v))) = _
  rw [exteriorRestrictInv_section, sheafExteriorZeroIso_section,
    sheafExteriorZeroIso_section, map_one]

theorem sheafExteriorRestrictIso_zero (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules) :
    (sheafExteriorRestrictIso g M 0).hom ≫ (sheafExteriorZeroIso (M.restrict g)).hom =
      (Scheme.Modules.restrictFunctor g).map (sheafExteriorZeroIso M).hom ≫
        (Scheme.Modules.restrictUnitIso g).hom := by
  rw [← sheafExteriorRestrictIso_inv_zero, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

theorem sheafExteriorRestrictIso_inv_one (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules) :
    (sheafExteriorRestrictIso g M 1).inv ≫
        (Scheme.Modules.restrictFunctor g).map (sheafExteriorOneIso M).hom =
      (sheafExteriorOneIso (M.restrict g)).hom := by
  apply sheafExterior_hom_ext
  intro U v
  change (sheafExteriorOneIso M).hom.val.app (op (g ''ᵁ U.unop))
      ((exteriorRestrictInv g M 1).val.app U (sheafExteriorSection _ 1 U v)) = _
  rw [exteriorRestrictInv_section, sheafExteriorOneIso_section, sheafExteriorOneIso_section]

theorem sheafExteriorRestrictIso_one (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules) :
    (sheafExteriorRestrictIso g M 1).hom ≫ (sheafExteriorOneIso (M.restrict g)).hom =
      (Scheme.Modules.restrictFunctor g).map (sheafExteriorOneIso M).hom := by
  rw [← sheafExteriorRestrictIso_inv_one, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

theorem sheafUnitPullbackIso_restrict (g : Y ⟶ X) [IsOpenImmersion g] :
    (Scheme.Modules.restrictUnitIso g).hom =
      (Scheme.Modules.restrictFunctorIsoPullback g).hom.app (SheafOfModules.unit X.ringCatSheaf) ≫
        (sheafUnitPullbackIso g).hom := by
  apply ((Scheme.Modules.restrictAdjunction g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  rw [show (Scheme.Modules.restrictAdjunction g).homEquiv _ _
      ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app
        (SheafOfModules.unit X.ringCatSheaf)) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        (SheafOfModules.unit X.ringCatSheaf) from
          Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ _]
  rw [sheafUnitPullbackIso_adjoint]
  apply (SheafOfModules.unitHomEquiv _).injective
  ext U
  change (g.appIso (g ⁻¹ᵁ U.unop)).hom
    (X.presheaf.map (homOfLE (g.image_preimage_le U.unop)).op 1) = g.app U.unop 1
  simp only [map_one]

theorem sheafUnitPullbackIso_restrict_inv (g : Y ⟶ X) [IsOpenImmersion g] :
    (Scheme.Modules.restrictUnitIso g).inv =
      (sheafUnitPullbackIso g).inv ≫
        (Scheme.Modules.restrictFunctorIsoPullback g).inv.app
          (SheafOfModules.unit X.ringCatSheaf) := by
  apply (cancel_mono ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app
    (SheafOfModules.unit X.ringCatSheaf) ≫ (sheafUnitPullbackIso g).hom)).mp
  rw [← sheafUnitPullbackIso_restrict, Iso.inv_hom_id]
  simp [sheafUnitPullbackIso_restrict, Category.assoc]

instance sheafTensorPullbackHom_isIso_of_isOpenImmersion (g : Y ⟶ X) [IsOpenImmersion g]
    (M N : X.Modules) : IsIso (sheafTensorPullbackHom g M N) := by
  let e := Scheme.Modules.restrictFunctorIsoPullback g
  let t := sheafTensorMap (e.inv.app M) (e.inv.app N)
  have : IsIso t := ⟨⟨sheafTensorMap (e.hom.app M) (e.hom.app N), by
    dsimp [t]
    rw [← sheafTensorMap_comp]
    simp, by
    dsimp [t]
    rw [← sheafTensorMap_comp]
    simp⟩⟩
  have : IsIso (e.hom.app (sheafTensor M N) ≫ sheafTensorPullbackHom g M N ≫ t) := by
    change IsIso ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app _ ≫ _ ≫ _)
    rw [← sheafTensorRestrictIso_hom_pullback]
    infer_instance
  have : IsIso (sheafTensorPullbackHom g M N ≫ t) :=
    IsIso.of_isIso_comp_left (e.hom.app (sheafTensor M N)) _
  exact IsIso.of_isIso_comp_right _ t

instance sheafExteriorPullbackHom_isIso_of_isOpenImmersion (g : Y ⟶ X) [IsOpenImmersion g]
    (M : X.Modules) (q : Nat) : IsIso (sheafExteriorPullbackHom g M q) := by
  let e := Scheme.Modules.restrictFunctorIsoPullback g
  let t := sheafExteriorMap (e.inv.app M) q
  have : IsIso t := ⟨⟨sheafExteriorMap (e.hom.app M) q, by
    dsimp [t]
    rw [← sheafExteriorMap_comp]
    simp [sheafExteriorMap_id], by
    dsimp [t]
    rw [← sheafExteriorMap_comp]
    simp [sheafExteriorMap_id]⟩⟩
  have : IsIso (e.hom.app (sheafExterior M q) ≫ sheafExteriorPullbackHom g M q ≫ t) := by
    change IsIso ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app _ ≫ _ ≫ _)
    rw [← sheafExteriorRestrictIso_hom_pullback]
    infer_instance
  have : IsIso (sheafExteriorPullbackHom g M q ≫ t) :=
    IsIso.of_isIso_comp_left (e.hom.app (sheafExterior M q)) _
  exact IsIso.of_isIso_comp_right _ t

/- Sheafification units are locally bijective. Finite products of units
allow bilinear and alternating maps to descend into a sheaf. -/
open MonoidalCategory

section SheafificationDescent
private abbrev types (M : X.PresheafOfModules) : X.Opensᵒᵖ ⥤ Type :=
  M.presheaf ⋙ forget Ab
private abbrev typesMap {M N : X.PresheafOfModules} (f : M ⟶ N) :
    types M ⟶ types N :=
  Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map f) (forget Ab)
private abbrev sh (M : X.PresheafOfModules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj M
private abbrev unit (M : X.PresheafOfModules) : M ⟶ (sh M).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app M
private abbrev ringTypes (X : Scheme.{0}) : X.Opensᵒᵖ ⥤ Type :=
  X.presheaf ⋙ forget CommRingCat
local instance (M : X.PresheafOfModules) (U : X.Opensᵒᵖ) :
    Module ((ringTypes X).obj U) ((types M).obj U) := (M.obj U).isModule
local instance (M : X.PresheafOfModules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) ((types M).obj U) := (M.obj U).isModule
private theorem unitW (M : X.PresheafOfModules) :
    (Opens.grothendieckTopology X).W (typesMap (unit M)) := by
  let : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) (typesMap (unit M)) := by
    change Presheaf.IsLocallyInjective _
      (Functor.whiskerRight (toSheafify _ M.presheaf) (forget Ab))
    infer_instance
  let : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) (typesMap (unit M)) := by
    change Presheaf.IsLocallySurjective _
      (Functor.whiskerRight (toSheafify _ M.presheaf) (forget Ab))
    infer_instance
  exact GrothendieckTopology.W_of_isLocallyBijective _ _
private theorem typesSheaf (P : X.Modules) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (types P.val) :=
  ((sheafCompose _ (forget Ab)).obj ((SheafOfModules.toSheaf _).obj P)).property
private theorem prodUnitW (M N : X.PresheafOfModules) :
    (Opens.grothendieckTopology X).W (typesMap (unit M) ⊗ₘ typesMap (unit N)) :=
  (Opens.grothendieckTopology X).W.tensorHom_mem _ _ (unitW M) (unitW N)

local instance (M : X.PresheafOfModules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.obj U) := (M.obj U).isModule
private def PresheafBilinear (M N : X.PresheafOfModules) (P : X.Modules) :=
  { b : ∀ U : X.Opensᵒᵖ,
      M.obj U →ₗ[X.presheaf.obj U] N.obj U →ₗ[X.presheaf.obj U] P.val.obj U //
    ∀ {U V : X.Opensᵒᵖ} (i : U ⟶ V) m n,
      P.val.map i (b U m n) = b V (M.map i m) (N.map i n) }
private def bilinearTypes {M N : X.PresheafOfModules} {P : X.Modules}
    (b : PresheafBilinear M N P) : types M ⊗ types N ⟶ types P.val where
  app U := ↾fun x => b.1 U x.1 x.2
  naturality {U V} i := by ext x; exact (b.2 i x.1 x.2).symm
private def bilinearDesc {M N : X.PresheafOfModules} {P : X.Modules}
    (b : PresheafBilinear M N P) : types (sh M).val ⊗ types (sh N).val ⟶ types P.val :=
  ((prodUnitW M N (types P.val) (typesSheaf P)).surjective (bilinearTypes b)).choose
private theorem bilinearDesc_fac {M N : X.PresheafOfModules} {P : X.Modules}
    (b : PresheafBilinear M N P) :
    (typesMap (unit M) ⊗ₘ typesMap (unit N)) ≫ bilinearDesc b = bilinearTypes b :=
  ((prodUnitW M N (types P.val) (typesSheaf P)).surjective (bilinearTypes b)).choose_spec
private theorem bilinearDesc_unit {M N : X.PresheafOfModules} {P : X.Modules}
    (b : PresheafBilinear M N P) (U : X.Opensᵒᵖ) (m : M.obj U) (n : N.obj U) :
    (bilinearDesc b).app U ((unit M).app U m, (unit N).app U n) = b.1 U m n :=
  congrArg (fun t => t.app U (m,n)) (bilinearDesc_fac b)
private def typesAdd (M : X.PresheafOfModules) : types M ⊗ types M ⟶ types M where
  app U := ↾fun x => x.1 + x.2
  naturality {U V} i := by
    ext x
    change M.map i x.1 + M.map i x.2 = M.map i (x.1 + x.2)
    exact ((M.map i).hom.map_add x.1 x.2).symm
private def typesSum {F : X.Opensᵒᵖ ⥤ Type} {P : X.Modules}
    (f g : F ⟶ types P.val) : F ⟶ types P.val where
  app U := ↾fun x => f.app U x + g.app U x
  naturality {U V} i := by
    ext x
    change f.app V (F.map i x) + g.app V (F.map i x) =
      P.val.map i (f.app U x + g.app U x)
    rw [map_add]
    exact congrArg₂ (· + ·) (NatTrans.naturality_apply f i x) (NatTrans.naturality_apply g i x)
private theorem bilinearDesc_add_left {M N : X.PresheafOfModules} {P : X.Modules}
    (b : PresheafBilinear M N P) (U : X.Opensᵒᵖ)
    (m m' : (sh M).val.obj U) (n : (sh N).val.obj U) :
    (bilinearDesc b).app U (m + m', n) =
      (bilinearDesc b).app U (m,n) + (bilinearDesc b).app U (m',n) := by
  let L : (types (sh M).val ⊗ types (sh M).val) ⊗ types (sh N).val ⟶ types P.val :=
    (typesAdd (sh M).val ⊗ₘ 𝟙 _) ≫ bilinearDesc b
  let R : (types (sh M).val ⊗ types (sh M).val) ⊗ types (sh N).val ⟶ types P.val :=
    typesSum ((CartesianMonoidalCategory.fst _ _ ⊗ₘ 𝟙 _) ≫ bilinearDesc b)
      ((CartesianMonoidalCategory.snd _ _ ⊗ₘ 𝟙 _) ≫ bilinearDesc b)
  have hW := (Opens.grothendieckTopology X).W.tensorHom_mem _ _ (prodUnitW M M) (unitW N)
  have h : L = R := (hW _ (typesSheaf P)).injective (by
    ext U ⟨⟨a,a'⟩,c⟩
    change (bilinearDesc b).app _ ((unit M).app _ a + (unit M).app _ a', (unit N).app _ c) =
      (bilinearDesc b).app _ ((unit M).app _ a, (unit N).app _ c) +
      (bilinearDesc b).app _ ((unit M).app _ a', (unit N).app _ c)
    rw [← map_add, bilinearDesc_unit, bilinearDesc_unit, bilinearDesc_unit, map_add]
    rfl)
  exact congrArg (fun t => t.app U ((m,m'),n)) h

private theorem bilinearDesc_add_right {M N : X.PresheafOfModules} {P : X.Modules}
    (b : PresheafBilinear M N P) (U : X.Opensᵒᵖ)
    (m : (sh M).val.obj U) (n n' : (sh N).val.obj U) :
    (bilinearDesc b).app U (m, n + n') =
      (bilinearDesc b).app U (m,n) + (bilinearDesc b).app U (m,n') := by
  let L : types (sh M).val ⊗ (types (sh N).val ⊗ types (sh N).val) ⟶ types P.val :=
    (𝟙 _ ⊗ₘ typesAdd (sh N).val) ≫ bilinearDesc b
  let R : types (sh M).val ⊗ (types (sh N).val ⊗ types (sh N).val) ⟶ types P.val :=
    typesSum ((𝟙 _ ⊗ₘ CartesianMonoidalCategory.fst _ _) ≫ bilinearDesc b)
      ((𝟙 _ ⊗ₘ CartesianMonoidalCategory.snd _ _) ≫ bilinearDesc b)
  have hW := (Opens.grothendieckTopology X).W.tensorHom_mem _ _ (unitW M) (prodUnitW N N)
  have h : L = R := (hW _ (typesSheaf P)).injective (by
    ext U ⟨a,⟨c,c'⟩⟩
    change (bilinearDesc b).app U ((unit M).app U a, (unit N).app U c + (unit N).app U c') =
      (bilinearDesc b).app U ((unit M).app U a, (unit N).app U c) +
      (bilinearDesc b).app U ((unit M).app U a, (unit N).app U c')
    rw [← map_add, bilinearDesc_unit, bilinearDesc_unit, bilinearDesc_unit, map_add])
  exact congrArg (fun t => t.app U (m,(n,n'))) h
private def typesSmul (M : X.PresheafOfModules) : ringTypes X ⊗ types M ⟶ types M where
  app U := ↾fun x => x.1 • x.2
  naturality {U V} i := by
    ext x
    change (X.presheaf.map i x.1) • M.map i x.2 = M.map i (x.1 • x.2)
    exact (M.map_smul i x.1 x.2).symm
private theorem bilinearDesc_smul_left {M N : X.PresheafOfModules} {P : X.Modules}
    (b : PresheafBilinear M N P) (U : X.Opensᵒᵖ) (r : X.presheaf.obj U)
    (m : (sh M).val.obj U) (n : (sh N).val.obj U) :
    (bilinearDesc b).app U (r • m, n) = r • (bilinearDesc b).app U (m,n) := by
  let L : (ringTypes X ⊗ types (sh M).val) ⊗ types (sh N).val ⟶ types P.val :=
    (typesSmul (sh M).val ⊗ₘ 𝟙 _) ≫ bilinearDesc b
  let R : (ringTypes X ⊗ types (sh M).val) ⊗ types (sh N).val ⟶ types P.val :=
    (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ bilinearDesc b) ≫ typesSmul P.val
  have hW := (Opens.grothendieckTopology X).W.tensorHom_mem _ _
    ((Opens.grothendieckTopology X).W.tensorHom_mem _ _
      ((Opens.grothendieckTopology X).W.id_mem (ringTypes X)) (unitW M)) (unitW N)
  have h : L = R := (hW _ (typesSheaf P)).injective (by
    ext U ⟨⟨r,a⟩,c⟩
    change (bilinearDesc b).app U (r • (unit M).app U a, (unit N).app U c) =
      r • (bilinearDesc b).app U ((unit M).app U a, (unit N).app U c)
    rw [← map_smul, bilinearDesc_unit, bilinearDesc_unit]
    exact LinearMap.congr_fun ((b.1 U).map_smul r a) c)
  exact congrArg (fun t => t.app U ((r,m),n)) h
private theorem bilinearDesc_smul_right {M N : X.PresheafOfModules} {P : X.Modules}
    (b : PresheafBilinear M N P) (U : X.Opensᵒᵖ) (r : X.presheaf.obj U)
    (m : (sh M).val.obj U) (n : (sh N).val.obj U) :
    (bilinearDesc b).app U (m, r • n) = r • (bilinearDesc b).app U (m,n) := by
  let L : ringTypes X ⊗ (types (sh M).val ⊗ types (sh N).val) ⟶ types P.val :=
    { app V := ↾fun x => (bilinearDesc b).app V (x.2.1, x.1 • x.2.2)
      naturality {U V} i := by
        ext x
        change (bilinearDesc b).app V
          ((sh M).val.map i x.2.1, (X.presheaf.map i x.1) • (sh N).val.map i x.2.2) = _
        change (bilinearDesc b).app V
          ((sh M).val.map i x.2.1, (X.ringCatSheaf.obj.map i x.1) • (sh N).val.map i x.2.2) = _
        rw [← (sh N).val.map_smul]
        exact congrArg (fun t => t (x.2.1, x.1 • x.2.2)) ((bilinearDesc b).naturality i) }
  let R : ringTypes X ⊗ (types (sh M).val ⊗ types (sh N).val) ⟶ types P.val :=
    (𝟙 _ ⊗ₘ bilinearDesc b) ≫ typesSmul P.val
  have hW := (Opens.grothendieckTopology X).W.tensorHom_mem _ _
    ((Opens.grothendieckTopology X).W.id_mem (ringTypes X)) (prodUnitW M N)
  have h : L = R := (hW _ (typesSheaf P)).injective (by
    ext U ⟨r,⟨a,c⟩⟩
    change (bilinearDesc b).app U ((unit M).app U a, r • (unit N).app U c) =
      r • (bilinearDesc b).app U ((unit M).app U a, (unit N).app U c)
    rw [← map_smul, bilinearDesc_unit, bilinearDesc_unit, map_smul])
  exact congrArg (fun t => t.app U (r,(m,n))) h
private def bilinearSheafify {M N : X.PresheafOfModules} {P : X.Modules}
    (b : PresheafBilinear M N P) : SheafBilinear (sh M) (sh N) P :=
  ⟨fun U =>
    { toFun := fun m =>
        { toFun := fun n => (bilinearDesc b).app U (m,n)
          map_add' := bilinearDesc_add_right b U m
          map_smul' := fun r n => bilinearDesc_smul_right b U r m n }
      map_add' := fun m m' => LinearMap.ext (bilinearDesc_add_left b U m m')
      map_smul' := fun r m => LinearMap.ext (bilinearDesc_smul_left b U r m) },
    by
      intro U V i m n
      exact (congrArg (fun t => t (m,n)) ((bilinearDesc b).naturality i)).symm⟩
private theorem bilinearSheafify_unit {M N : X.PresheafOfModules} {P : X.Modules}
    (b : PresheafBilinear M N P) (U : X.Opensᵒᵖ) (m : M.obj U) (n : N.obj U) :
    (bilinearSheafify b).1 U ((unit M).app U m) ((unit N).app U n) = b.1 U m n :=
  bilinearDesc_unit b U m n

private abbrev tensorPresheaf (M N : X.PresheafOfModules) :=
  PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.presheaf) M N
private def tensorSheafifyHom (M N : X.PresheafOfModules) :
    sh (tensorPresheaf M N) ⟶ sheafTensor (sh M) (sh N) :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (PresheafOfModulesOfCommRing.Monoidal.tensorHom (unit M) (unit N))
private theorem tensorSheafifyHom_unit (M N : X.PresheafOfModules) (U : X.Opensᵒᵖ)
    (m : M.obj U) (n : N.obj U) :
    (tensorSheafifyHom M N).val.app U ((unit (tensorPresheaf M N)).app U (m ⊗ₜ n)) =
      sheafTensorSection (sh M) (sh N) U ((unit M).app U m) ((unit N).app U n) := by
  exact (congrArg (fun t => t.app U (m ⊗ₜ n))
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.naturality
      (PresheafOfModulesOfCommRing.Monoidal.tensorHom (unit M) (unit N)))).symm
private def tensorPresheafBilinear (M N : X.PresheafOfModules) :
    PresheafBilinear M N (sh (tensorPresheaf M N)) :=
  ⟨fun U => (TensorProduct.mk _ _ _).compr₂ ((unit (tensorPresheaf M N)).app U).hom,
    fun {_U _V} i m n =>
      (PresheafOfModules.naturality_apply (unit (tensorPresheaf M N)) i (m ⊗ₜ n)).symm⟩
private def tensorSheafifyInv (M N : X.PresheafOfModules) :
    sheafTensor (sh M) (sh N) ⟶ sh (tensorPresheaf M N) :=
  (sheafTensorBilinearEquiv (sh M) (sh N) _).symm
    (bilinearSheafify (tensorPresheafBilinear M N))
private theorem tensorSheafifyInv_unit (M N : X.PresheafOfModules) (U : X.Opensᵒᵖ)
    (m : M.obj U) (n : N.obj U) :
    (tensorSheafifyInv M N).val.app U
      (sheafTensorSection (sh M) (sh N) U ((unit M).app U m) ((unit N).app U n)) =
      (unit (tensorPresheaf M N)).app U (m ⊗ₜ n) := by
  rw [← sheafTensorBilinearEquiv_apply]
  change (sheafTensorBilinearEquiv _ _ _ ((sheafTensorBilinearEquiv _ _ _).symm _)).1 _ _ _ = _
  rw [Equiv.apply_symm_apply]
  exact bilinearSheafify_unit (tensorPresheafBilinear M N) U m n
private theorem tensorSheafifyHom_inv_id (M N : X.PresheafOfModules) :
    tensorSheafifyHom M N ≫ tensorSheafifyInv M N = 𝟙 _ := by
  apply (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).injective
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  change (tensorSheafifyInv M N).val.app U
    ((tensorSheafifyHom M N).val.app U ((unit (tensorPresheaf M N)).app U (m ⊗ₜ n))) = _
  rw [tensorSheafifyHom_unit, tensorSheafifyInv_unit]
  rfl
private theorem tensorSheafifyInv_hom_id (M N : X.PresheafOfModules) :
    tensorSheafifyInv M N ≫ tensorSheafifyHom M N = 𝟙 _ := by
  apply (sheafTensorBilinearEquiv (sh M) (sh N) _).injective
  apply Subtype.ext
  let L := bilinearTypes (M := (sh M).val) (N := (sh N).val)
    (show PresheafBilinear _ _ _ from
      sheafTensorBilinearEquiv (sh M) (sh N) _ (tensorSheafifyInv M N ≫ tensorSheafifyHom M N))
  let R := bilinearTypes (M := (sh M).val) (N := (sh N).val)
    (show PresheafBilinear _ _ _ from
      sheafTensorBilinearEquiv (sh M) (sh N) _ (𝟙 _))
  have h : L = R := (prodUnitW M N _ (typesSheaf (sheafTensor (sh M) (sh N)))).injective (by
    ext U ⟨m,n⟩
    change (tensorSheafifyHom M N).val.app U ((tensorSheafifyInv M N).val.app U
      (sheafTensorSection (sh M) (sh N) U ((unit M).app U m) ((unit N).app U n))) = _
    rw [tensorSheafifyInv_unit, tensorSheafifyHom_unit]
    rfl)
  funext U
  ext m n
  exact congrArg (fun t => t.app U (m,n)) h

def sheafTensorSheafificationIso (M N : X.PresheafOfModules) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.presheaf) M N) ≅
      sheafTensor ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj M)
        ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj N) where
  hom := tensorSheafifyHom M N
  inv := tensorSheafifyInv M N
  hom_inv_id := tensorSheafifyHom_inv_id M N
  inv_hom_id := tensorSheafifyInv_hom_id M N


theorem sheafTensorSheafificationIso_hom_unit_section (M N : X.PresheafOfModules)
    (U : X.Opensᵒᵖ) (m : M.obj U) (n : N.obj U) :
    (sheafTensorSheafificationIso M N).hom.val.app U
      ((unit (tensorPresheaf M N)).app U (m ⊗ₜ n)) =
      sheafTensorSection (sh M) (sh N) U ((unit M).app U m) ((unit N).app U n) :=
  tensorSheafifyHom_unit M N U m n

theorem sheafTensorSheafificationIso_inv_unit_section (M N : X.PresheafOfModules)
    (U : X.Opensᵒᵖ) (m : M.obj U) (n : N.obj U) :
    (sheafTensorSheafificationIso M N).inv.val.app U
      (sheafTensorSection (sh M) (sh N) U ((unit M).app U m) ((unit N).app U n)) =
      (unit (tensorPresheaf M N)).app U (m ⊗ₜ n) :=
  tensorSheafifyInv_unit M N U m n

private def tupleTypes (M : X.PresheafOfModules) (q : Nat) : X.Opensᵒᵖ ⥤ Type where
  obj U := Fin q → M.obj U
  map i := ↾fun v j => M.map i (v j)
  map_id U := by ext v j; exact congrArg (fun t => t (v j)) (M.presheaf.map_id U)
  map_comp i k := by ext v j; exact M.map_comp_apply i k (v j)
private def tupleMap {M N : X.PresheafOfModules} (f : M ⟶ N) (q : Nat) :
    tupleTypes M q ⟶ tupleTypes N q where
  app U := ↾fun v j => f.app U (v j)
  naturality {U V} i := by
    apply ConcreteCategory.hom_ext
    intro v
    funext j
    exact PresheafOfModules.naturality_apply f i (v j)
private def tupleSuccIso (M : X.PresheafOfModules) (q : Nat) :
    tupleTypes M (q+1) ≅ types M ⊗ tupleTypes M q :=
  NatIso.ofComponents (fun U =>
    { hom := ↾fun v => (v 0, Fin.tail v)
      inv := ↾fun x => Fin.cons x.1 x.2
      hom_inv_id := by
        apply ConcreteCategory.hom_ext
        intro v
        exact Fin.cons_self_tail v
      inv_hom_id := by ext x; rfl })
    (fun i => by ext v; rfl)
private theorem tupleUnitW (M : X.PresheafOfModules) (q : Nat) :
    (Opens.grothendieckTopology X).W (tupleMap (unit M) q) := by
  induction q with
  | zero =>
    have : IsIso (tupleMap (unit M) 0) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro U
      apply (CategoryTheory.isIso_iff_bijective _).2
      constructor
      · intro a b _; funext i; exact Fin.elim0 i
      · intro v; exact ⟨Fin.elim0, by funext i; exact Fin.elim0 i⟩
    exact (Opens.grothendieckTopology X).W.of_isIso _
  | succ q hq =>
    have hW := (Opens.grothendieckTopology X).W.tensorHom_mem _ _ (unitW M) hq
    exact ((Opens.grothendieckTopology X).W.arrow_mk_iso_iff
      (Arrow.isoMk (tupleSuccIso M q) (tupleSuccIso (sh M).val q) (by ext U v; rfl))).2 hW

private theorem tupleMap_update {M N : X.PresheafOfModules} (f : M ⟶ N) (q : Nat)
    (U : X.Opensᵒᵖ) (v : Fin q → M.obj U) (i : Fin q) (x : M.obj U) :
    (tupleMap f q).app U (Function.update v i x) =
      Function.update ((tupleMap f q).app U v) i (f.app U x) := by
  classical
  funext j
  by_cases h : j = i
  · subst j; simp [tupleMap]
  · simp [tupleMap, Function.update_of_ne h]
private theorem tupleTypes_map_update (M : X.PresheafOfModules) (q : Nat)
    {U V : X.Opensᵒᵖ} (k : U ⟶ V) (v : Fin q → M.obj U) (i : Fin q) (x : M.obj U) :
    (tupleTypes M q).map k (Function.update v i x) =
      Function.update ((tupleTypes M q).map k v) i (M.map k x) := by
  classical
  funext j
  by_cases h : j = i
  · subst j; simp [tupleTypes]
  · simp [tupleTypes, Function.update_of_ne h]
private def tupleUpdate (M : X.PresheafOfModules) (q : Nat) (i : Fin q) :
    tupleTypes M q ⊗ types M ⟶ tupleTypes M q where
  app U := ↾fun x => Function.update x.1 i x.2
  naturality {U V} k := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (tupleTypes_map_update M q k x.1 i x.2).symm
private def tupleAddUpdate (M : X.PresheafOfModules) (q : Nat) (i : Fin q) :
    tupleTypes M q ⊗ types M ⟶ tupleTypes M q where
  app U := ↾fun (x : (Fin q → M.obj U) × M.obj U) => Function.update x.1 i (x.1 i + x.2)
  naturality {U V} k := by
    apply ConcreteCategory.hom_ext
    intro x
    change Function.update ((tupleTypes M q).map k x.1) i (M.map k (x.1 i) + M.map k x.2) = _
    rw [← map_add]
    exact (tupleTypes_map_update M q k x.1 i _).symm
private def tupleSmulUpdate (M : X.PresheafOfModules) (q : Nat) (i : Fin q) :
    ringTypes X ⊗ tupleTypes M q ⟶ tupleTypes M q where
  app U := ↾fun x => Function.update x.2 i (x.1 • x.2 i)
  naturality {U V} k := by
    apply ConcreteCategory.hom_ext
    intro x
    change Function.update ((tupleTypes M q).map k x.2) i
      ((X.ringCatSheaf.obj.map k x.1) • M.map k (x.2 i)) = _
    rw [← M.map_smul]
    exact (tupleTypes_map_update M q k x.2 i _).symm
private def tupleRepeat (M : X.PresheafOfModules) (q : Nat) (i j : Fin q) :
    tupleTypes M q ⟶ tupleTypes M q where
  app U := ↾fun v => Function.update v i (v j)
  naturality {U V} k := by
    apply ConcreteCategory.hom_ext
    intro v
    exact (tupleTypes_map_update M q k v i _).symm
private def typesZero (F : X.Opensᵒᵖ ⥤ Type) (P : X.Modules) : F ⟶ types P.val where
  app U := ↾fun _ => 0
  naturality {U V} i := by ext x; exact (P.val.map i).hom.map_zero.symm
def CompatiblePresheafAlternating (M : X.PresheafOfModules) (P : X.Modules) (q : Nat) :=
  { a : ∀ U : X.Opensᵒᵖ, (M.obj U) [⋀^Fin q]→ₗ[X.presheaf.obj U] (P.val.obj U) //
    ∀ {U V : X.Opensᵒᵖ} (i : U ⟶ V) v,
      P.val.map i (a U v) = a V (fun j => M.map i (v j)) }
private def alternatingTypes {M : X.PresheafOfModules} {P : X.Modules} {q : Nat}
    (a : CompatiblePresheafAlternating M P q) : tupleTypes M q ⟶ types P.val where
  app U := ↾fun v => a.1 U v
  naturality {U V} i := by ext v; exact (a.2 i v).symm
private def alternatingDesc {M : X.PresheafOfModules} {P : X.Modules} {q : Nat}
    (a : CompatiblePresheafAlternating M P q) : tupleTypes (sh M).val q ⟶ types P.val :=
  ((tupleUnitW M q _ (typesSheaf P)).surjective (alternatingTypes a)).choose
private theorem alternatingDesc_fac {M : X.PresheafOfModules} {P : X.Modules} {q : Nat}
    (a : CompatiblePresheafAlternating M P q) :
    tupleMap (unit M) q ≫ alternatingDesc a = alternatingTypes a :=
  ((tupleUnitW M q _ (typesSheaf P)).surjective (alternatingTypes a)).choose_spec
private theorem alternatingDesc_unit {M : X.PresheafOfModules} {P : X.Modules} {q : Nat}
    (a : CompatiblePresheafAlternating M P q) (U : X.Opensᵒᵖ) (v : Fin q → M.obj U) :
    (alternatingDesc a).app U ((tupleMap (unit M) q).app U v) = a.1 U v :=
  congrArg (fun t => t.app U v) (alternatingDesc_fac a)
private theorem alternatingDesc_add {M : X.PresheafOfModules} {P : X.Modules} {q : Nat}
    (a : CompatiblePresheafAlternating M P q) (U : X.Opensᵒᵖ)
    (v : Fin q → (sh M).val.obj U) (i : Fin q) (x : (sh M).val.obj U) :
    (alternatingDesc a).app U (Function.update v i (v i + x)) =
      (alternatingDesc a).app U v + (alternatingDesc a).app U (Function.update v i x) := by
  let L := tupleAddUpdate (sh M).val q i ≫ alternatingDesc a
  let R := typesSum ((CartesianMonoidalCategory.fst _ _) ≫ alternatingDesc a)
    (tupleUpdate (sh M).val q i ≫ alternatingDesc a)
  have hW := (Opens.grothendieckTopology X).W.tensorHom_mem _ _ (tupleUnitW M q) (unitW M)
  have h : L = R := (hW _ (typesSheaf P)).injective (by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro p
    change (Fin q → M.obj U) × M.obj U at p
    rcases p with ⟨v,x⟩
    change (alternatingDesc a).app U
        (Function.update ((tupleMap (unit M) q).app U v) i
          ((unit M).app U (v i) + (unit M).app U x)) =
      (alternatingDesc a).app U ((tupleMap (unit M) q).app U v) +
      (alternatingDesc a).app U
        (Function.update ((tupleMap (unit M) q).app U v) i ((unit M).app U x))
    rw [← map_add, ← tupleMap_update, ← tupleMap_update]
    rw [alternatingDesc_unit, alternatingDesc_unit, alternatingDesc_unit]
    exact (a.1 U).map_update_add v i (v i) x |>.trans (by rw [Function.update_eq_self]))
  exact congrArg (fun t => t.app U (v,x)) h
private theorem alternatingDesc_smul {M : X.PresheafOfModules} {P : X.Modules} {q : Nat}
    (a : CompatiblePresheafAlternating M P q) (U : X.Opensᵒᵖ)
    (v : Fin q → (sh M).val.obj U) (i : Fin q) (r : X.presheaf.obj U) :
    (alternatingDesc a).app U (Function.update v i (r • v i)) =
      r • (alternatingDesc a).app U v := by
  let L := tupleSmulUpdate (sh M).val q i ≫ alternatingDesc a
  let R := (𝟙 (ringTypes X) ⊗ₘ alternatingDesc a) ≫ typesSmul P.val
  have hW := (Opens.grothendieckTopology X).W.tensorHom_mem _ _
    ((Opens.grothendieckTopology X).W.id_mem (ringTypes X)) (tupleUnitW M q)
  have h : L = R := (hW _ (typesSheaf P)).injective (by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro p
    change (X.presheaf.obj U) × (Fin q → M.obj U) at p
    rcases p with ⟨r,v⟩
    change (alternatingDesc a).app U
        (Function.update ((tupleMap (unit M) q).app U v) i (r • (unit M).app U (v i))) =
      r • (alternatingDesc a).app U ((tupleMap (unit M) q).app U v)
    rw [← map_smul, ← tupleMap_update]
    rw [alternatingDesc_unit, alternatingDesc_unit]
    exact (a.1 U).map_update_smul v i r (v i) |>.trans (by rw [Function.update_eq_self]))
  exact congrArg (fun t => t.app U (r,v)) h
private theorem alternatingDesc_repeat {M : X.PresheafOfModules} {P : X.Modules} {q : Nat}
    (a : CompatiblePresheafAlternating M P q) (U : X.Opensᵒᵖ)
    (v : Fin q → (sh M).val.obj U) (i j : Fin q) (hij : i ≠ j) :
    (alternatingDesc a).app U (Function.update v i (v j)) = 0 := by
  classical
  let L := tupleRepeat (sh M).val q i j ≫ alternatingDesc a
  let R := typesZero (tupleTypes (sh M).val q) P
  have h : L = R := (tupleUnitW M q _ (typesSheaf P)).injective (by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro v
    change (alternatingDesc a).app U
      (Function.update ((tupleMap (unit M) q).app U v) i ((unit M).app U (v j))) = 0
    rw [← tupleMap_update]
    rw [alternatingDesc_unit]
    exact (a.1 U).map_eq_zero_of_eq _ (by simp [hij.symm]) hij)
  exact congrArg (fun t => t.app U v) h
private def alternatingSheafify {M : X.PresheafOfModules} {P : X.Modules} {q : Nat}
    (a : CompatiblePresheafAlternating M P q) : SheafAlternating (sh M) P q := by
  classical
  refine ⟨fun U =>
    { toMultilinearMap := MultilinearMap.mk' (fun v => (alternatingDesc a).app U v) ?_ ?_
      map_eq_zero_of_eq' := ?_ }, ?_⟩
  · intro v i x y
    simpa only [Function.update_self, Function.update_idem] using
      alternatingDesc_add a U (Function.update v i x) i y
  · intro v i r x
    simpa only [Function.update_self, Function.update_idem] using
      alternatingDesc_smul a U (Function.update v i x) i r
  · intro v i j hv hij
    have h : Function.update v i (v j) = v := by rw [← hv, Function.update_eq_self]
    rw [← h]
    exact alternatingDesc_repeat a U v i j hij
  · intro U V i v
    exact (congrArg (fun t => t v) ((alternatingDesc a).naturality i)).symm


private def alternatingRestrict {M : X.PresheafOfModules} {P : X.Modules} {q : Nat}
    (a : SheafAlternating (sh M) P q) : CompatiblePresheafAlternating M P q :=
  ⟨fun U => (a.1 U).compLinearMap ((unit M).app U).hom,
    fun {U V} i v => by
      change P.val.map i (a.1 U (fun j => (unit M).app U (v j))) =
        a.1 V (fun j => (unit M).app V (M.map i (v j)))
      rw [a.2]
      congr 1
      funext j
      exact (PresheafOfModules.naturality_apply (unit M) i (v j)).symm⟩
private theorem alternatingRestrict_sheafify {M : X.PresheafOfModules} {P : X.Modules} {q : Nat}
    (a : CompatiblePresheafAlternating M P q) :
    alternatingRestrict (alternatingSheafify a) = a := by
  apply Subtype.ext
  funext U
  apply AlternatingMap.ext
  intro v
  exact alternatingDesc_unit a U v
private theorem alternatingSheafify_restrict {M : X.PresheafOfModules} {P : X.Modules} {q : Nat}
    (a : SheafAlternating (sh M) P q) : alternatingSheafify (alternatingRestrict a) = a := by
  apply Subtype.ext
  let L := alternatingTypes (M := (sh M).val)
    (show CompatiblePresheafAlternating _ _ q from alternatingSheafify (alternatingRestrict a))
  let R := alternatingTypes (M := (sh M).val)
    (show CompatiblePresheafAlternating _ _ q from a)
  have h : L = R := (tupleUnitW M q _ (typesSheaf P)).injective (by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro v
    exact alternatingDesc_unit (alternatingRestrict a) U v)
  funext U
  apply AlternatingMap.ext
  intro v
  exact congrArg (fun t => t.app U v) h

def sheafExteriorSheafificationHomEquiv (M : X.PresheafOfModules) (P : X.Modules) (q : Nat) :
    (sheafExterior ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj M) q ⟶ P) ≃
      CompatiblePresheafAlternating M P q :=
  (sheafExteriorAlternatingEquiv (sh M) P q).trans
    { toFun := alternatingRestrict
      invFun := alternatingSheafify
      left_inv := alternatingSheafify_restrict
      right_inv := alternatingRestrict_sheafify }

theorem sheafExteriorSheafificationHomEquiv_apply
    (M : X.PresheafOfModules) (P : X.Modules) (q : Nat)
    (f : sheafExterior (sh M) q ⟶ P) (U : X.Opensᵒᵖ) (v : Fin q → M.obj U) :
    (sheafExteriorSheafificationHomEquiv M P q f).1 U v =
      f.val.app U (sheafExteriorSection (sh M) q U (fun j => (unit M).app U (v j))) :=
  sheafExteriorAlternatingEquiv_apply (sh M) P q f U _

theorem sheafExteriorSheafificationHomEquiv_symm_apply
    (M : X.PresheafOfModules) (P : X.Modules) (q : Nat)
    (a : CompatiblePresheafAlternating M P q) (U : X.Opensᵒᵖ) (v : Fin q → M.obj U) :
    ((sheafExteriorSheafificationHomEquiv M P q).symm a).val.app U
      (sheafExteriorSection (sh M) q U (fun j => (unit M).app U (v j))) = a.1 U v := by
  have h := (sheafExteriorSheafificationHomEquiv M P q).apply_symm_apply a
  exact (sheafExteriorSheafificationHomEquiv_apply M P q _ U v).symm.trans
    (congrArg (fun t => t.1 U v) h)
end SheafificationDescent

section TensorPullbackDescent
variable {X Y : Scheme.{0}}
local instance (M : X.PresheafOfModules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.obj U) := (M.obj U).isModule
local instance (g : Y ⟶ X) :
    (PresheafOfModules.pushforward.{0} g.toRingCatSheafHom.hom).IsRightAdjoint :=
  PresheafOfModules.instIsRightAdjointPushforward _
private abbrev pt (M N : X.PresheafOfModules) :=
  PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.presheaf) M N
private abbrev pth {M M' N N' : X.PresheafOfModules} (a : M ⟶ M') (b : N ⟶ N') :=
  PresheafOfModulesOfCommRing.Monoidal.tensorHom (R := X.presheaf) a b
private abbrev pb (g : Y ⟶ X) := PresheafOfModules.pullback.{0} g.toRingCatSheafHom.hom
private abbrev pf (g : Y ⟶ X) := PresheafOfModules.pushforward.{0} g.toRingCatSheafHom.hom
private abbrev pa (g : Y ⟶ X) :=
  PresheafOfModules.pullbackPushforwardAdjunction.{0} g.toRingCatSheafHom.hom
private def pbTensorPush (g : Y ⟶ X) {M N : X.PresheafOfModules} {P Q : Y.PresheafOfModules}
    (a : M ⟶ (pf g).obj P) (b : N ⟶ (pf g).obj Q) : pt M N ⟶ (pf g).obj (pt P Q) where
  app U := ModuleCat.MonoidalCategory.tensorLift
    (fun m n => a.app U m ⊗ₜ[Y.presheaf.obj (op (g ⁻¹ᵁ U.unop))] b.app U n)
    (by intro m m' n; rw [map_add, TensorProduct.add_tmul])
    (by
      intro r m n
      rw [(a.app U).hom.map_smul]
      change ((g.app U.unop r) • (show P.obj (op (g ⁻¹ᵁ U.unop)) from a.app U m)) ⊗ₜ[Y.presheaf.obj
          (op (g ⁻¹ᵁ U.unop))] (show Q.obj (op (g ⁻¹ᵁ U.unop)) from b.app U n) =
        (g.app U.unop r) • ((show P.obj (op (g ⁻¹ᵁ U.unop)) from a.app U m) ⊗ₜ[Y.presheaf.obj
          (op (g ⁻¹ᵁ U.unop))] (show Q.obj (op (g ⁻¹ᵁ U.unop)) from b.app U n))
      exact TensorProduct.smul_tmul' _ _ _)
    (by intro m n n'; rw [map_add, TensorProduct.tmul_add])
    (by
      intro r m n
      rw [(b.app U).hom.map_smul]
      change (show P.obj (op (g ⁻¹ᵁ U.unop)) from a.app U m) ⊗ₜ[Y.presheaf.obj
          (op (g ⁻¹ᵁ U.unop))] ((g.app U.unop r) •
            (show Q.obj (op (g ⁻¹ᵁ U.unop)) from b.app U n)) =
        (g.app U.unop r) • ((show P.obj (op (g ⁻¹ᵁ U.unop)) from a.app U m) ⊗ₜ[Y.presheaf.obj
          (op (g ⁻¹ᵁ U.unop))] (show Q.obj (op (g ⁻¹ᵁ U.unop)) from b.app U n))
      exact TensorProduct.tmul_smul _ _ _)
  naturality {U V} i := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    change (show P.obj (op (g ⁻¹ᵁ V.unop)) from a.app V (M.map i m)) ⊗ₜ
        (show Q.obj (op (g ⁻¹ᵁ V.unop)) from b.app V (N.map i n)) =
      (pt P Q).map ((TopologicalSpace.Opens.map g.base).map i.unop).op
        ((show P.obj (op (g ⁻¹ᵁ U.unop)) from a.app U m) ⊗ₜ[Y.presheaf.obj (op (g ⁻¹ᵁ U.unop))]
          (show Q.obj (op (g ⁻¹ᵁ U.unop)) from b.app U n))
    erw [PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul]
    rw [PresheafOfModules.naturality_apply, PresheafOfModules.naturality_apply]
    rfl
private def pbTensorHom (g : Y ⟶ X) (M N : X.PresheafOfModules) :
    (pb g).obj (pt M N) ⟶ pt ((pb g).obj M) ((pb g).obj N) :=
  ((pa g).homEquiv _ _).symm (pbTensorPush g ((pa g).unit.app M) ((pa g).unit.app N))
private theorem pbTensorHom_unit (g : Y ⟶ X) (M N : X.PresheafOfModules)
    (U : X.Opens) (m : M.obj (op U)) (n : N.obj (op U)) :
    (pbTensorHom g M N).app (op (g ⁻¹ᵁ U))
      (((pa g).unit.app (pt M N)).app (op U) (m ⊗ₜ n)) =
      (show ((pb g).obj M).obj (op (g ⁻¹ᵁ U)) from ((pa g).unit.app M).app (op U) m) ⊗ₜ
      (show ((pb g).obj N).obj (op (g ⁻¹ᵁ U)) from ((pa g).unit.app N).app (op U) n) := by
  have h : (pa g).unit.app (pt M N) ≫ (pf g).map (pbTensorHom g M N) =
      pbTensorPush g ((pa g).unit.app M) ((pa g).unit.app N) :=
    ((pa g).homEquiv _ _).apply_symm_apply _
  exact congrArg (fun f => f.app (op U) (m ⊗ₜ n)) h
private theorem pbTensorHom_natural (g : Y ⟶ X) {M M' N N' : X.PresheafOfModules}
    (a : M ⟶ M') (b : N ⟶ N') :
    (pb g).map (pth a b) ≫ pbTensorHom g M' N' =
      pbTensorHom g M N ≫ (pth ((pb g).map a) ((pb g).map b)) := by
  apply ((pa g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [pbTensorHom, Equiv.apply_symm_apply]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  change (show ((pb g).obj M').obj (op (g ⁻¹ᵁ U.unop)) from
      ((pa g).unit.app M').app U (a.app U m)) ⊗ₜ
      (show ((pb g).obj N').obj (op (g ⁻¹ᵁ U.unop)) from
        ((pa g).unit.app N').app U (b.app U n)) =
    ((pb g).map a).app _ (((pa g).unit.app M).app U m) ⊗ₜ[Y.presheaf.obj (op (g ⁻¹ᵁ U.unop))]
      ((pb g).map b).app _ (((pa g).unit.app N).app U n)
  exact congrArg₂ (fun (x : ((pb g).obj M').obj (op (g ⁻¹ᵁ U.unop)))
      (y : ((pb g).obj N').obj (op (g ⁻¹ᵁ U.unop))) => x ⊗ₜ[Y.presheaf.obj (op (g ⁻¹ᵁ U.unop))] y)
    (congrArg (fun f => f.app U m) ((pa g).unit.naturality a))
    (congrArg (fun f => f.app U n) ((pa g).unit.naturality b))
local instance (U : X.Opensᵒᵖ) : Module (X.presheaf.obj U) (X.ringCatSheaf.obj.obj U) :=
  inferInstanceAs (Module (X.presheaf.obj U) (X.presheaf.obj U))
private abbrev fy (X : Scheme.{0}) (U : X.Opens) : X.PresheafOfModules :=
  (PresheafOfModules.free X.ringCatSheaf.obj).obj (yoneda.obj U)
private def fyTensorApp (U V : X.Opens) (W : X.Opensᵒᵖ) :
    (pt (fy X U) (fy X V)).obj W ≅ (fy X (U ⊓ V)).obj W := by
  let e : ((W.unop ⟶ U) × (W.unop ⟶ V)) ≃ (W.unop ⟶ U ⊓ V) :=
    { toFun := fun h => homOfLE (le_inf (leOfHom h.1) (leOfHom h.2))
      invFun := fun h => (homOfLE ((leOfHom h).trans inf_le_left),
        homOfLE ((leOfHom h).trans inf_le_right))
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  exact ModuleCat.FreeMonoidal.μIso (X.presheaf.obj W) _ _ ≪≫
    (ModuleCat.free (X.presheaf.obj W)).mapIso e.toIso
private theorem fyTensorApp_mk (U V : X.Opens) (W : X.Opensᵒᵖ)
    (h : W.unop ⟶ U) (k : W.unop ⟶ V) :
    (fyTensorApp U V W).hom (ModuleCat.freeMk h ⊗ₜ ModuleCat.freeMk k) =
      ModuleCat.freeMk (homOfLE (le_inf (leOfHom h) (leOfHom k))) := by
  change (ModuleCat.free (X.presheaf.obj W)).map _
    ((ModuleCat.FreeMonoidal.μIso (X.presheaf.obj W) _ _).hom _) = _
  rw [ModuleCat.FreeMonoidal.μIso_hom_freeMk_tmul_freeMk, ModuleCat.free_map_apply]
  rfl
private theorem fy_map_mk (U : X.Opens) {W W' : X.Opensᵒᵖ}
    (i : W ⟶ W') (h : W.unop ⟶ U) :
    (fy X U).map i (ModuleCat.freeMk h) = ModuleCat.freeMk (i.unop ≫ h) := by
  exact ModuleCat.freeDesc_apply _ _
private def fyTensorIso (U V : X.Opens) : pt (fy X U) (fy X V) ≅ fy X (U ⊓ V) := by
  refine PresheafOfModules.isoMk (fyTensorApp U V) ?_
  intro W W' i
  apply ModuleCat.hom_ext
  apply TensorProduct.ext (R := X.presheaf.obj W) (R₂ := X.presheaf.obj W)
  apply Finsupp.lhom_ext'
  intro h
  apply LinearMap.ext_ring
  apply Finsupp.lhom_ext'
  intro k
  apply LinearMap.ext_ring
  change (fyTensorApp U V W').hom ((pt (fy X U) (fy X V)).map i
    (ModuleCat.freeMk h ⊗ₜ ModuleCat.freeMk k)) =
    (fy X (U ⊓ V)).map i ((fyTensorApp U V W).hom
      (ModuleCat.freeMk h ⊗ₜ ModuleCat.freeMk k))
  erw [PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul]
  erw [fy_map_mk, fy_map_mk, fyTensorApp_mk, fyTensorApp_mk, fy_map_mk]
  rfl
private def pbFyIso (g : Y ⟶ X) (U : X.Opens) :
    (pb g).obj (fy X U) ≅ fy Y (g ⁻¹ᵁ U) :=
  ((pa g).corepresentableBy (fy X U)).uniqueUpToIso
    (PresheafOfModules.pushforwardCompCoyonedaFreeYonedaCorepresentableBy
      g.toRingCatSheafHom.hom U)
private theorem pbFyIso_unit (g : Y ⟶ X) (U : X.Opens) :
    (pbFyIso g U).hom.app (op (g ⁻¹ᵁ U))
      (((pa g).unit.app (fy X U)).app (op U) (ModuleCat.freeMk (𝟙 U))) =
        ModuleCat.freeMk (𝟙 (g ⁻¹ᵁ U)) := by
  have h : (pa g).homEquiv _ _ (pbFyIso g U).hom =
      PresheafOfModules.freeYonedaEquiv.symm
        (ModuleCat.freeMk (𝟙 (g ⁻¹ᵁ U))) := by
    simp [pbFyIso, Functor.CorepresentableBy.uniqueUpToIso_hom,
      Adjunction.corepresentableBy,
      PresheafOfModules.pushforwardCompCoyonedaFreeYonedaCorepresentableBy,
      Coyoneda.fullyFaithful]
    rfl
  exact (congrArg (fun f => f.app (op U) (ModuleCat.freeMk (𝟙 U))) h).trans
    (PresheafOfModules.freeYonedaEquiv_symm_app _ _ _)
private theorem pbFyIso_unit_map (g : Y ⟶ X) (U W : X.Opens) (h : W ⟶ U) :
    (pbFyIso g U).hom.app (op (g ⁻¹ᵁ W))
      (((pa g).unit.app (fy X U)).app (op W) (ModuleCat.freeMk h)) =
      ModuleCat.freeMk ((TopologicalSpace.Opens.map g.base).map h) := by
  let a := (pa g).unit.app (fy X U) ≫ (pf g).map (pbFyIso g U).hom
  have hn := PresheafOfModules.naturality_apply a h.op (ModuleCat.freeMk (𝟙 U))
  erw [fy_map_mk] at hn
  change a.app (op W) (ModuleCat.freeMk h) = _ at hn
  refine hn.trans ?_
  change (fy Y (g ⁻¹ᵁ U)).map ((TopologicalSpace.Opens.map g.base).map h).op
    ((pbFyIso g U).hom.app (op (g ⁻¹ᵁ U))
      (((pa g).unit.app (fy X U)).app (op U) (ModuleCat.freeMk (𝟙 U)))) = _
  rw [pbFyIso_unit, fy_map_mk]
  rfl
private theorem pbTensorHom_fy_square (g : Y ⟶ X) (U V : X.Opens) :
    (pb g).map (fyTensorIso U V).hom ≫ (pbFyIso g (U ⊓ V)).hom =
      pbTensorHom g (fy X U) (fy X V) ≫
        pth (pbFyIso g U).hom (pbFyIso g V).hom ≫
          (fyTensorIso (g ⁻¹ᵁ U) (g ⁻¹ᵁ V)).hom := by
  apply ((pa g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left]
  simp only [Adjunction.homEquiv_naturality_right, pbTensorHom, Equiv.apply_symm_apply]
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply TensorProduct.ext (R := X.presheaf.obj W) (R₂ := X.presheaf.obj W)
  apply Finsupp.lhom_ext'
  intro h
  apply LinearMap.ext_ring
  apply Finsupp.lhom_ext'
  intro k
  apply LinearMap.ext_ring
  change (pbFyIso g (U ⊓ V)).hom.app (op (g ⁻¹ᵁ W.unop))
      (((pa g).unit.app (fy X (U ⊓ V))).app W
        ((fyTensorApp U V W).hom (ModuleCat.freeMk h ⊗ₜ ModuleCat.freeMk k))) =
    (fyTensorApp (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) (op (g ⁻¹ᵁ W.unop))).hom
      ((pbFyIso g U).hom.app (op (g ⁻¹ᵁ W.unop))
        (((pa g).unit.app (fy X U)).app W (ModuleCat.freeMk h)) ⊗ₜ
      (pbFyIso g V).hom.app (op (g ⁻¹ᵁ W.unop))
        (((pa g).unit.app (fy X V)).app W (ModuleCat.freeMk k)))
  rw [fyTensorApp_mk, pbFyIso_unit_map, pbFyIso_unit_map, pbFyIso_unit_map, fyTensorApp_mk]
  rfl
private theorem pbTensorHom_fy_isIso (g : Y ⟶ X) (U V : X.Opens) :
    IsIso (pbTensorHom g (fy X U) (fy X V)) := by
  have h := pbTensorHom_fy_square g U V
  have : IsIso (pth (pbFyIso g U).hom (pbFyIso g V).hom) := by
    change IsIso (MonoidalCategory.tensorHom
      (C := PresheafOfModulesOfCommRing.{0} Y.presheaf) (pbFyIso g U).hom (pbFyIso g V).hom)
    infer_instance
  have : IsIso (pbTensorHom g (fy X U) (fy X V) ≫
      pth (pbFyIso g U).hom (pbFyIso g V).hom ≫
        (fyTensorIso (g ⁻¹ᵁ U) (g ⁻¹ᵁ V)).hom) := by rw [← h]; infer_instance
  exact IsIso.of_isIso_comp_right (pbTensorHom g (fy X U) (fy X V))
    (pth (pbFyIso g U).hom (pbFyIso g V).hom ≫
      (fyTensorIso (g ⁻¹ᵁ U) (g ⁻¹ᵁ V)).hom)
local instance (g : Y ⟶ X) : (pb g).IsLeftAdjoint := (pa g).isLeftAdjoint
private def pbTensorNatRight (g : Y ⟶ X) (M : X.PresheafOfModules) :
    MonoidalCategory.tensorLeft (C := PresheafOfModulesOfCommRing.{0} X.presheaf) M ⋙ pb g ⟶
      pb g ⋙ MonoidalCategory.tensorLeft
        (C := PresheafOfModulesOfCommRing.{0} Y.presheaf) ((pb g).obj M) where
  app N := pbTensorHom g M N
  naturality {N N'} b := by
    change (pb g).map (pth (𝟙 M) b) ≫ pbTensorHom g M N' =
      pbTensorHom g M N ≫ pth (𝟙 ((pb g).obj M)) ((pb g).map b)
    have h := pbTensorHom_natural g (𝟙 M) b
    rw [show (pb g).map (𝟙 M) = 𝟙 _ from (pb g).map_id M] at h
    exact h
private def pbTensorNatLeft (g : Y ⟶ X) (N : X.PresheafOfModules) :
    MonoidalCategory.tensorRight (C := PresheafOfModulesOfCommRing.{0} X.presheaf) N ⋙ pb g ⟶
      pb g ⋙ MonoidalCategory.tensorRight
        (C := PresheafOfModulesOfCommRing.{0} Y.presheaf) ((pb g).obj N) where
  app M := pbTensorHom g M N
  naturality {M M'} a := by
    change (pb g).map (pth a (𝟙 N)) ≫ pbTensorHom g M' N =
      pbTensorHom g M N ≫ pth ((pb g).map a) (𝟙 ((pb g).obj N))
    have h := pbTensorHom_natural g a (𝟙 N)
    rw [show (pb g).map (𝟙 N) = 𝟙 _ from (pb g).map_id N] at h
    exact h
private theorem presheafIsoOfFreeYoneda {C : Type*} [Category C]
    {F G : X.PresheafOfModules ⥤ C}
    [Limits.PreservesColimitsOfSize.{0, 0} F] [Limits.PreservesColimitsOfSize.{0, 0} G]
    (a : F ⟶ G) (h : ∀ U : X.Opens, IsIso (a.app (fy X U))) (M : X.PresheafOfModules) :
    IsIso (a.app M) := by
  have hc (N : X.PresheafOfModules) : IsIso (a.app N.freeYonedaCoproduct) := by
    let K := Discrete.functor (PresheafOfModules.Elements.freeYoneda (M := N))
    have (j : Discrete N.Elements) : IsIso ((Functor.whiskerLeft K a).app j) := h j.as.1.unop
    have : IsIso (Functor.whiskerLeft K a) := NatIso.isIso_of_isIso_app _
    exact Limits.isIso_app_coconePt_of_preservesColimit K a _ (Limits.colimit.isColimit K)
  let K := Limits.parallelPair M.toFreeYonedaCoproduct 0
  have (j : Limits.WalkingParallelPair) : IsIso ((Functor.whiskerLeft K a).app j) := by
    cases j <;> apply hc
  have : IsIso (Functor.whiskerLeft K a) := NatIso.isIso_of_isIso_app _
  exact Limits.isIso_app_coconePt_of_preservesColimit K a _
    M.isColimitFreeYonedaCoproductsCokernelCofork
private theorem pbTensorHom_isIso (g : Y ⟶ X) (M N : X.PresheafOfModules) :
    IsIso (pbTensorHom g M N) := by
  have (K : X.PresheafOfModules) : Limits.PreservesColimitsOfSize.{0, 0}
      (MonoidalCategory.tensorLeft (C := PresheafOfModulesOfCommRing.{0} X.presheaf) K) :=
    inferInstance
  have (K : X.PresheafOfModules) : Limits.PreservesColimitsOfSize.{0, 0}
      (MonoidalCategory.tensorRight (C := PresheafOfModulesOfCommRing.{0} X.presheaf) K) :=
    inferInstance
  have (K : Y.PresheafOfModules) : Limits.PreservesColimitsOfSize.{0, 0}
      (MonoidalCategory.tensorLeft (C := PresheafOfModulesOfCommRing.{0} Y.presheaf) K) :=
    inferInstance
  have (K : Y.PresheafOfModules) : Limits.PreservesColimitsOfSize.{0, 0}
      (MonoidalCategory.tensorRight (C := PresheafOfModulesOfCommRing.{0} Y.presheaf) K) :=
    inferInstance
  have : Limits.PreservesColimitsOfSize.{0, 0} (pb g) :=
    (pa g).leftAdjoint_preservesColimits
  have h (V : X.Opens) : IsIso (pbTensorHom g M (fy X V)) :=
    presheafIsoOfFreeYoneda (pbTensorNatLeft g (fy X V))
      (fun U => pbTensorHom_fy_isIso g U V) M
  exact presheafIsoOfFreeYoneda (pbTensorNatRight g M) h N
local instance (T : Scheme.{0}) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology T) (𝟙 T.ringCatSheaf.obj) :=
  Presheaf.isLocallyInjective_of_injective _ _ (fun _ => Function.injective_id)
local instance (T : Scheme.{0}) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology T) (𝟙 T.ringCatSheaf.obj) :=
  inferInstance
private abbrev sha (T : Scheme.{0}) :=
  PresheafOfModules.sheafificationAdjunction.{0} (𝟙 T.ringCatSheaf.obj)
private abbrev shf (T : Scheme.{0}) :=
  PresheafOfModules.sheafification.{0} (𝟙 T.ringCatSheaf.obj)
private abbrev pbi (g : Y ⟶ X) := SheafOfModules.pullbackIso.{0} g.toRingCatSheafHom
private abbrev sci (g : Y ⟶ X) :=
  SheafOfModules.sheafificationCompPullback.{0} g.toRingCatSheafHom
private theorem pbi_unit (g : Y ⟶ X) (M : X.Modules) (U : X.Opens) (m : M.val.obj (op U)) :
    ((pbi g).hom.app M).val.app (op (g ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) m) =
    ((sha Y).unit.app ((pb g).obj M.val)).app (op (g ⁻¹ᵁ U))
      (((pa g).unit.app M.val).app (op U) m) := by
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (SheafOfModules.pullbackPushforwardAdjunction.{0} g.toRingCatSheafHom)
    (SheafOfModules.PullbackConstruction.adjunction.{0} g.toRingCatSheafHom) M
  exact congrArg (fun f => f.val.app (op U) m) h
private theorem sci_unit (g : Y ⟶ X) (M : X.PresheafOfModules) (U : X.Opens)
    (m : M.obj (op U)) :
    ((sci g).hom.app M).val.app (op (g ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app ((shf X).obj M)).val.app
        (op U) (((sha X).unit.app M).app (op U) m)) =
    ((sha Y).unit.app ((pb g).obj M)).app (op (g ⁻¹ᵁ U))
      (((pa g).unit.app M).app (op U) m) := by
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    ((sha X).comp (SheafOfModules.pullbackPushforwardAdjunction.{0} g.toRingCatSheafHom))
    ((pa g).comp (sha Y)) M
  exact congrArg (fun f => f.app (op U) m) h
private def tensorSheafMapIso {M M' N N' : Y.Modules} (a : M ≅ M') (b : N ≅ N') :
    sheafTensor M N ≅ sheafTensor M' N' where
  hom := sheafTensorMap a.hom b.hom
  inv := sheafTensorMap a.inv b.inv
  hom_inv_id := by rw [← sheafTensorMap_comp, Iso.hom_inv_id, Iso.hom_inv_id, sheafTensorMap_id]
  inv_hom_id := by rw [← sheafTensorMap_comp, Iso.inv_hom_id, Iso.inv_hom_id, sheafTensorMap_id]
private def tensorPullbackBridge (g : Y ⟶ X) (M N : X.Modules) :
    (Scheme.Modules.pullback g).obj (sheafTensor M N) ≅
      sheafTensor ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N) := by
  have := pbTensorHom_isIso g M.val N.val
  exact (sci g).app (pt M.val N.val) ≪≫
    (shf Y).mapIso (asIso (pbTensorHom g M.val N.val)) ≪≫
      sheafTensorSheafificationIso ((pb g).obj M.val) ((pb g).obj N.val) ≪≫
        tensorSheafMapIso ((pbi g).app M).symm ((pbi g).app N).symm
private theorem shf_map_unit {P Q : Y.PresheafOfModules} (a : P ⟶ Q)
    (V : Y.Opensᵒᵖ) (x : P.obj V) :
    ((shf Y).map a).val.app V (((sha Y).unit.app P).app V x) =
      ((sha Y).unit.app Q).app V (a.app V x) :=
  (congrArg (fun f => f.app V x) ((sha Y).unit.naturality a)).symm
private theorem pbi_inv_unit (g : Y ⟶ X) (M : X.Modules) (U : X.Opens)
    (m : M.val.obj (op U)) :
    ((pbi g).inv.app M).val.app (op (g ⁻¹ᵁ U))
      (((sha Y).unit.app ((pb g).obj M.val)).app (op (g ⁻¹ᵁ U))
        (((pa g).unit.app M.val).app (op U) m)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) m := by
  erw [← pbi_unit]
  exact congrArg (fun f => f.val.app (op (g ⁻¹ᵁ U))
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) m))
    (((pbi g).app M).hom_inv_id)
private theorem tensorPullbackBridge_unit (g : Y ⟶ X) (M N : X.Modules)
    (U : X.Opens) (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    (tensorPullbackBridge g M N).hom.val.app (op (g ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafTensor M N)).val.app
        (op U) (sheafTensorSection M N (op U) m n)) =
    sheafTensorSection ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N)
      (op (g ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) m)
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op U) n) := by
  change (sheafTensorMap ((pbi g).inv.app M) ((pbi g).inv.app N)).val.app _
    ((sheafTensorSheafificationIso ((pb g).obj M.val) ((pb g).obj N.val)).hom.val.app _
      (((shf Y).map (pbTensorHom g M.val N.val)).val.app _
        (((sci g).hom.app (pt M.val N.val)).val.app _
          (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafTensor M N)).val.app
            (op U) (((sha X).unit.app (pt M.val N.val)).app (op U) (m ⊗ₜ n)))))) = _
  erw [sci_unit g (pt M.val N.val) U (m ⊗ₜ n)]
  erw [shf_map_unit (pbTensorHom g M.val N.val) (op (g ⁻¹ᵁ U))
    (((pa g).unit.app (pt M.val N.val)).app (op U) (m ⊗ₜ n))]
  erw [pbTensorHom_unit g M.val N.val U m n]
  erw [sheafTensorSheafificationIso_hom_unit_section ((pb g).obj M.val) ((pb g).obj N.val)
    (op (g ⁻¹ᵁ U)) (((pa g).unit.app M.val).app (op U) m)
      (((pa g).unit.app N.val).app (op U) n)]
  erw [sheafTensorMap_section ((pbi g).inv.app M) ((pbi g).inv.app N)]
  exact congrArg₂ (sheafTensorSection ((Scheme.Modules.pullback g).obj M)
    ((Scheme.Modules.pullback g).obj N) (op (g ⁻¹ᵁ U)))
      (pbi_inv_unit g M U m) (pbi_inv_unit g N U n)
private theorem tensorPullbackBridge_eq (g : Y ⟶ X) (M N : X.Modules) :
    (tensorPullbackBridge g M N).hom = sheafTensorPullbackHom g M N := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  rw [show (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (sheafTensorPullbackHom g M N) = _ from sheafTensorPullbackHom_adjoint g M N]
  apply sheafTensor_hom_ext
  intro U m n
  change (tensorPullbackBridge g M N).hom.val.app (op (g ⁻¹ᵁ U.unop))
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafTensor M N)).val.app U
      (sheafTensorSection M N U m n)) = _
  rw [tensorPullbackBridge_unit]
  exact (sheafTensorPushforward_section g _ _ U m n).symm
instance sheafTensorPullbackHom_isIso (g : Y ⟶ X) (M N : X.Modules) :
    IsIso (sheafTensorPullbackHom g M N) := by
  rw [← tensorPullbackBridge_eq]
  infer_instance
def sheafTensorPullbackIso (g : Y ⟶ X) (M N : X.Modules) :
    (Scheme.Modules.pullback g).obj (sheafTensor M N) ≅
      sheafTensor ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N) :=
  asIso (sheafTensorPullbackHom g M N)
theorem sheafTensorPullbackIso_hom_unit_section (g : Y ⟶ X) (M N : X.Modules)
    (U : X.Opens) (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    (sheafTensorPullbackIso g M N).hom.val.app (op (g ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafTensor M N)).val.app
        (op U) (sheafTensorSection M N (op U) m n)) =
      sheafTensorSection ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N)
        (op (g ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) m)
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op U) n) :=
  sheafTensorPullbackHom_unit_section g M N U m n
theorem sheafTensorPullbackIso_inv_unit_section (g : Y ⟶ X) (M N : X.Modules)
    (U : X.Opens) (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    (sheafTensorPullbackIso g M N).inv.val.app (op (g ⁻¹ᵁ U))
      (sheafTensorSection ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N)
        (op (g ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) m)
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op U) n)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafTensor M N)).val.app
        (op U) (sheafTensorSection M N (op U) m n) := by
  rw [← sheafTensorPullbackIso_hom_unit_section]
  exact congrArg (fun f => f.val.app (op (g ⁻¹ᵁ U))
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafTensor M N)).val.app
      (op U) (sheafTensorSection M N (op U) m n))) (sheafTensorPullbackIso g M N).hom_inv_id
theorem sheafTensorPullbackIso_inv_natural (g : Y ⟶ X) {M M' N N' : X.Modules}
    (a : M ⟶ M') (b : N ⟶ N') :
    sheafTensorMap ((Scheme.Modules.pullback g).map a) ((Scheme.Modules.pullback g).map b) ≫
        (sheafTensorPullbackIso g M' N').inv =
      (sheafTensorPullbackIso g M N).inv ≫
        (Scheme.Modules.pullback g).map (sheafTensorMap a b) := by
  apply (cancel_epi (sheafTensorPullbackIso g M N).hom).1
  have h := congrArg (fun k => k ≫ (sheafTensorPullbackIso g M' N').inv)
    (sheafTensorPullbackHom_natural g a b)
  change (Scheme.Modules.pullback g).map (sheafTensorMap a b) ≫
      (sheafTensorPullbackIso g M' N').hom ≫ (sheafTensorPullbackIso g M' N').inv =
    ((sheafTensorPullbackIso g M N).hom ≫
      sheafTensorMap ((Scheme.Modules.pullback g).map a) ((Scheme.Modules.pullback g).map b)) ≫
        (sheafTensorPullbackIso g M' N').inv at h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h.symm
theorem sheafTensorPullbackIso_inv_id (M N : X.Modules) :
    sheafTensorMap ((Scheme.Modules.pullbackId X).hom.app M)
        ((Scheme.Modules.pullbackId X).hom.app N) ≫
      (Scheme.Modules.pullbackId X).inv.app (sheafTensor M N) =
        (sheafTensorPullbackIso (𝟙 X) M N).inv := by
  apply (cancel_epi (sheafTensorPullbackIso (𝟙 X) M N).hom).1
  rw [← Category.assoc, show (sheafTensorPullbackIso (𝟙 X) M N).hom ≫
      sheafTensorMap ((Scheme.Modules.pullbackId X).hom.app M)
        ((Scheme.Modules.pullbackId X).hom.app N) = _ from sheafTensorPullbackHom_id M N]
  simp
theorem sheafTensorPullbackIso_inv_comp {Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X)
    (M N : X.Modules) :
    (sheafTensorPullbackIso f ((Scheme.Modules.pullback g).obj M)
        ((Scheme.Modules.pullback g).obj N)).inv ≫
      (Scheme.Modules.pullback f).map (sheafTensorPullbackIso g M N).inv ≫
        (Scheme.Modules.pullbackComp f g).hom.app (sheafTensor M N) =
    sheafTensorMap ((Scheme.Modules.pullbackComp f g).hom.app M)
      ((Scheme.Modules.pullbackComp f g).hom.app N) ≫
        (sheafTensorPullbackIso (f ≫ g) M N).inv := by
  let a := (sheafTensorPullbackIso g M N)
  let b := sheafTensorPullbackIso f ((Scheme.Modules.pullback g).obj M)
    ((Scheme.Modules.pullback g).obj N)
  let c := sheafTensorPullbackIso (f ≫ g) M N
  let t := tensorSheafMapIso ((Scheme.Modules.pullbackComp f g).app M)
    ((Scheme.Modules.pullbackComp f g).app N)
  have h : (Scheme.Modules.pullback f).map a.hom ≫ b.hom =
      (Scheme.Modules.pullbackComp f g).hom.app (sheafTensor M N) ≫ c.hom ≫ t.inv :=
    sheafTensorPullbackHom_comp f g M N
  have hi := congrArg (fun k => b.inv ≫ (Scheme.Modules.pullback f).map a.inv ≫ k ≫
    t.hom ≫ c.inv) h
  have hm : (Scheme.Modules.pullback f).map a.inv ≫
      (Scheme.Modules.pullback f).map a.hom = 𝟙 _ := by
    rw [← Functor.map_comp, a.inv_hom_id]
    exact (Scheme.Modules.pullback f).map_id _
  have hma (k : (Scheme.Modules.pullback f).obj
      (sheafTensor ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N)) ⟶
      (Scheme.Modules.pullback (f ≫ g)).obj (sheafTensor M N)) :
      (Scheme.Modules.pullback f).map a.inv ≫ (Scheme.Modules.pullback f).map a.hom ≫ k = k := by
    rw [← Category.assoc, hm, Category.id_comp]
  simp only [Category.assoc, t.inv_hom_id_assoc, c.hom_inv_id, Category.comp_id, hma,
    b.inv_hom_id_assoc] at hi
  exact hi.symm
end TensorPullbackDescent

namespace ExteriorPullbackGenerators

variable {X Y : Scheme.{0}} (g : Y ⟶ X) (M : X.PresheafOfModules)

private def presheafUnitOn (U : X.Opens) (W : Y.Opens) (h : W ≤ g ⁻¹ᵁ U)
    (m : M.obj (op U)) : (((pb g).obj M)).obj (op W) :=
  (((pb g).obj M)).map (homOfLE h).op (((pa g).unit.app M).app (op U) m)

private theorem presheafUnitOn_restrict (U : X.Opens) (W : Y.Opens) (h : W ≤ g ⁻¹ᵁ U)
    (W' : Y.Opens) (j : W' ≤ W) (m : M.obj (op U)) :
    (((pb g).obj M)).map (homOfLE j).op (presheafUnitOn g M U W h m) =
      presheafUnitOn g M U W' (j.trans h) m := by
  dsimp only [presheafUnitOn]
  rw [← PresheafOfModules.map_comp_apply]
  rfl

private def unitGenerators (W : Y.Opens) : Set ((((pb g).obj M)).obj (op W)) :=
  {x | ∃ (U : X.Opens) (h : W ≤ g ⁻¹ᵁ U) (m : M.obj (op U)),
    x = presheafUnitOn g M U W h m}

private def unitSpan : (((pb g).obj M)).Submodule where
  obj W := Submodule.span (Y.presheaf.obj W) (unitGenerators g M W.unop)
  map {V W} k := by
    intro x hx
    change (((pb g).obj M)).map k x ∈ Submodule.span (Y.presheaf.obj W)
      (unitGenerators g M W.unop)
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨U, h, m, rfl⟩
      apply Submodule.subset_span
      refine ⟨U, (leOfHom k.unop).trans h, m, ?_⟩
      exact presheafUnitOn_restrict g M U V.unop h W.unop (leOfHom k.unop) m
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy hx' hy' =>
      rw [map_add]
      exact Submodule.add_mem _ hx' hy'
    | smul r x hx hx' =>
      rw [PresheafOfModules.map_smul]
      exact Submodule.smul_mem _ _ hx'

private def unitIntoSpan : M ⟶
    (PresheafOfModules.pushforward g.toRingCatSheafHom.hom).obj
      (unitSpan g M).toPresheafOfModules where
  app U := by
    let Q := (PresheafOfModules.pushforward g.toRingCatSheafHom.hom).obj
      (unitSpan g M).toPresheafOfModules
    letI := (Q.obj U).isModule
    exact ModuleCat.ofHom (X := M.obj U) (Y := Q.obj U)
      { toFun := fun m => (show Q.obj U from ⟨((pa g).unit.app M).app U m,
          Submodule.subset_span ⟨U.unop, le_refl _, m, by
            simp [presheafUnitOn]⟩⟩)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun r m => Subtype.ext ((((pa g).unit.app M).app U).hom.map_smul r m) }
  naturality {U V} k := by
    ext m
    apply Subtype.ext
    exact PresheafOfModules.naturality_apply ((pa g).unit.app M) k m

private theorem unitIntoSpan_comp :
    unitIntoSpan g M ≫ (PresheafOfModules.pushforward g.toRingCatSheafHom.hom).map
      (unitSpan g M).ι = (pa g).unit.app M := by
  ext U m
  rfl

private theorem spanLift_comp :
    ((pa g).homEquiv M (unitSpan g M).toPresheafOfModules).symm (unitIntoSpan g M) ≫
      (unitSpan g M).ι = 𝟙 (((pb g).obj M)) := by
  apply ((pa g).homEquiv M (((pb g).obj M))).injective
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
    unitIntoSpan_comp, Adjunction.homEquiv_id]

private theorem presheafUnitOn_span (W : Y.Opens) :
    Submodule.span (Y.presheaf.obj (op W)) (unitGenerators g M W) = ⊤ := by
  apply top_unique
  intro x hx
  let lift := ((pa g).homEquiv M (unitSpan g M).toPresheafOfModules).symm
    (unitIntoSpan g M)
  have h := congrArg (fun t => t.app (op W) x) (spanLift_comp g M)
  change (lift.app (op W) x).val = x at h
  exact h ▸ (lift.app (op W) x).property

private theorem presheafUnitOn_natural_source (U U' : X.Opens) (i : U' ≤ U)
    (W : Y.Opens) (h : W ≤ g ⁻¹ᵁ U) (h' : W ≤ g ⁻¹ᵁ U') (m : M.obj (op U)) :
    presheafUnitOn g M U W h m =
      presheafUnitOn g M U' W h' (M.map (homOfLE i).op m) := by
  dsimp only [presheafUnitOn]
  erw [PresheafOfModules.naturality_apply ((pa g).unit.app M) (homOfLE i).op m]
  change _ = (((pb g).obj M)).map (homOfLE h').op
    ((((pb g).obj M)).map ((TopologicalSpace.Opens.map g.base).map (homOfLE i)).op
      (((pa g).unit.app M).app (op U) m))
  rw [← PresheafOfModules.map_comp_apply]
  rfl

private theorem commonSource {ι : Type} [Finite ι] (U : ι → X.Opens) (W : Y.Opens)
    (h : ∀ i, W ≤ g ⁻¹ᵁ U i) : W ≤ g ⁻¹ᵁ (⨅ i, U i) := by
  intro w hw
  change g.base w ∈ ((⨅ i, U i : X.Opens) : Set X)
  rw [TopologicalSpace.Opens.coe_iInf]
  exact Set.mem_iInter.mpr fun i => h i hw

private theorem finiteCommonPresentation (W : Y.Opens) (x : (((pb g).obj M)).obj (op W)) :
    ∃ (U : X.Opens) (h : W ≤ g ⁻¹ᵁ U) (s : Finset (unitGenerators g M W))
      (c : s → Y.presheaf.obj (op W)) (m : s → M.obj (op U)),
      ∑ j : s, c j • presheafUnitOn g M U W h (m j) = x := by
  classical
  have hx : x ∈ Submodule.span (Y.presheaf.obj (op W))
      (Set.range (fun j : unitGenerators g M W => j.val)) := by
    rw [Subtype.range_coe, presheafUnitOn_span]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  choose U h m hm using fun j : c.support => j.val.property
  let T : X.Opens := ⨅ j, U j
  have hT : W ≤ g ⁻¹ᵁ T := commonSource g U W h
  refine ⟨T, hT, c.support, (fun j => c j.val),
    (fun j => M.map (homOfLE (iInf_le U j)).op (m j)), ?_⟩
  calc
    _ = ∑ j : c.support, c j.val • j.val.val := by
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      exact ((hm j).trans
        (presheafUnitOn_natural_source g M (U j) T (iInf_le U j) W (h j) hT (m j))).symm
    _ = x := (Finset.sum_coe_sort c.support (fun j => c j • j.val)).trans hc

private theorem presheafAlternating_ext (P : Y.Modules) (q : Nat)
    (a b : CompatiblePresheafAlternating (((pb g).obj M)) P q)
    (h : ∀ (U : X.Opens) (v : Fin q → M.obj (op U)),
      a.1 (op (g ⁻¹ᵁ U)) (fun i => ((pa g).unit.app M).app (op U) (v i)) =
      b.1 (op (g ⁻¹ᵁ U)) (fun i => ((pa g).unit.app M).app (op U) (v i))) :
    a = b := by
  classical
  apply Subtype.ext
  funext W
  have hg : Submodule.span (Y.presheaf.obj W)
      (Set.range (fun x : unitGenerators g M W.unop => x.val)) = ⊤ := by
    simpa only [Subtype.range_coe] using presheafUnitOn_span g M W.unop
  have heq : (a.1 W).toMultilinearMap = (b.1 W).toMultilinearMap := by
    apply MultilinearMap.ext_of_span_eq_top
      (g := fun {_ : Fin q} (x : unitGenerators g M W.unop) => x.val) (fun _ => hg)
    intro v
    choose U hU m hm using fun i => (v i).property
    let T : X.Opens := ⨅ i, U i
    have hT : W.unop ≤ g ⁻¹ᵁ T := commonSource g U W.unop hU
    let t : Fin q → M.obj (op T) := fun i => M.map (homOfLE (iInf_le U i)).op (m i)
    have hv : (fun i => (v i).val) =
        fun i => presheafUnitOn g M T W.unop hT (t i) := by
      funext i
      exact (hm i).trans
        (presheafUnitOn_natural_source g M (U i) T (iInf_le U i) W.unop (hU i) hT (m i))
    change a.1 W (fun i => (v i).val) = b.1 W (fun i => (v i).val)
    rw [hv]
    exact (a.2 (homOfLE hT).op _).symm.trans
      ((congrArg ((P.val.map (homOfLE hT).op)) (h T t)).trans (b.2 (homOfLE hT).op _))
  apply AlternatingMap.ext
  intro v
  exact congrArg (fun t => t v) heq


end ExteriorPullbackGenerators

namespace ExteriorPullbackGenerators
variable {X Y : Scheme.{0}} (g : Y ⟶ X) (M : X.Modules)
private theorem exteriorHom_ext (P : Y.Modules) (q : Nat)
    (a b : sheafExterior ((Scheme.Modules.pullback g).obj M) q ⟶ P)
    (h : ∀ (U : X.Opens) (v : Fin q → M.val.obj (op U)),
      a.val.app (op (g ⁻¹ᵁ U))
        (sheafExteriorSection _ q (op (g ⁻¹ᵁ U)) (fun i =>
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) (v i))) =
      b.val.app (op (g ⁻¹ᵁ U))
        (sheafExteriorSection _ q (op (g ⁻¹ᵁ U)) (fun i =>
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) (v i)))) :
    a = b := by
  have he : sheafExteriorMap ((pbi g).app M).inv q ≫ a =
      sheafExteriorMap ((pbi g).app M).inv q ≫ b := by
    apply (sheafExteriorSheafificationHomEquiv (((pb g).obj M.val)) P q).injective
    apply presheafAlternating_ext g M.val P q
    intro U v
    rw [sheafExteriorSheafificationHomEquiv_apply, sheafExteriorSheafificationHomEquiv_apply]
    change a.val.app _ ((sheafExteriorMap ((pbi g).app M).inv q).val.app _
      (sheafExteriorSection _ q _ _)) =
      b.val.app _ ((sheafExteriorMap ((pbi g).app M).inv q).val.app _
      (sheafExteriorSection _ q _ _))
    rw [sheafExteriorMap_section]
    have hv : (fun j => ((pbi g).app M).inv.val.app (op (g ⁻¹ᵁ U))
        (((sha Y).unit.app ((pb g).obj M.val)).app (op (g ⁻¹ᵁ U))
          (((pa g).unit.app M.val).app (op U) (v j)))) =
        (fun j => ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app
          (op U) (v j)) := by
      funext j
      exact pbi_inv_unit g M U (v j)
    exact (congrArg (fun t => a.val.app (op (g ⁻¹ᵁ U))
      (sheafExteriorSection _ q (op (g ⁻¹ᵁ U)) t)) hv).trans
        ((h U v).trans (congrArg (fun t => b.val.app (op (g ⁻¹ᵁ U))
          (sheafExteriorSection _ q (op (g ⁻¹ᵁ U)) t)) hv).symm)
  have hc := congrArg (fun t => sheafExteriorMap ((pbi g).app M).hom q ≫ t) he
  simp only [← Category.assoc, ← sheafExteriorMap_comp,
    ((pbi g).app M).hom_inv_id] at hc
  erw [sheafExteriorMap_id] at hc
  simpa only [Category.id_comp] using hc

private theorem exteriorPullbackHom_epi (q : Nat) : Epi (sheafExteriorPullbackHom g M q) := by
  constructor
  intro P a b hab
  apply exteriorHom_ext g M P q a b
  intro U v
  have h := congrArg (fun t => t.val.app (op (g ⁻¹ᵁ U))
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafExterior M q)).val.app
      (op U) (sheafExteriorSection M q (op U) v))) hab
  change a.val.app _ ((sheafExteriorPullbackHom g M q).val.app _ _) =
    b.val.app _ ((sheafExteriorPullbackHom g M q).val.app _ _) at h
  rw [sheafExteriorPullbackHom_unit_section] at h
  exact h

end ExteriorPullbackGenerators

namespace ExteriorPullbackExtension
variable {X Y : Scheme.{0}}
local instance (M : X.PresheafOfModules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.obj U) := (M.obj U).isModule
private def power (M : X.PresheafOfModules) (q : Nat) : X.PresheafOfModules :=
  Nat.rec M (fun _ N => pt M N) q
private def word (M : X.PresheafOfModules) : (q : Nat) → (U : X.Opensᵒᵖ) →
    (Fin (q + 1) → M.obj U) → (power M q).obj U :=
  Nat.rec (fun _ v => v 0) (fun _ w U v => v 0 ⊗ₜ[X.presheaf.obj U] w U (fun i => v i.succ))
section Algebra
variable (R : Type) [CommRing R] (M P : ModuleCat R)
private def oneEquiv : (M →ₗ[R] P) ≃ₗ[R] MultilinearMap R (fun _ : Fin 1 => M) P where
  __ := MultilinearMap.ofSubsingleton R M P (0 : Fin 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end Algebra

private def powerEquiv (M : X.PresheafOfModules) (U : X.Opensᵒᵖ)
    (P : ModuleCat (X.presheaf.obj U)) :
    (q : Nat) → ((power M q).obj U →ₗ[X.presheaf.obj U] P) ≃ₗ[X.presheaf.obj U]
      MultilinearMap (X.presheaf.obj U) (fun _ : Fin (q + 1) => M.obj U) P :=
  Nat.rec (oneEquiv _ _ P) (fun q e =>
    (TensorProduct.lift.equiv (RingHom.id (X.presheaf.obj U))
      (M.obj U) ((power M q).obj U) P).symm.trans
      ((LinearEquiv.congrRight e).trans
        (multilinearCurryLeftEquiv (X.presheaf.obj U)
          (fun _ : Fin (q + 1 + 1) => M.obj U) P).symm))

private theorem powerEquiv_apply (M : X.PresheafOfModules) (U : X.Opensᵒᵖ)
    (P : ModuleCat (X.presheaf.obj U)) (q : Nat)
    (f : (power M q).obj U →ₗ[X.presheaf.obj U] P) (v : Fin (q + 1) → M.obj U) :
    powerEquiv M U P q f v = f (word M q U v) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change powerEquiv M U P q _ (fun i => v i.succ) = _
    erw [ih]
    rfl

private theorem power_ext (M : X.PresheafOfModules) (q : Nat) (U : X.Opensᵒᵖ)
    (P : ModuleCat (X.presheaf.obj U)) (f h : (power M q).obj U →ₗ[X.presheaf.obj U] P)
    (he : ∀ v, f (word M q U v) = h (word M q U v)) : f = h := by
  apply (powerEquiv M U P q).injective
  ext v
  simpa only [powerEquiv_apply] using he v

private theorem word_restrict (M : X.PresheafOfModules) (q : Nat)
    {U V : X.Opensᵒᵖ} (k : U ⟶ V) (v : Fin (q + 1) → M.obj U) :
    (power M q).map k (word M q U v) = word M q V (fun i => M.map k (v i)) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change (pt M (power M q)).map k (v 0 ⊗ₜ word M q U _) = _
    erw [PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul, ih]
    rfl

private def CompatibleMulti (M N : X.PresheafOfModules) (q : Nat) :=
  {a : ∀ U : X.Opensᵒᵖ,
    MultilinearMap (X.presheaf.obj U) (fun _ : Fin (q + 1) => M.obj U) (N.obj U) //
    ∀ {U V : X.Opensᵒᵖ} (k : U ⟶ V) (v : Fin (q + 1) → M.obj U),
      N.map k (a U v) = a V (fun i => M.map k (v i))}

private def powerLift (M N : X.PresheafOfModules) (q : Nat) (a : CompatibleMulti M N q) :
    power M q ⟶ N where
  app U := ModuleCat.ofHom ((powerEquiv M U (N.obj U) q).symm (a.1 U))
  naturality {U V} k := by
    apply ModuleCat.hom_ext
    apply power_ext M q U ((ModuleCat.restrictScalars (X.presheaf.map k).hom).obj (N.obj V))
    intro v
    change ((powerEquiv M V (N.obj V) q).symm (a.1 V))
        ((power M q).map k (word M q U v)) =
      N.map k (((powerEquiv M U (N.obj U) q).symm (a.1 U)) (word M q U v))
    rw [word_restrict]
    have hv (T : X.Opensᵒᵖ) (v : Fin (q + 1) → M.obj T) :
        ((powerEquiv M T (N.obj T) q).symm (a.1 T)) (word M q T v) = a.1 T v := by
      rw [← powerEquiv_apply, LinearEquiv.apply_symm_apply]
    rw [hv, hv]
    exact (a.2 k v).symm

private theorem powerLift_word (M N : X.PresheafOfModules) (q : Nat) (a : CompatibleMulti M N q)
    (U : X.Opensᵒᵖ) (v : Fin (q + 1) → M.obj U) :
    (powerLift M N q a).app U (word M q U v) = a.1 U v := by
  change ((powerEquiv M U (N.obj U) q).symm (a.1 U)) (word M q U v) = _
  rw [← powerEquiv_apply, LinearEquiv.apply_symm_apply]

open MonoidalCategory in
private def tensorLeftIso (M : X.PresheafOfModules) {N N' : X.PresheafOfModules} (e : N ≅ N') :
    pt M N ≅ pt M N' := by
  let M' : PresheafOfModulesOfCommRing X.presheaf := M
  let e' : (show PresheafOfModulesOfCommRing X.presheaf from N) ≅ N' := e
  exact Iso.refl M' ⊗ᵢ e'

private def powerPullbackIso (g : Y ⟶ X) (M : X.PresheafOfModules) : (q : Nat) →
    (pb g).obj (power M q) ≅ power ((pb g).obj M) q :=
  Nat.rec (Iso.refl _) (fun q e => by
    have := pbTensorHom_isIso g M (power M q)
    exact asIso (pbTensorHom g M (power M q)) ≪≫ tensorLeftIso ((pb g).obj M) e)

private theorem powerPullbackIso_unit (g : Y ⟶ X) (M : X.PresheafOfModules)
    (q : Nat) (U : X.Opens) (v : Fin (q + 1) → M.obj (op U)) :
    (powerPullbackIso g M q).hom.app (op (g ⁻¹ᵁ U))
      (((pa g).unit.app (power M q)).app (op U) (word M q (op U) v)) =
    word ((pb g).obj M) q (op (g ⁻¹ᵁ U))
      (fun i => ((pa g).unit.app M).app (op U) (v i)) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change (pth (𝟙 ((pb g).obj M)) (powerPullbackIso g M q).hom).app _
      ((pbTensorHom g M (power M q)).app _
        (((pa g).unit.app (pt M (power M q))).app (op U)
          (v 0 ⊗ₜ word M q (op U) (fun i => v i.succ)))) = _
    erw [pbTensorHom_unit g M (power M q) U (v 0)
      (word M q (op U) (fun i => v i.succ))]
    change (show ((pb g).obj M).obj (op (g ⁻¹ᵁ U)) from
      ((pa g).unit.app M).app (op U) (v 0)) ⊗ₜ[Y.presheaf.obj (op (g ⁻¹ᵁ U))]
      (powerPullbackIso g M q).hom.app _
        (((pa g).unit.app (power M q)).app (op U) (word M q (op U) _)) = _
    erw [ih]
    rfl

private def extendMulti (g : Y ⟶ X) (M : X.PresheafOfModules) (N : Y.PresheafOfModules)
    (q : Nat) (a : CompatibleMulti M ((PresheafOfModules.pushforward
      g.toRingCatSheafHom.hom).obj N) q) : CompatibleMulti ((pb g).obj M) N q := by
  let f : power ((pb g).obj M) q ⟶ N := (powerPullbackIso g M q).inv ≫
    ((pa g).homEquiv _ N).symm (powerLift M _ q a)
  refine ⟨fun U => powerEquiv ((pb g).obj M) U (N.obj U) q (f.app U).hom, ?_⟩
  intro U V k v
  rw [powerEquiv_apply, powerEquiv_apply, ← word_restrict]
  exact (PresheafOfModules.naturality_apply f k (word ((pb g).obj M) q U v)).symm

private theorem extendMulti_unit (g : Y ⟶ X) (M : X.PresheafOfModules) (N : Y.PresheafOfModules)
    (q : Nat) (a : CompatibleMulti M ((PresheafOfModules.pushforward
      g.toRingCatSheafHom.hom).obj N) q)
    (U : X.Opens) (v : Fin (q + 1) → M.obj (op U)) :
    (extendMulti g M N q a).1 (op (g ⁻¹ᵁ U))
      (fun i => ((pa g).unit.app M).app (op U) (v i)) = a.1 (op U) v := by
  dsimp only [extendMulti]
  rw [powerEquiv_apply, ← powerPullbackIso_unit]
  change (((pa g).homEquiv _ N).symm (powerLift M _ q a)).app _
    ((powerPullbackIso g M q).inv.app _
      ((powerPullbackIso g M q).hom.app _
        (((pa g).unit.app (power M q)).app (op U) (word M q (op U) v)))) = _
  have hi := congrArg (fun f => f.app (op (g ⁻¹ᵁ U))
    (((pa g).unit.app (power M q)).app (op U) (word M q (op U) v)))
    (powerPullbackIso g M q).hom_inv_id
  change (powerPullbackIso g M q).inv.app _
    ((powerPullbackIso g M q).hom.app _ _) = _ at hi
  erw [hi]
  have hu := ((pa g).homEquiv _ N).apply_symm_apply (powerLift M _ q a)
  exact (congrArg (fun f => f.app (op U) (word M q (op U) v)) hu).trans
    (powerLift_word M _ q a (op U) v)


open ExteriorPullbackGenerators

private theorem extendMulti_restricted_unit (g : Y ⟶ X) (M : X.PresheafOfModules)
    (N : Y.PresheafOfModules) (q : Nat)
    (a : CompatibleMulti M ((PresheafOfModules.pushforward g.toRingCatSheafHom.hom).obj N) q)
    (U : X.Opens) (W : Y.Opens) (h : W ≤ g ⁻¹ᵁ U) (v : Fin (q + 1) → M.obj (op U)) :
    (extendMulti g M N q a).1 (op W) (fun i => presheafUnitOn g M U W h (v i)) =
      N.map (homOfLE h).op (a.1 (op U) v) := by
  rw [← extendMulti_unit g M N q a U v]
  exact ((extendMulti g M N q a).2 (homOfLE h).op _).symm

private theorem existsCommonSpan (g : Y ⟶ X) (M : X.PresheafOfModules)
    {ι : Type} [Finite ι] (W : Y.Opens) (v : ι → ((pb g).obj M).obj (op W)) :
    ∃ (U : X.Opens) (h : W ≤ g ⁻¹ᵁ U), ∀ i,
      v i ∈ Submodule.span (Y.presheaf.obj (op W)) (Set.range (presheafUnitOn g M U W h)) := by
  classical
  choose U h s c m hm using fun i => finiteCommonPresentation g M W (v i)
  let T : X.Opens := ⨅ i, U i
  have hT : W ≤ g ⁻¹ᵁ T := commonSource g U W h
  refine ⟨T, hT, fun i => ?_⟩
  rw [← hm i]
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨M.map (homOfLE (iInf_le U i)).op (m i j),
    (presheafUnitOn_natural_source g M (U i) T (iInf_le U i) W (h i) hT (m i j)).symm⟩

section ScalarExtension
variable (g : Y ⟶ X) (M : X.PresheafOfModules) (U : X.Opens) (W : Y.Opens)
    (h : W ≤ g ⁻¹ᵁ U)
private abbrev scalarHom : (X.presheaf.obj (op U)) →+* (Y.presheaf.obj (op W)) :=
  (Y.presheaf.map (homOfLE h).op).hom.comp (g.app U).hom
private def unitBaseChange :
    letI := (scalarHom g U W h).toAlgebra
    (Y.presheaf.obj (op W)) ⊗[X.presheaf.obj (op U)] M.obj (op U) →ₗ[
      Y.presheaf.obj (op W)] ((pb g).obj M).obj (op W) := by
  letI := (scalarHom g U W h).toAlgebra
  letI : Module (X.presheaf.obj (op U)) (((pb g).obj M).obj (op W)) :=
    Module.compHom _ (scalarHom g U W h)
  letI : IsScalarTower (X.presheaf.obj (op U)) (Y.presheaf.obj (op W))
      (((pb g).obj M).obj (op W)) := ⟨fun r s n => mul_smul _ _ _⟩
  let f : M.obj (op U) →ₗ[X.presheaf.obj (op U)] ((pb g).obj M).obj (op W) :=
    { toFun := presheafUnitOn g M U W h
      map_add' := by
        intro m n
        dsimp only [presheafUnitOn]
        erw [(((pa g).unit.app M).app (op U)).hom.map_add,
          ((((pb g).obj M)).map (homOfLE h).op).hom.map_add]
      map_smul' := by
        intro r m
        dsimp only [presheafUnitOn]
        erw [(((pa g).unit.app M).app (op U)).hom.map_smul]
        change ((pb g).obj M).map (homOfLE h).op
          ((g.app U r) • (show ((pb g).obj M).obj (op (g ⁻¹ᵁ U)) from
            ((pa g).unit.app M).app (op U) m)) = _
        rw [PresheafOfModules.map_smul]
        rfl }
  exact f.liftBaseChange (Y.presheaf.obj (op W))

private theorem unitBaseChange_one (m : M.obj (op U)) :
    letI := (scalarHom g U W h).toAlgebra
    unitBaseChange g M U W h ((1 : Y.presheaf.obj (op W)) ⊗ₜ[X.presheaf.obj (op U)] m) =
      presheafUnitOn g M U W h m := by
  dsimp only [unitBaseChange]
  rw [LinearMap.liftBaseChange_tmul, one_smul]
  rfl

end ScalarExtension

section Alternation
variable (g : Y ⟶ X) (M : X.Modules) (P : Y.Modules) (q : Nat)
  (a : SheafAlternating M ((Scheme.Modules.pushforward g).obj P) (q + 1))
local instance (T : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (T.val.obj U) := (T.val.obj U).isModule

private def sourceMulti : CompatibleMulti M.val ((PresheafOfModules.pushforward
    g.toRingCatSheafHom.hom).obj P.val) q :=
  ⟨fun U => (a.1 U).toMultilinearMap, fun k v => a.2 k v⟩

private def restrictedAlternating (U : X.Opens) (W : Y.Opens) (h : W ≤ g ⁻¹ᵁ U) :
    letI := Module.compHom (P.val.obj (op W)) (scalarHom g U W h)
    AlternatingMap (X.presheaf.obj (op U)) (M.val.obj (op U)) (P.val.obj (op W)) (Fin (q + 1)) := by
  letI := Module.compHom (P.val.obj (op W)) (scalarHom g U W h)
  exact
    { toFun := fun v => P.val.map (homOfLE h).op (a.1 (op U) v)
      map_update_add' := by
        intro _ v i x y
        rw [(a.1 (op U)).map_update_add]
        exact (P.val.map (homOfLE h).op).hom.map_add _ _
      map_update_smul' := by
        intro _ v i r m
        rw [(a.1 (op U)).map_update_smul]
        change P.val.map (homOfLE h).op
          ((g.app U r) • (show P.val.obj (op (g ⁻¹ᵁ U)) from
            a.1 (op U) (Function.update v i m))) = _
        rw [PresheafOfModules.map_smul]
        rfl
      map_eq_zero_of_eq' := by
        intro v i j he hij
        rw [(a.1 (op U)).map_eq_zero_of_eq v he hij]
        exact (P.val.map (homOfLE h).op).hom.map_zero }

private def baseAlternating (U : X.Opens) (W : Y.Opens) (h : W ≤ g ⁻¹ᵁ U) :
    letI := (scalarHom g U W h).toAlgebra
    AlternatingMap (Y.presheaf.obj (op W))
      ((Y.presheaf.obj (op W)) ⊗[X.presheaf.obj (op U)] M.val.obj (op U))
      (P.val.obj (op W)) (Fin (q + 1)) := by
  letI := (scalarHom g U W h).toAlgebra
  letI : Module (X.presheaf.obj (op U)) (P.val.obj (op W)) :=
    Module.compHom _ (scalarHom g U W h)
  letI : IsScalarTower (X.presheaf.obj (op U)) (Y.presheaf.obj (op W))
      (P.val.obj (op W)) := ⟨fun r s n => mul_smul _ _ _⟩
  exact (((exteriorPower.alternatingMapLinearEquiv
      (restrictedAlternating g M P q a U W h)).liftBaseChange (Y.presheaf.obj (op W))).comp
      (Projective.ExteriorBaseChange.toTensor (X.presheaf.obj (op U))
        (Y.presheaf.obj (op W)) (M.val.obj (op U)) (q + 1))).compAlternatingMap
    (exteriorPower.ιMulti (Y.presheaf.obj (op W)) (q + 1))

private theorem baseAlternating_one (U : X.Opens) (W : Y.Opens) (h : W ≤ g ⁻¹ᵁ U)
    (v : Fin (q + 1) → M.val.obj (op U)) :
    letI := (scalarHom g U W h).toAlgebra
    baseAlternating g M P q a U W h
        (fun i => (1 : Y.presheaf.obj (op W)) ⊗ₜ[X.presheaf.obj (op U)] v i) =
      P.val.map (homOfLE h).op (a.1 (op U) v) := by
  let := (scalarHom g U W h).toAlgebra
  let : Module (X.presheaf.obj (op U)) (P.val.obj (op W)) :=
    Module.compHom _ (scalarHom g U W h)
  let : IsScalarTower (X.presheaf.obj (op U)) (Y.presheaf.obj (op W))
      (P.val.obj (op W)) := ⟨fun r s n => mul_smul _ _ _⟩
  dsimp only [baseAlternating, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply]
  rw [Projective.ExteriorBaseChange.toTensor_ιMulti_one,
    LinearMap.liftBaseChange_tmul, one_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private theorem extendMulti_base (U : X.Opens) (W : Y.Opens) (h : W ≤ g ⁻¹ᵁ U) :
    letI := (scalarHom g U W h).toAlgebra
    ((extendMulti g M.val P.val q (sourceMulti g M P q a)).1 (op W)).compLinearMap
      (fun _ => unitBaseChange g M.val U W h) =
      (baseAlternating g M P q a U W h).toMultilinearMap := by
  let := (scalarHom g U W h).toAlgebra
  have hs : Submodule.span (Y.presheaf.obj (op W))
      (Set.range (fun m : M.val.obj (op U) =>
        (1 : Y.presheaf.obj (op W)) ⊗ₜ[X.presheaf.obj (op U)] m)) = ⊤ := by
    apply top_unique
    intro x hx
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul s m =>
      have hc := Submodule.smul_mem (Submodule.span (Y.presheaf.obj (op W))
        (Set.range (fun m : M.val.obj (op U) =>
          (1 : Y.presheaf.obj (op W)) ⊗ₜ[X.presheaf.obj (op U)] m))) s
          (Submodule.subset_span ⟨m, rfl⟩)
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using hc
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  apply MultilinearMap.ext_of_span_eq_top
    (g := fun {_ : Fin (q + 1)} (m : M.val.obj (op U)) =>
      (1 : Y.presheaf.obj (op W)) ⊗ₜ[X.presheaf.obj (op U)] m) (fun _ => hs)
  intro v
  simp only [MultilinearMap.compLinearMap_apply, unitBaseChange_one]
  exact (extendMulti_restricted_unit g M.val P.val q (sourceMulti g M P q a) U W h v).trans
    (baseAlternating_one g M P q a U W h v).symm

private theorem extendMulti_alternating (W : Y.Opens) :
    ∀ (v : Fin (q + 1) → ((pb g).obj M.val).obj (op W)) (i j : Fin (q + 1)),
      v i = v j → i ≠ j →
      (extendMulti g M.val P.val q (sourceMulti g M P q a)).1 (op W) v = 0 := by
  intro v i j hv hij
  obtain ⟨U, h, hs⟩ := existsCommonSpan g M.val W v
  let := (scalarHom g U W h).toAlgebra
  have hr (k : Fin (q + 1)) : v k ∈ LinearMap.range (unitBaseChange g M.val U W h) := by
    apply (Submodule.span_le.mpr ?_) (hs k)
    rintro _ ⟨m, rfl⟩
    exact ⟨(1 : Y.presheaf.obj (op W)) ⊗ₜ[X.presheaf.obj (op U)] m,
      unitBaseChange_one g M.val U W h m⟩
  choose t ht using hr
  let t' := Function.update t i (t j)
  have he : (fun k => unitBaseChange g M.val U W h (t' k)) = v := by
    funext k
    by_cases hk : k = i
    · subst k; simp only [t', Function.update_self]; exact (ht j).trans hv.symm
    · simp only [t', Function.update_of_ne hk]; exact ht k
  have heq := congrArg (fun b => b t') (extendMulti_base g M P q a U W h)
  change (extendMulti g M.val P.val q (sourceMulti g M P q a)).1 (op W)
    (fun k => unitBaseChange g M.val U W h (t' k)) =
      baseAlternating g M P q a U W h t' at heq
  rw [he] at heq
  exact heq.trans ((baseAlternating g M P q a U W h).map_eq_zero_of_eq t'
    (by simp [t', hij.symm]) hij)
end Alternation

private def extendAlternating (g : Y ⟶ X) (M : X.Modules) (P : Y.Modules) (q : Nat)
    (a : SheafAlternating M ((Scheme.Modules.pushforward g).obj P) (q + 1)) :
    CompatiblePresheafAlternating ((pb g).obj M.val) P (q + 1) :=
  ⟨fun W => { toMultilinearMap := (extendMulti g M.val P.val q (sourceMulti g M P q a)).1 W
              map_eq_zero_of_eq' := extendMulti_alternating g M P q a W.unop },
    (extendMulti g M.val P.val q (sourceMulti g M P q a)).2⟩

private theorem extendAlternating_unit (g : Y ⟶ X) (M : X.Modules) (P : Y.Modules) (q : Nat)
    (a : SheafAlternating M ((Scheme.Modules.pushforward g).obj P) (q + 1))
    (U : X.Opens) (v : Fin (q + 1) → M.val.obj (op U)) :
    (extendAlternating g M P q a).1 (op (g ⁻¹ᵁ U))
      (fun i => ((pa g).unit.app M.val).app (op U) (v i)) = a.1 (op U) v :=
  extendMulti_unit g M.val P.val q (sourceMulti g M P q a) U v

private def inverse (g : Y ⟶ X) (M : X.Modules) (q : Nat) :
    sheafExterior ((Scheme.Modules.pullback g).obj M) (q + 1) ⟶
      (Scheme.Modules.pullback g).obj (sheafExterior M (q + 1)) :=
  sheafExteriorMap ((pbi g).app M).hom (q + 1) ≫
    (sheafExteriorSheafificationHomEquiv ((pb g).obj M.val) _ (q + 1)).symm
      (extendAlternating g M _ q (sheafExteriorAlternatingEquiv M _ (q + 1)
        ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafExterior M (q + 1)))))

private theorem inverse_unit (g : Y ⟶ X) (M : X.Modules) (q : Nat)
    (U : X.Opens) (v : Fin (q + 1) → M.val.obj (op U)) :
    (inverse g M q).val.app (op (g ⁻¹ᵁ U))
      (sheafExteriorSection ((Scheme.Modules.pullback g).obj M) (q + 1) (op (g ⁻¹ᵁ U))
        (fun i => ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app
          (op U) (v i))) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafExterior M (q + 1))).val.app
        (op U) (sheafExteriorSection M (q + 1) (op U) v) := by
  change ((sheafExteriorSheafificationHomEquiv ((pb g).obj M.val) _ (q + 1)).symm _).val.app
    (op (g ⁻¹ᵁ U)) ((sheafExteriorMap ((pbi g).app M).hom (q + 1)).val.app _
      (sheafExteriorSection _ (q + 1) _ _)) = _
  rw [sheafExteriorMap_section]
  have hv : (fun i => ((pbi g).app M).hom.val.app (op (g ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) (v i))) =
      (fun i => ((sha Y).unit.app ((pb g).obj M.val)).app (op (g ⁻¹ᵁ U))
        (((pa g).unit.app M.val).app (op U) (v i))) := by
    funext i
    exact pbi_unit g M U (v i)
  rw [hv]
  erw [sheafExteriorSheafificationHomEquiv_symm_apply, extendAlternating_unit,
    sheafExteriorAlternatingEquiv_apply]

private theorem hom_inverse (g : Y ⟶ X) (M : X.Modules) (q : Nat) :
    sheafExteriorPullbackHom g M (q + 1) ≫ inverse g M q = 𝟙 _ := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  apply sheafExterior_hom_ext
  intro U v
  change (inverse g M q).val.app _ ((sheafExteriorPullbackHom g M (q + 1)).val.app _
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafExterior M (q + 1))).val.app U
      (sheafExteriorSection M (q + 1) U v))) = _
  erw [sheafExteriorPullbackHom_unit_section g M (q + 1) U.unop v,
    inverse_unit g M q U.unop v]
  rfl

private theorem inverse_hom (g : Y ⟶ X) (M : X.Modules) (q : Nat) :
    inverse g M q ≫ sheafExteriorPullbackHom g M (q + 1) = 𝟙 _ := by
  have := exteriorPullbackHom_epi g M (q + 1)
  apply (cancel_epi (sheafExteriorPullbackHom g M (q + 1))).1
  rw [← Category.assoc, hom_inverse, Category.id_comp, Category.comp_id]
end ExteriorPullbackExtension

section ExteriorPullbackComparisons
variable {X Y : Scheme.{0}}
instance sheafExteriorPullbackHom_isIso (g : Y ⟶ X) (M : X.Modules) (q : Nat) :
    IsIso (sheafExteriorPullbackHom g M q) := by
  cases q with
  | zero => infer_instance
  | succ q =>
    exact ⟨⟨ExteriorPullbackExtension.inverse g M q,
      ExteriorPullbackExtension.hom_inverse g M q, ExteriorPullbackExtension.inverse_hom g M q⟩⟩

def sheafExteriorPullbackIso (g : Y ⟶ X) (M : X.Modules) (q : Nat) :
    (Scheme.Modules.pullback g).obj (sheafExterior M q) ≅
      sheafExterior ((Scheme.Modules.pullback g).obj M) q :=
  asIso (sheafExteriorPullbackHom g M q)

theorem sheafExteriorPullbackIso_hom_unit_section (g : Y ⟶ X) (M : X.Modules) (q : Nat)
    (U : X.Opens) (v : Fin q → M.val.obj (op U)) :
    (sheafExteriorPullbackIso g M q).hom.val.app (op (g ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafExterior M q)).val.app
        (op U) (sheafExteriorSection M q (op U) v)) =
      sheafExteriorSection ((Scheme.Modules.pullback g).obj M) q (op (g ⁻¹ᵁ U))
        (fun i => ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app
          (op U) (v i)) :=
  sheafExteriorPullbackHom_unit_section g M q U v

theorem sheafExteriorPullbackIso_inv_unit_section (g : Y ⟶ X) (M : X.Modules) (q : Nat)
    (U : X.Opens) (v : Fin q → M.val.obj (op U)) :
    (sheafExteriorPullbackIso g M q).inv.val.app (op (g ⁻¹ᵁ U))
      (sheafExteriorSection ((Scheme.Modules.pullback g).obj M) q (op (g ⁻¹ᵁ U))
        (fun i => ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app
          (op U) (v i))) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafExterior M q)).val.app
        (op U) (sheafExteriorSection M q (op U) v) := by
  rw [← sheafExteriorPullbackIso_hom_unit_section]
  exact congrArg (fun f => f.val.app (op (g ⁻¹ᵁ U))
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafExterior M q)).val.app
      (op U) (sheafExteriorSection M q (op U) v))) (sheafExteriorPullbackIso g M q).hom_inv_id

theorem sheafExteriorPullbackIso_inv_natural (g : Y ⟶ X) {M N : X.Modules}
    (a : M ⟶ N) (q : Nat) :
    sheafExteriorMap ((Scheme.Modules.pullback g).map a) q ≫
        (sheafExteriorPullbackIso g N q).inv =
      (sheafExteriorPullbackIso g M q).inv ≫
        (Scheme.Modules.pullback g).map (sheafExteriorMap a q) := by
  apply (cancel_epi (sheafExteriorPullbackIso g M q).hom).1
  have h := congrArg (fun k => k ≫ (sheafExteriorPullbackIso g N q).inv)
    (sheafExteriorPullbackHom_natural g a q)
  change (Scheme.Modules.pullback g).map (sheafExteriorMap a q) ≫
      (sheafExteriorPullbackIso g N q).hom ≫ (sheafExteriorPullbackIso g N q).inv =
    ((sheafExteriorPullbackIso g M q).hom ≫
      sheafExteriorMap ((Scheme.Modules.pullback g).map a) q) ≫
        (sheafExteriorPullbackIso g N q).inv at h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h.symm

theorem sheafExteriorPullbackIso_inv_id (M : X.Modules) (q : Nat) :
    sheafExteriorMap ((Scheme.Modules.pullbackId X).hom.app M) q ≫
      (Scheme.Modules.pullbackId X).inv.app (sheafExterior M q) =
        (sheafExteriorPullbackIso (𝟙 X) M q).inv := by
  apply (cancel_epi (sheafExteriorPullbackIso (𝟙 X) M q).hom).1
  rw [← Category.assoc, show (sheafExteriorPullbackIso (𝟙 X) M q).hom ≫
      sheafExteriorMap ((Scheme.Modules.pullbackId X).hom.app M) q = _
      from sheafExteriorPullbackHom_id M q]
  simp

private def exteriorSheafMapIso {M N : X.Modules} (e : M ≅ N) (q : Nat) :
    sheafExterior M q ≅ sheafExterior N q where
  hom := sheafExteriorMap e.hom q
  inv := sheafExteriorMap e.inv q
  hom_inv_id := by rw [← sheafExteriorMap_comp, e.hom_inv_id, sheafExteriorMap_id]
  inv_hom_id := by rw [← sheafExteriorMap_comp, e.inv_hom_id, sheafExteriorMap_id]

theorem sheafExteriorPullbackIso_inv_comp {Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X)
    (M : X.Modules) (q : Nat) :
    (sheafExteriorPullbackIso f ((Scheme.Modules.pullback g).obj M) q).inv ≫
      (Scheme.Modules.pullback f).map (sheafExteriorPullbackIso g M q).inv ≫
        (Scheme.Modules.pullbackComp f g).hom.app (sheafExterior M q) =
    sheafExteriorMap ((Scheme.Modules.pullbackComp f g).hom.app M) q ≫
      (sheafExteriorPullbackIso (f ≫ g) M q).inv := by
  let a := sheafExteriorPullbackIso g M q
  let b := sheafExteriorPullbackIso f ((Scheme.Modules.pullback g).obj M) q
  let c := sheafExteriorPullbackIso (f ≫ g) M q
  let t := exteriorSheafMapIso ((Scheme.Modules.pullbackComp f g).app M) q
  have h : (Scheme.Modules.pullback f).map a.hom ≫ b.hom =
      (Scheme.Modules.pullbackComp f g).hom.app (sheafExterior M q) ≫ c.hom ≫ t.inv :=
    sheafExteriorPullbackHom_comp f g M q
  have hi := congrArg (fun k => b.inv ≫ (Scheme.Modules.pullback f).map a.inv ≫ k ≫
    t.hom ≫ c.inv) h
  have hm : (Scheme.Modules.pullback f).map a.inv ≫
      (Scheme.Modules.pullback f).map a.hom = 𝟙 _ := by
    rw [← Functor.map_comp, a.inv_hom_id]
    exact (Scheme.Modules.pullback f).map_id _
  have hma (k : (Scheme.Modules.pullback f).obj
      (sheafExterior ((Scheme.Modules.pullback g).obj M) q) ⟶
      (Scheme.Modules.pullback (f ≫ g)).obj (sheafExterior M q)) :
      (Scheme.Modules.pullback f).map a.inv ≫ (Scheme.Modules.pullback f).map a.hom ≫ k = k := by
    rw [← Category.assoc, hm, Category.id_comp]
  simp only [Category.assoc, t.inv_hom_id_assoc, c.hom_inv_id, Category.comp_id, hma,
    b.inv_hom_id_assoc] at hi
  exact hi.symm

theorem sheafExteriorPullbackIso_inv_zero (g : Y ⟶ X) (M : X.Modules) :
    (sheafExteriorPullbackIso g M 0).inv ≫
      (Scheme.Modules.pullback g).map (sheafExteriorZeroIso M).hom ≫
        (sheafUnitPullbackIso g).hom =
      (sheafExteriorZeroIso ((Scheme.Modules.pullback g).obj M)).hom := by
  apply (cancel_epi (sheafExteriorPullbackIso g M 0).hom).1
  rw [← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  exact (sheafExteriorPullbackHom_zero g M).symm

theorem sheafExteriorPullbackIso_inv_one (g : Y ⟶ X) (M : X.Modules) :
    (sheafExteriorPullbackIso g M 1).inv ≫
      (Scheme.Modules.pullback g).map (sheafExteriorOneIso M).hom =
      (sheafExteriorOneIso ((Scheme.Modules.pullback g).obj M)).hom := by
  apply (cancel_epi (sheafExteriorPullbackIso g M 1).hom).1
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  exact (sheafExteriorPullbackHom_one g M).symm

theorem sheafExteriorPullbackIso_inv_restrict (g : Y ⟶ X) [IsOpenImmersion g]
    (M : X.Modules) (q : Nat) :
    sheafExteriorMap ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app M) q ≫
      (sheafExteriorPullbackIso g M q).inv ≫
        (Scheme.Modules.restrictFunctorIsoPullback g).inv.app (sheafExterior M q) =
      (sheafExteriorRestrictIso g M q).inv := by
  let t := exteriorSheafMapIso ((Scheme.Modules.restrictFunctorIsoPullback g).app M) q
  apply (cancel_epi (sheafExteriorRestrictIso g M q).hom).1
  rw [sheafExteriorRestrictIso_hom_pullback]
  change (Scheme.Modules.restrictFunctorIsoPullback g).hom.app (sheafExterior M q) ≫
    (sheafExteriorPullbackIso g M q).hom ≫ t.inv ≫
      t.hom ≫ (sheafExteriorPullbackIso g M q).inv ≫
        (Scheme.Modules.restrictFunctorIsoPullback g).inv.app (sheafExterior M q) = _
  simp only [Category.assoc, t.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_app]
  simpa only [Category.assoc, Iso.hom_inv_id] using
    congrArg (fun k => k ≫ (sheafExteriorRestrictIso g M q).inv)
      (sheafExteriorRestrictIso_hom_pullback g M q)
end ExteriorPullbackComparisons
end Projective.GeometricCohomology
