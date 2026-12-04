import PoleReduction.DifferentialForms.SheafFormsPullback.Core
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Sites.Monoidal
import Mathlib.CategoryTheory.Monoidal.Closed.Types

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
end Projective.GeometricCohomology
