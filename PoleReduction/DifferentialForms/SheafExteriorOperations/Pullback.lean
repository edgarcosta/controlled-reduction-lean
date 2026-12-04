import PoleReduction.DifferentialForms.SheafFormsPullback.Core
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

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

end Projective.GeometricCohomology
