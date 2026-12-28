import PoleReduction.DifferentialForms.SheafExteriorOperations.Pullback
import Lean.Util.CollectAxioms

open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology

set_option backward.isDefEq.respectTransparency false

noncomputable section ArbitrarySheaves

variable {X Y Z : Scheme.{0}} (g : Y ⟶ X) (f : Z ⟶ Y) (M N : X.Modules)
  (q : Nat) (U : X.Opens) (m : M.val.obj (op U)) (n : N.val.obj (op U))
  (v : Fin q → M.val.obj (op U))

example {P Q : Y.Modules} (a : M ⟶ (Scheme.Modules.pushforward g).obj P)
    (b : N ⟶ (Scheme.Modules.pushforward g).obj Q) :
    (sheafTensorPushforward g a b).val.app (op U) (sheafTensorSection M N (op U) m n) =
      sheafTensorSection P Q (op (g ⁻¹ᵁ U)) (a.val.app (op U) m) (b.val.app (op U) n) :=
  sheafTensorPushforward_section g a b (op U) m n

example {P : Y.Modules} (a : M ⟶ (Scheme.Modules.pushforward g).obj P) :
    (sheafExteriorPushforward g a q).val.app (op U) (sheafExteriorSection M q (op U) v) =
      sheafExteriorSection P q (op (g ⁻¹ᵁ U)) (fun i => a.val.app (op U) (v i)) :=
  sheafExteriorPushforward_section g a q (op U) v

example : (Scheme.Modules.pullback g).obj (sheafTensor M N) ⟶
    sheafTensor ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N) :=
  sheafTensorPullbackHom g M N

example : (Scheme.Modules.pullback g).obj (sheafExterior M q) ⟶
    sheafExterior ((Scheme.Modules.pullback g).obj M) q :=
  sheafExteriorPullbackHom g M q

example :
    (sheafTensorPullbackHom g M N).val.app (op (g ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafTensor M N)).val.app (op
          U) (sheafTensorSection M N (op U) m n)) =
      sheafTensorSection ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N)
        (op (g ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) m)
          (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op U) n) :=
  sheafTensorPullbackHom_unit_section g M N U m n

example :
    (sheafExteriorPullbackHom g M q).val.app (op (g ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafExterior M q)).val.app
          (op U) (sheafExteriorSection M q (op U) v)) =
      sheafExteriorSection ((Scheme.Modules.pullback g).obj M) q (op (g ⁻¹ᵁ U))
        (fun i => ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) (v
          i)) :=
  sheafExteriorPullbackHom_unit_section g M q U v

local instance (P : Y.Modules) (V : Y.Opensᵒᵖ) :
    Module (Y.presheaf.obj V) (P.val.obj V) := (P.val.obj V).isModule

example (b : Y.presheaf.obj (op (g ⁻¹ᵁ U))) :
    (sheafTensorPullbackHom g M N).val.app (op (g ⁻¹ᵁ U))
        (b • (show ((Scheme.Modules.pullback g).obj (sheafTensor M N)).val.obj (op (g ⁻¹ᵁ U)) from
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafTensor M N)).val.app
            (op U) (sheafTensorSection M N (op U) m n))) =
      b • sheafTensorSection ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj
        N) (op (g ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) m)
          (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op U) n) := by
  erw [((sheafTensorPullbackHom g M N).val.app (op (g ⁻¹ᵁ U))).hom.map_smul,
    sheafTensorPullbackHom_unit_section]

example (b : Y.presheaf.obj (op (g ⁻¹ᵁ U))) :
    (sheafExteriorPullbackHom g M q).val.app (op (g ⁻¹ᵁ U))
        (b • (show ((Scheme.Modules.pullback g).obj (sheafExterior M q)).val.obj (op (g ⁻¹ᵁ U)) from
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafExterior M q)).val.app
            (op U) (sheafExteriorSection M q (op U) v))) =
      b • sheafExteriorSection ((Scheme.Modules.pullback g).obj M) q (op (g ⁻¹ᵁ U))
        (fun i => ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) (v
          i)) := by
  erw [((sheafExteriorPullbackHom g M q).val.app (op (g ⁻¹ᵁ U))).hom.map_smul,
    sheafExteriorPullbackHom_unit_section]

example {M' N' : X.Modules} (a : M ⟶ M') (b : N ⟶ N') :
    (Scheme.Modules.pullback g).map (sheafTensorMap a b) ≫ sheafTensorPullbackHom g M' N' =
      sheafTensorPullbackHom g M N ≫ sheafTensorMap ((Scheme.Modules.pullback g).map a)
        ((Scheme.Modules.pullback g).map b) :=
  sheafTensorPullbackHom_natural g a b

example {M' : X.Modules} (a : M ⟶ M') :
    (Scheme.Modules.pullback g).map (sheafExteriorMap a q) ≫ sheafExteriorPullbackHom g M' q =
      sheafExteriorPullbackHom g M q ≫ sheafExteriorMap ((Scheme.Modules.pullback g).map a) q :=
  sheafExteriorPullbackHom_natural g a q

example : sheafTensorPullbackHom (𝟙 X) M N ≫
    sheafTensorMap ((Scheme.Modules.pullbackId X).hom.app M)
      ((Scheme.Modules.pullbackId X).hom.app N) =
    (Scheme.Modules.pullbackId X).hom.app (sheafTensor M N) := sheafTensorPullbackHom_id M N

example : sheafExteriorPullbackHom (𝟙 X) M q ≫
    sheafExteriorMap ((Scheme.Modules.pullbackId X).hom.app M) q =
    (Scheme.Modules.pullbackId X).hom.app (sheafExterior M q) := sheafExteriorPullbackHom_id M q

example : (Scheme.Modules.pullback f).map (sheafTensorPullbackHom g M N) ≫
      sheafTensorPullbackHom f ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback
        g).obj N) =
    (Scheme.Modules.pullbackComp f g).hom.app (sheafTensor M N) ≫
      sheafTensorPullbackHom (f ≫ g) M N ≫
        sheafTensorMap ((Scheme.Modules.pullbackComp f g).inv.app M)
          ((Scheme.Modules.pullbackComp f g).inv.app N) := sheafTensorPullbackHom_comp f g M N

example : (Scheme.Modules.pullback f).map (sheafExteriorPullbackHom g M q) ≫
      sheafExteriorPullbackHom f ((Scheme.Modules.pullback g).obj M) q =
    (Scheme.Modules.pullbackComp f g).hom.app (sheafExterior M q) ≫
      sheafExteriorPullbackHom (f ≫ g) M q ≫
        sheafExteriorMap ((Scheme.Modules.pullbackComp f g).inv.app M) q :=
  sheafExteriorPullbackHom_comp f g M q

example : sheafExteriorPullbackHom g M 0 ≫ (sheafExteriorZeroIso _).hom =
    (Scheme.Modules.pullback g).map (sheafExteriorZeroIso M).hom ≫ (sheafUnitPullbackIso g).hom :=
  sheafExteriorPullbackHom_zero g M

example : sheafExteriorPullbackHom g M 1 ≫ (sheafExteriorOneIso _).hom =
    (Scheme.Modules.pullback g).map (sheafExteriorOneIso M).hom := sheafExteriorPullbackHom_one g M

example : (asIso (sheafExteriorPullbackHom g M 0)).hom ≫
      (asIso (sheafExteriorPullbackHom g M 0)).inv = 𝟙 _ := Iso.hom_inv_id _
example : (asIso (sheafExteriorPullbackHom g M 0)).inv ≫
      (asIso (sheafExteriorPullbackHom g M 0)).hom = 𝟙 _ := Iso.inv_hom_id _
example : (asIso (sheafExteriorPullbackHom g M 1)).hom ≫
      (asIso (sheafExteriorPullbackHom g M 1)).inv = 𝟙 _ := Iso.hom_inv_id _
example : (asIso (sheafExteriorPullbackHom g M 1)).inv ≫
      (asIso (sheafExteriorPullbackHom g M 1)).hom = 𝟙 _ := Iso.inv_hom_id _

example : IsIso (SheafOfModules.pullbackObjUnitToUnit.{0} g.toRingCatSheafHom) := inferInstance

example : (Scheme.Modules.pullback g).obj (SheafOfModules.unit X.ringCatSheaf) ≅
    SheafOfModules.unit Y.ringCatSheaf :=
  sheafUnitPullbackIso g

example (a : X.presheaf.obj (op U)) :
    (sheafUnitPullbackIso g).hom.val.app (op (g ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (SheafOfModules.unit
        X.ringCatSheaf)).val.app (op U) a) = g.app U a :=
  sheafUnitPullbackIso_hom_unit_section g U a

example (a : X.presheaf.obj (op U)) :
    (sheafUnitPullbackIso g).inv.val.app (op (g ⁻¹ᵁ U)) (g.app U a) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (SheafOfModules.unit
        X.ringCatSheaf)).val.app (op U) a :=
  sheafUnitPullbackIso_inv_unit_section g U a

example : (sheafUnitPullbackIso g).hom ≫ (sheafUnitPullbackIso g).inv = 𝟙 _ := Iso.hom_inv_id _
example : (sheafUnitPullbackIso g).inv ≫ (sheafUnitPullbackIso g).hom = 𝟙 _ := Iso.inv_hom_id _

example : (sheafUnitPullbackIso (𝟙 X)).hom =
    (Scheme.Modules.pullbackId X).hom.app (SheafOfModules.unit X.ringCatSheaf) :=
  sheafUnitPullbackIso_id

example : (sheafUnitPullbackIso (f ≫ g)).hom =
    (Scheme.Modules.pullbackComp f g).inv.app (SheafOfModules.unit X.ringCatSheaf) ≫
      (Scheme.Modules.pullback f).map (sheafUnitPullbackIso g).hom ≫
        (sheafUnitPullbackIso f).hom := sheafUnitPullbackIso_comp f g

example (j : Y ⟶ X) [IsOpenImmersion j] :
    (sheafTensor M N).restrict j ≅ sheafTensor (M.restrict j) (N.restrict j) :=
  sheafTensorRestrictIso j M N

example (j : Y ⟶ X) [IsOpenImmersion j] :
    (sheafExterior M q).restrict j ≅ sheafExterior (M.restrict j) q :=
  sheafExteriorRestrictIso j M q

end ArbitrarySheaves

section OpenRestrictions
variable {X Y : Scheme.{0}}

example (g : Y ⟶ X) [IsOpenImmersion g] (M N : X.Modules) :
    (sheafTensorRestrictIso g M N).hom =
      (Scheme.Modules.restrictFunctorIsoPullback g).hom.app (sheafTensor M N) ≫
        sheafTensorPullbackHom g M N ≫
          sheafTensorMap ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app M)
            ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app N) := by
  apply sheafTensorRestrictIso_hom_pullback

example (g : Y ⟶ X) [IsOpenImmersion g]
    (M : X.Modules) (q : Nat) :
    (sheafExteriorRestrictIso g M q).hom =
      (Scheme.Modules.restrictFunctorIsoPullback g).hom.app (sheafExterior M q) ≫
        sheafExteriorPullbackHom g M q ≫
          sheafExteriorMap ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app M) q := by
  apply sheafExteriorRestrictIso_hom_pullback

example (g : Y ⟶ X) [IsOpenImmersion g]
    (M N : X.Modules) (U : Y.Opens)
    (m : M.val.obj (op (g ''ᵁ U))) (n : N.val.obj (op (g ''ᵁ U))) :
    (sheafTensorRestrictIso g M N).hom.val.app (op U)
      (((sheafTensor M N).restrictAppIso g U).inv
        (sheafTensorSection M N (op (g ''ᵁ U)) m n)) =
      sheafTensorSection (M.restrict g) (N.restrict g) (op U)
        ((M.restrictAppIso g U).inv m) ((N.restrictAppIso g U).inv n) := by
  apply sheafTensorRestrictIso_hom_section

example (g : Y ⟶ X) [IsOpenImmersion g]
    (M N : X.Modules) (U : Y.Opens)
    (m : (M.restrict g).val.obj (op U)) (n : (N.restrict g).val.obj (op U)) :
    ((sheafTensor M N).restrictAppIso g U).hom
      ((sheafTensorRestrictIso g M N).inv.val.app (op U)
        (sheafTensorSection (M.restrict g) (N.restrict g) (op U) m n)) =
      sheafTensorSection M N (op (g ''ᵁ U))
        ((M.restrictAppIso g U).hom m) ((N.restrictAppIso g U).hom n) := by
  apply sheafTensorRestrictIso_inv_section

example (g : Y ⟶ X) [IsOpenImmersion g]
    (M : X.Modules) (q : Nat) (U : Y.Opens) (v : Fin q → M.val.obj (op (g ''ᵁ U))) :
    (sheafExteriorRestrictIso g M q).hom.val.app (op U)
      (((sheafExterior M q).restrictAppIso g U).inv
        (sheafExteriorSection M q (op (g ''ᵁ U)) v)) =
      sheafExteriorSection (M.restrict g) q (op U)
        (fun i => (M.restrictAppIso g U).inv (v i)) := by
  apply sheafExteriorRestrictIso_hom_section

example (g : Y ⟶ X) [IsOpenImmersion g]
    (M : X.Modules) (q : Nat) (U : Y.Opens)
    (v : Fin q → (M.restrict g).val.obj (op U)) :
    ((sheafExterior M q).restrictAppIso g U).hom
      ((sheafExteriorRestrictIso g M q).inv.val.app (op U)
        (sheafExteriorSection (M.restrict g) q (op U) v)) =
      sheafExteriorSection M q (op (g ''ᵁ U))
        (fun i => (M.restrictAppIso g U).hom (v i)) := by
  apply sheafExteriorRestrictIso_inv_section

example (g : Y ⟶ X) [IsOpenImmersion g]
    {M M' N N' : X.Modules} (a : M ⟶ M') (b : N ⟶ N') :
    sheafTensorMap ((Scheme.Modules.restrictFunctor g).map a)
        ((Scheme.Modules.restrictFunctor g).map b) ≫ (sheafTensorRestrictIso g M' N').inv =
      (sheafTensorRestrictIso g M N).inv ≫
        (Scheme.Modules.restrictFunctor g).map (sheafTensorMap a b) := by
  apply sheafTensorRestrictIso_inv_natural

example (g : Y ⟶ X) [IsOpenImmersion g]
    {M N : X.Modules} (a : M ⟶ N) (q : Nat) :
    sheafExteriorMap ((Scheme.Modules.restrictFunctor g).map a) q ≫
        (sheafExteriorRestrictIso g N q).inv =
      (sheafExteriorRestrictIso g M q).inv ≫
        (Scheme.Modules.restrictFunctor g).map (sheafExteriorMap a q) := by
  apply sheafExteriorRestrictIso_inv_natural

example (g : Y ⟶ X) [IsOpenImmersion g]
    {M M' N N' : X.Modules} (a : M ⟶ M') (b : N ⟶ N') :
    (Scheme.Modules.restrictFunctor g).map (sheafTensorMap a b) ≫
        (sheafTensorRestrictIso g M' N').hom =
      (sheafTensorRestrictIso g M N).hom ≫
        sheafTensorMap ((Scheme.Modules.restrictFunctor g).map a)
          ((Scheme.Modules.restrictFunctor g).map b) := by
  apply sheafTensorRestrictIso_natural

example (g : Y ⟶ X) [IsOpenImmersion g]
    {M N : X.Modules} (a : M ⟶ N) (q : Nat) :
    (Scheme.Modules.restrictFunctor g).map (sheafExteriorMap a q) ≫
        (sheafExteriorRestrictIso g N q).hom =
      (sheafExteriorRestrictIso g M q).hom ≫
        sheafExteriorMap ((Scheme.Modules.restrictFunctor g).map a) q := by
  apply sheafExteriorRestrictIso_natural

example (M N : X.Modules) :
    (sheafTensorRestrictIso (𝟙 X) M N).inv ≫
        Scheme.Modules.restrictFunctorId.hom.app (sheafTensor M N) =
      sheafTensorMap (Scheme.Modules.restrictFunctorId.hom.app M)
        (Scheme.Modules.restrictFunctorId.hom.app N) := by
  apply sheafTensorRestrictIso_inv_id

example (M : X.Modules) (q : Nat) :
    (sheafExteriorRestrictIso (𝟙 X) M q).inv ≫
        Scheme.Modules.restrictFunctorId.hom.app (sheafExterior M q) =
      sheafExteriorMap (Scheme.Modules.restrictFunctorId.hom.app M) q := by
  apply sheafExteriorRestrictIso_inv_id

example (M N : X.Modules) :
    (sheafTensorRestrictIso (𝟙 X) M N).hom ≫
        sheafTensorMap (Scheme.Modules.restrictFunctorId.hom.app M)
          (Scheme.Modules.restrictFunctorId.hom.app N) =
      Scheme.Modules.restrictFunctorId.hom.app (sheafTensor M N) := by
  apply sheafTensorRestrictIso_id

example (M : X.Modules) (q : Nat) :
    (sheafExteriorRestrictIso (𝟙 X) M q).hom ≫
        sheafExteriorMap (Scheme.Modules.restrictFunctorId.hom.app M) q =
      Scheme.Modules.restrictFunctorId.hom.app (sheafExterior M q) := by
  apply sheafExteriorRestrictIso_id

example {Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion g] (M N : X.Modules) :
    (sheafTensorRestrictIso f (M.restrict g) (N.restrict g)).inv ≫
        (Scheme.Modules.restrictFunctor f).map (sheafTensorRestrictIso g M N).inv ≫
          (Scheme.Modules.restrictFunctorComp f g).inv.app (sheafTensor M N) =
      sheafTensorMap ((Scheme.Modules.restrictFunctorComp f g).inv.app M)
          ((Scheme.Modules.restrictFunctorComp f g).inv.app N) ≫
        (sheafTensorRestrictIso (f ≫ g) M N).inv := by
  apply sheafTensorRestrictIso_inv_comp

example {Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion g] (M : X.Modules) (q : Nat) :
    (sheafExteriorRestrictIso f (M.restrict g) q).inv ≫
        (Scheme.Modules.restrictFunctor f).map (sheafExteriorRestrictIso g M q).inv ≫
          (Scheme.Modules.restrictFunctorComp f g).inv.app (sheafExterior M q) =
      sheafExteriorMap ((Scheme.Modules.restrictFunctorComp f g).inv.app M) q ≫
        (sheafExteriorRestrictIso (f ≫ g) M q).inv := by
  apply sheafExteriorRestrictIso_inv_comp

example {Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion g] (M N : X.Modules) :
    (Scheme.Modules.restrictFunctorComp f g).hom.app (sheafTensor M N) ≫
        (Scheme.Modules.restrictFunctor f).map (sheafTensorRestrictIso g M N).hom ≫
          (sheafTensorRestrictIso f (M.restrict g) (N.restrict g)).hom =
      (sheafTensorRestrictIso (f ≫ g) M N).hom ≫
        sheafTensorMap ((Scheme.Modules.restrictFunctorComp f g).hom.app M)
          ((Scheme.Modules.restrictFunctorComp f g).hom.app N) := by
  apply sheafTensorRestrictIso_comp

example {Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion g] (M : X.Modules) (q : Nat) :
    (Scheme.Modules.restrictFunctorComp f g).hom.app (sheafExterior M q) ≫
        (Scheme.Modules.restrictFunctor f).map (sheafExteriorRestrictIso g M q).hom ≫
          (sheafExteriorRestrictIso f (M.restrict g) q).hom =
      (sheafExteriorRestrictIso (f ≫ g) M q).hom ≫
        sheafExteriorMap ((Scheme.Modules.restrictFunctorComp f g).hom.app M) q := by
  apply sheafExteriorRestrictIso_comp

example (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules) :
    (sheafExteriorRestrictIso g M 0).inv ≫
        (Scheme.Modules.restrictFunctor g).map (sheafExteriorZeroIso M).hom ≫
          (Scheme.Modules.restrictUnitIso g).hom =
      (sheafExteriorZeroIso (M.restrict g)).hom := by
  apply sheafExteriorRestrictIso_inv_zero

example (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules) :
    (sheafExteriorRestrictIso g M 0).hom ≫ (sheafExteriorZeroIso (M.restrict g)).hom =
      (Scheme.Modules.restrictFunctor g).map (sheafExteriorZeroIso M).hom ≫
        (Scheme.Modules.restrictUnitIso g).hom := by
  apply sheafExteriorRestrictIso_zero

example (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules) :
    (sheafExteriorRestrictIso g M 1).inv ≫
        (Scheme.Modules.restrictFunctor g).map (sheafExteriorOneIso M).hom =
      (sheafExteriorOneIso (M.restrict g)).hom := by
  apply sheafExteriorRestrictIso_inv_one

example (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules) :
    (sheafExteriorRestrictIso g M 1).hom ≫ (sheafExteriorOneIso (M.restrict g)).hom =
      (Scheme.Modules.restrictFunctor g).map (sheafExteriorOneIso M).hom := by
  apply sheafExteriorRestrictIso_one

example (g : Y ⟶ X) [IsOpenImmersion g] :
    (Scheme.Modules.restrictUnitIso g).hom =
      (Scheme.Modules.restrictFunctorIsoPullback g).hom.app (SheafOfModules.unit X.ringCatSheaf) ≫
        (sheafUnitPullbackIso g).hom := by
  apply sheafUnitPullbackIso_restrict

example (g : Y ⟶ X) [IsOpenImmersion g] :
    (Scheme.Modules.restrictUnitIso g).inv =
      (sheafUnitPullbackIso g).inv ≫
        (Scheme.Modules.restrictFunctorIsoPullback g).inv.app
          (SheafOfModules.unit X.ringCatSheaf) := by
  apply sheafUnitPullbackIso_restrict_inv

example (g : Y ⟶ X) [IsOpenImmersion g]
    (M N : X.Modules) : IsIso (sheafTensorPullbackHom g M N) := by
  apply sheafTensorPullbackHom_isIso_of_isOpenImmersion

example (g : Y ⟶ X) [IsOpenImmersion g]
    (M : X.Modules) (q : Nat) : IsIso (sheafExteriorPullbackHom g M q) := by
  apply sheafExteriorPullbackHom_isIso_of_isOpenImmersion

example (g : Y ⟶ X) [IsOpenImmersion g] (M N : X.Modules) :
    (sheafTensorRestrictIso g M N).hom ≫ (sheafTensorRestrictIso g M N).inv = 𝟙 _ :=
  Iso.hom_inv_id _
example (g : Y ⟶ X) [IsOpenImmersion g] (M N : X.Modules) :
    (sheafTensorRestrictIso g M N).inv ≫ (sheafTensorRestrictIso g M N).hom = 𝟙 _ :=
  Iso.inv_hom_id _
example (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules) (q : Nat) :
    (sheafExteriorRestrictIso g M q).hom ≫ (sheafExteriorRestrictIso g M q).inv = 𝟙 _ :=
  Iso.hom_inv_id _
example (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules) (q : Nat) :
    (sheafExteriorRestrictIso g M q).inv ≫ (sheafExteriorRestrictIso g M q).hom = 𝟙 _ :=
  Iso.inv_hom_id _
local instance (P : Y.Modules) (V : Y.Opensᵒᵖ) :
    Module (Y.presheaf.obj V) (P.val.obj V) := (P.val.obj V).isModule

example (g : Y ⟶ X) [IsOpenImmersion g] (M N : X.Modules) (U : Y.Opens)
    (b : Y.presheaf.obj (op U))
    (s : (sheafTensor (M.restrict g) (N.restrict g)).val.obj (op U)) :
    (sheafTensorRestrictIso g M N).inv.val.app (op U) (b • s) =
      b • (sheafTensorRestrictIso g M N).inv.val.app (op U) s :=
  ((sheafTensorRestrictIso g M N).inv.val.app (op U)).hom.map_smul b s

example (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules) (q : Nat) (U : Y.Opens)
    (b : Y.presheaf.obj (op U)) (s : (sheafExterior (M.restrict g) q).val.obj (op U)) :
    (sheafExteriorRestrictIso g M q).inv.val.app (op U) (b • s) =
      b • (sheafExteriorRestrictIso g M q).inv.val.app (op U) s :=
  ((sheafExteriorRestrictIso g M q).inv.val.app (op U)).hom.map_smul b s

example (g : Y ⟶ X) [IsOpenImmersion g] (M N : X.Modules) (U : X.Opens)
    (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    (inv (sheafTensorPullbackHom g M N)).val.app (op (g ⁻¹ᵁ U))
      (sheafTensorSection ((Scheme.Modules.pullback g).obj M)
        ((Scheme.Modules.pullback g).obj N) (op (g ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) m)
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op U) n)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        (sheafTensor M N)).val.app (op U) (sheafTensorSection M N (op U) m n) := by
  rw [← sheafTensorPullbackHom_unit_section]
  exact congrArg (fun k => k.val.app (op (g ⁻¹ᵁ U))
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafTensor M N)).val.app
      (op U) (sheafTensorSection M N (op U) m n)))
    (IsIso.hom_inv_id (sheafTensorPullbackHom g M N))

example (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules) (q : Nat) (U : X.Opens)
    (v : Fin q → M.val.obj (op U)) :
    (inv (sheafExteriorPullbackHom g M q)).val.app (op (g ⁻¹ᵁ U))
      (sheafExteriorSection ((Scheme.Modules.pullback g).obj M) q (op (g ⁻¹ᵁ U))
        (fun i => ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app
          (op U) (v i))) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        (sheafExterior M q)).val.app (op U) (sheafExteriorSection M q (op U) v) := by
  rw [← sheafExteriorPullbackHom_unit_section]
  exact congrArg (fun k => k.val.app (op (g ⁻¹ᵁ U))
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafExterior M q)).val.app
      (op U) (sheafExteriorSection M q (op U) v)))
    (IsIso.hom_inv_id (sheafExteriorPullbackHom g M q))

end OpenRestrictions

noncomputable section SheafificationDescent
variable {X Y : Scheme.{0}}
private abbrev associated (M : X.PresheafOfModules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj M
private abbrev associatedUnit (M : X.PresheafOfModules) : M ⟶ (associated M).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app M
local instance (M : X.PresheafOfModules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.obj U) := (M.obj U).isModule
open scoped TensorProduct
variable (A B : X.PresheafOfModules) (P : X.Modules) (q : Nat) (U : X.Opensᵒᵖ)
example :
    (sheafTensorSheafificationIso A B).hom ≫ (sheafTensorSheafificationIso A B).inv = 𝟙 _ :=
  Iso.hom_inv_id _
example :
    (sheafTensorSheafificationIso A B).inv ≫ (sheafTensorSheafificationIso A B).hom = 𝟙 _ :=
  Iso.inv_hom_id _
example (a : A.obj U) (b : B.obj U) :
    (sheafTensorSheafificationIso A B).hom.val.app U
      ((associatedUnit (PresheafOfModulesOfCommRing.Monoidal.tensorObj
        (R := X.presheaf) A B)).app U (a ⊗ₜ b)) =
      sheafTensorSection (associated A) (associated B) U
        ((associatedUnit A).app U a) ((associatedUnit B).app U b) :=
  sheafTensorSheafificationIso_hom_unit_section A B U a b
example (a : A.obj U) (b : B.obj U) :
    (sheafTensorSheafificationIso A B).inv.val.app U
      (sheafTensorSection (associated A) (associated B) U
        ((associatedUnit A).app U a) ((associatedUnit B).app U b)) =
      (associatedUnit (PresheafOfModulesOfCommRing.Monoidal.tensorObj
        (R := X.presheaf) A B)).app U (a ⊗ₜ b) :=
  sheafTensorSheafificationIso_inv_unit_section A B U a b
example (r : X.presheaf.obj U)
    (s : (sheafTensor (associated A) (associated B)).val.obj U) :
    (sheafTensorSheafificationIso A B).inv.val.app U (r • s) =
      r • (sheafTensorSheafificationIso A B).inv.val.app U s :=
  ((sheafTensorSheafificationIso A B).inv.val.app U).hom.map_smul r s
example (h : sheafExterior (associated A) q ⟶ P) (v : Fin q → A.obj U) :
    (sheafExteriorSheafificationHomEquiv A P q h).1 U v =
      h.val.app U (sheafExteriorSection (associated A) q U
        (fun i => (associatedUnit A).app U (v i))) :=
  sheafExteriorSheafificationHomEquiv_apply A P q h U v
example (a : CompatiblePresheafAlternating A P q) (v : Fin q → A.obj U) :
    ((sheafExteriorSheafificationHomEquiv A P q).symm a).val.app U
      (sheafExteriorSection (associated A) q U
        (fun i => (associatedUnit A).app U (v i))) = a.1 U v :=
  sheafExteriorSheafificationHomEquiv_symm_apply A P q a U v
example (a : CompatiblePresheafAlternating A P q) :
    sheafExteriorSheafificationHomEquiv A P q
      ((sheafExteriorSheafificationHomEquiv A P q).symm a) = a :=
  Equiv.apply_symm_apply _ _
example (h : sheafExterior (associated A) q ⟶ P) :
    (sheafExteriorSheafificationHomEquiv A P q).symm
      (sheafExteriorSheafificationHomEquiv A P q h) = h :=
  Equiv.symm_apply_apply _ _
example (a : CompatiblePresheafAlternating A P 0) :
    ((sheafExteriorSheafificationHomEquiv A P 0).symm a).val.app U
      (sheafExteriorSection (associated A) 0 U Fin.elim0) = a.1 U Fin.elim0 := by
  simpa only [show (fun i : Fin 0 => (associatedUnit A).app U (Fin.elim0 i)) = Fin.elim0
    from funext fun i => i.elim0] using
    sheafExteriorSheafificationHomEquiv_symm_apply A P 0 a U Fin.elim0
example (a : CompatiblePresheafAlternating A P 1) (m : A.obj U) :
    ((sheafExteriorSheafificationHomEquiv A P 1).symm a).val.app U
      (sheafExteriorSection (associated A) 1 U (fun _ => (associatedUnit A).app U m)) =
      a.1 U (fun _ => m) :=
  sheafExteriorSheafificationHomEquiv_symm_apply A P 1 a U (fun _ => m)
local instance (g : Y ⟶ X) :
    (PresheafOfModules.pushforward.{0} g.toRingCatSheafHom.hom).IsRightAdjoint :=
  PresheafOfModules.instIsRightAdjointPushforward _
example (g : Y ⟶ X) (M : X.Modules) (P : Y.Modules) (q : Nat)
    (a : CompatiblePresheafAlternating
      ((PresheafOfModules.pullback.{0} g.toRingCatSheafHom.hom).obj M.val) P q) :
    sheafExterior (associated ((PresheafOfModules.pullback.{0}
      g.toRingCatSheafHom.hom).obj M.val)) q ⟶ P :=
  (sheafExteriorSheafificationHomEquiv _ P q).symm a
end SheafificationDescent

noncomputable section GeneralTensorInverse
variable {X Y Z : Scheme.{0}} (g : Y ⟶ X) (f : Z ⟶ Y) (M N : X.Modules)
  (U : X.Opens) (m : M.val.obj (op U)) (n : N.val.obj (op U))
example : IsIso (sheafTensorPullbackHom g M N) := inferInstance
example : (sheafTensorPullbackIso g M N).hom = sheafTensorPullbackHom g M N := rfl
example : (sheafTensorPullbackIso g M N).hom ≫ (sheafTensorPullbackIso g M N).inv = 𝟙 _ :=
  Iso.hom_inv_id _
example : (sheafTensorPullbackIso g M N).inv ≫ (sheafTensorPullbackIso g M N).hom = 𝟙 _ :=
  Iso.inv_hom_id _
example :
    (sheafTensorPullbackIso g M N).hom.val.app (op (g ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafTensor M N)).val.app
        (op U) (sheafTensorSection M N (op U) m n)) =
    sheafTensorSection ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N)
      (op (g ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) m)
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op U) n) :=
  sheafTensorPullbackIso_hom_unit_section g M N U m n
example :
    (sheafTensorPullbackIso g M N).inv.val.app (op (g ⁻¹ᵁ U))
      (sheafTensorSection ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N)
        (op (g ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) m)
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op U) n)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafTensor M N)).val.app
        (op U) (sheafTensorSection M N (op U) m n) :=
  sheafTensorPullbackIso_inv_unit_section g M N U m n
local instance (P : Y.Modules) (V : Y.Opensᵒᵖ) :
    Module (Y.presheaf.obj V) (P.val.obj V) := (P.val.obj V).isModule
example (V : Y.Opensᵒᵖ) (b : Y.presheaf.obj V) (s : (sheafTensor
    ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N)).val.obj V) :
    (sheafTensorPullbackIso g M N).inv.val.app V (b • s) =
      b • (sheafTensorPullbackIso g M N).inv.val.app V s :=
  ((sheafTensorPullbackIso g M N).inv.val.app V).hom.map_smul b s
example {M' N' : X.Modules} (a : M ⟶ M') (b : N ⟶ N') :
    sheafTensorMap ((Scheme.Modules.pullback g).map a) ((Scheme.Modules.pullback g).map b) ≫
        (sheafTensorPullbackIso g M' N').inv =
      (sheafTensorPullbackIso g M N).inv ≫ (Scheme.Modules.pullback g).map (sheafTensorMap a b) :=
  sheafTensorPullbackIso_inv_natural g a b
example :
    sheafTensorMap ((Scheme.Modules.pullbackId X).hom.app M)
        ((Scheme.Modules.pullbackId X).hom.app N) ≫
      (Scheme.Modules.pullbackId X).inv.app (sheafTensor M N) =
        (sheafTensorPullbackIso (𝟙 X) M N).inv :=
  sheafTensorPullbackIso_inv_id M N
example :
    (sheafTensorPullbackIso f ((Scheme.Modules.pullback g).obj M)
        ((Scheme.Modules.pullback g).obj N)).inv ≫
      (Scheme.Modules.pullback f).map (sheafTensorPullbackIso g M N).inv ≫
        (Scheme.Modules.pullbackComp f g).hom.app (sheafTensor M N) =
    sheafTensorMap ((Scheme.Modules.pullbackComp f g).hom.app M)
      ((Scheme.Modules.pullbackComp f g).hom.app N) ≫
        (sheafTensorPullbackIso (f ≫ g) M N).inv :=
  sheafTensorPullbackIso_inv_comp f g M N
example [IsOpenImmersion g] :
    sheafTensorMap ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app M)
        ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app N) ≫
      (sheafTensorPullbackIso g M N).inv ≫
        (Scheme.Modules.restrictFunctorIsoPullback g).inv.app (sheafTensor M N) =
      (sheafTensorRestrictIso g M N).inv := by
  let a := (Scheme.Modules.restrictFunctorIsoPullback g).app (sheafTensor M N)
  let b := (Scheme.Modules.restrictFunctorIsoPullback g).app M
  let c := (Scheme.Modules.restrictFunctorIsoPullback g).app N
  let t : sheafTensor ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N) ≅
      sheafTensor (M.restrict g) (N.restrict g) :=
    { hom := sheafTensorMap b.inv c.inv
      inv := sheafTensorMap b.hom c.hom
      hom_inv_id := by rw [← sheafTensorMap_comp, Iso.inv_hom_id, Iso.inv_hom_id,
        sheafTensorMap_id]
      inv_hom_id := by rw [← sheafTensorMap_comp, Iso.hom_inv_id, Iso.hom_inv_id,
        sheafTensorMap_id] }
  have h : a ≪≫ sheafTensorPullbackIso g M N ≪≫ t = sheafTensorRestrictIso g M N :=
    Iso.ext (sheafTensorRestrictIso_hom_pullback g M N).symm
  exact congrArg Iso.inv h
end GeneralTensorInverse

noncomputable section GeneralExteriorInverse
variable {X Y Z : Scheme.{0}}
local instance (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule
example (g : Y ⟶ X) (M : X.Modules) (q : Nat) :
    IsIso (sheafExteriorPullbackHom g M q) := inferInstance
example (g : Y ⟶ X) (M : X.Modules) (q : Nat) :
    (sheafExteriorPullbackIso g M q).hom = sheafExteriorPullbackHom g M q := rfl
example (g : Y ⟶ X) (M : X.Modules) (q : Nat) :
    (sheafExteriorPullbackIso g M q).hom ≫ (sheafExteriorPullbackIso g M q).inv = 𝟙 _ :=
  (sheafExteriorPullbackIso g M q).hom_inv_id
example (g : Y ⟶ X) (M : X.Modules) (q : Nat) :
    (sheafExteriorPullbackIso g M q).inv ≫ (sheafExteriorPullbackIso g M q).hom = 𝟙 _ :=
  (sheafExteriorPullbackIso g M q).inv_hom_id

example (g : Y ⟶ X) (M : X.Modules) (q : Nat)
    (U : X.Opens) (v : Fin q → M.val.obj (op U)) :
    (sheafExteriorPullbackIso g M q).hom.val.app (op (g ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafExterior M q)).val.app
        (op U) (sheafExteriorSection M q (op U) v)) =
      sheafExteriorSection ((Scheme.Modules.pullback g).obj M) q (op (g ⁻¹ᵁ U))
        (fun i => ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app
          (op U) (v i)) :=
  sheafExteriorPullbackIso_hom_unit_section g M q U v

example (g : Y ⟶ X) (M : X.Modules) (q : Nat)
    (U : X.Opens) (v : Fin q → M.val.obj (op U)) :
    (sheafExteriorPullbackIso g M q).inv.val.app (op (g ⁻¹ᵁ U))
      (sheafExteriorSection ((Scheme.Modules.pullback g).obj M) q (op (g ⁻¹ᵁ U))
        (fun i => ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app
          (op U) (v i))) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (sheafExterior M q)).val.app
        (op U) (sheafExteriorSection M q (op U) v) :=
  sheafExteriorPullbackIso_inv_unit_section g M q U v

example (g : Y ⟶ X) {M N : X.Modules}
    (a : M ⟶ N) (q : Nat) :
    sheafExteriorMap ((Scheme.Modules.pullback g).map a) q ≫
        (sheafExteriorPullbackIso g N q).inv =
      (sheafExteriorPullbackIso g M q).inv ≫
        (Scheme.Modules.pullback g).map (sheafExteriorMap a q) :=
  sheafExteriorPullbackIso_inv_natural g a q

example (M : X.Modules) (q : Nat) :
    sheafExteriorMap ((Scheme.Modules.pullbackId X).hom.app M) q ≫
      (Scheme.Modules.pullbackId X).inv.app (sheafExterior M q) =
        (sheafExteriorPullbackIso (𝟙 X) M q).inv :=
  sheafExteriorPullbackIso_inv_id M q

example {Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X)
    (M : X.Modules) (q : Nat) :
    (sheafExteriorPullbackIso f ((Scheme.Modules.pullback g).obj M) q).inv ≫
      (Scheme.Modules.pullback f).map (sheafExteriorPullbackIso g M q).inv ≫
        (Scheme.Modules.pullbackComp f g).hom.app (sheafExterior M q) =
    sheafExteriorMap ((Scheme.Modules.pullbackComp f g).hom.app M) q ≫
      (sheafExteriorPullbackIso (f ≫ g) M q).inv :=
  sheafExteriorPullbackIso_inv_comp f g M q

example (g : Y ⟶ X) (M : X.Modules) :
    (sheafExteriorPullbackIso g M 0).inv ≫
      (Scheme.Modules.pullback g).map (sheafExteriorZeroIso M).hom ≫
        (sheafUnitPullbackIso g).hom =
      (sheafExteriorZeroIso ((Scheme.Modules.pullback g).obj M)).hom :=
  sheafExteriorPullbackIso_inv_zero g M

example (g : Y ⟶ X) (M : X.Modules) :
    (sheafExteriorPullbackIso g M 1).inv ≫
      (Scheme.Modules.pullback g).map (sheafExteriorOneIso M).hom =
      (sheafExteriorOneIso ((Scheme.Modules.pullback g).obj M)).hom :=
  sheafExteriorPullbackIso_inv_one g M

example (g : Y ⟶ X) [IsOpenImmersion g]
    (M : X.Modules) (q : Nat) :
    sheafExteriorMap ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app M) q ≫
      (sheafExteriorPullbackIso g M q).inv ≫
        (Scheme.Modules.restrictFunctorIsoPullback g).inv.app (sheafExterior M q) =
      (sheafExteriorRestrictIso g M q).inv :=
  sheafExteriorPullbackIso_inv_restrict g M q

example (g : Y ⟶ X) (M : X.Modules) (q : Nat) (W : Y.Opens)
    (b : Y.presheaf.obj (op W))
    (x : (sheafExterior ((Scheme.Modules.pullback g).obj M) q).val.obj (op W)) :
    (sheafExteriorPullbackIso g M q).inv.val.app (op W) (b • x) =
      b • (sheafExteriorPullbackIso g M q).inv.val.app (op W) x :=
  ((sheafExteriorPullbackIso g M q).inv.val.app (op W)).hom.map_smul b x
example (g : Y ⟶ X) (M : X.Modules) :
    (sheafExteriorPullbackIso g M 0).hom ≫ (sheafExteriorZeroIso _).hom =
      (Scheme.Modules.pullback g).map (sheafExteriorZeroIso M).hom ≫
        (sheafUnitPullbackIso g).hom := sheafExteriorPullbackHom_zero g M
example (g : Y ⟶ X) (M : X.Modules) :
    (sheafExteriorPullbackIso g M 1).hom ≫ (sheafExteriorOneIso _).hom =
      (Scheme.Modules.pullback g).map (sheafExteriorOneIso M).hom :=
  sheafExteriorPullbackHom_one g M
end GeneralExteriorInverse

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let mod := `PoleReduction.DifferentialForms.SheafExteriorOperations.Pullback
  let some idx := env.getModuleIdx? mod | throwError "Owned module is not loaded"
  let names := env.header.moduleData[idx.toNat]!.constNames
  let mut scanned : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx then scanned := scanned.push n
  unless scanned.size == names.size && scanned.all names.contains do
    throwError "Module inventory disagrees with the full environment scan"
  let required : Array Name := #[
    `Projective.GeometricCohomology.sheafExteriorPullbackIso_hom_unit_section,
    `Projective.GeometricCohomology.sheafExteriorPullbackIso_inv_unit_section,
    `Projective.GeometricCohomology.sheafExteriorPullbackIso_inv_natural,
    `Projective.GeometricCohomology.sheafExteriorPullbackIso_inv_id,
    `Projective.GeometricCohomology.sheafExteriorPullbackIso_inv_comp,
    `Projective.GeometricCohomology.sheafExteriorPullbackIso_inv_zero,
    `Projective.GeometricCohomology.sheafExteriorPullbackIso_inv_one,
    `Projective.GeometricCohomology.sheafExteriorPullbackIso_inv_restrict,
    `Projective.GeometricCohomology.sheafExteriorPullbackHom_isIso,
    `Projective.GeometricCohomology.sheafExteriorPullbackIso,
    `Projective.GeometricCohomology.sheafTensorPullbackHom_isIso,
    `Projective.GeometricCohomology.sheafTensorPullbackIso,
    `Projective.GeometricCohomology.sheafTensorPullbackIso_hom_unit_section,
    `Projective.GeometricCohomology.sheafTensorPullbackIso_inv_unit_section,
    `Projective.GeometricCohomology.sheafTensorPullbackIso_inv_natural,
    `Projective.GeometricCohomology.sheafTensorPullbackIso_inv_id,
    `Projective.GeometricCohomology.sheafTensorPullbackIso_inv_comp,
    `Projective.GeometricCohomology.sheafPushforward_isRightAdjoint,
    `Projective.GeometricCohomology.sheafPullbackSite_final,
    `Projective.GeometricCohomology.sheafUnitPullbackIso,
    `Projective.GeometricCohomology.sheafTensor_hom_ext,
    `Projective.GeometricCohomology.sheafTensorMap_section,
    `Projective.GeometricCohomology.sheafTensorPushforward,
    `Projective.GeometricCohomology.sheafTensorPushforward_section,
    `Projective.GeometricCohomology.sheafExteriorPushforward_section,
    `Projective.GeometricCohomology.sheafTensorPullbackHom,
    `Projective.GeometricCohomology.sheafExteriorPullbackHom,
    `Projective.GeometricCohomology.sheafTensorPullbackHom_adjoint,
    `Projective.GeometricCohomology.sheafExteriorPullbackHom_adjoint,
    `Projective.GeometricCohomology.sheafTensorPullbackHom_unit_section,
    `Projective.GeometricCohomology.sheafExteriorPullbackHom_unit_section,
    `Projective.GeometricCohomology.sheafUnitPullbackIso_adjoint,
    `Projective.GeometricCohomology.sheafUnitPullbackIso_hom_unit_section,
    `Projective.GeometricCohomology.sheafUnitPullbackIso_inv_unit_section,
    `Projective.GeometricCohomology.sheafTensorPushforward_natural_source,
    `Projective.GeometricCohomology.sheafTensorPushforward_natural_target,
    `Projective.GeometricCohomology.sheafExteriorPushforward_natural_source,
    `Projective.GeometricCohomology.sheafExteriorPushforward_natural_target,
    `Projective.GeometricCohomology.sheafTensorPullbackHom_natural,
    `Projective.GeometricCohomology.sheafExteriorPullbackHom_natural,
    `Projective.GeometricCohomology.homEquiv_sheafTensorPullbackHom_comp,
    `Projective.GeometricCohomology.homEquiv_sheafExteriorPullbackHom_comp,
    `Projective.GeometricCohomology.sheafTensorPullbackHom_id,
    `Projective.GeometricCohomology.sheafExteriorPullbackHom_id,
    `Projective.GeometricCohomology.sheafExteriorPullbackHom_zero,
    `Projective.GeometricCohomology.sheafExteriorPullbackHom_one,
    `Projective.GeometricCohomology.sheafExteriorPullbackHom_zero_isIso,
    `Projective.GeometricCohomology.sheafExteriorPullbackHom_one_isIso,
    `Projective.GeometricCohomology.sheafTensorPushforward_comp,
    `Projective.GeometricCohomology.sheafExteriorPushforward_comp,
    `Projective.GeometricCohomology.sheafExteriorPullbackHom_comp,
    `Projective.GeometricCohomology.sheafTensorPullbackHom_comp,
    `Projective.GeometricCohomology.sheafUnitPullbackIso_id,
    `Projective.GeometricCohomology.sheafUnitPullbackIso_comp,
    `Projective.GeometricCohomology.sheafTensorRestrictIso,
    `Projective.GeometricCohomology.sheafExteriorRestrictIso,
    `Projective.GeometricCohomology.sheafTensorRestrictIso_hom_pullback,
    `Projective.GeometricCohomology.sheafExteriorRestrictIso_hom_pullback,
    `Projective.GeometricCohomology.sheafTensorRestrictIso_hom_section,
    `Projective.GeometricCohomology.sheafTensorRestrictIso_inv_section,
    `Projective.GeometricCohomology.sheafExteriorRestrictIso_hom_section,
    `Projective.GeometricCohomology.sheafExteriorRestrictIso_inv_section,
    `Projective.GeometricCohomology.sheafTensorRestrictIso_inv_natural,
    `Projective.GeometricCohomology.sheafExteriorRestrictIso_inv_natural,
    `Projective.GeometricCohomology.sheafTensorRestrictIso_natural,
    `Projective.GeometricCohomology.sheafExteriorRestrictIso_natural,
    `Projective.GeometricCohomology.sheafTensorRestrictIso_inv_id,
    `Projective.GeometricCohomology.sheafExteriorRestrictIso_inv_id,
    `Projective.GeometricCohomology.sheafTensorRestrictIso_id,
    `Projective.GeometricCohomology.sheafExteriorRestrictIso_id,
    `Projective.GeometricCohomology.sheafTensorRestrictIso_inv_comp,
    `Projective.GeometricCohomology.sheafExteriorRestrictIso_inv_comp,
    `Projective.GeometricCohomology.sheafTensorRestrictIso_comp,
    `Projective.GeometricCohomology.sheafExteriorRestrictIso_comp,
    `Projective.GeometricCohomology.sheafExteriorRestrictIso_inv_zero,
    `Projective.GeometricCohomology.sheafExteriorRestrictIso_zero,
    `Projective.GeometricCohomology.sheafExteriorRestrictIso_inv_one,
    `Projective.GeometricCohomology.sheafExteriorRestrictIso_one,
    `Projective.GeometricCohomology.sheafUnitPullbackIso_restrict,
    `Projective.GeometricCohomology.sheafUnitPullbackIso_restrict_inv,
    `Projective.GeometricCohomology.sheafTensorPullbackHom_isIso_of_isOpenImmersion,
    `Projective.GeometricCohomology.sheafExteriorPullbackHom_isIso_of_isOpenImmersion,
    `Projective.GeometricCohomology.sheafTensorSheafificationIso,
    `Projective.GeometricCohomology.sheafTensorSheafificationIso_hom_unit_section,
    `Projective.GeometricCohomology.sheafTensorSheafificationIso_inv_unit_section,
    `Projective.GeometricCohomology.CompatiblePresheafAlternating,
    `Projective.GeometricCohomology.sheafExteriorSheafificationHomEquiv,
    `Projective.GeometricCohomology.sheafExteriorSheafificationHomEquiv_apply,
    `Projective.GeometricCohomology.sheafExteriorSheafificationHomEquiv_symm_apply
  ]
  let audit := fun (entries : Array Name) => do
    if entries.isEmpty || !(required.all entries.contains) then return false
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    for n in entries do
      unless (env.checked.get.find? n).isSome do return false
      let some ci := env.find? n | return false
      if ci.isUnsafe || ci.isPartial then return false
      let axioms ← liftCoreM <| collectAxioms n
      unless axioms.toList.all allowed.contains do return false
    return true
  unless ← audit names do throwError "Owned inventory or standard-axiom audit failed"
  unless !(← audit #[]) do throwError "Empty inventory was accepted"
  let missing := names.filter (· != `Projective.GeometricCohomology.sheafTensorPushforward)
  unless !(← audit missing) do throwError "Missing public name was accepted"
  unless !(← audit (names.push ``sorryAx)) do throwError "Nonstandard axiom was accepted"
  for n in names do
    logInfo m!"AUDITED {n}"
  logInfo m!"{names.size} owned constants audited; all three rejecting controls passed"
