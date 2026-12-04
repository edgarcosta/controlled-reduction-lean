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

example : (Scheme.Modules.pullback g).obj (sheafTensor M N) ⟶ sheafTensor ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N) :=
  sheafTensorPullbackHom g M N

example : (Scheme.Modules.pullback g).obj (sheafExterior M q) ⟶ sheafExterior ((Scheme.Modules.pullback g).obj M) q :=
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

example : (Scheme.Modules.pullback g).obj (SheafOfModules.unit X.ringCatSheaf) ≅ SheafOfModules.unit Y.ringCatSheaf :=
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

end ArbitrarySheaves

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
    `Projective.GeometricCohomology.sheafUnitPullbackIso_comp
  ]
  let audit := fun (entries : Array Name) => do
    if entries.isEmpty || !(required.all entries.contains) then return false
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    for n in entries do
      unless (env.checked.get.find? n).isSome do return false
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
