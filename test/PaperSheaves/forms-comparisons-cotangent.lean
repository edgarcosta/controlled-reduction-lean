import PoleReduction.DifferentialForms.SheafFormsAffine.Cotangent
import Lean.Util.CollectAxioms

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {X Y Z : Scheme}
  (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
  (g : X ⟶ Y) (h : g ≫ pY = pX)

example : (Scheme.Modules.pullback g).obj (cotangentSheaf pY) ⟶ cotangentSheaf pX :=
  cotangentPullback pY pX g h

example : (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (cotangentSheaf pY) ≫
    (Scheme.Modules.pushforward g).map (cotangentPullback pY pX g h) =
      cotangentPushforward pY pX g h := cotangentPullback_adjoint pY pX g h

example (U : Y.Opensᵒᵖ) (a : Y.presheaf.obj U) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (cotangentSheaf pY) ≫
      (Scheme.Modules.pushforward g).map (cotangentPullback pY pX g h)).val.app U
        ((cotangentDerivation pY).d a) =
          (cotangentDerivation pX).d (g.app U.unop a) :=
  cotangentPullback_adjoint_d pY pX g h U a

example : cotangentPullback pX pX (𝟙 X) (by simp) =
    (Scheme.Modules.pullbackId X).hom.app (cotangentSheaf pX) := cotangentPullback_id pX

example (pZ : Z ⟶ Spec (CommRingCat.of R)) (f : Y ⟶ Z) (hf : f ≫ pZ = pY) :
    cotangentPullback pZ pX (g ≫ f) (by rw [Category.assoc, hf, h]) =
      (Scheme.Modules.pullbackComp g f).inv.app (cotangentSheaf pZ) ≫
        (Scheme.Modules.pullback g).map (cotangentPullback pZ pY f hf) ≫
          cotangentPullback pY pX g h := cotangentPullback_comp pZ pY pX g f h hf

example (s : SecR pY (cotangentSheaf pY) ⊤) :
    cotangentPullbackTopSections pY pX g h s =
      (cotangentPushforward pY pX g h).val.app (op ⊤) s :=
  cotangentPullbackTopSections_apply pY pX g h s

example (a : Y.presheaf.obj (op ⊤)) :
    cotangentPullbackTopSections pY pX g h ((cotangentDerivation pY).d a) =
      (cotangentDerivation pX).d (g.appTop a) := cotangentPullbackTopSections_d pY pX g h a

example : cotangentPullbackTopSections pX pX (𝟙 X) (by simp) = LinearMap.id :=
  cotangentPullbackTopSections_id pX

example (pZ : Z ⟶ Spec (CommRingCat.of R)) (f : Y ⟶ Z) (hf : f ≫ pZ = pY) :
    (cotangentPullbackTopSections pY pX g h).comp
        (cotangentPullbackTopSections pZ pY f hf) =
      cotangentPullbackTopSections pZ pX (g ≫ f) (by rw [Category.assoc, hf, h]) :=
  cotangentPullbackTopSections_comp pY pX g h pZ f hf

section Open
variable (j : Y ⟶ X) [IsOpenImmersion j]

example : (cotangentSheaf pX).restrict j ≅ cotangentSheaf (j ≫ pX) :=
  cotangentRestrictIso pX j

example : (cotangentRestrictIso pX j).hom =
    (Scheme.Modules.restrictFunctorIsoPullback j).hom.app (cotangentSheaf pX) ≫
      cotangentPullback pX (j ≫ pX) j rfl := cotangentRestrictIso_hom pX j

example : (cotangentRestrictIso pX j).hom ≫ (cotangentRestrictIso pX j).inv = 𝟙 _ :=
  (cotangentRestrictIso pX j).hom_inv_id

example : (cotangentRestrictIso pX j).inv ≫ (cotangentRestrictIso pX j).hom = 𝟙 _ :=
  (cotangentRestrictIso pX j).inv_hom_id

example (U : Y.Opensᵒᵖ) (a : X.presheaf.obj (op (j ''ᵁ U.unop))) :
    (cotangentRestrictIso pX j).hom.val.app U ((cotangentDerivation pX).d a) =
      (cotangentDerivation (j ≫ pX)).d ((j.appIso U.unop).hom a) :=
  cotangentRestrictIso_hom_d pX j U a

example (U : Y.Opensᵒᵖ) (a : Y.presheaf.obj U) :
    (cotangentRestrictIso pX j).inv.val.app U ((cotangentDerivation (j ≫ pX)).d a) =
      (cotangentDerivation pX).d ((j.appIso U.unop).inv a) :=
  cotangentRestrictIso_inv_d pX j U a

example {U V : Y.Opensᵒᵖ} (i : U ⟶ V)
    (s : ((cotangentSheaf pX).restrict j).val.obj U) :
    (cotangentSheaf (j ≫ pX)).val.map i ((cotangentRestrictIso pX j).hom.val.app U s) =
      (cotangentRestrictIso pX j).hom.val.app V
        (((cotangentSheaf pX).restrict j).val.map i s) :=
  cotangentRestrictIso_hom_restrict pX j i s

example {U V : Y.Opensᵒᵖ} (i : U ⟶ V) (s : (cotangentSheaf (j ≫ pX)).val.obj U) :
    ((cotangentSheaf pX).restrict j).val.map i ((cotangentRestrictIso pX j).inv.val.app U s) =
      (cotangentRestrictIso pX j).inv.val.app V ((cotangentSheaf (j ≫ pX)).val.map i s) :=
  cotangentRestrictIso_inv_restrict pX j i s

example : cotangentRestrictIso pX (𝟙 X) ≪≫
      eqToIso (congrArg cotangentSheaf (Category.id_comp pX)) =
    (Scheme.Modules.restrictFunctorId (X := X)).app (cotangentSheaf pX) :=
  cotangentRestrictIso_id pX

example : eqToHom (congrArg cotangentSheaf (Category.id_comp pX)).symm ≫
      (cotangentRestrictIso pX (𝟙 X)).inv =
    (Scheme.Modules.restrictFunctorId (X := X)).inv.app (cotangentSheaf pX) :=
  cotangentRestrictIso_id_inv pX

example (i : Z ⟶ Y) [IsOpenImmersion i] :
    cotangentRestrictIso pX (i ≫ j) ≪≫
        eqToIso (congrArg cotangentSheaf (Category.assoc i j pX)) =
      (Scheme.Modules.restrictFunctorComp i j).app (cotangentSheaf pX) ≪≫
        (Scheme.Modules.restrictFunctor i).mapIso (cotangentRestrictIso pX j) ≪≫
          cotangentRestrictIso (j ≫ pX) i := cotangentRestrictIso_comp pX j i

example (i : Z ⟶ Y) [IsOpenImmersion i] :
    (cotangentRestrictIso pX (i ≫ j)).inv =
      eqToHom (congrArg cotangentSheaf (Category.assoc i j pX)) ≫
        (cotangentRestrictIso (j ≫ pX) i).inv ≫
        (Scheme.Modules.restrictFunctor i).map (cotangentRestrictIso pX j).inv ≫
        (Scheme.Modules.restrictFunctorComp i j).inv.app (cotangentSheaf pX) :=
  cotangentRestrictIso_comp_inv pX j i
end Open

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mod := `PoleReduction.DifferentialForms.SheafFormsAffine.Cotangent
  let some idx := env.getModuleIdx? mod | throwError "Cotangent module is not loaded"
  let names := env.header.moduleData[idx.toNat]!.constNames
  let required : Array Name := #[
    `Projective.GeometricCohomology.cotangentPullback,
    `Projective.GeometricCohomology.cotangentPullback_adjoint,
    `Projective.GeometricCohomology.cotangentPullback_adjoint_d,
    `Projective.GeometricCohomology.cotangentPullback_id,
    `Projective.GeometricCohomology.cotangentPullback_comp,
    `Projective.GeometricCohomology.cotangentPullbackTopSections,
    `Projective.GeometricCohomology.cotangentPullbackTopSections_apply,
    `Projective.GeometricCohomology.cotangentPullbackTopSections_d,
    `Projective.GeometricCohomology.cotangentPullbackTopSections_id,
    `Projective.GeometricCohomology.cotangentPullbackTopSections_comp,
    `Projective.GeometricCohomology.cotangentRestrictIso,
    `Projective.GeometricCohomology.cotangentRestrictIso_hom,
    `Projective.GeometricCohomology.cotangentRestrictIso_hom_d,
    `Projective.GeometricCohomology.cotangentRestrictIso_inv_d,
    `Projective.GeometricCohomology.cotangentRestrictIso_hom_restrict,
    `Projective.GeometricCohomology.cotangentRestrictIso_inv_restrict,
    `Projective.GeometricCohomology.cotangentRestrictIso_id_inv,
    `Projective.GeometricCohomology.cotangentRestrictIso_comp_inv,
    `Projective.GeometricCohomology.cotangentRestrictIso_id,
    `Projective.GeometricCohomology.cotangentRestrictIso_comp]
  let audit := fun (entries : Array Name) => do
    if entries.isEmpty || !(required.all entries.contains) then return false
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    for n in entries do
      unless (env.checked.get.find? n).isSome do return false
      let axs ← liftCoreM <| collectAxioms n
      unless axs.toList.all allowed.contains do return false
    return true
  unless ← audit names do throwError "Cotangent inventory or axiom audit failed"
  unless !(← audit #[]) do throwError "Empty inventory was accepted"
  unless !(← audit (names.filter (· != required[0]!))) do
    throwError "Missing required name was accepted"
  unless !(← audit (names.push ``sorryAx)) do
    throwError "Existing nonstandard candidate was accepted"
  for n in names do
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"AUDITED {n}: {axs}"
  logInfo m!"Audited {names.size} constants with three rejecting controls"
