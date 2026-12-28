import PoleReduction.DifferentialForms.SheafFormsAffine
import PoleReduction.DifferentialForms.SheafFormsPullback
import Lean.Util.CollectAxioms

noncomputable section
open Projective.GeometricCohomology Projective.DifferentialForms
open scoped TensorProduct

universe uR uS uA uB

section
variable (R : Type uR) (S : Type uS) (A : Type uA) (B : Type uB)
  [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]

example (q : Nat) := relativeFormsBaseChangeEquiv R S A B q
example (q : Nat) (b : B) (a : A) (t : Fin q -> A) :=
  relativeFormsBaseChangeEquiv_tmul R S A B q b a t
example [SMulCommClass S A B] (q : Nat) (b : B) (w : Forms R A q) :=
  relativeFormsBaseChangeEquiv_tmul_eq R S A B q b w
end

open CategoryTheory AlgebraicGeometry Opposite

namespace FormsComparisonsCoreEndpoint

set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme} (g : X ⟶ Y) {M : Y.Modules} {N : X.Modules}

local instance {Z : Scheme} (M : Z.Modules) (U : Z.Opensᵒᵖ) :
    Module (Z.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

theorem pushforward_section (a : M ⟶ (Scheme.Modules.pushforward g).obj N)
    (q : Nat) (U : Y.Opensᵒᵖ) (v : Fin q → M.val.obj U) :
    (sheafExteriorPushforward g a q).val.app U (sheafExteriorSection M q U v) =
      sheafExteriorSection N q (op (g ⁻¹ᵁ U.unop)) (fun i => a.val.app U (v i)) := by
  erw [← sheafExteriorAlternatingEquiv_apply M
    ((Scheme.Modules.pushforward g).obj (sheafExterior N q)) q
    (sheafExteriorPushforward g a q) U v]
  change (sheafExteriorAlternatingEquiv M _ q
    ((sheafExteriorAlternatingEquiv M _ q).symm _)).1 U v = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem pushforward_scalar (a : M ⟶ (Scheme.Modules.pushforward g).obj N)
    (q : Nat) (U : Y.Opensᵒᵖ) (r : Y.presheaf.obj U)
    (v : Fin q → M.val.obj U) :
    (sheafExteriorPushforward g a q).val.app U (r • sheafExteriorSection M q U v) =
      (g.app U.unop r) • sheafExteriorSection N q (op (g ⁻¹ᵁ U.unop))
        (fun i => a.val.app U (v i)) := by
  erw [(sheafExteriorPushforward g a q).val.app U |>.hom.map_smul,
    pushforward_section]
  rfl

example (M : X.Modules) :
    (sheafExteriorZeroIso M).hom ≫ (sheafExteriorZeroIso M).inv = 𝟙 _ :=
  (sheafExteriorZeroIso M).hom_inv_id

example (M : X.Modules) :
    (sheafExteriorZeroIso M).inv ≫ (sheafExteriorZeroIso M).hom = 𝟙 _ :=
  (sheafExteriorZeroIso M).inv_hom_id

example {R : Type} [CommRing R] (pX : X ⟶ Spec (CommRingCat.of R)) :
    (omegaZeroIso pX).hom ≫ (omegaZeroIso pX).inv = 𝟙 _ :=
  (omegaZeroIso pX).hom_inv_id

example {R : Type} [CommRing R] (pX : X ⟶ Spec (CommRingCat.of R)) :
    (omegaZeroIso pX).inv ≫ (omegaZeroIso pX).hom = 𝟙 _ :=
  (omegaZeroIso pX).inv_hom_id

section Scalars
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  (pR : X ⟶ Spec (CommRingCat.of R)) (pS : X ⟶ Spec (CommRingCat.of S))
  (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) (M : X.Modules)

example : (baseLinearRestrictScalarsIso pR pS h M).hom ≫
    (baseLinearRestrictScalarsIso pR pS h M).inv = 𝟙 _ :=
  (baseLinearRestrictScalarsIso pR pS h M).hom_inv_id

example : (baseLinearRestrictScalarsIso pR pS h M).inv ≫
    (baseLinearRestrictScalarsIso pR pS h M).hom = 𝟙 _ :=
  (baseLinearRestrictScalarsIso pR pS h M).inv_hom_id

variable (pY : Y ⟶ Spec (CommRingCat.of R)) (hg : g ≫ pY = pR)

example : (baseLinearPushforwardIso pY pR g hg M).hom ≫
    (baseLinearPushforwardIso pY pR g hg M).inv = 𝟙 _ :=
  (baseLinearPushforwardIso pY pR g hg M).hom_inv_id

example : (baseLinearPushforwardIso pY pR g hg M).inv ≫
    (baseLinearPushforwardIso pY pR g hg M).hom = 𝟙 _ :=
  (baseLinearPushforwardIso pY pR g hg M).inv_hom_id
end Scalars

section Affine
variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (M : ModuleCat A)

example (x) : (tildeTopSectionsLinearEquiv R A M).symm
    (tildeTopSectionsLinearEquiv R A M x) = x :=
  (tildeTopSectionsLinearEquiv R A M).symm_apply_apply x

example (x) : tildeTopSectionsLinearEquiv R A M
    ((tildeTopSectionsLinearEquiv R A M).symm x) = x :=
  (tildeTopSectionsLinearEquiv R A M).apply_symm_apply x

example : (omega_affine_zero_iso R A).hom ≫ (omega_affine_zero_iso R A).inv = 𝟙 _ :=
  (omega_affine_zero_iso R A).hom_inv_id

example : (omega_affine_zero_iso R A).inv ≫ (omega_affine_zero_iso R A).hom = 𝟙 _ :=
  (omega_affine_zero_iso R A).inv_hom_id
end Affine

section Algebra
variable (R : Type uR) (S : Type uS) (A : Type uA) (B : Type uB)
  [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]

example (q : Nat) (x) : (relativeFormsBaseChangeEquiv R S A B q).symm
    (relativeFormsBaseChangeEquiv R S A B q x) = x :=
  (relativeFormsBaseChangeEquiv R S A B q).symm_apply_apply x

example (q : Nat) (x) : relativeFormsBaseChangeEquiv R S A B q
    ((relativeFormsBaseChangeEquiv R S A B q).symm x) = x :=
  (relativeFormsBaseChangeEquiv R S A B q).apply_symm_apply x
end Algebra

end FormsComparisonsCoreEndpoint

#check sheafExterior_hom_ext
#check sheafExteriorZeroIso
#check sheafExteriorZeroIso_section
#check sheafExteriorZeroIso_inv_one
#check sheafExteriorMap
#check sheafExteriorMap_section
#check sheafExteriorMap_id
#check sheafExteriorMap_comp
#check omegaZeroIso
#check sheafExteriorOneIso_section
#check omegaDerivation_eq_wedge
#check baseScalarMap_affine
#check tildeTopSectionsLinearEquiv
#check tildeTopSectionsLinearEquiv_toOpen
#check omega_affine_zero_iso
#check baseScalarMap_restrictScalars
#check restrictScalarsSheaf_additive
#check restrictScalarsSheaf_preservesZeroMorphisms
#check baseLinearRestrictScalarsIso
#check baseLinearRestrictScalarsIso_natural
#check baseLinearRestrictScalarsIso_hom_apply
#check baseLinearRestrictScalarsIso_inv_apply
#check baseScalarMap_pushforward
#check baseScalars_pushforward
#check baseLinearPushforwardIso
#check baseLinearPushforwardIso_hom_apply
#check baseLinearPushforwardIso_inv_apply
#check baseLinearPushforwardIso_natural
#check cotangentPushforward
#check cotangentPushforward_d
#check omegaPushforward
#check omegaPullback
#check omegaPushforward_section
#check omegaPullback_adjoint
#check omegaPushforward_generator
#check omegaPullbackTopSections
#check omegaPullbackTopSections_apply
#check cotangentPushforward_id
#check omegaPushforward_id
#check cotangentPushforward_comp
#check omegaPushforward_comp
#check omegaPullback_id
#check omegaPullback_comp
#check omegaPullbackTopSections_generator
#check omegaPullbackTopSections_id
#check omegaPullbackTopSections_comp
#check baseLinearRestrictScalarsIso_comp_apply
#check baseLinearRestrictScalarsIso_pushforward_apply
#check relativeFormsBaseChangeEquiv
#check relativeFormsBaseChangeEquiv_tmul
#check relativeFormsBaseChangeEquiv_tmul_eq


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #[`PoleReduction.DifferentialForms.SheafExteriorOperations.Core,
    `PoleReduction.DifferentialForms.SheafFormsAffine.Core,
    `PoleReduction.DifferentialForms.SheafFormsPullback.Core]
  let required : Array (Array Name) := #[
    #[`Projective.GeometricCohomology.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafCarrierCarrierRingCatObjFunctorIsSheafGrothendieckTopologyRingCatSheafObjVal_poleReduction_1,
      `Projective.GeometricCohomology.sheafExteriorMap,
      (Name.num `_private.PoleReduction.DifferentialForms.SheafExteriorOperations.Core 0 ++
        `Projective.GeometricCohomology.emptyWedge),
      `Projective.GeometricCohomology.sheafExterior_hom_ext,
      `Projective.GeometricCohomology.sheafExteriorZeroIso._proof_1,
      (Name.num `_private.PoleReduction.DifferentialForms.SheafExteriorOperations.Core 0 ++
        `Projective.GeometricCohomology.oneAlternating._proof_1),
      `Projective.GeometricCohomology.omegaZeroIso,
      (Name.num `_private.PoleReduction.DifferentialForms.SheafExteriorOperations.Core 0 ++
        `Projective.GeometricCohomology.extZeroToUnit),
      `Projective.GeometricCohomology.sheafExteriorZeroIso._proof_2,
      (Name.num `_private.PoleReduction.DifferentialForms.SheafExteriorOperations.Core 0 ++
        `Projective.GeometricCohomology.emptyWedge._proof_1),
      `Projective.GeometricCohomology.sheafExteriorOneIso_section,
      `Projective.GeometricCohomology.sheafExteriorMap._proof_1,
      (Name.num `_private.PoleReduction.DifferentialForms.SheafExteriorOperations.Core 0 ++
        `Projective.GeometricCohomology.unitToExtZero),
      `Projective.GeometricCohomology.sheafExteriorZeroIso_inv_one,
      `Projective.GeometricCohomology.sheafExteriorMap_section,
      (Name.num `_private.PoleReduction.DifferentialForms.SheafExteriorOperations.Core 0 ++
        `Projective.GeometricCohomology.extZeroToUnit_section),
      `Projective.GeometricCohomology.sheafExteriorZeroIso_section,
      `Projective.GeometricCohomology.omegaDerivation_eq_wedge,
      (Name.num `_private.PoleReduction.DifferentialForms.SheafExteriorOperations.Core 0 ++
        `Projective.GeometricCohomology.oneAlternating),
      (Name.num `_private.PoleReduction.DifferentialForms.SheafExteriorOperations.Core 0 ++
        `Projective.GeometricCohomology.unitToExtZero_one),
      `Projective.GeometricCohomology.sheafExteriorMap_id,
      `Projective.GeometricCohomology.sheafExteriorZeroIso,
      `Projective.GeometricCohomology.sheafExteriorMap_comp],
    #[`Projective.GeometricCohomology.omega_affine_zero_iso,
      `Projective.GeometricCohomology.tildeTopSectionsLinearEquiv_toOpen,
      `Projective.GeometricCohomology.omega_affine_zero_iso._proof_1,
      `Projective.GeometricCohomology.tildeTopSectionsLinearEquiv._proof_5,
      `Projective.GeometricCohomology.tildeTopSectionsLinearEquiv._proof_1,
      `Projective.GeometricCohomology.tildeTopSectionsLinearEquiv._proof_4,
      `Projective.GeometricCohomology.baseScalarMap_affine,
      `Projective.GeometricCohomology.tildeTopSectionsLinearEquiv._proof_6,
      `Projective.GeometricCohomology.tildeTopSectionsLinearEquiv._proof_2,
      `Projective.GeometricCohomology.tildeTopSectionsLinearEquiv._proof_3,
      `Projective.GeometricCohomology.tildeTopSectionsLinearEquiv],
    #[`Projective.GeometricCohomology.cotangentPushforward,
      (Name.num `_private.PoleReduction.DifferentialForms.SheafFormsPullback.Core 0 ++
        `Projective.GeometricCohomology.exteriorPushforwardAlternating),
      `Projective.GeometricCohomology.baseLinearRestrictScalarsIso._proof_6,
      `Projective.GeometricCohomology.baseLinearPushforwardIso._proof_2,
      `Projective.GeometricCohomology.baseLinearPushforwardIso._proof_3,
      `Projective.GeometricCohomology.cotangentPushforward_d,
      `Projective.GeometricCohomology.baseLinearRestrictScalarsIso._proof_2,
      `Projective.GeometricCohomology.baseLinearRestrictScalarsIso._proof_3,
      `Projective.GeometricCohomology.omegaPushforward_id,
      `Projective.GeometricCohomology.baseScalarMap_restrictScalars,
      `Projective.GeometricCohomology.relativeFormsBaseChangeEquiv,
      (Name.num `_private.PoleReduction.DifferentialForms.SheafFormsPullback.Core 0 ++
        `Projective.GeometricCohomology.cotangentPushforwardDerivation),
      `Projective.GeometricCohomology.restrictScalarsSheaf_additive,
      `Projective.GeometricCohomology.omegaPushforward,
      `Projective.GeometricCohomology.omegaPullback_adjoint,
      (Name.num `_private.PoleReduction.DifferentialForms.SheafFormsPullback.Core 0 ++
        `Projective.GeometricCohomology.exteriorPushforwardAlternating._proof_2),
      (Name.num `_private.PoleReduction.DifferentialForms.SheafFormsPullback.Core 0 ++
        `Projective.GeometricCohomology.exteriorPushforwardAlternating._proof_3),
      `Projective.GeometricCohomology.omegaPushforward_comp,
      `Projective.GeometricCohomology.omegaPullbackTopSections_generator,
      `Projective.GeometricCohomology.relativeFormsBaseChangeEquiv_tmul,
      `Projective.GeometricCohomology.baseLinearPushforwardIso._proof_6,
      `Projective.GeometricCohomology.baseLinearRestrictScalarsIso_comp_apply,
      `Projective.GeometricCohomology.restrictScalarsSheaf_preservesZeroMorphisms,
      `Projective.GeometricCohomology.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafCarrierCarrierRingCatObjFunctorIsSheafGrothendieckTopologyRingCatSheafObjVal_poleReduction_2,
      `Projective.GeometricCohomology.baseLinearPushforwardIso_natural,
      (Name.num `_private.PoleReduction.DifferentialForms.SheafFormsPullback.Core 0 ++
        `Projective.GeometricCohomology.exteriorPushforward._proof_1),
      `Projective.GeometricCohomology.omegaPullbackTopSections_apply,
      `Projective.GeometricCohomology.baseLinearRestrictScalarsIso_natural,
      `Projective.GeometricCohomology.baseLinearRestrictScalarsIso._proof_5,
      `Projective.GeometricCohomology.baseLinearPushforwardIso._proof_1,
      `Projective.GeometricCohomology.baseLinearPushforwardIso._proof_4,
      `Projective.GeometricCohomology.baseScalarMap_pushforward,
      `Projective.GeometricCohomology.omegaPullbackTopSections,
      `Projective.GeometricCohomology.omegaPullback_comp,
      `Projective.GeometricCohomology.baseLinearRestrictScalarsIso_inv_apply,
      `Projective.GeometricCohomology.baseLinearRestrictScalarsIso._proof_8,
      `Projective.GeometricCohomology.baseLinearRestrictScalarsIso._proof_9,
      `Projective.GeometricCohomology.baseLinearRestrictScalarsIso_pushforward_apply,
      `Projective.GeometricCohomology.baseLinearRestrictScalarsIso._proof_7,
      `Projective.GeometricCohomology.cotangentPushforward_id,
      `Projective.GeometricCohomology.baseScalars_pushforward,
      `Projective.GeometricCohomology.cotangentPushforward_comp,
      `Projective.GeometricCohomology.omegaPullbackTopSections_id,
      `Projective.GeometricCohomology.baseLinearPushforwardIso._proof_7,
      `Projective.GeometricCohomology.baseLinearPushforwardIso_hom_apply,
      (Name.num `_private.PoleReduction.DifferentialForms.SheafFormsPullback.Core 0 ++
        `Projective.GeometricCohomology.exteriorPushforwardAlternating._proof_1),
      (Name.num `_private.PoleReduction.DifferentialForms.SheafFormsPullback.Core 0 ++
        `Projective.GeometricCohomology.exteriorPushforward),
      `Projective.GeometricCohomology.omegaPullbackTopSections_comp,
      `Projective.GeometricCohomology.omegaPushforward_section,
      (Name.num `_private.PoleReduction.DifferentialForms.SheafFormsPullback.Core 0 ++
        `Projective.GeometricCohomology.cotangentPushforwardDerivation._proof_1),
      `Projective.GeometricCohomology.omegaPullback_id,
      (Name.num `_private.PoleReduction.DifferentialForms.SheafFormsPullback.Core 0 ++
        `Projective.GeometricCohomology.cotangentPushforwardDerivation._proof_3),
      `Projective.GeometricCohomology.relativeFormsBaseChangeEquiv_tmul_eq,
      (Name.num `_private.PoleReduction.DifferentialForms.SheafFormsPullback.Core 0 ++
        `Projective.GeometricCohomology.cotangentPushforwardDerivation._proof_2),
      `Projective.GeometricCohomology.omegaPushforward_generator,
      `Projective.GeometricCohomology.baseLinearRestrictScalarsIso_hom_apply,
      `Projective.GeometricCohomology.baseLinearRestrictScalarsIso._proof_4,
      `Projective.GeometricCohomology.baseLinearRestrictScalarsIso._proof_1,
      `Projective.GeometricCohomology.baseLinearPushforwardIso._proof_5,
      `Projective.GeometricCohomology.omegaPullback,
      `Projective.GeometricCohomology.baseLinearRestrictScalarsIso,
      `Projective.GeometricCohomology.baseLinearPushforwardIso,
      `Projective.GeometricCohomology.baseLinearPushforwardIso_inv_apply]
  ]
  let replaceable : Array Name := #[
    `Projective.GeometricCohomology.relativeFormsBaseChangeEquiv._proof_1,
    `Projective.GeometricCohomology.relativeFormsBaseChangeEquiv._proof_2,
    `Projective.GeometricCohomology.relativeFormsBaseChangeEquiv._proof_3,
    `Projective.GeometricCohomology.relativeFormsBaseChangeEquiv.congr_simp]
  let retained := required.flatten
  unless required.map Array.size == #[23, 11, 63] && retained.size == 97 &&
      replaceable.size == 4 && retained.all (fun n => !replaceable.contains n) do
    throwError "The original inventory must partition into 97 required and four replaceable names"
  let mut inventories : Array (Name × Array Name) := #[]
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "Module {mod} is not loaded"
    inventories := inventories.push (mod, env.header.moduleData[idx.toNat]!.constNames)
  let audit := fun (entries : Array (Name × Array Name)) => do
    if entries.map Prod.fst != modules then return false
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    for i in [:modules.size] do
      let names := entries[i]!.2
      if names.isEmpty || !(required[i]!.all names.contains) then return false
      for n in names do
        unless (env.checked.get.find? n).isSome do return false
        let axs ← liftCoreM <| collectAxioms n
        unless axs.toList.all allowed.contains do return false
    return true
  unless ← audit inventories do throwError "Core inventory or standard-axiom audit failed"
  unless !(← audit #[]) do throwError "Empty inventory was accepted"
  unless !(← audit (inventories.extract 0 2)) do throwError "Omitted module was accepted"
  let first := (required[0]!)[0]!
  let missing := inventories.set! 0 (modules[0]!, inventories[0]!.2.filter (· != first))
  unless !(← audit missing) do throwError "Missing retained name was accepted"
  let emptyModule := inventories.set! 0 (modules[0]!, #[])
  unless !(← audit emptyModule) do throwError "Empty module was accepted"
  let nonstandard := inventories.set! 0 (modules[0]!, inventories[0]!.2.push ``sorryAx)
  unless !(← audit nonstandard) do throwError "Nonstandard axiom was accepted"
  for (mod, names) in inventories do
    let fresh := names.filter (fun n => !retained.contains n)
    logInfo m!"{mod}: {names.size} audited constants; new or regenerated: {fresh}"
  logInfo "Exact 97-name inventory and all five rejecting controls passed"
