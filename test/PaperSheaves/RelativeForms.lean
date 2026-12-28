import PoleReduction.DifferentialForms.SheafDifferentialForms
import Lean.Util.CollectAxioms

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (M N P : X.Modules)

example : X.Modules := sheafTensor M N

example : (sheafTensor M N ⟶ P) ≃ SheafBilinear M N P :=
  sheafTensorBilinearEquiv M N P

example (b : SheafBilinear M N P) :
    sheafTensorBilinearEquiv M N P ((sheafTensorBilinearEquiv M N P).symm b) = b :=
  (sheafTensorBilinearEquiv M N P).apply_symm_apply b

example (f : sheafTensor M N ⟶ P) :
    (sheafTensorBilinearEquiv M N P).symm (sheafTensorBilinearEquiv M N P f) = f :=
  (sheafTensorBilinearEquiv M N P).symm_apply_apply f

example (f : sheafTensor M N ⟶ P) (U : X.Opensᵒᵖ)
    (m : M.val.obj U) (n : N.val.obj U) :
    (sheafTensorBilinearEquiv M N P f).1 U m n =
      f.val.app U (sheafTensorSection M N U m n) :=
  sheafTensorBilinearEquiv_apply M N P f U m n

example {U V : X.Opensᵒᵖ} (i : U ⟶ V) (m : M.val.obj U) (n : N.val.obj U) :
    (sheafTensor M N).val.map i (sheafTensorSection M N U m n) =
      sheafTensorSection M N V (M.val.map i m) (N.val.map i n) :=
  sheafTensorSection_restrict M N i m n

example : sheafTensorMap (𝟙 M) (𝟙 N) = 𝟙 (sheafTensor M N) :=
  sheafTensorMap_id M N

example {M' M'' N' N'' : X.Modules} (f : M ⟶ M') (f' : M' ⟶ M'')
    (g : N ⟶ N') (g' : N' ⟶ N'') :
    sheafTensorMap (f ≫ f') (g ≫ g') = sheafTensorMap f g ≫ sheafTensorMap f' g' :=
  sheafTensorMap_comp f f' g g'

example (q : Nat) : X.Modules := sheafExterior M q

example (q : Nat) : (sheafExterior M q ⟶ P) ≃ SheafAlternating M P q :=
  sheafExteriorAlternatingEquiv M P q

example (q : Nat) (a : SheafAlternating M P q) :
    sheafExteriorAlternatingEquiv M P q ((sheafExteriorAlternatingEquiv M P q).symm a) = a :=
  (sheafExteriorAlternatingEquiv M P q).apply_symm_apply a

example (q : Nat) (f : sheafExterior M q ⟶ P) :
    (sheafExteriorAlternatingEquiv M P q).symm (sheafExteriorAlternatingEquiv M P q f) = f :=
  (sheafExteriorAlternatingEquiv M P q).symm_apply_apply f

example (q : Nat) (f : sheafExterior M q ⟶ P) (U : X.Opensᵒᵖ)
    (v : Fin q → M.val.obj U) :
    (sheafExteriorAlternatingEquiv M P q f).1 U v =
      f.val.app U (sheafExteriorSection M q U v) :=
  sheafExteriorAlternatingEquiv_apply M P q f U v

example (q : Nat) {U V : X.Opensᵒᵖ} (i : U ⟶ V) (v : Fin q → M.val.obj U) :
    (sheafExterior M q).val.map i (sheafExteriorSection M q U v) =
      sheafExteriorSection M q V (fun j => M.val.map i (v j)) :=
  sheafExteriorSection_restrict M q i v

example : sheafExterior M 1 ≅ M := sheafExteriorOneIso M

example (q : Nat) : omega pX q = sheafExterior (cotangentSheaf pX) q := rfl

example : omega pX 1 ≅ cotangentSheaf pX := omegaOneIso pX

example : (omega pX 1 ⟶ M) ≃
    PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf) M.val (baseScalars pX) :=
  omegaHomEquiv pX M

example (d : PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf) M.val (baseScalars pX)) :
    omegaHomEquiv pX M ((omegaHomEquiv pX M).symm d) = d :=
  (omegaHomEquiv pX M).apply_symm_apply d

example (f : omega pX 1 ⟶ M) :
    (omegaHomEquiv pX M).symm (omegaHomEquiv pX M f) = f :=
  (omegaHomEquiv pX M).symm_apply_apply f

example (f : omega pX 1 ⟶ M) (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (omegaHomEquiv pX M f).d a = f.val.app U ((omegaDerivation pX).d a) :=
  omegaHomEquiv_apply pX M f U a

example {U V : X.Opensᵒᵖ} (i : U ⟶ V) (a : X.presheaf.obj U) :
    (omegaDerivation pX).d (X.presheaf.map i a) =
      (omega pX 1).val.map i ((omegaDerivation pX).d a) :=
  omegaDerivation_restrict pX i a

example (U : X.Opensᵒᵖ) (a b : X.presheaf.obj U) :
    (omegaDerivation pX).d (a * b) =
      a • (omegaDerivation pX).d b + b • (omegaDerivation pX).d a :=
  omegaDerivation_mul pX U a b

example (U : X.Opensᵒᵖ) (r : R) :
    (omegaDerivation pX).d ((baseScalars pX).app U r) = 0 :=
  omegaDerivation_base pX U r

example :
    (baseLinear pX).obj (SheafOfModules.unit X.ringCatSheaf) ⟶
      (baseLinear pX).obj (omega pX 1) := omegaUniversalDifferential pX

example (U : X.Opensᵒᵖ) (r : R)
    (a : ((baseLinear pX).obj (SheafOfModules.unit X.ringCatSheaf)).obj.obj U) :
    ((omegaUniversalDifferential pX).hom.app U) (r • a) =
      r • ((omegaUniversalDifferential pX).hom.app U) a :=
  ((omegaUniversalDifferential pX).hom.app U).hom.map_smul r a

example (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    ((omegaUniversalDifferential pX).hom.app U) a = (omegaDerivation pX).d a :=
  omegaUniversalDifferential_apply pX U a

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for mod in #[`PoleReduction.DifferentialForms.SheafTensor,
      `PoleReduction.DifferentialForms.SheafDifferentialForms] do
    let some idx := env.getModuleIdx? mod | throwError "Module {mod} is not loaded"
    let names := env.header.moduleData[idx.toNat]!.constNames
    for n in names do
      let axs ← liftCoreM <| collectAxioms n
      for ax in axs do
        unless allowed.contains ax do
          throwError "{n} depends on unexpected axiom {ax}"
    logInfo m!"{mod}: {names.size} constants use standard axioms"
