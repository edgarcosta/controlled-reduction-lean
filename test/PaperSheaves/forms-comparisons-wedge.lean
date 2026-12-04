import PoleReduction.DifferentialForms.SheafExteriorOperations.Wedge
import PoleReduction.DifferentialForms.SheafFormsAffine.Core
import PoleReduction.DifferentialForms.SheafFormsPullback.Core
import Mathlib.Data.ZMod.Basic

open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsComparisonsWedgeEndpoint

variable {X : Scheme} (M : X.Modules) (p q r : Nat)

local instance (P : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (P.val.obj U) := (P.val.obj U).isModule

example : sheafTensor (sheafExterior M p) (sheafExterior M q) ⟶
    sheafExterior M (p + q) := sheafExteriorWedge M p q

example (U : X.Opensᵒᵖ) (v : Fin p → M.val.obj U) (w : Fin q → M.val.obj U) :
    (sheafExteriorWedge M p q).val.app U
      (sheafTensorSection _ _ U (sheafExteriorSection M p U v)
        (sheafExteriorSection M q U w)) = sheafExteriorSection M (p + q) U (Fin.append v w) :=
  sheafExteriorWedge_section M p q U v w

example (U : X.Opensᵒᵖ) (x : (sheafExterior M p).val.obj U)
    (y : (sheafExterior M q).val.obj U) :
    (sheafExteriorWedge M p q).val.app U (sheafTensorSection _ _ U x y) =
      sheafExteriorWedgeBilinear M p q U x y := sheafExteriorWedge_tmul M p q U x y

example (U : X.Opensᵒᵖ) (x x' : (sheafExterior M p).val.obj U)
    (y : (sheafExterior M q).val.obj U) :
    sheafExteriorWedgeBilinear M p q U (x+x') y =
      sheafExteriorWedgeBilinear M p q U x y + sheafExteriorWedgeBilinear M p q U x' y :=
  congrArg (fun f => f y) ((sheafExteriorWedgeBilinear M p q U).map_add x x')

example (U : X.Opensᵒᵖ) (x : (sheafExterior M p).val.obj U)
    (y y' : (sheafExterior M q).val.obj U) :
    sheafExteriorWedgeBilinear M p q U x (y+y') =
      sheafExteriorWedgeBilinear M p q U x y + sheafExteriorWedgeBilinear M p q U x y' :=
  (sheafExteriorWedgeBilinear M p q U x).map_add y y'

example (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) (x : (sheafExterior M p).val.obj U)
    (y : (sheafExterior M q).val.obj U) :
    sheafExteriorWedgeBilinear M p q U (a • x) y =
      a • sheafExteriorWedgeBilinear M p q U x y :=
  congrArg (fun f => f y) ((sheafExteriorWedgeBilinear M p q U).map_smul a x)

example (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) (x : (sheafExterior M p).val.obj U)
    (y : (sheafExterior M q).val.obj U) :
    sheafExteriorWedgeBilinear M p q U x (a • y) =
      a • sheafExteriorWedgeBilinear M p q U x y :=
  (sheafExteriorWedgeBilinear M p q U x).map_smul a y

example {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (x : (sheafExterior M p).val.obj U) (y : (sheafExterior M q).val.obj U) :
    (sheafExterior M (p+q)).val.map i (sheafExteriorWedgeBilinear M p q U x y) =
      sheafExteriorWedgeBilinear M p q V ((sheafExterior M p).val.map i x)
        ((sheafExterior M q).val.map i y) := sheafExteriorWedge_restrict M p q i x y

example {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (x : (sheafTensor (sheafExterior M p) (sheafExterior M q)).val.obj U) :
    (sheafExterior M (p+q)).val.map i ((sheafExteriorWedge M p q).val.app U x) =
      (sheafExteriorWedge M p q).val.app V
        ((sheafTensor (sheafExterior M p) (sheafExterior M q)).val.map i x) :=
  sheafExteriorWedge_restrict_tensor M p q i x

example {N : X.Modules} (f : M ⟶ N) :
    sheafTensorMap (sheafExteriorMap f p) (sheafExteriorMap f q) ≫ sheafExteriorWedge N p q =
      sheafExteriorWedge M p q ≫ sheafExteriorMap f (p+q) :=
  sheafExteriorWedge_naturality f p q

example (U : X.Opensᵒᵖ) (x : (sheafExterior M p).val.obj U)
    (y : (sheafExterior M q).val.obj U) (z : (sheafExterior M r).val.obj U) :
    (eqToHom (congrArg (sheafExterior M) (Nat.add_assoc p q r))).val.app U
      (sheafExteriorWedgeBilinear M (p+q) r U (sheafExteriorWedgeBilinear M p q U x y) z) =
      sheafExteriorWedgeBilinear M p (q+r) U x (sheafExteriorWedgeBilinear M q r U y z) :=
  sheafExteriorWedge_assoc M p q r U x y z

example (U : X.Opensᵒᵖ) : sheafExteriorUnit M U =
    (sheafExteriorZeroIso M).inv.val.app U (1 : X.presheaf.obj U) := rfl

example (U : X.Opensᵒᵖ) :
    sheafExteriorUnit M U = sheafExteriorSection M 0 U Fin.elim0 :=
  sheafExteriorUnit_section M U

example {U V : X.Opensᵒᵖ} (i : U ⟶ V) :
    (sheafExterior M 0).val.map i (sheafExteriorUnit M U) = sheafExteriorUnit M V :=
  sheafExteriorUnit_restrict M i

example (U : X.Opensᵒᵖ) (x : (sheafExterior M p).val.obj U) :
    (eqToHom (congrArg (sheafExterior M) (Nat.zero_add p))).val.app U
      (sheafExteriorWedgeBilinear M 0 p U (sheafExteriorUnit M U) x) = x :=
  sheafExteriorWedge_unit_left M p U x

example (U : X.Opensᵒᵖ) (x : (sheafExterior M p).val.obj U) :
    sheafExteriorWedgeBilinear M p 0 U x (sheafExteriorUnit M U) = x :=
  sheafExteriorWedge_unit_right M p U x

example (U : X.Opensᵒᵖ) (x y : (sheafExterior M 1).val.obj U) :
    sheafExteriorWedgeBilinear M 1 1 U x y = sheafExteriorSection M 2 U
      (Fin.append (fun _ : Fin 1 => (sheafExteriorOneIso M).hom.val.app U x)
        (fun _ : Fin 1 => (sheafExteriorOneIso M).hom.val.app U y)) :=
  sheafExteriorWedge_one M U x y

example (U : X.Opensᵒᵖ) (x : (sheafExterior M 1).val.obj U) :
    sheafExteriorWedgeBilinear M 1 1 U x x = 0 := sheafExteriorWedge_square_zero M U x

example (M : (Spec (CommRingCat.of (ZMod 2))).Modules)
    (U : (Spec (CommRingCat.of (ZMod 2))).Opensᵒᵖ) (x : (sheafExterior M 1).val.obj U) :
    sheafExteriorWedgeBilinear M 1 1 U x x = 0 := sheafExteriorWedge_square_zero M U x

variable {R : Type} [CommRing R] (pX : X ⟶ Spec (CommRingCat.of R))

example : sheafTensor (omega pX p) (omega pX q) ⟶ omega pX (p + q) := omegaWedge pX p q

example : omegaWedge pX p q = sheafExteriorWedge (cotangentSheaf pX) p q := rfl

example (U : X.Opensᵒᵖ) (v : Fin p → (cotangentSheaf pX).val.obj U)
    (w : Fin q → (cotangentSheaf pX).val.obj U) :
    (omegaWedge pX p q).val.app U (sheafTensorSection _ _ U
      (sheafExteriorSection (cotangentSheaf pX) p U v)
      (sheafExteriorSection (cotangentSheaf pX) q U w)) =
        sheafExteriorSection (cotangentSheaf pX) (p+q) U (Fin.append v w) :=
  sheafExteriorWedge_section (cotangentSheaf pX) p q U v w

example (U : X.Opensᵒᵖ) (a b : X.presheaf.obj U) :
    (omegaWedge pX 1 1).val.app U (sheafTensorSection _ _ U
      ((omegaDerivation pX).d a) ((omegaDerivation pX).d b)) =
        sheafExteriorSection (cotangentSheaf pX) 2 U
          (Fin.append (fun _ : Fin 1 => (cotangentDerivation pX).d a)
            (fun _ : Fin 1 => (cotangentDerivation pX).d b)) := by
  rw [omegaDerivation_eq_wedge, omegaDerivation_eq_wedge]
  exact sheafExteriorWedge_section (cotangentSheaf pX) 1 1 U _ _

end FormsComparisonsWedgeEndpoint

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mod := `PoleReduction.DifferentialForms.SheafExteriorOperations.Wedge
  let some idx := env.getModuleIdx? mod | throwError "The wedge module is not loaded"
  let names := env.header.moduleData[idx.toNat]!.constNames
  let required := #[`Projective.GeometricCohomology.sheafExteriorWedge,
    `Projective.GeometricCohomology.omegaWedge,
    `Projective.GeometricCohomology.sheafExteriorWedgeBilinear,
    `Projective.GeometricCohomology.sheafExteriorWedge_section,
    `Projective.GeometricCohomology.sheafExteriorWedge_tmul,
    `Projective.GeometricCohomology.sheafExteriorWedge_restrict,
    `Projective.GeometricCohomology.sheafExteriorWedge_restrict_tensor,
    `Projective.GeometricCohomology.sheafExteriorWedge_naturality,
    `Projective.GeometricCohomology.sheafExteriorWedge_assoc,
    `Projective.GeometricCohomology.sheafExteriorUnit,
    `Projective.GeometricCohomology.sheafExteriorUnit_section,
    `Projective.GeometricCohomology.sheafExteriorUnit_restrict,
    `Projective.GeometricCohomology.sheafExteriorWedge_unit_left,
    `Projective.GeometricCohomology.sheafExteriorWedge_unit_right,
    `Projective.GeometricCohomology.sheafExteriorWedge_one,
    `Projective.GeometricCohomology.sheafExteriorWedge_square_zero]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let audit := fun (candidates : Array Name) => do
    if candidates.isEmpty || !(required.all candidates.contains) then return false
    for n in candidates do
      unless (env.checked.get.find? n).isSome do return false
      let axs ← liftCoreM <| collectAxioms n
      unless axs.toList.all allowed.contains do return false
    return true
  unless ← audit names do throwError "The wedge inventory or standard-axiom audit failed"
  unless !(← audit #[]) do throwError "An empty inventory was accepted"
  unless !(← audit (names.filter (· != required[0]!))) do
    throwError "A missing public declaration was accepted"
  unless !(← audit (names.push `MissingWedgeAuditCandidate)) do
    throwError "A nonexistent constant was accepted"
  let rejectedAxioms ← liftCoreM <| collectAxioms ``sorryAx
  unless rejectedAxioms.toList.contains ``sorryAx do
    throwError "The existing nonstandard candidate does not exercise axiom rejection"
  unless !(← audit (names.push ``sorryAx)) do throwError "A nonstandard axiom was accepted"
  for n in names do
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"AUDIT {n}: {axs.toList}"
  logInfo m!"Audited all {names.size} wedge constants and four rejecting controls"
