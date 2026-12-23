import PoleReduction.DifferentialForms.SheafExteriorOperations.Tilde
import PoleReduction.DifferentialForms.SheafFormsAffine.Core
import PoleReduction.DifferentialForms.SheafFormsPullback.Core
import Lean.Util.CollectAxioms
import Mathlib.AlgebraicGeometry.Modules.Tilde

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
open Projective.GeometricCohomology

variable {A : Type} [CommRing A] (M N : ModuleCat A) (q : Nat)

example :
    sheafTensor (tilde (R := CommRingCat.of A) M) (tilde (R := CommRingCat.of A) N) ≅
      tilde (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N)) :=
  sheafTensorTildeIso M N

example : sheafExterior (tilde (R := CommRingCat.of A) M) q ≅
    tilde (R := CommRingCat.of A) (M.exteriorPower q) := sheafExteriorTildeIso M q

example (U : (Spec (CommRingCat.of A)).Opens) (m : M) (n : N) :
    (sheafTensorTildeIso M N).hom.val.app (op U)
      (sheafTensorSection _ _ (op U) (tilde.toOpen (R := CommRingCat.of A) M U m)
        (tilde.toOpen (R := CommRingCat.of A) N U n)) =
    tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N)) U (m ⊗ₜ[A] n) :=
  sheafTensorTildeIso_hom_section M N U m n

example (U : (Spec (CommRingCat.of A)).Opens) (v : Fin q → M) :
    (sheafExteriorTildeIso M q).hom.val.app (op U)
      (sheafExteriorSection _ q (op U) (fun i => tilde.toOpen (R := CommRingCat.of A) M U (v i))) =
    tilde.toOpen (R := CommRingCat.of A) (M.exteriorPower q) U
      (exteriorPower.ιMulti A q v) :=
  sheafExteriorTildeIso_hom_section M q U v

example : (sheafTensorTildeIso M N).hom ≫ (sheafTensorTildeIso M N).inv = 𝟙 _ :=
  (sheafTensorTildeIso M N).hom_inv_id
example : (sheafTensorTildeIso M N).inv ≫ (sheafTensorTildeIso M N).hom = 𝟙 _ :=
  (sheafTensorTildeIso M N).inv_hom_id
example : (sheafExteriorTildeIso M q).hom ≫ (sheafExteriorTildeIso M q).inv = 𝟙 _ :=
  (sheafExteriorTildeIso M q).hom_inv_id
example : (sheafExteriorTildeIso M q).inv ≫ (sheafExteriorTildeIso M q).hom = 𝟙 _ :=
  (sheafExteriorTildeIso M q).inv_hom_id

example (U : (Spec (CommRingCat.of A)).Opens) (m : M) (n : N) :=
  sheafTensorTildeIso_inv_section M N U m n
example (U : (Spec (CommRingCat.of A)).Opens) (v : Fin q → M) :=
  sheafExteriorTildeIso_inv_section M q U v
example (f : A) (m : M) (n : N) := tensorTildeBasicEquiv_tmul M N f m n
example (f : A) (v : Fin q → M) := exteriorTildeBasicEquiv_ιMulti M q f v

example {M' N' : ModuleCat A} (f : M ⟶ M') (g : N ⟶ N') :=
  sheafTensorTildeIso_natural f g
example {M' : ModuleCat A} (f : M ⟶ M') := sheafExteriorTildeIso_natural f q
example := sheafExteriorTildeIso_zero M
example := sheafExteriorTildeIso_one M

example (f : A) (m : M) (n : N) (i j : Nat) :=
  sheafTensorTildeIso_hom_fraction M N f m n i j
example (f : A) (m : M) (n : N) (k : Nat) :=
  sheafTensorTildeIso_inv_fraction M N f m n k
example (f : A) (v : Fin q → M) (n : Fin q → Nat) :=
  sheafExteriorTildeIso_hom_fraction M q f v n
example (f : A) (v : Fin q → M) (k : Nat) :=
  sheafExteriorTildeIso_inv_fraction M q f v k
example (f g : A) (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f) :=
  tensorTildeBasicEquiv_restrict M N f g h
example (f g : A) (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f) :=
  tensorTildeBasicEquiv_symm_restrict M N f g h
example (f g : A) (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f) :=
  exteriorTildeBasicEquiv_restrict M q f g h
example (f g : A) (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f) :=
  exteriorTildeBasicEquiv_symm_restrict M q f g h
example {M' N' : ModuleCat A} (f : M ⟶ M') (g : N ⟶ N') :=
  sheafTensorTildeIso_inv_natural f g
example {M' : ModuleCat A} (f : M ⟶ M') := sheafExteriorTildeIso_inv_natural f q
example := sheafTensorTildeIso_id M N
example := sheafExteriorTildeIso_id M q
example {M' M'' N' N'' : ModuleCat A}
    (a : M ⟶ M') (b : N ⟶ N') (a' : M' ⟶ M'') (b' : N' ⟶ N'') :=
  sheafTensorTildeIso_comp a b a' b'
example {M' M'' : ModuleCat A} (a : M ⟶ M') (b : M' ⟶ M'') :=
  sheafExteriorTildeIso_comp a b q

example {M' M'' N' N'' : ModuleCat A}
    (a : M ⟶ M') (b : N ⟶ N') (a' : M' ⟶ M'') (b' : N' ⟶ N'') :=
  sheafTensorTildeIso_inv_comp a b a' b'
example {M' M'' : ModuleCat A} (a : M ⟶ M') (b : M' ⟶ M'') :=
  sheafExteriorTildeIso_inv_comp a b q
example {U V : (Spec (CommRingCat.of A)).Opens} (h : V ≤ U) :=
  sheafTensorTildeIso_restrict M N h
example {U V : (Spec (CommRingCat.of A)).Opens} (h : V ≤ U) :=
  sheafTensorTildeIso_inv_restrict M N h
example {U V : (Spec (CommRingCat.of A)).Opens} (h : V ≤ U) :=
  sheafExteriorTildeIso_restrict M q h
example {U V : (Spec (CommRingCat.of A)).Opens} (h : V ≤ U) :=
  sheafExteriorTildeIso_inv_restrict M q h
example (f : A) := tildeBasicInv_mul f
example := sheafTensorTildeIso_inv_natural (𝟙 M) (𝟙 N)
example := sheafExteriorTildeIso_inv_natural (𝟙 M) q

example := congrArg Iso.inv (show
    sheafExteriorTildeIso M 0 ≪≫
      (tilde.functor (CommRingCat.of A)).mapIso (exteriorPower.zeroEquiv A M).toModuleIso ≪≫
      tildeSelf (R := CommRingCat.of A) = sheafExteriorZeroIso (tilde (R := CommRingCat.of A) M)
    from Iso.ext (sheafExteriorTildeIso_zero M))
example := congrArg Iso.inv (show
    sheafExteriorTildeIso M 1 ≪≫
      (tilde.functor (CommRingCat.of A)).mapIso (exteriorPower.oneEquiv A M).toModuleIso =
      sheafExteriorOneIso (tilde (R := CommRingCat.of A) M)
    from Iso.ext (sheafExteriorTildeIso_one M))

section CharacteristicTwo
variable [CharP A 2]
example := sheafExteriorTildeIso M q
example (U : (Spec (CommRingCat.of A)).Opens) (v : Fin q → M) :=
  sheafExteriorTildeIso_hom_section M q U v
end CharacteristicTwo

example (f : A) (m : M) (n : N) (i j : Nat) :=
  tensorTildeBasicEquiv_fraction M N f m n i j
example (f : A) (m : M) (n : N) (k : Nat) :=
  tensorTildeBasicEquiv_symm_fraction M N f m n k
example (f : A) (v : Fin q → M) (n : Fin q → Nat) :=
  exteriorTildeBasicEquiv_fraction M q f v n
example (f : A) (v : Fin q → M) (k : Nat) :=
  exteriorTildeBasicEquiv_symm_fraction M q f v k

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #[
    `PoleReduction.DifferentialForms.SheafExteriorOperations.Core,
    `PoleReduction.DifferentialForms.SheafFormsAffine.Core,
    `PoleReduction.DifferentialForms.SheafFormsPullback.Core,
    `PoleReduction.DifferentialForms.SheafExteriorOperations.Tilde]
  let mut inventories : Array (Name × Array Name) := #[]
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "Module {mod} is not loaded"
    let names := env.header.moduleData[idx.toNat]!.constNames
    let scanned := env.constants.toList.filterMap fun (n, _) =>
      if env.getModuleIdxFor? n == some idx then some n else none
    unless names.size > 0 && names.size == scanned.length && scanned.all names.contains do
      throwError "Incomplete constant inventory for {mod}"
    inventories := inventories.push (mod, names)
  unless (inventories.extract 0 3).map (fun x => x.2.size) == #[23, 11, 71] do
    throwError "The accepted Core must contain all 105 constants"
  let auditNames := fun (names : Array Name) => do
    if names.isEmpty then return false
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    for n in names do
      let some info := env.find? n | return false
      if info.isUnsafe then return false
      let axs ← liftCoreM <| collectAxioms n
      unless axs.toList.all allowed.contains do return false
    return true
  let auditInventory := fun (entries : Array (Name × Array Name)) => do
    if entries.size != inventories.size then return false
    for i in [:inventories.size] do
      if entries[i]!.1 != inventories[i]!.1 then return false
      let names := entries[i]!.2
      let expected := inventories[i]!.2
      if names.size != expected.size || !(expected.all names.contains) then return false
      unless ← auditNames names do return false
    return true
  unless ← auditInventory inventories do throwError "Standard-axiom inventory audit failed"
  unless !(← auditInventory #[]) do throwError "Empty inventory was accepted"
  unless !(← auditInventory (inventories.extract 0 3)) do throwError "Omitted module was accepted"
  let owned := inventories[3]!
  let missing := inventories.set! 3 (owned.1, owned.2.extract 1 owned.2.size)
  unless !(← auditInventory missing) do throwError "An omitted constant was accepted"
  unless !(← auditNames #[`Projective.GeometricCohomology.missingTildeControl]) do
    throwError "A missing name was accepted"
  unless !(← auditNames (owned.2.push ``sorryAx)) do
    throwError "An existing nonstandard axiom was accepted"
  for (mod, names) in inventories do
    logInfo m!"{mod}: {names.size} constants audited"
  for n in (inventories.flatMap Prod.snd).qsort (fun a b => a.toString < b.toString) do
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"AUDITED {n}: {axs}"
  logInfo "Complete inventories, standard axioms, and five rejecting controls verified"
