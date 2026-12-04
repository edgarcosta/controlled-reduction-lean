import PoleReduction.DifferentialForms.SheafFormsAffine
import PoleReduction.DifferentialForms.SheafFormsPullback
import Lean.Util.CollectAxioms

/-! Public contracts for the proved relative-form comparison prefix. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology
open scoped TensorProduct

namespace RelativeFormsComparisonsEndpoint

variable {R : Type} [CommRing R] {X Y : Scheme}
  (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
  (g : X ⟶ Y) (h : g ≫ pY = pX)

local instance {Z : Scheme} (M : Z.Modules) (U : Z.Opensᵒᵖ) :
    Module (Z.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

def exteriorMap {M N : X.Modules} (f : M ⟶ N) (q : Nat) :
    sheafExterior M q ⟶ sheafExterior N q := sheafExteriorMap f q

theorem exteriorMap_generator {M N : X.Modules} (f : M ⟶ N) (q : Nat)
    (U : X.Opensᵒᵖ) (v : Fin q → M.val.obj U) :
    (sheafExteriorMap f q).val.app U (sheafExteriorSection M q U v) =
      sheafExteriorSection N q U (fun i => f.val.app U (v i)) :=
  sheafExteriorMap_section f q U v

theorem exteriorMap_identity (M : X.Modules) (q : Nat) :
    sheafExteriorMap (𝟙 M) q = 𝟙 _ := sheafExteriorMap_id q

theorem exteriorMap_composition {M N P : X.Modules} (f : M ⟶ N) (k : N ⟶ P)
    (q : Nat) : sheafExteriorMap (f ≫ k) q = sheafExteriorMap f q ≫ sheafExteriorMap k q :=
  sheafExteriorMap_comp f k q

def exteriorZero (M : X.Modules) :
    sheafExterior M 0 ≅ SheafOfModules.unit X.ringCatSheaf := sheafExteriorZeroIso M

theorem exteriorZero_empty (M : X.Modules) (U : X.Opensᵒᵖ) :
    (exteriorZero M).hom.val.app U (sheafExteriorSection M 0 U Fin.elim0) =
      (1 : X.presheaf.obj U) := sheafExteriorZeroIso_section M U Fin.elim0

theorem exteriorZero_inverse (M : X.Modules) (U : X.Opensᵒᵖ) :
    (exteriorZero M).inv.val.app U (1 : X.presheaf.obj U) =
      sheafExteriorSection M 0 U Fin.elim0 := sheafExteriorZeroIso_inv_one M U

theorem exteriorOne_generator (M : X.Modules) (U : X.Opensᵒᵖ)
    (v : Fin 1 → M.val.obj U) :
    (sheafExteriorOneIso M).hom.val.app U (sheafExteriorSection M 1 U v) = v 0 :=
  sheafExteriorOneIso_section M U v

def arbitraryPullback (q : Nat) :
    (Scheme.Modules.pullback g).obj (omega pY q) ⟶ omega pX q := omegaPullback pY pX g h q

def pushforwardComparison (M : X.Modules) :
    (baseLinear pY).obj ((Scheme.Modules.pushforward g).obj M) ≅
      (TopCat.Sheaf.pushforward (ModuleCat R) g.base).obj ((baseLinear pX).obj M) :=
  baseLinearPushforwardIso pY pX g h M

theorem pullback_generator (q : Nat) (U : Y.Opensᵒᵖ)
    (a : Y.presheaf.obj U) (t : Fin q → Y.presheaf.obj U) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (arbitraryPullback pY pX g h q)).val.app U
        (a • sheafExteriorSection (cotangentSheaf pY) q U
          (fun i => (cotangentDerivation pY).d (t i))) =
      g.app U.unop a • sheafExteriorSection (cotangentSheaf pX) q
        (op (g ⁻¹ᵁ U.unop)) (fun i => (cotangentDerivation pX).d (g.app U.unop (t i))) := by
  change ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (omega pY q) ≫
    (Scheme.Modules.pushforward g).map (omegaPullback pY pX g h q)).val.app U _ = _
  rw [omegaPullback_adjoint]
  exact omegaPushforward_generator pY pX g h q U a t

theorem topSections_definition (q : Nat) :
    omegaPullbackTopSections pY pX g h q =
      (((baseLinear pY).map
        ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (omega pY q) ≫
          (Scheme.Modules.pushforward g).map (omegaPullback pY pX g h q)) ≫
        (baseLinearPushforwardIso pY pX g h (omega pX q)).hom).hom.app (op ⊤)).hom := rfl

theorem pullback_identity (q : Nat) :
    omegaPullback pX pX (𝟙 X) (by simp) q =
      (Scheme.Modules.pullbackId X).hom.app (omega pX q) := omegaPullback_id pX q

theorem pullback_composition {Z : Scheme} (pZ : Z ⟶ Spec (CommRingCat.of R))
    (f : Y ⟶ Z) (hf : f ≫ pZ = pY) (q : Nat) :
    omegaPullback pZ pX (g ≫ f) (by rw [Category.assoc, hf, h]) q =
      (Scheme.Modules.pullbackComp g f).inv.app (omega pZ q) ≫
        (Scheme.Modules.pullback g).map (omegaPullback pZ pY f hf q) ≫
          omegaPullback pY pX g h q := omegaPullback_comp pZ pY pX g f h hf q

section Scalars
variable (S : Type) [CommRing S] [Algebra R S]

#synth (sheafCompose (Opens.grothendieckTopology (TopCat.of X))
  (ModuleCat.restrictScalars (algebraMap R S))).Additive
#synth (sheafCompose (Opens.grothendieckTopology (TopCat.of X))
  (ModuleCat.restrictScalars (algebraMap R S))).PreservesZeroMorphisms

def cartesianScalarComparison (N : (pullback pX
    (Spec.map (CommRingCat.ofHom (algebraMap R S))) : Scheme).Modules) :
    (baseLinear (pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S))) ≫ pX)).obj N ≅
      (sheafCompose (Opens.grothendieckTopology
        (TopCat.of (pullback pX (Spec.map (CommRingCat.ofHom (algebraMap R S))) : Scheme)))
        (ModuleCat.restrictScalars (algebraMap R S))).obj
          ((baseLinear (pullback.snd pX
            (Spec.map (CommRingCat.ofHom (algebraMap R S))))).obj N) :=
  baseLinearRestrictScalarsIso _ _ (pullback.condition (f := pX)
    (g := Spec.map (CommRingCat.ofHom (algebraMap R S)))) N
end Scalars

section Affine
variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]

def tildeSections (M : ModuleCat A) :
    SecR (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (tilde (R := CommRingCat.of A) M) ⊤ ≃ₗ[R]
        (ModuleCat.restrictScalars (algebraMap R A)).obj M :=
  tildeTopSectionsLinearEquiv R A M

theorem tildeSections_generator (M : ModuleCat A) (m : M) :
    tildeSections R A M (tilde.toOpen (R := CommRingCat.of A) M ⊤ m) = m :=
  tildeTopSectionsLinearEquiv_toOpen R A M m

def affineDegreeZero :
    omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) 0 ≅
      tilde (R := CommRingCat.of A)
        (ModuleCat.of A (Projective.DifferentialForms.Forms R A 0)) :=
  omega_affine_zero_iso R A
end Affine

section Algebra
open Projective.DifferentialForms KaehlerDifferential
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]

def algebraicBaseChange (q : Nat) : B ⊗[A] Forms R A q ≃ₗ[B] Forms S B q :=
  relativeFormsBaseChangeEquiv R S A B q

theorem algebraicBaseChange_generator (q : Nat) (b : B) (a : A) (t : Fin q → A) :
    algebraicBaseChange R S A B q
      (b ⊗ₜ[A] (a • exteriorPower.ιMulti A q (fun i => D R A (t i)))) =
      (b * algebraMap A B a) • exteriorPower.ιMulti B q
        (fun i => D S B (algebraMap A B (t i))) :=
  relativeFormsBaseChangeEquiv_tmul R S A B q b a t
end Algebra

end RelativeFormsComparisonsEndpoint

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for mod in #[`PoleReduction.DifferentialForms.SheafExteriorOperations,
      `PoleReduction.DifferentialForms.SheafFormsAffine,
      `PoleReduction.DifferentialForms.SheafFormsPullback] do
    let some idx := env.getModuleIdx? mod | throwError "Module {mod} is not loaded"
    let names := env.header.moduleData[idx.toNat]!.constNames
    for n in names do
      let axs ← liftCoreM <| collectAxioms n
      for ax in axs do
        unless allowed.contains ax do
          throwError "{n} depends on unexpected axiom {ax}"
    logInfo m!"{mod}: {names.size} constants use standard axioms"
