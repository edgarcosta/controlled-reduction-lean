import PoleReduction.DifferentialForms.SheafFormsAffine
import PoleReduction.DifferentialForms.SheafFormsPullback
import PoleReduction.DifferentialForms.SheafFormsAffine.Comparisons
import PoleReduction.DifferentialForms.SheafExteriorOperations.Wedge
import Lean.Util.CollectAxioms
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Public contracts for relative-form comparison constructions. -/

noncomputable section
set_option backward.isDefEq.respectTransparency true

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

section FinalCoherence

example (N : X.Modules) :
    (baseLinearPushforwardIso pX pX (𝟙 X) (by simp) N).hom =
      (baseLinear pX).map ((Scheme.Modules.pushforwardId X).hom.app N) :=
  baseLinearPushforwardIso_id pX N

example (S : Type) [CommRing S] [Algebra R S]
    (pS : X ⟶ Spec (CommRingCat.of S))
    (hp : pX = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (cotangentRestrictBase pX pS hp).val.app U ((cotangentDerivation pX).d a) =
      (cotangentDerivation pS).d a := cotangentRestrictBase_d pX pS hp U a

example (N : X.Modules) :
    (baseLinearPushforwardIso pX pX (𝟙 X) (by simp) N).inv =
      (baseLinear pX).map ((Scheme.Modules.pushforwardId X).inv.app N) :=
  baseLinearPushforwardIso_id_inv pX N

example (S : Type) [CommRing S] [Algebra R S] (q : Nat) :
    (Scheme.Modules.pullback
      (pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S))))).obj (omega pX q) ⟶
      omega (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R S)))) q :=
  omegaBaseChangeHom pX S q

example (S : Type) [CommRing S] [Algebra R S] (q : Nat) (U : X.Opensᵒᵖ)
    (a : X.presheaf.obj U) (t : Fin q → X.presheaf.obj U) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
      (omegaBaseChangeHom pX S q)).val.app U
        (a • sheafExteriorSection (cotangentSheaf pX) q U
          (fun i => (cotangentDerivation pX).d (t i))) =
      pr.app U.unop a • sheafExteriorSection (cotangentSheaf ps) q
        (op (pr ⁻¹ᵁ U.unop)) (fun i => (cotangentDerivation ps).d (pr.app U.unop (t i))) :=
  omegaBaseChangeHom_adjoint_generator pX S q U a t

end FinalCoherence

section ScalarAssertions
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] {X Y : Scheme}

example (pR : X ⟶ Spec (CommRingCat.of R)) (N : X.Modules) :
    (baseLinearRestrictScalarsIso pR pR (by simp) N).hom ≫
      (sheafCompose_map (Opens.grothendieckTopology (TopCat.of X))
        (ModuleCat.restrictScalarsId' (algebraMap R R) (by ext; simp)).hom).app
          ((baseLinear pR).obj N) = 𝟙 _ := baseLinearRestrictScalarsIso_id pR N

example
    (pR : X ⟶ Spec (CommRingCat.of R)) (pS : X ⟶ Spec (CommRingCat.of S))
    (pT : X ⟶ Spec (CommRingCat.of T))
    (hRS : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (hST : pS = pT ≫ Spec.map (CommRingCat.ofHom (algebraMap S T))) (N : X.Modules) :
    (baseLinearRestrictScalarsIso pR pS hRS N).hom ≫
      (sheafCompose (Opens.grothendieckTopology (TopCat.of X))
        (ModuleCat.restrictScalars (algebraMap R S))).map
          (baseLinearRestrictScalarsIso pS pT hST N).hom =
    (baseLinearRestrictScalarsIso pR pT (by
      rw [hRS, hST, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← IsScalarTower.algebraMap_eq]) N).hom ≫
      (sheafCompose_map (Opens.grothendieckTopology (TopCat.of X))
        (ModuleCat.restrictScalarsComp' (algebraMap R S) (algebraMap S T) (algebraMap R T)
          (IsScalarTower.algebraMap_eq R S T)).hom).app ((baseLinear pT).obj N) :=
            baseLinearRestrictScalarsIso_comp pR pS pT hRS hST N

example
    (pYR : Y ⟶ Spec (CommRingCat.of R)) (pYS : Y ⟶ Spec (CommRingCat.of S))
    (pXR : X ⟶ Spec (CommRingCat.of R)) (pXS : X ⟶ Spec (CommRingCat.of S))
    (g : X ⟶ Y) (hR : g ≫ pYR = pXR) (hS : g ≫ pYS = pXS)
    (hY : pYR = pYS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (hX : pXR = pXS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) (N : X.Modules) :
    (baseLinearPushforwardIso pYR pXR g hR N).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g.base).map
        (baseLinearRestrictScalarsIso pXR pXS hX N).hom =
    (baseLinearRestrictScalarsIso pYR pYS hY ((Scheme.Modules.pushforward g).obj N)).hom ≫
      (sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (ModuleCat.restrictScalars (algebraMap R S))).map
          (baseLinearPushforwardIso pYS pXS g hS N).hom :=
          baseLinearRestrictScalarsIso_pushforward pYR pYS pXR pXS g hR hS hY hX N

end ScalarAssertions

section CartesianAffine
variable (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
example (q : Nat) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
      (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q) ≅
        omega (Spec.map (CommRingCat.ofHom (algebraMap S B))) q :=
  omegaAffineBaseChangeIso R S A B q
example (q : Nat) :
    (omegaAffineBaseChangeIso R S A B q).hom ≫ (omegaAffineBaseChangeIso R S A B q).inv =
      𝟙 _ := (omegaAffineBaseChangeIso R S A B q).hom_inv_id
example (q : Nat) :
    (omegaAffineBaseChangeIso R S A B q).inv ≫ (omegaAffineBaseChangeIso R S A B q).hom =
      𝟙 _ := (omegaAffineBaseChangeIso R S A B q).inv_hom_id

end CartesianAffine

end RelativeFormsComparisonsEndpoint

open Lean Elab Command

namespace RelativeFormsContinuation0
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme}
example (g : Y ⟶ X) (M : X.Modules) (p q : Nat) :
    (Scheme.Modules.pullback g).map (sheafExteriorWedge M p q) ≫
        (sheafExteriorPullbackIso g M (p + q)).hom =
      (sheafTensorPullbackIso g (sheafExterior M p) (sheafExterior M q)).hom ≫
        sheafTensorMap (sheafExteriorPullbackIso g M p).hom
          (sheafExteriorPullbackIso g M q).hom ≫
            sheafExteriorWedge ((Scheme.Modules.pullback g).obj M) p q :=
  sheafExteriorPullbackIso_wedge g M p q
example (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) (p q : Nat) :
    (Scheme.Modules.restrictFunctor j).map (sheafExteriorWedge M p q) ≫
        (sheafExteriorRestrictIso j M (p + q)).hom =
      (sheafTensorRestrictIso j (sheafExterior M p) (sheafExterior M q)).hom ≫
        sheafTensorMap (sheafExteriorRestrictIso j M p).hom
          (sheafExteriorRestrictIso j M q).hom ≫ sheafExteriorWedge (M.restrict j) p q :=
  sheafExteriorRestrictIso_wedge j M p q
variable {R : Type} [CommRing R]
example (pX : X ⟶ Spec (CommRingCat.of R)) (pY : Y ⟶ Spec (CommRingCat.of R))
    (g : Y ⟶ X) (h : g ≫ pX = pY) (p q : Nat) :
    (Scheme.Modules.pullback g).map (omegaWedge pX p q) ≫
        omegaPullback pX pY g h (p + q) =
      (sheafTensorPullbackIso g (omega pX p) (omega pX q)).hom ≫
        sheafTensorMap (omegaPullback pX pY g h p) (omegaPullback pX pY g h q) ≫
          omegaWedge pY p q := omegaPullback_wedge pX pY g h p q
example (pX : X ⟶ Spec (CommRingCat.of R)) (pY : Y ⟶ Spec (CommRingCat.of R))
    (g : Y ⟶ X) (h : g ≫ pX = pY) :
    omegaPullback pX pY g h 0 ≫ (omegaZeroIso pY).hom =
      (Scheme.Modules.pullback g).map (omegaZeroIso pX).hom ≫ (sheafUnitPullbackIso g).hom :=
  omegaPullback_zero pX pY g h

end
end RelativeFormsContinuation0

namespace RelativeFormsContinuation1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme}
example (g : Y ⟶ X) (M : X.Modules) (p q : Nat) :
    sheafTensorMap (sheafExteriorPullbackIso g M p).inv
        (sheafExteriorPullbackIso g M q).inv ≫
      (sheafTensorPullbackIso g (sheafExterior M p) (sheafExterior M q)).inv ≫
        (Scheme.Modules.pullback g).map (sheafExteriorWedge M p q) =
      sheafExteriorWedge ((Scheme.Modules.pullback g).obj M) p q ≫
        (sheafExteriorPullbackIso g M (p + q)).inv :=
  sheafExteriorPullbackIso_inv_wedge g M p q
example (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) (p q : Nat) :
    sheafTensorMap (sheafExteriorRestrictIso j M p).inv
        (sheafExteriorRestrictIso j M q).inv ≫
      (sheafTensorRestrictIso j (sheafExterior M p) (sheafExterior M q)).inv ≫
        (Scheme.Modules.restrictFunctor j).map (sheafExteriorWedge M p q) =
      sheafExteriorWedge (M.restrict j) p q ≫
        (sheafExteriorRestrictIso j M (p + q)).inv :=
  sheafExteriorRestrictIso_inv_wedge j M p q
variable {R : Type} [CommRing R]
example (pX : X ⟶ Spec (CommRingCat.of R)) (j : Y ⟶ X) [IsOpenImmersion j]
    (p q : Nat) :
    (Scheme.Modules.restrictFunctor j).map (omegaWedge pX p q) ≫
        (omegaRestrictIso pX j (p + q)).hom =
      (sheafTensorRestrictIso j (omega pX p) (omega pX q)).hom ≫
        sheafTensorMap (omegaRestrictIso pX j p).hom (omegaRestrictIso pX j q).hom ≫
          omegaWedge (j ≫ pX) p q := omegaRestrictIso_wedge pX j p q
example (pX : X ⟶ Spec (CommRingCat.of R)) (S : Type) [CommRing S] [Algebra R S]
    (p q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    (Scheme.Modules.pullback pr).map (omegaWedge pX p q) ≫
        omegaBaseChangeHom pX S (p + q) =
      (sheafTensorPullbackIso pr (omega pX p) (omega pX q)).hom ≫
        sheafTensorMap (omegaBaseChangeHom pX S p) (omegaBaseChangeHom pX S q) ≫
          omegaWedge ps p q := omegaBaseChangeHom_wedge pX S p q
example (pX : X ⟶ Spec (CommRingCat.of R)) (S : Type) [CommRing S] [Algebra R S] :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    omegaBaseChangeHom pX S 0 ≫ (omegaZeroIso ps).hom =
      (Scheme.Modules.pullback pr).map (omegaZeroIso pX).hom ≫ (sheafUnitPullbackIso pr).hom :=
  omegaBaseChangeHom_zero pX S

end
end RelativeFormsContinuation1

namespace RelativeFormsContinuation2
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.DifferentialForms
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
example (p q : Nat)
    (x : SecR (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) p) ⊤)
    (y : SecR (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q) ⊤) :
    omega_affine_sections R A (p + q)
      (sheafExteriorWedgeBilinear (cotangentSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))) p q (op ⊤) x y) =
      GradedMonoid.GMul.mul (A := fun n => Forms R A n)
        (omega_affine_sections R A p x) (omega_affine_sections R A q y) :=
  omega_affine_sections_wedge R A p q x y
example (p q : Nat) (u : Forms R A p) (v : Forms R A q) :
    (omega_affine_sections R A (p + q)).symm
        (GradedMonoid.GMul.mul (A := fun n => Forms R A n) u v) =
      sheafExteriorWedgeBilinear (cotangentSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))) p q (op ⊤)
        ((omega_affine_sections R A p).symm u) ((omega_affine_sections R A q).symm v) :=
  omega_affine_sections_symm_wedge R A p q u v

end
end RelativeFormsContinuation2

namespace RelativeFormsContinuation3
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.DifferentialForms
set_option backward.isDefEq.respectTransparency true
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
local instance {Z : Scheme} (M : Z.Modules) (U : Z.Opensᵒᵖ) :
    Module (Z.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule
example (q : Nat) (a : A) (t : Fin q → A) :
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).homEquiv _ _
        (omegaAffineBaseChangeIso R S A B q).hom).val.app (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
        sheafExteriorSection (cotangentSheaf
          (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q (op ⊤)
          (fun i => (cotangentDerivation _).d
            ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (t i)))) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap A B a) •
        sheafExteriorSection (cotangentSheaf
          (Spec.map (CommRingCat.ofHom (algebraMap S B)))) q (op ⊤)
          (fun i => (cotangentDerivation _).d
            ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap A B (t i)))) :=
  omegaAffineBaseChangeIso_adjoint_generator R S A B q a t

end
end RelativeFormsContinuation3

namespace RelativeFormsContinuation4
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.DifferentialForms
set_option backward.isDefEq.respectTransparency true
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
local instance {Z : Scheme} (M : Z.Modules) (U : Z.Opensᵒᵖ) :
    Module (Z.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule
example (q : Nat) (b : B) (a : A) (t : Fin q → A) :
    (omegaAffineBaseChangeIso R S A B q).hom.val.app (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b •
    (show ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
      (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q)).val.obj (op ⊤) from
      ((Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map (CommRingCat.ofHom (algebraMap A B)))).unit.app
          (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q)).val.app (op ⊤)
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
          sheafExteriorSection (cotangentSheaf
            (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q (op ⊤)
            (fun i => (cotangentDerivation _).d
              ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (t i)))))) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (b * algebraMap A B a) •
      sheafExteriorSection (cotangentSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap S B)))) q (op ⊤)
        (fun i => (cotangentDerivation _).d
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap A B (t i)))) :=
            omegaAffineBaseChangeIso_hom_generator R S A B q b a t
example (q : Nat) (b : B) (a : A) (t : Fin q → A) :
    (omegaAffineBaseChangeIso R S A B q).inv.val.app (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (b * algebraMap A B a) •
      sheafExteriorSection (cotangentSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap S B)))) q (op ⊤)
        (fun i => (cotangentDerivation _).d
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap A B (t i))))) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv b •
    (show ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
      (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q)).val.obj (op ⊤) from
      ((Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map (CommRingCat.ofHom (algebraMap A B)))).unit.app
          (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q)).val.app (op ⊤)
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
          sheafExteriorSection (cotangentSheaf
            (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q (op ⊤)
            (fun i => (cotangentDerivation _).d
              ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (t i))))) :=
                omegaAffineBaseChangeIso_inv_generator R S A B q b a t

end
end RelativeFormsContinuation4

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `PoleReduction.DifferentialForms.SheafExteriorOperations.Core,
    `PoleReduction.DifferentialForms.SheafFormsAffine.Core,
    `PoleReduction.DifferentialForms.SheafFormsPullback.Core,
    `PoleReduction.DifferentialForms.SheafExteriorOperations.Tilde,
    `PoleReduction.DifferentialForms.SheafExteriorOperations.Pullback,
    `PoleReduction.DifferentialForms.SheafExteriorOperations.Wedge,
    `PoleReduction.DifferentialForms.SheafFormsAffine.Cotangent,
    `PoleReduction.DifferentialForms.SheafFormsAffine.Comparisons,
    `PoleReduction.DifferentialForms.SheafFormsPullback.BaseChange]
  let retainedRequired : Array (Array Name) := #[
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
  let retained := retainedRequired.flatten
  unless retainedRequired.map Array.size == #[23, 11, 63] && retained.size == 97 &&
      replaceable.size == 4 && retained.all (fun n => !replaceable.contains n) do
    throwError "The original inventory must partition into 97 required and four replaceable names"
  let expectedCounts := #[23, 11, 71, 141, 407, 117, 181, 121, 648]
  let moduleOK := fun (count : Nat) (stored scanned : Array Name) =>
    count > 0 && stored.size == count && scanned.size == count &&
      stored.all scanned.contains && scanned.all stored.contains
  let mut all : Array Name := #[]
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let stored := env.header.moduleData[idx.toNat]!.constNames
    let mut scanned : Array Name := #[]
    for (n, _) in env.constants.map₁.toList ++ env.constants.map₂.toList do
      if env.getModuleIdxFor? n == some idx then scanned := scanned.push n
    unless moduleOK expectedCounts[modules.toList.idxOf m]! stored scanned do
      throwError "Empty or mismatched module inventory: {m}"
    if all.size < 105 then
      let i := (modules.toList.idxOf m)
      unless retainedRequired[i]!.all scanned.contains do
        throwError "Missing retained Core declaration"
    unless !(moduleOK (scanned.size + 1) stored scanned) do
      throwError "Wrong count accepted: {m}"
    all := all ++ scanned
    logInfo (s!"MODULE {m} {scanned.size}")
  let required : Array Name := retained ++ #[
    `Projective.GeometricCohomology.omegaAffinePullbackPresentation,
    `Projective.GeometricCohomology.omegaAffineBaseChangeIso_tilde,
    `Projective.GeometricCohomology.omegaAffineBaseChangeIso_inv_tilde,
    `Projective.GeometricCohomology.omegaAffineBaseChangeIso_tensor,
    `Projective.GeometricCohomology.omegaAffineBaseChangeIso_inv_tensor,
    `Projective.GeometricCohomology.omegaPullback_affine_tmul,
    `Projective.GeometricCohomology.omegaPullback_one,
    `Projective.GeometricCohomology.omegaPullback_exterior_one,
    `Projective.GeometricCohomology.omegaRestrictIso_inv_wedge,
    `Projective.GeometricCohomology.omegaRestrictIso_zero,
    `Projective.GeometricCohomology.omegaRestrictIso_inv_zero,
    `Projective.GeometricCohomology.omegaRestrictIso_one,
    `Projective.GeometricCohomology.omegaRestrictIso_inv_one,
    `Projective.GeometricCohomology.omega_affine_iso_wedge,
    `Projective.GeometricCohomology.omega_affine_iso_inv_wedge,
    `Projective.GeometricCohomology.omegaAffineBaseChangeIso_open_tilde,
    `Projective.GeometricCohomology.omegaAffineBaseChangeIso_open_tensor,
    `Projective.GeometricCohomology.omegaAffineBaseChangeIso_inv_open_tilde,
    `Projective.GeometricCohomology.omegaAffineBaseChangeIso_inv_open_tensor,
    `Projective.GeometricCohomology.omegaAffineTensorMap,
    `Projective.GeometricCohomology.omegaAffineTensorMap_tmul,
    `Projective.GeometricCohomology.omegaPullback_affine_tilde,
    `Projective.GeometricCohomology.omegaPullback_affine_inv_tilde,
    `Projective.GeometricCohomology.omegaPullback_affine_tensor,
    `Projective.GeometricCohomology.sheafTildeRestrictIso_unit,
    `Projective.GeometricCohomology.sheafTildeRestrictIso_inv_natural,
    `Projective.GeometricCohomology.sheafTildeRestrictIso_inv_unit,
    `Projective.GeometricCohomology.sheafTildeRestrictIso_id,
    `Projective.GeometricCohomology.sheafTildeRestrictIso_inv_id,
    `Projective.GeometricCohomology.sheafTildeRestrictIso_comp,
    `Projective.GeometricCohomology.sheafTildeRestrictIso_inv_comp,
    `Projective.GeometricCohomology.sheafTensorTildeIso_chart,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_chart,
    `Projective.GeometricCohomology.sheafTensorMapIso,
    `Projective.GeometricCohomology.sheafTensorAffineChartIso,
    `Projective.GeometricCohomology.sheafExteriorAffineChartIso,
    `Projective.GeometricCohomology.sheafTildeRefinedChartIso,
    `Projective.GeometricCohomology.sheafTensorTildeIso_chart_iso,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_chart_iso,
    `Projective.GeometricCohomology.sheafTensorTildeIso_common_chart,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_common_chart,
    `Projective.GeometricCohomology.sheafTensorTildeIso_chart_iso_inv,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_chart_iso_inv,
    `Projective.GeometricCohomology.sheafTensorTildeIso_common_chart_inv,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_common_chart_inv,
    `Projective.GeometricCohomology.sheafTildeChartTransitionIso,
    `Projective.GeometricCohomology.sheafTensorTildeIso_common_refinement,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_common_refinement,
    `Projective.GeometricCohomology.exists_affine_common_refinement,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_open_wedge,
    `Projective.GeometricCohomology.sheafExteriorTildeRestrictionIso,
    `Projective.GeometricCohomology.sheafExteriorTildeWedgeRestrictionIso,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_inv_open_wedge,
    `Projective.GeometricCohomology.sheafExteriorTildeWedgeChartIso,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_chart_wedge,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_inv_chart_wedge,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_open_zero,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_open_one,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_open_zero_iso,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_open_one_iso,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_inv_open_zero_iso,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_inv_open_one_iso,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_chart_zero,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_chart_one,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_chart_zero_iso,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_chart_one_iso,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_inv_chart_zero_iso,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_inv_chart_one_iso,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_open,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_inv_open,
    `Projective.GeometricCohomology.sheafTildeRestrictIso_natural,
    `Projective.GeometricCohomology.sheafTildeRestrictIso,
    `Projective.GeometricCohomology.sheafTildeRestrictIso_hom_toOpen,
    `Projective.GeometricCohomology.sheafTildeRestrictIso_inv_toOpen,
    `Projective.GeometricCohomology.sheafTensorTildeIso_open,
    `Projective.GeometricCohomology.sheafTensorTildeIso_inv_open,
    `Projective.GeometricCohomology.omegaAffineBaseChangeIso_comp,
    `Projective.GeometricCohomology.omegaAffineBaseChangeIso_inv_comp,
    `Projective.GeometricCohomology.omegaAffineBaseChangeSpecIso_comp,
    `Projective.GeometricCohomology.omegaBaseChangeScalarComponent,
    `Projective.GeometricCohomology.omegaBaseChangeScalar_factorization,
    `Projective.GeometricCohomology.omegaRestrictBase_open,
    `Projective.GeometricCohomology.omegaBaseChangeAdjoint_comp,
    `Projective.GeometricCohomology.omegaBaseChangeAdjoint_self,
    `Projective.GeometricCohomology.omegaBaseChangeScalar_comp,
    `Projective.GeometricCohomology.omegaBaseChangeScalar_self,
    `Projective.GeometricCohomology.omegaBaseChangeAdjoint_natural,
    `Projective.GeometricCohomology.omegaBaseChangeScalar_natural,
    `Projective.GeometricCohomology.omegaPullback_open_transport,
    `Projective.GeometricCohomology.omegaRestrictBase_open_inv,
    `Projective.GeometricCohomology.baseLinearRestrictScalarsIso_open,
    `Projective.GeometricCohomology.omegaScalarRestriction_open,
    `Projective.GeometricCohomology.omegaBaseChangeScalar_open,
    `Projective.GeometricCohomology.omegaAffineBaseChangeIso_tmul,
    `Projective.GeometricCohomology.omegaBaseChangeHom_affine_tmul,
    `Projective.GeometricCohomology.omegaBaseChangeHom_comp_affine_tmul,
    `Projective.GeometricCohomology.omegaFlatBaseChange_open,
    `Projective.GeometricCohomology.omegaFlatBaseChange_inv_open,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_wedge,
    `Projective.GeometricCohomology.sheafExteriorTildeIso_inv_wedge,
    `Projective.GeometricCohomology.omegaBaseChangeHom_one,
    `Projective.GeometricCohomology.omegaBaseChangeHom_exterior_one,
    `Projective.GeometricCohomology.omegaFlatBaseChange_inv_exterior_one,
    `Projective.GeometricCohomology.omegaFlatBaseChange_inv_comp,
    `Projective.GeometricCohomology.relativeFormsBaseChangeEquiv_comp,
    `Projective.GeometricCohomology.relativeFormsBaseChangeEquiv_comp_iso,
    `Projective.GeometricCohomology.omegaFlatBaseChange_inv_self_unit,
    `Projective.GeometricCohomology.omegaBaseChangeHom_eq_exterior,
    `Projective.GeometricCohomology.omegaRestrictBase_pullback,
    `Projective.GeometricCohomology.omegaBaseChangeHom_natural,
    `Projective.GeometricCohomology.omegaBaseChangeHom_isIso,
    `Projective.GeometricCohomology.omegaFlatBaseChange,
    `Projective.GeometricCohomology.omegaFlatBaseChange_inv_natural,
    `Projective.GeometricCohomology.omegaFlatBaseChange_affine_inv,
    `Projective.GeometricCohomology.omegaRestrictBase_comp,
    `Projective.GeometricCohomology.omegaRestrictBase_id,
    `Projective.GeometricCohomology.omegaFlatBaseChange_inv_wedge,
    `Projective.GeometricCohomology.omegaFlatBaseChange_inv_zero,
    `Projective.GeometricCohomology.omegaBaseChangeCompSpecIso,
    `Projective.GeometricCohomology.omegaBaseChangeCompSpecIso_fst,
    `Projective.GeometricCohomology.omegaBaseChangeCompSpecIso_snd,
    `Projective.GeometricCohomology.omegaBaseChangeHom_comp,
    `Projective.GeometricCohomology.omegaBaseChangeSelfSpecIso,
    `Projective.GeometricCohomology.omegaBaseChangeSelfSpecIso_fst,
    `Projective.GeometricCohomology.omegaBaseChangeHom_self,
    `Projective.GeometricCohomology.omegaBaseChangeSelfSpecIso_inv_snd,
    `Projective.GeometricCohomology.omegaBaseChangeHom_self_unit,
    `Projective.GeometricCohomology.omegaFractionFieldBaseChange,
    `Projective.GeometricCohomology.omegaChartSections_wedge,
    `Projective.GeometricCohomology.omegaChartSections_symm_wedge,
    `Projective.GeometricCohomology.omegaAffineBaseChangeIso_hom,
    `Projective.GeometricCohomology.omegaAffineBaseChangeSpecIso,
    `Projective.GeometricCohomology.omegaAffineBaseChangeSpecIso_fst,
    `Projective.GeometricCohomology.omegaAffineBaseChangeSpecIso_snd,
    `Projective.GeometricCohomology.omegaAffineBaseChangeIso_cartesian,
    `Projective.GeometricCohomology.omegaBaseChangeHom_affine_isIso,
`Projective.GeometricCohomology.omegaPullback_eq_exteriorPullback,
    `Projective.GeometricCohomology.sheafExteriorMapIso,
    `Projective.GeometricCohomology.omega_affine_iso,
    `Projective.GeometricCohomology.omega_affine_sections,
    `Projective.GeometricCohomology.omegaRestrictIso,
    `Projective.GeometricCohomology.omegaRestrictIso_hom,
    `Projective.GeometricCohomology.omega_affine_iso_hom_section,
    `Projective.GeometricCohomology.omega_affine_iso_inv_section,
    `Projective.GeometricCohomology.omega_affine_iso_hom_generator,
    `Projective.GeometricCohomology.omega_affine_iso_inv_generator,
    `Projective.GeometricCohomology.omega_affine_sections_generator,
    `Projective.GeometricCohomology.omega_affine_sections_symm_generator,
    `Projective.GeometricCohomology.sheafExteriorMap_zero,
    `Projective.GeometricCohomology.sheafExteriorMap_one,
    `Projective.GeometricCohomology.omega_affine_iso_one,
    `Projective.GeometricCohomology.omega_affine_iso_zero,
    `Projective.GeometricCohomology.baseLinearRestrictSections,
    `Projective.GeometricCohomology.omegaOpenSections,
    `Projective.GeometricCohomology.baseLinearRestrictSectionsOver,
    `Projective.GeometricCohomology.omegaOpenSectionsOver,
    `Projective.GeometricCohomology.omegaChartSections,
    `Projective.GeometricCohomology.omega_affine_sections_natural,
    `Projective.GeometricCohomology.omega_affine_sections_inv_natural,
    `Projective.GeometricCohomology.omega_affine_structure,
    `Projective.GeometricCohomology.omega_affine_localization,
    `Projective.GeometricCohomology.omega_affine_localizedModule,
    `Projective.GeometricCohomology.omegaRestrictIso_hom_section,
    `Projective.GeometricCohomology.omegaRestrictIso_inv_section,
    `Projective.GeometricCohomology.omegaRestrictIso_hom_restrict,
    `Projective.GeometricCohomology.omegaRestrictIso_inv_restrict,
    `Projective.GeometricCohomology.omegaRestrictIso_id,
    `Projective.GeometricCohomology.omegaRestrictIso_comp,
    `Projective.GeometricCohomology.omegaRestrictIso_inv_generator,
    `Projective.GeometricCohomology.omegaOpenSections_symm_generator,
    `Projective.GeometricCohomology.omegaOpenSectionsOver_symm_generator,
    `Projective.GeometricCohomology.omegaChartSections_symm_generator,
    `Projective.GeometricCohomology.omegaChartSections_generator,
    `Projective.GeometricCohomology.omegaChartRange_le,
    `Projective.GeometricCohomology.omegaChartSections_natural,
    `Projective.GeometricCohomology.omega_affine_sections_id,
    `Projective.GeometricCohomology.omegaAffineBasicChartIso,
    `Projective.GeometricCohomology.omega_affine_sections_comp,
    `Projective.GeometricCohomology.omegaChartSections_overlap,
    `Projective.GeometricCohomology.omega_affine_iso_top_generator,
    `Projective.GeometricCohomology.omega_affine_sections_top_generator,
    `Projective.GeometricCohomology.omega_affine_sections_symm_top_generator,
    `Projective.GeometricCohomology.sheafExteriorPushforward,
    `Projective.GeometricCohomology.sheafTensorPullbackIso_hom_unit_section,
    `Projective.GeometricCohomology.sheafTensorPullbackIso_inv_unit_section,
    `Projective.GeometricCohomology.sheafExteriorPullbackIso_hom_unit_section,
    `Projective.GeometricCohomology.sheafExteriorPullbackIso_inv_unit_section,
    `Projective.GeometricCohomology.omegaBaseChangeHom,
    `Projective.GeometricCohomology.omegaBaseChangeHom_adjoint_generator,
    `Projective.GeometricCohomology.omegaAffineBaseChangeIso,
    `Projective.GeometricCohomology.baseLinearRestrictScalarsIso_comp,
    `Projective.GeometricCohomology.baseLinearRestrictScalarsIso_pushforward,
    `Projective.GeometricCohomology.sheafExteriorPullbackIso_wedge,
    `Projective.GeometricCohomology.sheafExteriorRestrictIso_wedge,
    `Projective.GeometricCohomology.omegaPullback_wedge,
    `Projective.GeometricCohomology.omegaPullback_zero,
    `Projective.GeometricCohomology.sheafExteriorPullbackIso_inv_wedge,
    `Projective.GeometricCohomology.sheafExteriorRestrictIso_inv_wedge,
    `Projective.GeometricCohomology.omegaRestrictIso_wedge,
    `Projective.GeometricCohomology.omegaBaseChangeHom_wedge,
    `Projective.GeometricCohomology.omegaBaseChangeHom_zero,
    `Projective.GeometricCohomology.omega_affine_sections_wedge,
    `Projective.GeometricCohomology.omega_affine_sections_symm_wedge,
    `Projective.GeometricCohomology.omegaAffineBaseChangeIso_adjoint_generator,
    `Projective.GeometricCohomology.omegaAffineBaseChangeIso_hom_generator,
    `Projective.GeometricCohomology.omegaAffineBaseChangeIso_inv_generator]
  let inventoryOK := fun (mods : Array Name) (names : Array Name) =>
    mods.size == modules.size && modules.all mods.contains && !names.isEmpty &&
      names.size == all.size && all.all names.contains && required.all names.contains
  unless inventoryOK modules all do throwError "Incomplete inventory"
  unless !(inventoryOK #[] #[]) do throwError "Empty inventory accepted"
  unless !(inventoryOK (modules.pop) all) do throwError "Omitted module accepted"
  unless !(inventoryOK modules (all.filter (· != required[0]!))) do
    throwError "Omitted name accepted"
  let standard := fun (names : Array Name) => do
    if names.isEmpty then return false
    for n in names do
      let some ci := env.find? n | return false
      unless (env.checked.get.find? n).isSome do return false
      if ci.isUnsafe || ci.isPartial then return false
      if (env.find? (Compiler.mkUnsafeRecName n)).isSome then return false
      if ci matches .axiomInfo _ then return false
      if (Compiler.getImplementedBy? env n).isSome || isExtern env n then return false
      let axioms ← liftCoreM <| collectAxioms n
      unless axioms.toList.all [``propext, ``Classical.choice, ``Quot.sound].contains do
        return false
    return true
  unless ← standard all do throwError "Nonstandard constant in module inventory"
  let nonstandard ← liftCoreM <| collectAxioms ``sorryAx
  unless !nonstandard.toList.all [``propext, ``Classical.choice, ``Quot.sound].contains do
    throwError "Nonstandard axiom whitelist control failed"
  unless !(← standard #[``sorryAx]) do throwError "Existing sorryAx accepted"
  unless !(← standard #[``Lean.ofReduceBool]) do throwError "Native reduction axiom accepted"
  unless !(← standard #[``unsafeCast]) do throwError "Unsafe constant accepted"
  let some partialControl := env.find? ``Lean.Syntax.reprint |
    throwError "Missing partial-wrapper control"
  unless !partialControl.isUnsafe && !partialControl.isPartial &&
      (env.find? (Compiler.mkUnsafeRecName ``Lean.Syntax.reprint)).isSome do
    throwError "Partial-wrapper control metadata changed"
  unless !(← standard #[``Lean.Syntax.reprint]) do
    throwError "Partial recursive wrapper accepted"
  unless !(← standard #[`AbsentComparisonControl]) do throwError "Missing constant accepted"
  unless !(← standard #[]) do throwError "Empty axiom audit accepted"
  for m in modules do
    let idx := (env.getModuleIdx? m).get!
    for n in env.header.moduleData[idx.toNat]!.constNames do
      let axioms ← liftCoreM <| collectAxioms n
      logInfo (s!"INVENTORY {m} | {n} | {axioms}")
  logInfo (s!"AUDIT PASS: {all.size} constants and all rejecting controls")

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap S B))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => pullback.fst pA f
local notation "ps" => pullback.snd pA f
example (h : g ≫ pA = pB ≫ f) (q : Nat) :
    (omegaAffineBaseChangeIso R S A B q).hom =
      omegaPullback pA (g ≫ pA) g rfl q ≫ omegaRestrictBase (g ≫ pA) pB h q :=
  omegaAffineBaseChangeIso_hom R S A B q
example : Spec (CommRingCat.of B) ≅ pullback pA f := omegaAffineBaseChangeSpecIso R S A B
example (q : Nat) :
    (Scheme.Modules.pullbackCongr (omegaAffineBaseChangeSpecIso_fst R S A B)).hom.app
      (omega pA q) ≫ (omegaAffineBaseChangeIso R S A B q).hom =
    (Scheme.Modules.pullbackComp (omegaAffineBaseChangeSpecIso R S A B).hom pr).inv.app
      (omega pA q) ≫
    (Scheme.Modules.pullback (omegaAffineBaseChangeSpecIso R S A B).hom).map
      (omegaBaseChangeHom pA S q) ≫
    omegaPullback ps pB (omegaAffineBaseChangeSpecIso R S A B).hom
      (omegaAffineBaseChangeSpecIso_snd R S A B) q :=
  omegaAffineBaseChangeIso_cartesian R S A B q
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable (R S A : Type) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A]
example (q : Nat) : IsIso (omegaBaseChangeHom
    (Spec.map (CommRingCat.ofHom (algebraMap R A))) S q) :=
  omegaBaseChangeHom_affine_isIso R S A q
end Projective.GeometricCohomology

section ContinuationThree0
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X Y : Scheme}
variable (pYR : Y ⟶ Spec (CommRingCat.of R)) (pYS : Y ⟶ Spec (CommRingCat.of S))
  (pXR : X ⟶ Spec (CommRingCat.of R)) (pXS : X ⟶ Spec (CommRingCat.of S))
  (g : X ⟶ Y) (hR : g ≫ pYR = pXR) (hS : g ≫ pYS = pXS)
  (hY : pYR = pYS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
  (hX : pXR = pXS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
example (q : Nat) :
    omegaPullback pYR pXR g hR q ≫ omegaRestrictBase pXR pXS hX q =
      (Scheme.Modules.pullback g).map (omegaRestrictBase pYR pYS hY q) ≫
        omegaPullback pYS pXS g hS q :=
  omegaRestrictBase_pullback pYR pYS pXR pXS g hR hS hY hX q
end ContinuationThree0

section ContinuationThree1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency true
variable {R : Type} [CommRing R] {X Y : Scheme}
variable (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
  (g : X ⟶ Y) (h : g ≫ pY = pX) (S : Type) [CommRing S] [Algebra R S]
example (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let prY := pullback.fst pY f
    let prX := pullback.fst pX f
    let psY := pullback.snd pY f
    let psX := pullback.snd pX f
    let gS := pullback.lift (prX ≫ g) psX (by rw [Category.assoc, h, pullback.condition])
    let hS : gS ≫ psY = psX := pullback.lift_snd _ _ _
    let hp : gS ≫ prY = prX ≫ g := pullback.lift_fst _ _ _
    (Scheme.Modules.pullback gS).map (omegaBaseChangeHom pY S q) ≫
        omegaPullback psY psX gS hS q =
      (Scheme.Modules.pullbackComp gS prY).hom.app (omega pY q) ≫
        (Scheme.Modules.pullbackCongr hp).hom.app (omega pY q) ≫
          (Scheme.Modules.pullbackComp prX g).inv.app (omega pY q) ≫
            (Scheme.Modules.pullback prX).map (omegaPullback pY pX g h q) ≫
              omegaBaseChangeHom pX S q :=
  omegaBaseChangeHom_natural pY pX g h S q
end ContinuationThree1

section ContinuationThree2
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X : Scheme}
variable (pX : X ⟶ Spec (CommRingCat.of R))
example (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S] (q : Nat) :
    (Scheme.Modules.pullback
      (pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S))))).obj
        (omega pX q) ≅
      omega (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R S)))) q :=
  omegaFlatBaseChange pX S q

end ContinuationThree2

section ContinuationThree3
open CategoryTheory AlgebraicGeometry
open Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (S : Type) [CommRing S] [Algebra R S]
example (q : Nat) : IsIso (omegaBaseChangeHom pX S q) := omegaBaseChangeHom_isIso pX S q
end ContinuationThree3

section ContinuationThree4
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency true
variable {R : Type} [CommRing R] {X Y : Scheme}
variable (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
  (g : X ⟶ Y) (h : g ≫ pY = pX) (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]
example (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let prY := pullback.fst pY f
    let prX := pullback.fst pX f
    let psY := pullback.snd pY f
    let psX := pullback.snd pX f
    let gS := pullback.lift (prX ≫ g) psX (by rw [Category.assoc, h, pullback.condition])
    let hS : gS ≫ psY = psX := pullback.lift_snd _ _ _
    let hp : gS ≫ prY = prX ≫ g := pullback.lift_fst _ _ _
    omegaPullback psY psX gS hS q ≫ (omegaFlatBaseChange pX S q).inv =
      (Scheme.Modules.pullback gS).map (omegaFlatBaseChange pY S q).inv ≫
        (Scheme.Modules.pullbackComp gS prY).hom.app (omega pY q) ≫
          (Scheme.Modules.pullbackCongr hp).hom.app (omega pY q) ≫
            (Scheme.Modules.pullbackComp prX g).inv.app (omega pY q) ≫
              (Scheme.Modules.pullback prX).map (omegaPullback pY pX g h q) :=
  omegaFlatBaseChange_inv_natural pY pX g h S q
end ContinuationThree4

section ContinuationThree5
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency true
variable (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B] [Module.Flat R S]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap S B))
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => pullback.fst pA f
local notation "ps" => pullback.snd pA f
local notation "e" => omegaAffineBaseChangeSpecIso R S A B
example (q : Nat) :
    omegaPullback ps pB (e).hom (omegaAffineBaseChangeSpecIso_snd R S A B) q ≫
      (omegaAffineBaseChangeIso R S A B q).inv ≫
        (Scheme.Modules.pullbackCongr (omegaAffineBaseChangeSpecIso_fst R S A B)).inv.app
          (omega pA q) =
      (Scheme.Modules.pullback (e).hom).map (omegaFlatBaseChange pA S q).inv ≫
        (Scheme.Modules.pullbackComp (e).hom pr).hom.app (omega pA q) :=
  omegaFlatBaseChange_affine_inv R S A B q
end ContinuationThree5

section ContinuationThree6
open CategoryTheory AlgebraicGeometry
open Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency true
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] {X : Scheme}
variable (pR : X ⟶ Spec (CommRingCat.of R)) (pS : X ⟶ Spec (CommRingCat.of S))
  (pT : X ⟶ Spec (CommRingCat.of T))
  (hRS : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
  (hST : pS = pT ≫ Spec.map (CommRingCat.ofHom (algebraMap S T)))
example (q : Nat) :
    omegaRestrictBase pR pS hRS q ≫ omegaRestrictBase pS pT hST q =
      omegaRestrictBase pR pT (by
        rw [hRS, hST, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← IsScalarTower.algebraMap_eq]) q :=
  omegaRestrictBase_comp pR pS pT hRS hST q
example (q : Nat) : omegaRestrictBase pR pR (by simp) q = 𝟙 _ :=
  omegaRestrictBase_id pR q
end ContinuationThree6

section ContinuationThree7
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X : Scheme}
variable (pX : X ⟶ Spec (CommRingCat.of R)) (S : Type) [CommRing S] [Algebra R S]
  [Module.Flat R S]
example (p q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    sheafTensorMap (omegaFlatBaseChange pX S p).inv (omegaFlatBaseChange pX S q).inv ≫
      (sheafTensorPullbackIso pr (omega pX p) (omega pX q)).inv ≫
        (Scheme.Modules.pullback pr).map (omegaWedge pX p q) =
      omegaWedge ps p q ≫ (omegaFlatBaseChange pX S (p + q)).inv :=
  omegaFlatBaseChange_inv_wedge pX S p q
example :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    (omegaZeroIso ps).inv ≫ (omegaFlatBaseChange pX S 0).inv =
      (sheafUnitPullbackIso pr).inv ≫ (Scheme.Modules.pullback pr).map (omegaZeroIso pX).inv :=
  omegaFlatBaseChange_inv_zero pX S
end Projective.GeometricCohomology
end ContinuationThree7

section ContinuationThree8
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X : Scheme} (pX : X ⟶ Spec (CommRingCat.of R))
example (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R R))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    omegaBaseChangeHom pX R q = omegaPullback pX ps pr
      (by
        have hid : f = 𝟙 _ := by
          change Spec.map (𝟙 (CommRingCat.of R)) = 𝟙 _
          exact Spec.map_id _
        simpa only [hid, Category.comp_id] using (pullback.condition (f := pX) (g := f))) q :=
  omegaBaseChangeHom_self pX q
example :
    pullback pX (Spec.map (CommRingCat.ofHom (algebraMap R R))) ≅ X :=
  omegaBaseChangeSelfSpecIso pX
variable [IsDomain R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
example (q : Nat) :
    (Scheme.Modules.pullback (pullback.fst pX
      (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj (omega pX q) ≅
        omega (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R K)))) q :=
  omegaFractionFieldBaseChange pX K q
end Projective.GeometricCohomology
end ContinuationThree8

section ContinuationThree9
open CategoryTheory AlgebraicGeometry Opposite
open Projective.DifferentialForms
set_option backward.isDefEq.respectTransparency false
namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X Y : Scheme}
local instance (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

variable {A : Type} [CommRing A] [Algebra R A]
example (pX : X ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (h : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q r : Nat) (x : SecR pX (omega pX q) j.opensRange)
    (y : SecR pX (omega pX r) j.opensRange) :
    omegaChartSections pX j h (q + r)
        (sheafExteriorWedgeBilinear (cotangentSheaf pX) q r (op j.opensRange) x y) =
      GradedMonoid.GMul.mul (A := fun n => Forms R A n)
        (omegaChartSections pX j h q x) (omegaChartSections pX j h r y) :=
  omegaChartSections_wedge pX j h q r x y
example (pX : X ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (h : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q r : Nat) (u : Forms R A q) (v : Forms R A r) :
    (omegaChartSections pX j h (q+r)).symm
        (GradedMonoid.GMul.mul (A := fun n => Forms R A n) u v) =
      sheafExteriorWedgeBilinear (cotangentSheaf pX) q r (op j.opensRange)
        ((omegaChartSections pX j h q).symm u) ((omegaChartSections pX j h r).symm v) :=
  omegaChartSections_symm_wedge pX j h q r u v

end Projective.GeometricCohomology
end ContinuationThree9


section ContinuationThreeSuccessive
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Projective.GeometricCohomology
variable {R : Type} (S T : Type) [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] {X : Scheme}
variable (pX : X ⟶ Spec (CommRingCat.of R))
local notation "fRS" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "fST" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "fRT" => Spec.map (CommRingCat.ofHom (algebraMap R T))
local notation "prS" => pullback.fst pX fRS
local notation "psS" => pullback.snd pX fRS
local notation "prST" => pullback.fst psS fST
local notation "psST" => pullback.snd psS fST
local notation "prT" => pullback.fst pX fRT
local notation "psT" => pullback.snd pX fRT
example (q : Nat) :
    (Scheme.Modules.pullback prST).map (omegaBaseChangeHom pX S q) ≫
      omegaBaseChangeHom psS T q =
    (Scheme.Modules.pullbackComp prST prS).hom.app (omega pX q) ≫
      (Scheme.Modules.pullbackCongr (omegaBaseChangeCompSpecIso_fst S T pX).symm).hom.app
        (omega pX q) ≫
      (Scheme.Modules.pullbackComp (omegaBaseChangeCompSpecIso S T pX).hom prT).inv.app
        (omega pX q) ≫
      (Scheme.Modules.pullback (omegaBaseChangeCompSpecIso S T pX).hom).map
        (omegaBaseChangeHom pX T q) ≫
      omegaPullback psT psST (omegaBaseChangeCompSpecIso S T pX).hom
        (omegaBaseChangeCompSpecIso_snd S T pX) q :=
  omegaBaseChangeHom_comp S T pX q
end Projective.GeometricCohomology
end ContinuationThreeSuccessive

section ContinuationThreeExterior
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X : Scheme}
variable (pX : X ⟶ Spec (CommRingCat.of R)) (S : Type) [CommRing S] [Algebra R S]
example (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    omegaBaseChangeHom pX S q =
      sheafExteriorPullbackHom pr (cotangentSheaf pX) q ≫
        sheafExteriorMap (cotangentPullback pX (pr ≫ pX) pr rfl ≫
          cotangentRestrictBase (pr ≫ pX) ps pullback.condition) q :=
  omegaBaseChangeHom_eq_exterior pX S q
end Projective.GeometricCohomology
end ContinuationThreeExterior

section ContinuationThreeSelfUnit
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X : Scheme} (pX : X ⟶ Spec (CommRingCat.of R))
example :
    (omegaBaseChangeSelfSpecIso pX).inv ≫
      pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R R))) = pX :=
  omegaBaseChangeSelfSpecIso_inv_snd pX
example (q : Nat) :
    let e := omegaBaseChangeSelfSpecIso pX
    let pr := pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R R)))
    let ps := pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R R)))
    (Scheme.Modules.pullback e.inv).map (omegaBaseChangeHom pX R q) ≫
      omegaPullback ps pX e.inv (omegaBaseChangeSelfSpecIso_inv_snd pX) q =
    (Scheme.Modules.pullbackComp e.inv pr).hom.app (omega pX q) ≫
      (Scheme.Modules.pullbackCongr e.inv_hom_id).hom.app (omega pX q) ≫
      (Scheme.Modules.pullbackId X).hom.app (omega pX q) :=
  omegaBaseChangeHom_self_unit pX q
end ContinuationThreeSelfUnit

section DifferentialScalarBoundary
open KaehlerDifferential
variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
example : A →ₗ[R] KaehlerDifferential R A := (D R A).toLinearMap
example (a : A) (ha : D R A a ≠ 0) :
    ¬ ∃ L : A →ₗ[A] KaehlerDifferential R A, ∀ b, L b = D R A b := by
  rintro ⟨L, hL⟩
  have h1 : L 1 = 0 := by rw [hL, Derivation.map_one_eq_zero]
  apply ha
  rw [← hL, ← mul_one a, ← smul_eq_mul, L.map_smul, h1, smul_zero]
end DifferentialScalarBoundary

open Projective.DifferentialForms
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency true
namespace Projective.GeometricCohomology
variable {R : Type} (S T : Type) [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  [Module.Flat R S] [Module.Flat S T] {X : Scheme}
variable (pX : X ⟶ Spec (CommRingCat.of R))
local notation "fRS" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "fST" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "fRT" => Spec.map (CommRingCat.ofHom (algebraMap R T))
local notation "prS" => pullback.fst pX fRS
local notation "psS" => pullback.snd pX fRS
local notation "prST" => pullback.fst psS fST
local notation "psST" => pullback.snd psS fST
local notation "prT" => pullback.fst pX fRT
local notation "psT" => pullback.snd pX fRT
example (q : Nat) :
    letI : Module.Flat R T := Module.Flat.trans R S T
    let e := omegaBaseChangeCompSpecIso S T pX
    omegaPullback psT psST e.hom (omegaBaseChangeCompSpecIso_snd S T pX) q ≫
      (omegaFlatBaseChange psS T q).inv ≫
      (Scheme.Modules.pullback prST).map (omegaFlatBaseChange pX S q).inv =
    (Scheme.Modules.pullback e.hom).map (omegaFlatBaseChange pX T q).inv ≫
      (Scheme.Modules.pullbackComp e.hom prT).hom.app (omega pX q) ≫
      (Scheme.Modules.pullbackCongr (omegaBaseChangeCompSpecIso_fst S T pX).symm).inv.app
        (omega pX q) ≫
      (Scheme.Modules.pullbackComp prST prS).inv.app (omega pX q) :=
  omegaFlatBaseChange_inv_comp S T pX q
end Projective.GeometricCohomology

set_option backward.isDefEq.respectTransparency true
namespace Projective.GeometricCohomology
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable (R S T A B C : Type*) [CommRing R] [CommRing S] [CommRing T]
  [CommRing A] [CommRing B] [CommRing C]
  [Algebra R S] [Algebra S T] [Algebra R T]
  [Algebra R A] [Algebra R B] [Algebra R C]
  [Algebra S B] [Algebra S C] [Algebra T C]
  [Algebra A B] [Algebra B C] [Algebra A C]
  [IsScalarTower R S T] [IsScalarTower R A B] [IsScalarTower R S B]
  [IsScalarTower S B C] [IsScalarTower S T C]
  [IsScalarTower R A C] [IsScalarTower R T C] [IsScalarTower A B C]
  [Algebra.IsPushout R S A B] [Algebra.IsPushout S T B C]
include S B in
private theorem consumerCompositePushout : Algebra.IsPushout R T A C := by
  let : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq (fun r => by
    rw [IsScalarTower.algebraMap_apply R A B,
      ← IsScalarTower.algebraMap_apply A B C, ← IsScalarTower.algebraMap_apply R A C])
  exact (Algebra.IsPushout.comp_iff R S A B (T := T) (T' := C)).mpr inferInstance
example (q : Nat) (c : C) (b : B) (w : Forms R A q) :
    letI : Algebra.IsPushout R T A C := consumerCompositePushout R S T A B C
    relativeFormsBaseChangeEquiv S T B C q
      (c ⊗ₜ[B] relativeFormsBaseChangeEquiv R S A B q (b ⊗ₜ[A] w)) =
    relativeFormsBaseChangeEquiv R T A C q
      ((c * algebraMap B C b) ⊗ₜ[A] w) :=
  relativeFormsBaseChangeEquiv_comp R S T A B C q c b w
end Projective.GeometricCohomology

set_option backward.isDefEq.respectTransparency true
namespace Projective.GeometricCohomology
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable (R S T A B C : Type*) [CommRing R] [CommRing S] [CommRing T]
  [CommRing A] [CommRing B] [CommRing C]
  [Algebra R S] [Algebra S T] [Algebra R T]
  [Algebra R A] [Algebra R B] [Algebra R C]
  [Algebra S B] [Algebra S C] [Algebra T C]
  [Algebra A B] [Algebra B C] [Algebra A C]
  [IsScalarTower R S T] [IsScalarTower R A B] [IsScalarTower R S B]
  [IsScalarTower S B C] [IsScalarTower S T C]
  [IsScalarTower R A C] [IsScalarTower R T C] [IsScalarTower A B C]
  [Algebra.IsPushout R S A B] [Algebra.IsPushout S T B C]
example (q : Nat) :
    letI : Algebra.IsPushout R T A C := consumerCompositePushout R S T A B C
    ((relativeFormsBaseChangeEquiv R S A B q).baseChange B C _ _).trans
      (relativeFormsBaseChangeEquiv S T B C q) =
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C (Forms R A q)).trans
      (relativeFormsBaseChangeEquiv R T A C q) :=
  relativeFormsBaseChangeEquiv_comp_iso R S T A B C q
example (q : Nat) :
    letI : Algebra.IsPushout R T A C := consumerCompositePushout R S T A B C
    (((relativeFormsBaseChangeEquiv R S A B q).baseChange B C _ _).trans
      (relativeFormsBaseChangeEquiv S T B C q)).symm =
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C (Forms R A q)).trans
      (relativeFormsBaseChangeEquiv R T A C q)).symm :=
  congrArg LinearEquiv.symm (relativeFormsBaseChangeEquiv_comp_iso R S T A B C q)
end Projective.GeometricCohomology

set_option backward.isDefEq.respectTransparency false
namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X : Scheme} (pX : X ⟶ Spec (CommRingCat.of R))
example (q : Nat) :
    let e := omegaBaseChangeSelfSpecIso pX
    let pr := pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R R)))
    let ps := pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R R)))
    omegaPullback ps pX e.inv (omegaBaseChangeSelfSpecIso_inv_snd pX) q ≫
      (Scheme.Modules.pullbackId X).inv.app (omega pX q) ≫
      (Scheme.Modules.pullbackCongr e.inv_hom_id).inv.app (omega pX q) ≫
      (Scheme.Modules.pullbackComp e.inv pr).inv.app (omega pX q) =
    (Scheme.Modules.pullback e.inv).map (omegaFlatBaseChange pX R q).inv :=
  omegaFlatBaseChange_inv_self_unit pX q
end Projective.GeometricCohomology

end

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.DifferentialForms
open scoped TensorProduct


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Projective.DifferentialForms Projective.GeometricCohomology
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency true
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

namespace Projective.GeometricCohomology
variable (R S T A B C : Type)
  [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  [Algebra R A] [Algebra R B] [Algebra R C]
  [Algebra S B] [Algebra S C] [Algebra T C]
  [Algebra A B] [Algebra A C] [Algebra B C]
  [IsScalarTower R A B] [IsScalarTower R S B]
  [IsScalarTower S B C] [IsScalarTower S T C]
  [IsScalarTower R A C] [IsScalarTower R T C]
  [IsScalarTower A B C]
  [Algebra.IsPushout R S A B] [Algebra.IsPushout S T B C]

local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))
local notation "k" => Spec.map (CommRingCat.ofHom (algebraMap B C))
local notation "j" => Spec.map (CommRingCat.ofHom (algebraMap A C))
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))

example (q : Nat) :
    letI : Algebra.IsPushout R T A C := consumerCompositePushout R S T A B C
    (Scheme.Modules.pullback k).map (omegaAffineBaseChangeIso R S A B q).hom ≫
      (omegaAffineBaseChangeIso S T B C q).hom =
    (Scheme.Modules.pullbackComp k g).hom.app (omega pA q) ≫
      (Scheme.Modules.pullbackCongr (by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← IsScalarTower.algebraMap_eq] : k ≫ g = j)).hom.app (omega pA q) ≫
        (omegaAffineBaseChangeIso R T A C q).hom :=
  omegaAffineBaseChangeIso_comp R S T A B C q
example (q : Nat) :
    letI : Algebra.IsPushout R T A C := consumerCompositePushout R S T A B C
    (omegaAffineBaseChangeIso S T B C q).inv ≫
      (Scheme.Modules.pullback k).map (omegaAffineBaseChangeIso R S A B q).inv =
    (omegaAffineBaseChangeIso R T A C q).inv ≫
      (Scheme.Modules.pullbackCongr (by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← IsScalarTower.algebraMap_eq] : k ≫ g = j)).inv.app (omega pA q) ≫
        (Scheme.Modules.pullbackComp k g).inv.app (omega pA q) :=
  omegaAffineBaseChangeIso_inv_comp R S T A B C q
example :
    letI : Algebra.IsPushout R T A C := consumerCompositePushout R S T A B C
    let pAffine := Spec.map (CommRingCat.ofHom (algebraMap R A))
    let pB := Spec.map (CommRingCat.ofHom (algebraMap S B))
    let fRS := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let fST := Spec.map (CommRingCat.ofHom (algebraMap S T))
    let psS := pullback.snd pAffine fRS
    let eAB := omegaAffineBaseChangeSpecIso R S A B
    let eBC := omegaAffineBaseChangeSpecIso S T B C
    let eAC := omegaAffineBaseChangeSpecIso R T A C
    let u : pullback pB fST ⟶ pullback psS fST :=
      pullback.lift (pullback.fst pB fST ≫ eAB.hom) (pullback.snd pB fST)
        (by rw [Category.assoc, omegaAffineBaseChangeSpecIso_snd, pullback.condition])
    eBC.hom ≫ u ≫ (omegaBaseChangeCompSpecIso S T pAffine).hom = eAC.hom :=
  omegaAffineBaseChangeSpecIso_comp R S T A B C
end Projective.GeometricCohomology

end

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.DifferentialForms
open scoped TensorProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
open Projective.GeometricCohomology
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X Y : Scheme}

example (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    (baseLinear pX).map ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
        (omegaBaseChangeHom pX S q)) ≫
      (baseLinearPushforwardIso pX (pr ≫ pX) pr rfl (omega ps q)).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) pr.base).map
        (baseLinearRestrictScalarsIso (pr ≫ pX) ps pullback.condition (omega ps q)).hom =
    (baseLinear pX).map (omegaPushforward pX (pr ≫ pX) pr rfl q) ≫
      (baseLinearPushforwardIso pX (pr ≫ pX) pr rfl (omega (pr ≫ pX) q)).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) pr.base).map
        ((baseLinear (pr ≫ pX)).map (omegaRestrictBase (pr ≫ pX) ps pullback.condition q) ≫
          (baseLinearRestrictScalarsIso (pr ≫ pX) ps pullback.condition (omega ps q)).hom) :=
  omegaBaseChangeScalar_factorization pX S q

example (pR : X ⟶ Spec (CommRingCat.of R)) (pS : X ⟶ Spec (CommRingCat.of S))
    (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (j : Y ⟶ X) [IsOpenImmersion j] (q : Nat) :
    (Scheme.Modules.restrictFunctor j).map (omegaRestrictBase pR pS h q) ≫
      (omegaRestrictIso pS j q).hom =
    (omegaRestrictIso pR j q).hom ≫ omegaRestrictBase (j ≫ pR) (j ≫ pS)
      (by rw [Category.assoc, ← h]) q :=
  omegaRestrictBase_open pR pS h j q

example {T : Type} [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) :
    let fRS := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let fST := Spec.map (CommRingCat.ofHom (algebraMap S T))
    let fRT := Spec.map (CommRingCat.ofHom (algebraMap R T))
    let prS := pullback.fst pX fRS
    let psS := pullback.snd pX fRS
    let prST := pullback.fst psS fST
    let psST := pullback.snd psS fST
    let prT := pullback.fst pX fRT
    let psT := pullback.snd pX fRT
    let e := omegaBaseChangeCompSpecIso S T pX
    (Scheme.Modules.pullbackPushforwardAdjunction prS).homEquiv _ _
        (omegaBaseChangeHom pX S q) ≫
      (Scheme.Modules.pushforward prS).map
        ((Scheme.Modules.pullbackPushforwardAdjunction prST).homEquiv _ _
          (omegaBaseChangeHom psS T q)) ≫
      (Scheme.Modules.pushforwardComp prST prS).hom.app (omega psST q) =
    (Scheme.Modules.pullbackPushforwardAdjunction prT).homEquiv _ _
        (omegaBaseChangeHom pX T q) ≫
      (Scheme.Modules.pushforward prT).map
        (omegaPushforward psT psST e.hom (omegaBaseChangeCompSpecIso_snd S T pX) q) ≫
      (Scheme.Modules.pushforwardComp e.hom prT).hom.app (omega psST q) ≫
      (Scheme.Modules.pushforwardCongr (omegaBaseChangeCompSpecIso_fst S T pX)).hom.app
        (omega psST q) :=
  omegaBaseChangeAdjoint_comp S T pX q

example (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) :
    letI : Algebra R R := Algebra.id R
    let f := Spec.map (CommRingCat.ofHom (algebraMap R R))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    let e := omegaBaseChangeSelfSpecIso pX
    (Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
        (omegaBaseChangeHom pX R q) ≫
      (Scheme.Modules.pushforward pr).map
        (omegaPushforward ps pX e.inv (omegaBaseChangeSelfSpecIso_inv_snd pX) q) ≫
      (Scheme.Modules.pushforwardComp e.inv pr).hom.app (omega pX q) ≫
      (Scheme.Modules.pushforwardCongr e.inv_hom_id).hom.app (omega pX q) ≫
      (Scheme.Modules.pushforwardId X).hom.app (omega pX q) = 𝟙 _ :=
  omegaBaseChangeAdjoint_self pX q

end

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.DifferentialForms
open scoped TensorProduct


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency true
namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X : Scheme}


section
variable (S T : Type) [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
  [Algebra R T] [IsScalarTower R S T] (pX : X ⟶ Spec (CommRingCat.of R))
local notation "fRS" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "fST" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "fRT" => Spec.map (CommRingCat.ofHom (algebraMap R T))
local notation "prS" => pullback.fst pX fRS
local notation "psS" => pullback.snd pX fRS
local notation "prST" => pullback.fst psS fST
local notation "psST" => pullback.snd psS fST
local notation "prT" => pullback.fst pX fRT
local notation "psT" => pullback.snd pX fRT
local notation "e" => omegaBaseChangeCompSpecIso S T pX

example (q : Nat) :
    omegaBaseChangeScalarComponent pX S q ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (prS).base).map
        ((sheafCompose (Opens.grothendieckTopology (TopCat.of (pullback pX fRS : Scheme)))
          (ModuleCat.restrictScalars (algebraMap R S))).map
            (omegaBaseChangeScalarComponent psS T q)) =
    (baseLinear pX).map
      ((Scheme.Modules.pullbackPushforwardAdjunction prT).homEquiv _ _
          (omegaBaseChangeHom pX T q) ≫
        (Scheme.Modules.pushforward prT).map
          (omegaPushforward psT psST (e).hom (omegaBaseChangeCompSpecIso_snd S T pX) q) ≫
        (Scheme.Modules.pushforwardComp (e).hom prT).hom.app (omega psST q) ≫
        (Scheme.Modules.pushforwardCongr (omegaBaseChangeCompSpecIso_fst S T pX)).hom.app
          (omega psST q)) ≫
      (baseLinearPushforwardIso pX ((prST ≫ prS) ≫ pX) (prST ≫ prS) rfl _).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (prST ≫ prS).base).map
        ((baseLinearRestrictScalarsIso ((prST ≫ prS) ≫ pX) psST (by
          rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
            Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            ← IsScalarTower.algebraMap_eq]) (omega psST q)).hom ≫
          (sheafCompose_map (Opens.grothendieckTopology (TopCat.of (pullback psS fST : Scheme)))
            (ModuleCat.restrictScalarsComp' (algebraMap R S) (algebraMap S T) (algebraMap R T)
              (IsScalarTower.algebraMap_eq R S T)).hom).app
                ((baseLinear psST).obj (omega psST q))) :=
  omegaBaseChangeScalar_comp S T pX q
end

example (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) :
    letI : Algebra R R := Algebra.id R
    let f := Spec.map (CommRingCat.ofHom (algebraMap R R))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    let e := omegaBaseChangeSelfSpecIso pX
    omegaBaseChangeScalarComponent pX R q ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) pr.base).map
        ((sheafCompose_map (Opens.grothendieckTopology (TopCat.of (pullback pX f : Scheme)))
          (ModuleCat.restrictScalarsId' (algebraMap R R) (by ext; simp)).hom).app
            ((baseLinear ps).obj (omega ps q))) ≫
      (baseLinearPushforwardIso pX ps pr (by
        have hf : f = 𝟙 (Spec (CommRingCat.of R)) := by
          change Spec.map (𝟙 (CommRingCat.of R)) = 𝟙 _
          exact Spec.map_id _
        simpa only [hf, Category.comp_id] using (pullback.condition (f := pX) (g := f)))
          (omega ps q)).inv ≫
      (baseLinear pX).map
        ((Scheme.Modules.pushforward pr).map
          (omegaPushforward ps pX e.inv (omegaBaseChangeSelfSpecIso_inv_snd pX) q) ≫
          (Scheme.Modules.pushforwardComp e.inv pr).hom.app (omega pX q) ≫
          (Scheme.Modules.pushforwardCongr e.inv_hom_id).hom.app (omega pX q) ≫
          (Scheme.Modules.pushforwardId X).hom.app (omega pX q)) = 𝟙 _ :=
  omegaBaseChangeScalar_self pX q
end Projective.GeometricCohomology

end

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.DifferentialForms
open scoped TensorProduct


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency true
open Projective.GeometricCohomology
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X Y : Scheme}

example (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
    (g : X ⟶ Y) (h : g ≫ pY = pX) (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let prY := pullback.fst pY f
    let prX := pullback.fst pX f
    let psY := pullback.snd pY f
    let psX := pullback.snd pX f
    let gS := pullback.lift (prX ≫ g) psX (by rw [Category.assoc, h, pullback.condition])
    let hS : gS ≫ psY = psX := pullback.lift_snd _ _ _
    let hp : gS ≫ prY = prX ≫ g := pullback.lift_fst _ _ _
    (Scheme.Modules.pullbackPushforwardAdjunction prY).homEquiv _ _
        (omegaBaseChangeHom pY S q) ≫
      (Scheme.Modules.pushforward prY).map (omegaPushforward psY psX gS hS q) ≫
      (Scheme.Modules.pushforwardComp gS prY).hom.app (omega psX q) ≫
      (Scheme.Modules.pushforwardCongr hp).hom.app (omega psX q) =
    omegaPushforward pY pX g h q ≫
      (Scheme.Modules.pushforward g).map
        ((Scheme.Modules.pullbackPushforwardAdjunction prX).homEquiv _ _
          (omegaBaseChangeHom pX S q)) ≫
      (Scheme.Modules.pushforwardComp prX g).hom.app (omega psX q) :=
  omegaBaseChangeAdjoint_natural pY pX g h S q

example (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
    (j : X ⟶ Y) [IsOpenImmersion j] (h : j ≫ pY = pX) (q : Nat) :
    omegaPullback pY pX j h q =
      (Scheme.Modules.restrictFunctorIsoPullback j).inv.app (omega pY q) ≫
        (omegaRestrictIso pY j q).hom ≫ eqToHom (congrArg (fun p => omega p q) h) :=
  omegaPullback_open_transport pY pX j h q

example (pR : X ⟶ Spec (CommRingCat.of R)) (pS : X ⟶ Spec (CommRingCat.of S))
    (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (j : Y ⟶ X) [IsOpenImmersion j] (q : Nat) :
    omegaRestrictBase (j ≫ pR) (j ≫ pS) (by rw [Category.assoc, ← h]) q ≫
      (omegaRestrictIso pS j q).inv =
    (omegaRestrictIso pR j q).inv ≫ (Scheme.Modules.restrictFunctor j).map
      (omegaRestrictBase pR pS h q) :=
  omegaRestrictBase_open_inv pR pS h j q

example (pR : X ⟶ Spec (CommRingCat.of R)) (pS : X ⟶ Spec (CommRingCat.of S))
    (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (j : Y ⟶ X) [IsOpenImmersion j] (N : X.Modules) (U : Y.Opens)
    (z : SecR pR N (j ''ᵁ U)) :
    ((baseLinearRestrictScalarsIso (j ≫ pR) (j ≫ pS)
      (by rw [Category.assoc, ← h]) (N.restrict j)).hom.hom.app (op U))
        (baseLinearRestrictSections pR j N U z) =
    baseLinearRestrictSections pS j N U
      (((baseLinearRestrictScalarsIso pR pS h N).hom.hom.app (op (j ''ᵁ U))) z) :=
  baseLinearRestrictScalarsIso_open pR pS h j N U z

example (pR : X ⟶ Spec (CommRingCat.of R)) (pS : X ⟶ Spec (CommRingCat.of S))
    (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (j : Y ⟶ X) [IsOpenImmersion j] (q : Nat) (U : Y.Opens)
    (z : SecR pR (omega pR q) (j ''ᵁ U)) :
    (((baseLinear (j ≫ pR)).map
        (omegaRestrictBase (j ≫ pR) (j ≫ pS) (by rw [Category.assoc, ← h]) q) ≫
      (baseLinearRestrictScalarsIso (j ≫ pR) (j ≫ pS)
        (by rw [Category.assoc, ← h]) (omega (j ≫ pS) q)).hom).hom.app (op U))
      ((((baseLinear (j ≫ pR)).map (omegaRestrictIso pR j q).hom).hom.app (op U))
        (baseLinearRestrictSections pR j (omega pR q) U z)) =
    (((baseLinear (j ≫ pS)).map (omegaRestrictIso pS j q).hom).hom.app (op U))
      (baseLinearRestrictSections pS j (omega pS q) U
        ((((baseLinear pR).map (omegaRestrictBase pR pS h q) ≫
          (baseLinearRestrictScalarsIso pR pS h (omega pS q)).hom).hom.app
            (op (j ''ᵁ U))) z)) :=
  omegaScalarRestriction_open pR pS h j q U z

end

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.DifferentialForms
open scoped TensorProduct


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency true
open Projective.GeometricCohomology
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X Y : Scheme}

example (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
    (g : X ⟶ Y) (h : g ≫ pY = pX) (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let prY := pullback.fst pY f
    let prX := pullback.fst pX f
    let psY := pullback.snd pY f
    let psX := pullback.snd pX f
    let gS := pullback.lift (prX ≫ g) psX (by rw [Category.assoc, h, pullback.condition])
    let hS : gS ≫ psY = psX := pullback.lift_snd _ _ _
    let hp : gS ≫ prY = prX ≫ g := pullback.lift_fst _ _ _
    (baseLinear pY).map
      ((Scheme.Modules.pullbackPushforwardAdjunction prY).homEquiv _ _
          (omegaBaseChangeHom pY S q) ≫
        (Scheme.Modules.pushforward prY).map (omegaPushforward psY psX gS hS q) ≫
        (Scheme.Modules.pushforwardComp gS prY).hom.app (omega psX q) ≫
        (Scheme.Modules.pushforwardCongr hp).hom.app (omega psX q)) ≫
      (baseLinearPushforwardIso pY ((prX ≫ g) ≫ pY) (prX ≫ g) rfl (omega psX q)).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (prX ≫ g).base).map
        (baseLinearRestrictScalarsIso ((prX ≫ g) ≫ pY) psX (by
          rw [Category.assoc, h, pullback.condition]) (omega psX q)).hom =
    ((baseLinear pY).map (omegaPushforward pY pX g h q) ≫
      (baseLinearPushforwardIso pY pX g h (omega pX q)).hom) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g.base).map
        (omegaBaseChangeScalarComponent pX S q) :=
  omegaBaseChangeScalar_natural pY pX g h S q

end

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.DifferentialForms
open scoped TensorProduct


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency true
open Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X Y : Scheme}

example (pX : X ⟶ Spec (CommRingCat.of R)) (j : Y ⟶ X) [IsOpenImmersion j]
    (S : Type) [CommRing S] [Algebra R S] (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let prX := pullback.fst pX f
    let prY := pullback.fst (j ≫ pX) f
    let psX := pullback.snd pX f
    let psY := pullback.snd (j ≫ pX) f
    let jS := pullback.lift (prY ≫ j) psY (by rw [Category.assoc]; exact pullback.condition)
    let sq : IsPullback jS prY prX j := by
      apply IsPullback.of_right (t := (IsPullback.of_hasPullback pX f).flip)
        (s := ?_) (pullback.lift_fst _ _ _)
      rw [pullback.lift_snd]
      exact (IsPullback.of_hasPullback (j ≫ pX) f).flip
    letI : IsOpenImmersion jS := MorphismProperty.of_isPullback sq.flip inferInstance
    let hs : jS ≫ psX = psY := pullback.lift_snd _ _ _
    let hp : jS ≫ prX = prY ≫ j := pullback.lift_fst _ _ _
    (baseLinear pX).map
      ((Scheme.Modules.pullbackPushforwardAdjunction prX).homEquiv _ _
          (omegaBaseChangeHom pX S q) ≫
        (Scheme.Modules.pushforward prX).map
          ((Scheme.Modules.pullbackPushforwardAdjunction jS).homEquiv _ _
            ((Scheme.Modules.restrictFunctorIsoPullback jS).inv.app (omega psX q) ≫
              (omegaRestrictIso psX jS q).hom ≫
              eqToHom (congrArg (fun p => omega p q) hs))) ≫
        (Scheme.Modules.pushforwardComp jS prX).hom.app (omega psY q) ≫
        (Scheme.Modules.pushforwardCongr hp).hom.app (omega psY q)) ≫
      (baseLinearPushforwardIso pX ((prY ≫ j) ≫ pX) (prY ≫ j) rfl (omega psY q)).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (prY ≫ j).base).map
        (baseLinearRestrictScalarsIso ((prY ≫ j) ≫ pX) psY (by
          rw [Category.assoc, pullback.condition]) (omega psY q)).hom =
    ((baseLinear pX).map
      ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
        ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app (omega pX q) ≫
          (omegaRestrictIso pX j q).hom)) ≫
      (baseLinearPushforwardIso pX (j ≫ pX) j rfl (omega (j ≫ pX) q)).hom) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) j.base).map
        (omegaBaseChangeScalarComponent (j ≫ pX) S q) :=
  omegaBaseChangeScalar_open pX j S q

end

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.DifferentialForms
open scoped TensorProduct

namespace Projective.GeometricCohomology
local instance {Z : Scheme} (M : Z.Modules) (U : Z.Opensᵒᵖ) :
    Module (Z.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule
open Projective.DifferentialForms
set_option backward.isDefEq.respectTransparency true
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap S B))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))
example (q : Nat) (b : B) (w : Forms R A q) :
    (omegaAffineBaseChangeIso R S A B q).hom.val.app (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b •
        (show ((Scheme.Modules.pullback g).obj (omega pA q)).val.obj (op ⊤) from
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
            (omega pA q)).val.app (op ⊤) ((omega_affine_sections R A q).symm w))) =
    (omega_affine_sections S B q).symm
      (relativeFormsBaseChangeEquiv R S A B q (b ⊗ₜ[A] w)) :=
  omegaAffineBaseChangeIso_tmul R S A B q b w
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => pullback.fst pA f
local notation "ps" => pullback.snd pA f
local notation "e" => omegaAffineBaseChangeSpecIso R S A B

example (q : Nat) (b : B) (w : Forms R A q) :
    let G := (
      (Scheme.Modules.pullbackCongr (omegaAffineBaseChangeSpecIso_fst R S A B)).inv.app
      (omega pA q) ≫
      (Scheme.Modules.pullbackComp (e).hom pr).inv.app (omega pA q) ≫
      (Scheme.Modules.pullback (e).hom).map (omegaBaseChangeHom pA S q) ≫
      omegaPullback ps pB (e).hom (omegaAffineBaseChangeSpecIso_snd R S A B) q
    )
    G.val.app (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b •
        (show ((Scheme.Modules.pullback g).obj (omega pA q)).val.obj (op ⊤) from
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
            (omega pA q)).val.app (op ⊤) ((omega_affine_sections R A q).symm w))) =
    (omega_affine_sections S B q).symm
      (relativeFormsBaseChangeEquiv R S A B q (b ⊗ₜ[A] w)) :=
  omegaBaseChangeHom_affine_tmul R S A B q b w
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
local instance {Z : Scheme} (M : Z.Modules) (U : Z.Opensᵒᵖ) :
    Module (Z.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule
variable (R S T A B C : Type)
  [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  [Algebra R A] [Algebra R B] [Algebra R C]
  [Algebra S B] [Algebra S C] [Algebra T C]
  [Algebra A B] [Algebra A C] [Algebra B C]
  [IsScalarTower R A B] [IsScalarTower R S B]
  [IsScalarTower S B C] [IsScalarTower S T C]
  [IsScalarTower R A C] [IsScalarTower R T C]
  [IsScalarTower A B C]
  [Algebra.IsPushout R S A B] [Algebra.IsPushout S T B C]




local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap S B))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))
local notation "k" => Spec.map (CommRingCat.ofHom (algebraMap B C))
example (q : Nat) (c : C) (b : B) (w : Forms R A q) :
    letI : Algebra.IsPushout R T A C := consumerCompositePushout R S T A B C
    let GBC := (
      (Scheme.Modules.pullbackCongr (omegaAffineBaseChangeSpecIso_fst S T B C)).inv.app
      (omega (Spec.map (CommRingCat.ofHom (algebraMap S B))) q) ≫
      (Scheme.Modules.pullbackComp (omegaAffineBaseChangeSpecIso S T B C).hom
        (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap S B)))
        (Spec.map (CommRingCat.ofHom (algebraMap S T))))).inv.app
        (omega (Spec.map (CommRingCat.ofHom (algebraMap S B))) q) ≫
      (Scheme.Modules.pullback (omegaAffineBaseChangeSpecIso S T B C).hom).map
      (omegaBaseChangeHom (Spec.map (CommRingCat.ofHom (algebraMap S B))) T q) ≫
      omegaPullback (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap S B)))
        (Spec.map (CommRingCat.ofHom (algebraMap S T))))
        (Spec.map (CommRingCat.ofHom (algebraMap T C))) (omegaAffineBaseChangeSpecIso S T B C).hom
      (omegaAffineBaseChangeSpecIso_snd S T B C) q
    )
    let GAB := (
      (Scheme.Modules.pullbackCongr (omegaAffineBaseChangeSpecIso_fst R S A B)).inv.app
      (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q) ≫
      (Scheme.Modules.pullbackComp (omegaAffineBaseChangeSpecIso R S A B).hom
        (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))))).inv.app
        (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q) ≫
      (Scheme.Modules.pullback (omegaAffineBaseChangeSpecIso R S A B).hom).map
      (omegaBaseChangeHom (Spec.map (CommRingCat.ofHom (algebraMap R A))) S q) ≫
      omegaPullback (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))))
        (Spec.map (CommRingCat.ofHom (algebraMap S B))) (omegaAffineBaseChangeSpecIso R S A B).hom
      (omegaAffineBaseChangeSpecIso_snd R S A B) q
    )
    GBC.val.app (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of C)).inv c •
        (show ((Scheme.Modules.pullback k).obj (omega pB q)).val.obj (op ⊤) from
          ((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app
            (omega pB q)).val.app (op ⊤)
            (GAB.val.app (op ⊤)
              ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b •
                (show ((Scheme.Modules.pullback g).obj (omega pA q)).val.obj (op ⊤) from
                  ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
                    (omega pA q)).val.app (op ⊤) ((omega_affine_sections R A q).symm w)))))) =
    (omega_affine_sections T C q).symm
      (relativeFormsBaseChangeEquiv R T A C q ((c * algebraMap B C b) ⊗ₜ[A] w)) :=
  omegaBaseChangeHom_comp_affine_tmul R S T A B C q c b w
end Projective.GeometricCohomology

end

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.DifferentialForms
open scoped TensorProduct

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency true
variable {R : Type} [CommRing R] {X Y : Scheme}
variable (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
  (j : X ⟶ Y) [IsOpenImmersion j] (h : j ≫ pY = pX)
  (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]
example (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let prY := pullback.fst pY f
    let prX := pullback.fst pX f
    let psY := pullback.snd pY f
    let psX := pullback.snd pX f
    let jS := pullback.lift (prX ≫ j) psX (by rw [Category.assoc, h, pullback.condition])
    let sq : IsPullback jS prX prY j := by
      apply IsPullback.of_right (t := (IsPullback.of_hasPullback pY f).flip)
        (s := ?_) (pullback.lift_fst _ _ _)
      rw [pullback.lift_snd]
      simpa only [h] using (IsPullback.of_hasPullback pX f).flip
    letI : IsOpenImmersion jS := MorphismProperty.of_isPullback sq.flip inferInstance
    let hS : jS ≫ psY = psX := pullback.lift_snd _ _ _
    let hp : jS ≫ prY = prX ≫ j := pullback.lift_fst _ _ _
    (Scheme.Modules.pullback jS).map (omegaFlatBaseChange pY S q).hom ≫
        ((Scheme.Modules.restrictFunctorIsoPullback jS).inv.app (omega psY q) ≫
      (omegaRestrictIso psY jS q).hom ≫ eqToHom (congrArg (fun p => omega p q) hS)) =
      (Scheme.Modules.pullbackComp jS prY).hom.app (omega pY q) ≫
        (Scheme.Modules.pullbackCongr hp).hom.app (omega pY q) ≫
          (Scheme.Modules.pullbackComp prX j).inv.app (omega pY q) ≫
            (Scheme.Modules.pullback prX).map
            (((Scheme.Modules.restrictFunctorIsoPullback j).inv.app (omega pY q) ≫
                (omegaRestrictIso pY j q).hom ≫ eqToHom (congrArg (fun p => omega p q) h))) ≫
              (omegaFlatBaseChange pX S q).hom :=
  omegaFlatBaseChange_open pY pX j h S q
example (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let prY := pullback.fst pY f
    let prX := pullback.fst pX f
    let psY := pullback.snd pY f
    let psX := pullback.snd pX f
    let jS := pullback.lift (prX ≫ j) psX (by rw [Category.assoc, h, pullback.condition])
    let sq : IsPullback jS prX prY j := by
      apply IsPullback.of_right (t := (IsPullback.of_hasPullback pY f).flip)
        (s := ?_) (pullback.lift_fst _ _ _)
      rw [pullback.lift_snd]
      simpa only [h] using (IsPullback.of_hasPullback pX f).flip
    letI : IsOpenImmersion jS := MorphismProperty.of_isPullback sq.flip inferInstance
    let hS : jS ≫ psY = psX := pullback.lift_snd _ _ _
    let hp : jS ≫ prY = prX ≫ j := pullback.lift_fst _ _ _
    ((Scheme.Modules.restrictFunctorIsoPullback jS).inv.app (omega psY q) ≫
      (omegaRestrictIso psY jS q).hom ≫ eqToHom (congrArg (fun p => omega p q) hS)) ≫
        (omegaFlatBaseChange pX S q).inv =
      (Scheme.Modules.pullback jS).map (omegaFlatBaseChange pY S q).inv ≫
        (Scheme.Modules.pullbackComp jS prY).hom.app (omega pY q) ≫
          (Scheme.Modules.pullbackCongr hp).hom.app (omega pY q) ≫
            (Scheme.Modules.pullbackComp prX j).inv.app (omega pY q) ≫
              (Scheme.Modules.pullback prX).map
              (((Scheme.Modules.restrictFunctorIsoPullback j).inv.app (omega pY q) ≫
                (omegaRestrictIso pY j q).hom ≫ eqToHom (congrArg (fun p => omega p q) h))) :=
  omegaFlatBaseChange_inv_open pY pX j h S q
end Projective.GeometricCohomology

end

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.DifferentialForms
open scoped TensorProduct

namespace Projective.GeometricCohomology
variable {A : Type} [CommRing A]
example (M : ModuleCat A) (p q : Nat) :
    sheafExteriorWedge (tilde (R := CommRingCat.of A) M) p q ≫
      (sheafExteriorTildeIso M (p + q)).hom =
    sheafTensorMap (sheafExteriorTildeIso M p).hom (sheafExteriorTildeIso M q).hom ≫
      (sheafTensorTildeIso (M.exteriorPower p) (M.exteriorPower q)).hom ≫
        tilde.map (ModuleCat.ofHom (TensorProduct.lift
          (DirectSum.gMulLHom A (fun i : Nat => ⋀[A]^i M)))) :=
  sheafExteriorTildeIso_wedge M p q
example (M : ModuleCat A) (p q : Nat) :
    sheafTensorMap (sheafExteriorTildeIso M p).inv (sheafExteriorTildeIso M q).inv ≫
      sheafExteriorWedge (tilde (R := CommRingCat.of A) M) p q =
    (sheafTensorTildeIso (M.exteriorPower p) (M.exteriorPower q)).hom ≫
      tilde.map (ModuleCat.ofHom (TensorProduct.lift
        (DirectSum.gMulLHom A (fun i : Nat => ⋀[A]^i M)))) ≫
          (sheafExteriorTildeIso M (p + q)).inv :=
  sheafExteriorTildeIso_inv_wedge M p q
end Projective.GeometricCohomology

end

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.DifferentialForms
open scoped TensorProduct

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency true
variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (S : Type) [CommRing S] [Algebra R S]
  [Module.Flat R S]
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => pullback.fst pX f
local notation "ps" => pullback.snd pX f

example :
    omegaBaseChangeHom pX S 1 ≫ (omegaOneIso ps).hom =
      (Scheme.Modules.pullback pr).map (omegaOneIso pX).hom ≫
        cotangentPullback pX (pr ≫ pX) pr rfl ≫
          cotangentRestrictBase (pr ≫ pX) ps pullback.condition :=
  omegaBaseChangeHom_one pX S
example (q : Nat) :
    (Scheme.Modules.pullback pr).map
        (sheafExteriorMapIso (omegaOneIso pX) q).hom ≫ omegaBaseChangeHom pX S q =
      (sheafExteriorPullbackIso pr (omega pX 1) q).hom ≫
        sheafExteriorMap (omegaBaseChangeHom pX S 1) q ≫
          (sheafExteriorMapIso (omegaOneIso ps) q).hom :=
  omegaBaseChangeHom_exterior_one pX S q
example (q : Nat) :
    sheafExteriorMap (omegaFlatBaseChange pX S 1).inv q ≫
      (sheafExteriorPullbackIso pr (omega pX 1) q).inv ≫
        (Scheme.Modules.pullback pr).map (sheafExteriorMapIso (omegaOneIso pX) q).hom =
    (sheafExteriorMapIso (omegaOneIso ps) q).hom ≫ (omegaFlatBaseChange pX S q).inv :=
  omegaFlatBaseChange_inv_exterior_one pX S q
end Projective.GeometricCohomology

end

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.DifferentialForms
open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X : Scheme}
variable (pX : X ⟶ Spec (CommRingCat.of R)) (S : Type) [CommRing S] [Algebra R S]
example :
    sheafExteriorMap (omegaOneIso pX).hom 0 ≫ (omegaZeroIso pX).hom =
      (sheafExteriorZeroIso (omega pX 1)).hom := sheafExteriorMap_zero _

example :
    (sheafExteriorMapIso (omegaOneIso pX) 0).inv ≫
        (sheafExteriorZeroIso (omega pX 1)).hom = (omegaZeroIso pX).hom := by
  apply (cancel_epi (sheafExteriorMapIso (omegaOneIso pX) 0).hom).1
  simp only [Iso.hom_inv_id_assoc]
  change (sheafExteriorZeroIso (omega pX 1)).hom =
    sheafExteriorMap (omegaOneIso pX).hom 0 ≫
      (sheafExteriorZeroIso (cotangentSheaf pX)).hom
  exact (sheafExteriorMap_zero (omegaOneIso pX).hom).symm

example [Module.Flat R S] (q : Nat) :
    let pr := pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S)))
    let ps := pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (Scheme.Modules.pullback pr).mapIso (sheafExteriorMapIso (omegaOneIso pX) q) ≪≫
        omegaFlatBaseChange pX S q =
      sheafExteriorPullbackIso pr (omega pX 1) q ≪≫
        sheafExteriorMapIso (omegaFlatBaseChange pX S 1) q ≪≫
          sheafExteriorMapIso (omegaOneIso ps) q := by
  apply Iso.ext
  exact omegaBaseChangeHom_exterior_one pX S q

example (pZ : X ⟶ Spec (CommRingCat.of (ZMod 1))) (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap (ZMod 1) (ZMod 1)))
    let pr := pullback.fst pZ f
    let ps := pullback.snd pZ f
    (Scheme.Modules.pullback pr).map (sheafExteriorMap (omegaOneIso pZ).hom q) ≫
        omegaBaseChangeHom pZ (ZMod 1) q =
      (sheafExteriorPullbackIso pr (omega pZ 1) q).hom ≫
        sheafExteriorMap (omegaBaseChangeHom pZ (ZMod 1) 1) q ≫
          sheafExteriorMap (omegaOneIso ps).hom q := omegaBaseChangeHom_exterior_one pZ (ZMod 1) q

example (pZ : X ⟶ Spec (CommRingCat.of (ZMod 2))) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (ZMod 2)))
    let pr := pullback.fst pZ f
    let ps := pullback.snd pZ f
    (Scheme.Modules.pullback pr).map (sheafExteriorMap (omegaOneIso pZ).hom 2) ≫
        omegaBaseChangeHom pZ (ZMod 2) 2 =
      (sheafExteriorPullbackIso pr (omega pZ 1) 2).hom ≫
        sheafExteriorMap (omegaBaseChangeHom pZ (ZMod 2) 1) 2 ≫
          sheafExteriorMap (omegaOneIso ps).hom 2 := omegaBaseChangeHom_exterior_one pZ (ZMod 2) 2

end Projective.GeometricCohomology

end

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.DifferentialForms
open scoped TensorProduct

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))

example (M : ModuleCat A) [IsOpenImmersion g] :
    (tilde (R := CommRingCat.of A) M).restrict g ≅
      tilde (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M)) :=
  sheafTildeRestrictIso A B M
example (M : ModuleCat A) [IsOpenImmersion g]
    (U : (Spec (CommRingCat.of B)).Opens) (m : M) :
    (sheafTildeRestrictIso A B M).hom.val.app (op U)
      (((tilde (R := CommRingCat.of A) M).restrictAppIso g U).inv
        (tilde.toOpen (R := CommRingCat.of A) M (g ''ᵁ U) m)) =
    tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M)) U (1 ⊗ₜ[A] m) :=
  sheafTildeRestrictIso_hom_toOpen A B M U m
example (M : ModuleCat A) [IsOpenImmersion g]
    (U : (Spec (CommRingCat.of B)).Opens) (m : M) :
    (sheafTildeRestrictIso A B M).inv.val.app (op U)
      (tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] M)) U (1 ⊗ₜ[A] m)) =
    ((tilde (R := CommRingCat.of A) M).restrictAppIso g U).inv
      (tilde.toOpen (R := CommRingCat.of A) M (g ''ᵁ U) m) :=
  sheafTildeRestrictIso_inv_toOpen A B M U m
end Projective.GeometricCohomology

end

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))
example (M N : ModuleCat A) [IsOpenImmersion g] :
    (Scheme.Modules.restrictFunctor g).map (sheafTensorTildeIso M N).hom ≫
      (sheafTildeRestrictIso A B (ModuleCat.of A (M ⊗[A] N))).hom =
    (sheafTensorRestrictIso g (tilde (R := CommRingCat.of A) M)
      (tilde (R := CommRingCat.of A) N)).hom ≫
    sheafTensorMap (sheafTildeRestrictIso A B M).hom (sheafTildeRestrictIso A B N).hom ≫
    (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] M))
      (ModuleCat.of B (B ⊗[A] N))).hom ≫
    tilde.map (R := CommRingCat.of B)
      (TensorProduct.AlgebraTensorModule.distribBaseChange A B M N).symm.toModuleIso.hom :=
  sheafTensorTildeIso_open A B M N
example (M N : ModuleCat A) [IsOpenImmersion g] :
    (sheafTildeRestrictIso A B (ModuleCat.of A (M ⊗[A] N))).inv ≫
      (Scheme.Modules.restrictFunctor g).map (sheafTensorTildeIso M N).inv =
    tilde.map (R := CommRingCat.of B)
      (TensorProduct.AlgebraTensorModule.distribBaseChange A B M N).toModuleIso.hom ≫
    (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] M))
      (ModuleCat.of B (B ⊗[A] N))).inv ≫
    sheafTensorMap (sheafTildeRestrictIso A B M).inv (sheafTildeRestrictIso A B N).inv ≫
    (sheafTensorRestrictIso g (tilde (R := CommRingCat.of A) M)
      (tilde (R := CommRingCat.of A) N)).inv :=
  sheafTensorTildeIso_inv_open A B M N
end Projective.GeometricCohomology

end

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))
example (M : ModuleCat A) [IsOpenImmersion g] (q : Nat) :
    (Scheme.Modules.restrictFunctor g).map (sheafExteriorTildeIso M q).hom ≫
      (sheafTildeRestrictIso A B (M.exteriorPower q)).hom =
    (sheafExteriorRestrictIso g (tilde (R := CommRingCat.of A) M) q).hom ≫
    sheafExteriorMap (sheafTildeRestrictIso A B M).hom q ≫
    (sheafExteriorTildeIso (ModuleCat.of B (B ⊗[A] M)) q).hom ≫
    tilde.map (R := CommRingCat.of B) (ExteriorBaseChange.equiv A B M q).toModuleIso.hom :=
  sheafExteriorTildeIso_open A B M q
example (M : ModuleCat A) [IsOpenImmersion g] (q : Nat) :
    (sheafTildeRestrictIso A B (M.exteriorPower q)).inv ≫
      (Scheme.Modules.restrictFunctor g).map (sheafExteriorTildeIso M q).inv =
    tilde.map (R := CommRingCat.of B)
      (ExteriorBaseChange.equiv A B M q).symm.toModuleIso.hom ≫
    (sheafExteriorTildeIso (ModuleCat.of B (B ⊗[A] M)) q).inv ≫
    sheafExteriorMap (sheafTildeRestrictIso A B M).inv q ≫
    (sheafExteriorRestrictIso g (tilde (R := CommRingCat.of A) M) q).inv :=
  sheafExteriorTildeIso_inv_open A B M q
end Projective.GeometricCohomology

end

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))
example {M N : ModuleCat A} [IsOpenImmersion g] (a : M ⟶ N) :
    (Scheme.Modules.restrictFunctor g).map (tilde.map (R := CommRingCat.of A) a) ≫
      (sheafTildeRestrictIso A B N).hom =
    (sheafTildeRestrictIso A B M).hom ≫
      tilde.map (R := CommRingCat.of B) (ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B) a.hom)) :=
  sheafTildeRestrictIso_natural A B a
end Projective.GeometricCohomology
end

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
example (M N : ModuleCat A) (a : M ⟶ N)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    (sheafTildeRestrictIso A B M).inv ≫
      (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
      (tilde.map (R := CommRingCat.of A) a) =
    tilde.map (R := CommRingCat.of B)
      (ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B) a.hom)) ≫
      (sheafTildeRestrictIso A B N).inv :=
  sheafTildeRestrictIso_inv_natural A B a

example [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    (tildeSelf (R := CommRingCat.of B)).inv ≫
      tilde.map (R := CommRingCat.of B)
        (TensorProduct.AlgebraTensorModule.rid A B B).toModuleIso.inv ≫
      (sheafTildeRestrictIso A B (ModuleCat.of A A)).inv =
    (Scheme.Modules.restrictUnitIso
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).inv ≫
      (Scheme.Modules.restrictFunctor
        (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (tildeSelf (R := CommRingCat.of A)).inv :=
  sheafTildeRestrictIso_inv_unit A B

private theorem probeSelfMapEq (C : Type) [CommRing C] :
    Spec.map (CommRingCat.ofHom (algebraMap C C)) = 𝟙 (Spec (CommRingCat.of C)) := by
  change Spec.map (𝟙 (CommRingCat.of C)) = _
  exact Spec.map_id _

local instance probeSelfOpen (C : Type) [CommRing C] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap C C))) := by
  rw [probeSelfMapEq C]
  infer_instance


example (M : ModuleCat A) :
    (sheafTildeRestrictIso A A M).hom ≫
      tilde.map (R := CommRingCat.of A) (TensorProduct.lid A M).toModuleIso.hom =
    ((Scheme.Modules.restrictFunctorCongr (probeSelfMapEq A)).app
      (tilde (R := CommRingCat.of A) M)).hom ≫
      Scheme.Modules.restrictFunctorId.hom.app (tilde (R := CommRingCat.of A) M) :=
  sheafTildeRestrictIso_id A M

example (M : ModuleCat A) :
    tilde.map (R := CommRingCat.of A) (TensorProduct.lid A M).toModuleIso.inv ≫
      (sheafTildeRestrictIso A A M).inv =
    Scheme.Modules.restrictFunctorId.inv.app (tilde (R := CommRingCat.of A) M) ≫
      ((Scheme.Modules.restrictFunctorCongr (probeSelfMapEq A)).app
        (tilde (R := CommRingCat.of A) M)).inv :=
  sheafTildeRestrictIso_inv_id A M

variable (C : Type) [CommRing C] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

private theorem probeTowerSpec : (Spec.map (CommRingCat.ofHom (algebraMap B C))) ≫
    (Spec.map (CommRingCat.ofHom (algebraMap A B))) =
    (Spec.map (CommRingCat.ofHom (algebraMap A C))) := by
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact (IsScalarTower.algebraMap_apply A B C a).symm

private theorem probeTowerOpen [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B C)))] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A C))) := by
  rw [← probeTowerSpec A B C]
  infer_instance

example (M : ModuleCat A) [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B C)))] :
    letI := probeTowerOpen A B C
    ((Scheme.Modules.restrictFunctorCongr (probeTowerSpec A B C).symm).app
      (tilde (R := CommRingCat.of A) M)).hom ≫
    (Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap B C)))
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).hom.app (tilde (R := CommRingCat.of A) M) ≫
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap B C)))).map
    (sheafTildeRestrictIso A B M).hom ≫
    (sheafTildeRestrictIso B C (ModuleCat.of B (B ⊗[A] M))).hom ≫
    tilde.map (R := CommRingCat.of C)
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C M).toModuleIso.hom =
    (sheafTildeRestrictIso A C M).hom :=
  sheafTildeRestrictIso_comp A B C M

example (M : ModuleCat A)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B C)))] :
    letI := probeTowerOpen A B C
    (sheafTildeRestrictIso A C M).inv =
    tilde.map (R := CommRingCat.of C)
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C M).toModuleIso.inv ≫
    (sheafTildeRestrictIso B C (ModuleCat.of B (B ⊗[A] M))).inv ≫
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap B C)))).map
    (sheafTildeRestrictIso A B M).inv ≫
    (Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap B C)))
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).inv.app (tilde (R := CommRingCat.of A) M) ≫
    ((Scheme.Modules.restrictFunctorCongr (probeTowerSpec A B C).symm).app
      (tilde (R := CommRingCat.of A) M)).inv :=
  sheafTildeRestrictIso_inv_comp A B C M

end Projective.GeometricCohomology
end

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))
example {M N : ModuleCat A} [IsOpenImmersion g] (a : M ⟶ N) :
    (Scheme.Modules.restrictFunctor g).map (tilde.map (R := CommRingCat.of A) a) ≫
      (sheafTildeRestrictIso A B N).hom =
    (sheafTildeRestrictIso A B M).hom ≫
      tilde.map (R := CommRingCat.of B) (ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B) a.hom)) :=
  sheafTildeRestrictIso_natural A B a
example [IsOpenImmersion g] :
    (sheafTildeRestrictIso A B (ModuleCat.of A A)).hom ≫
      tilde.map (R := CommRingCat.of B)
        (TensorProduct.AlgebraTensorModule.rid A B B).toModuleIso.hom ≫
      (tildeSelf (R := CommRingCat.of B)).hom =
    (Scheme.Modules.restrictFunctor g).map (tildeSelf (R := CommRingCat.of A)).hom ≫
      (Scheme.Modules.restrictUnitIso g).hom :=
  sheafTildeRestrictIso_unit A B
end Projective.GeometricCohomology
end


noncomputable section
open CategoryTheory AlgebraicGeometry Opposite ExteriorAlgebra
open scoped TensorProduct
namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

example {X : Scheme} (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] (F G : X.Modules)
    (M N : ModuleCat A)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M)
    (eG : G.restrict i ≅ tilde (R := CommRingCat.of A) N) :
    (Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) i).hom.app
    (sheafTensor F G) ≫
      (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        ((sheafTensorRestrictIso i F G).hom ≫ sheafTensorMap eF.hom eG.hom ≫
          (sheafTensorTildeIso M N).hom) ≫
      (sheafTildeRestrictIso A B (ModuleCat.of A (M ⊗[A] N))).hom =
    (sheafTensorRestrictIso ((Spec.map (CommRingCat.ofHom (algebraMap A B))) ≫ i) F G).hom ≫
      sheafTensorMap
        ((Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap A B)))
          i).hom.app F ≫
          (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
          eF.hom ≫ (sheafTildeRestrictIso A B M).hom)
        ((Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap A B)))
          i).hom.app G ≫
          (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
          eG.hom ≫ (sheafTildeRestrictIso A B N).hom) ≫
      (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] M)) (ModuleCat.of B (B ⊗[A] N))).hom ≫
      tilde.map (R := CommRingCat.of B)
        (TensorProduct.AlgebraTensorModule.distribBaseChange A B M N).symm.toModuleIso.hom :=
  sheafTensorTildeIso_chart A B i F G M N eF eG

example {X : Scheme} (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] (F : X.Modules)
    (M : ModuleCat A) (q : Nat)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :
    (Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) i).hom.app
    (sheafExterior F q) ≫
      (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        ((sheafExteriorRestrictIso i F q).hom ≫ sheafExteriorMap eF.hom q ≫
          (sheafExteriorTildeIso M q).hom) ≫
      (sheafTildeRestrictIso A B (M.exteriorPower q)).hom =
    (sheafExteriorRestrictIso ((Spec.map (CommRingCat.ofHom (algebraMap A B))) ≫ i) F q).hom ≫
      sheafExteriorMap
        ((Scheme.Modules.restrictFunctorComp (Spec.map (CommRingCat.ofHom (algebraMap A B)))
          i).hom.app F ≫
          (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
          eF.hom ≫ (sheafTildeRestrictIso A B M).hom) q ≫
      (sheafExteriorTildeIso (ModuleCat.of B (B ⊗[A] M)) q).hom ≫
      tilde.map (R := CommRingCat.of B)
        (Projective.ExteriorBaseChange.equiv A B M q).toModuleIso.hom :=
  sheafExteriorTildeIso_chart A B i F M q eF

example {X Y Z : Scheme} (i : Y ⟶ X) (j : Z ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion j] (x : X)
    (hx : x ∈ i.opensRange ⊓ j.opensRange) :
    ∃ (C : CommRingCat) (w : Spec C ⟶ X) (k : Spec C ⟶ Y) (l : Spec C ⟶ Z),
      IsOpenImmersion w ∧ IsOpenImmersion k ∧ IsOpenImmersion l ∧
      x ∈ Set.range w ∧ k ≫ i = w ∧ l ≫ j = w :=
  exists_affine_common_refinement i j x hx

end Projective.GeometricCohomology
end


noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology
open scoped TensorProduct
namespace IndependentCommonCharts
variable (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A C] [Algebra B C]
variable {X : Scheme} (i : Spec (CommRingCat.of A) ⟶ X)
  (j : Spec (CommRingCat.of B) ⟶ X)
variable [IsOpenImmersion i] [IsOpenImmersion j]
variable [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A C)))]
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B C)))]
variable (h : Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ i =
  Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ j)
example (F : X.Modules) (M : ModuleCat A) (N : ModuleCat B)
    (a : F.restrict i ≅ tilde (R := CommRingCat.of A) M)
    (b : F.restrict j ≅ tilde (R := CommRingCat.of B) N) :
    tilde (R := CommRingCat.of C) (ModuleCat.of C (C ⊗[A] M)) ≅
      tilde (R := CommRingCat.of C) (ModuleCat.of C (C ⊗[B] N)) :=
  sheafTildeChartTransitionIso A B C i j h F M N a b

example (F G : X.Modules)
    (M N : ModuleCat A) (M' N' : ModuleCat B)
    (aF : F.restrict i ≅ tilde (R := CommRingCat.of A) M)
    (aG : G.restrict i ≅ tilde (R := CommRingCat.of A) N)
    (bF : F.restrict j ≅ tilde (R := CommRingCat.of B) M')
    (bG : G.restrict j ≅ tilde (R := CommRingCat.of B) N') :
    sheafTensorAffineChartIso C (Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ i) F G
      (ModuleCat.of C (C ⊗[A] M)) (ModuleCat.of C (C ⊗[A] N))
      (sheafTildeRefinedChartIso A C i F M aF) (sheafTildeRefinedChartIso A C i G N aG) ≪≫
    (sheafTensorTildeIso (ModuleCat.of C (C ⊗[A] M))
      (ModuleCat.of C (C ⊗[A] N))).symm ≪≫
    sheafTensorMapIso (sheafTildeChartTransitionIso A B C i j h F M M' aF bF)
      (sheafTildeChartTransitionIso A B C i j h G N N' aG bG) ≪≫
    sheafTensorTildeIso (ModuleCat.of C (C ⊗[B] M')) (ModuleCat.of C (C ⊗[B] N')) =
    (Scheme.Modules.restrictFunctorCongr h).app (sheafTensor F G) ≪≫
    sheafTensorAffineChartIso C (Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ j) F G
      (ModuleCat.of C (C ⊗[B] M')) (ModuleCat.of C (C ⊗[B] N'))
      (sheafTildeRefinedChartIso B C j F M' bF) (sheafTildeRefinedChartIso B C j G N' bG) :=
  sheafTensorTildeIso_common_refinement A B C i j h F G M N M' N' aF aG bF bG

example (F : X.Modules)
    (M : ModuleCat A) (M' : ModuleCat B) (q : Nat)
    (aF : F.restrict i ≅ tilde (R := CommRingCat.of A) M)
    (bF : F.restrict j ≅ tilde (R := CommRingCat.of B) M') :
    sheafExteriorAffineChartIso C (Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ i) F
      (ModuleCat.of C (C ⊗[A] M)) q (sheafTildeRefinedChartIso A C i F M aF) ≪≫
    (sheafExteriorTildeIso (ModuleCat.of C (C ⊗[A] M)) q).symm ≪≫
    sheafExteriorMapIso (sheafTildeChartTransitionIso A B C i j h F M M' aF bF) q ≪≫
    sheafExteriorTildeIso (ModuleCat.of C (C ⊗[B] M')) q =
    (Scheme.Modules.restrictFunctorCongr h).app (sheafExterior F q) ≪≫
    sheafExteriorAffineChartIso C (Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ j) F
      (ModuleCat.of C (C ⊗[B] M')) q (sheafTildeRefinedChartIso B C j F M' bF) :=
  sheafExteriorTildeIso_common_refinement A B C i j h F M M' q aF bF

example (F G : X.Modules)
    (M N : ModuleCat A) (M' N' : ModuleCat B)
    (aF : F.restrict i ≅ tilde (R := CommRingCat.of A) M)
    (aG : G.restrict i ≅ tilde (R := CommRingCat.of A) N)
    (bF : F.restrict j ≅ tilde (R := CommRingCat.of B) M')
    (bG : G.restrict j ≅ tilde (R := CommRingCat.of B) N') :
    (sheafTensorAffineChartIso C (Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ i) F G
      (ModuleCat.of C (C ⊗[A] M)) (ModuleCat.of C (C ⊗[A] N))
      (sheafTildeRefinedChartIso A C i F M aF) (sheafTildeRefinedChartIso A C i G N aG) ≪≫
    (sheafTensorTildeIso (ModuleCat.of C (C ⊗[A] M))
      (ModuleCat.of C (C ⊗[A] N))).symm ≪≫
    sheafTensorMapIso (sheafTildeChartTransitionIso A B C i j h F M M' aF bF)
      (sheafTildeChartTransitionIso A B C i j h G N N' aG bG) ≪≫
    sheafTensorTildeIso (ModuleCat.of C (C ⊗[B] M')) (ModuleCat.of C (C ⊗[B] N'))).inv =
    ((Scheme.Modules.restrictFunctorCongr h).app (sheafTensor F G) ≪≫
    sheafTensorAffineChartIso C (Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ j) F G
      (ModuleCat.of C (C ⊗[B] M')) (ModuleCat.of C (C ⊗[B] N'))
      (sheafTildeRefinedChartIso B C j F M' bF) (sheafTildeRefinedChartIso B C j G N' bG)).inv :=
  congrArg Iso.inv (sheafTensorTildeIso_common_refinement A B C i j h F G M N M' N' aF aG bF bG)

example (F : X.Modules)
    (M : ModuleCat A) (M' : ModuleCat B) (q : Nat)
    (aF : F.restrict i ≅ tilde (R := CommRingCat.of A) M)
    (bF : F.restrict j ≅ tilde (R := CommRingCat.of B) M') :
    (sheafExteriorAffineChartIso C (Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ i) F
      (ModuleCat.of C (C ⊗[A] M)) q (sheafTildeRefinedChartIso A C i F M aF) ≪≫
    (sheafExteriorTildeIso (ModuleCat.of C (C ⊗[A] M)) q).symm ≪≫
    sheafExteriorMapIso (sheafTildeChartTransitionIso A B C i j h F M M' aF bF) q ≪≫
    sheafExteriorTildeIso (ModuleCat.of C (C ⊗[B] M')) q).inv =
    ((Scheme.Modules.restrictFunctorCongr h).app (sheafExterior F q) ≪≫
    sheafExteriorAffineChartIso C (Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ j) F
      (ModuleCat.of C (C ⊗[B] M')) q (sheafTildeRefinedChartIso B C j F M' bF)).inv :=
  congrArg Iso.inv (sheafExteriorTildeIso_common_refinement A B C i j h F M M' q aF bF)
end IndependentCommonCharts
end

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite ExteriorAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

namespace Projective.GeometricCohomology
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
variable {X : Scheme} (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
example (M : ModuleCat A) (p q : Nat)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    let mu : (M.exteriorPower p ⊗[A] M.exteriorPower q) →ₗ[A] M.exteriorPower (p + q) :=
      TensorProduct.lift (DirectSum.gMulLHom A (fun n : Nat => ⋀[A]^n M) (i := p) (j := q))
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafExteriorWedge (tilde (R := CommRingCat.of A) M) p q) ≫
      (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafExteriorTildeIso M (p + q)).hom ≫
      (sheafTildeRestrictIso A B (M.exteriorPower (p + q))).hom =
    (sheafTensorRestrictIso (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (sheafExterior (tilde (R := CommRingCat.of A) M) p)
      (sheafExterior (tilde (R := CommRingCat.of A) M) q)).hom ≫
    sheafTensorMap
      ((Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafExteriorTildeIso M p).hom ≫ (sheafTildeRestrictIso A B (M.exteriorPower p)).hom)
      ((Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafExteriorTildeIso M q).hom ≫ (sheafTildeRestrictIso A B (M.exteriorPower q)).hom) ≫
    (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] M.exteriorPower p))
      (ModuleCat.of B (B ⊗[A] M.exteriorPower q))).hom ≫
    tilde.map (R := CommRingCat.of B)
      (TensorProduct.AlgebraTensorModule.distribBaseChange A B (M.exteriorPower p)
        (M.exteriorPower q)).symm.toModuleIso.hom ≫
    tilde.map (R := CommRingCat.of B) (ModuleCat.ofHom
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B) mu)) :=
  sheafExteriorTildeIso_open_wedge A B M p q

example (M : ModuleCat A) (p q : Nat)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    let mu : (M.exteriorPower p ⊗[A] M.exteriorPower q) →ₗ[A] M.exteriorPower (p + q) :=
      TensorProduct.lift (DirectSum.gMulLHom A (fun n : Nat => ⋀[A]^n M) (i := p) (j := q))
    (sheafExteriorTildeWedgeRestrictionIso A B M p q).inv ≫
      (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafExteriorWedge (tilde (R := CommRingCat.of A) M) p q) =
    tilde.map (R := CommRingCat.of B) (ModuleCat.ofHom
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B) mu)) ≫
      (sheafExteriorTildeRestrictionIso A B M (p + q)).inv :=
  sheafExteriorTildeIso_inv_open_wedge A B M p q

example (F : X.Modules) (M : ModuleCat A) (p q : Nat)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :
    (Scheme.Modules.restrictFunctor i).map (sheafExteriorWedge F p q) ≫
      (sheafExteriorAffineChartIso A i F M (p + q) eF).hom =
    (sheafExteriorTildeWedgeChartIso A i F M p q eF).hom ≫
      tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.lift
        (DirectSum.gMulLHom A (fun n : Nat => ⋀[A]^n M) (i := p) (j := q)))) :=
  sheafExteriorTildeIso_chart_wedge A i F M p q eF

example (F : X.Modules) (M : ModuleCat A) (p q : Nat)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :
    (sheafExteriorTildeWedgeChartIso A i F M p q eF).inv ≫
      (Scheme.Modules.restrictFunctor i).map (sheafExteriorWedge F p q) =
    tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.lift
      (DirectSum.gMulLHom A (fun n : Nat => ⋀[A]^n M) (i := p) (j := q)))) ≫
      (sheafExteriorAffineChartIso A i F M (p + q) eF).inv :=
  sheafExteriorTildeIso_inv_chart_wedge A i F M p q eF
end Projective.GeometricCohomology
end

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite ExteriorAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

example (M : ModuleCat A)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafExteriorTildeIso M 0).hom ≫
      (sheafTildeRestrictIso A B (M.exteriorPower 0)).hom ≫
      tilde.map (R := CommRingCat.of B) (ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B)
          (exteriorPower.zeroEquiv A M).toModuleIso.hom.hom)) ≫
      tilde.map (R := CommRingCat.of B)
        (TensorProduct.AlgebraTensorModule.rid A B B).toModuleIso.hom ≫
      (tildeSelf (R := CommRingCat.of B)).hom =
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafExteriorZeroIso (tilde (R := CommRingCat.of A) M)).hom ≫
      (Scheme.Modules.restrictUnitIso (Spec.map (CommRingCat.ofHom (algebraMap A B)))).hom :=
  sheafExteriorTildeIso_open_zero A B M

example (M : ModuleCat A)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafExteriorTildeIso M 1).hom ≫
      (sheafTildeRestrictIso A B (M.exteriorPower 1)).hom ≫
      tilde.map (R := CommRingCat.of B) (ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B)
          (exteriorPower.oneEquiv A M).toModuleIso.hom.hom)) =
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (sheafExteriorOneIso (tilde (R := CommRingCat.of A) M)).hom ≫
      (sheafTildeRestrictIso A B M).hom :=
  sheafExteriorTildeIso_open_one A B M
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable (A : Type) [CommRing A] {X : Scheme}
  (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
set_option backward.isDefEq.respectTransparency false

example (F : X.Modules) (M : ModuleCat A)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :
    (sheafExteriorAffineChartIso A i F M 0 eF).hom ≫
      tilde.map (R := CommRingCat.of A) (exteriorPower.zeroEquiv A M).toModuleIso.hom ≫
      (tildeSelf (R := CommRingCat.of A)).hom =
    (Scheme.Modules.restrictFunctor i).map (sheafExteriorZeroIso F).hom ≫
      (Scheme.Modules.restrictUnitIso i).hom :=
  sheafExteriorTildeIso_chart_zero A i F M eF
example (F : X.Modules) (M : ModuleCat A)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :
    (sheafExteriorAffineChartIso A i F M 1 eF).hom ≫
      tilde.map (R := CommRingCat.of A) (exteriorPower.oneEquiv A M).toModuleIso.hom =
    (Scheme.Modules.restrictFunctor i).map (sheafExteriorOneIso F).hom ≫ eF.hom :=
  sheafExteriorTildeIso_chart_one A i F M eF
end Projective.GeometricCohomology
end

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite ExteriorAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

namespace Projective.GeometricCohomology
variable (A : Type) [CommRing A] {X : Scheme}
  (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]

example (F : X.Modules) (M : ModuleCat A)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :
    (sheafExteriorAffineChartIso A i F M 0 eF ≪≫
      (tilde.functor (CommRingCat.of A)).mapIso (exteriorPower.zeroEquiv A M).toModuleIso ≪≫
      tildeSelf (R := CommRingCat.of A)).inv =
    ((Scheme.Modules.restrictFunctor i).mapIso (sheafExteriorZeroIso F) ≪≫
      Scheme.Modules.restrictUnitIso i).inv :=
  sheafExteriorTildeIso_inv_chart_zero_iso A i F M eF

example (F : X.Modules) (M : ModuleCat A)
    (eF : F.restrict i ≅ tilde (R := CommRingCat.of A) M) :
    (sheafExteriorAffineChartIso A i F M 1 eF ≪≫
      (tilde.functor (CommRingCat.of A)).mapIso (exteriorPower.oneEquiv A M).toModuleIso).inv =
    ((Scheme.Modules.restrictFunctor i).mapIso (sheafExteriorOneIso F) ≪≫ eF).inv :=
  sheafExteriorTildeIso_inv_chart_one_iso A i F M eF
end Projective.GeometricCohomology
end


noncomputable section
open CategoryTheory AlgebraicGeometry Opposite ExteriorAlgebra
open scoped TensorProduct
namespace RelativeFormsInternalBoundaryChecks
open Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false

local instance boundarySelfOpen (A : Type) [CommRing A] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A A))) := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap A A)) =
      𝟙 (Spec (CommRingCat.of A)) := by
    change Spec.map (𝟙 (CommRingCat.of A)) = _
    exact Spec.map_id _
  rw [h]
  infer_instance

example (M : ModuleCat (ZMod 1)) :
    (sheafTildeRestrictIso (ZMod 1) (ZMod 1) M).hom ≫
      tilde.map (R := CommRingCat.of (ZMod 1)) (TensorProduct.lid (ZMod 1) M).toModuleIso.hom =
    ((Scheme.Modules.restrictFunctorCongr (by
      change Spec.map (𝟙 (CommRingCat.of (ZMod 1))) = _
      exact Spec.map_id _)).app (tilde (R := CommRingCat.of (ZMod 1)) M)).hom ≫
      Scheme.Modules.restrictFunctorId.hom.app (tilde (R := CommRingCat.of (ZMod 1)) M) := by
  exact sheafTildeRestrictIso_id (ZMod 1) M

example (M : ModuleCat (ZMod 4)) (m : M) :
    (sheafTildeRestrictIso (ZMod 4) (ZMod 4) M).hom.val.app
        (op (PrimeSpectrum.basicOpen (2 : ZMod 4)))
      (((tilde (R := CommRingCat.of (ZMod 4)) M).restrictAppIso
        (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 4) (ZMod 4))))
        (PrimeSpectrum.basicOpen (2 : ZMod 4))).inv
        (tilde.toOpen (R := CommRingCat.of (ZMod 4)) M
          ((Spec.map (CommRingCat.ofHom (algebraMap (ZMod 4) (ZMod 4)))) ''ᵁ
            (PrimeSpectrum.basicOpen (2 : ZMod 4))) m)) =
    tilde.toOpen (R := CommRingCat.of (ZMod 4))
      (ModuleCat.of (ZMod 4) ((ZMod 4) ⊗[ZMod 4] M))
      (PrimeSpectrum.basicOpen (2 : ZMod 4)) ((1 : ZMod 4) ⊗ₜ[ZMod 4] m) := by
  exact sheafTildeRestrictIso_hom_toOpen (ZMod 4) (ZMod 4) M _ m

example (M : ModuleCat (ZMod 2)) :
    let mu : (M.exteriorPower 1 ⊗[ZMod 2] M.exteriorPower 1) →ₗ[ZMod 2] M.exteriorPower (1 + 1) :=
      TensorProduct.lift (DirectSum.gMulLHom (ZMod 2) (fun n : Nat => ⋀[ZMod 2]^n M)
        (i := 1) (j := 1))
    (sheafExteriorTildeWedgeRestrictionIso (ZMod 2) (ZMod 2) M 1 1).inv ≫
      (Scheme.Modules.restrictFunctor
        (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (ZMod 2))))).map
          (sheafExteriorWedge (tilde (R := CommRingCat.of (ZMod 2)) M) 1 1) =
    tilde.map (R := CommRingCat.of (ZMod 2)) (ModuleCat.ofHom
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : (ZMod 2) →ₗ[ZMod 2] (ZMod 2)) mu)) ≫
      (sheafExteriorTildeRestrictionIso (ZMod 2) (ZMod 2) M (1 + 1)).inv := by
  simpa only [ModuleCat.hom_ofHom] using
    sheafExteriorTildeIso_inv_open_wedge (ZMod 2) (ZMod 2) M 1 1

example (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))] (M : ModuleCat A) :
    ((Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (sheafExteriorTildeIso M 0) ≪≫ sheafTildeRestrictIso A B (M.exteriorPower 0) ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
          (exteriorPower.zeroEquiv A M)).toModuleIso ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (TensorProduct.AlgebraTensorModule.rid A B B).toModuleIso ≪≫
      tildeSelf (R := CommRingCat.of B)).inv =
    ((Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (sheafExteriorZeroIso (tilde (R := CommRingCat.of A) M)) ≪≫
      Scheme.Modules.restrictUnitIso (Spec.map (CommRingCat.ofHom (algebraMap A B)))).inv := by
  exact sheafExteriorTildeIso_inv_open_zero_iso A B M

end RelativeFormsInternalBoundaryChecks
end

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
private local instance formsComparisonSectionModule {Z : Scheme} (M : Z.Modules)
    (U : Z.Opensᵒᵖ) : Module (Z.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
namespace Projective.GeometricCohomology
open Projective.DifferentialForms
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
set_option backward.isDefEq.respectTransparency true
variable (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))

omit [Algebra R S] [Algebra R B] [Algebra S B] [IsScalarTower R A B]
  [IsScalarTower R S B] [Algebra.IsPushout R S A B] in
example (q : Nat) :
    (Scheme.Modules.pullback g).obj (omega pA q) ≅
      tilde (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] Forms R A q)) :=
  omegaAffinePullbackPresentation R A B q

example (q : Nat) :
    (omegaAffineBaseChangeIso R S A B q).hom ≫ (omega_affine_iso S B q).hom =
      (omegaAffinePullbackPresentation R A B q).hom ≫
        tilde.map (R := CommRingCat.of B)
          (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.hom :=
  omegaAffineBaseChangeIso_tilde R S A B q

example (q : Nat) :
    (omegaAffineBaseChangeIso R S A B q).inv ≫ (omegaAffinePullbackPresentation R A B q).hom =
      (omega_affine_iso S B q).hom ≫
        tilde.map (R := CommRingCat.of B)
          (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.inv :=
  omegaAffineBaseChangeIso_inv_tilde R S A B q

example (p q : Nat) :
    sheafTensorMap (omegaAffineBaseChangeIso R S A B p).hom
        (omegaAffineBaseChangeIso R S A B q).hom ≫
      sheafTensorMap (omega_affine_iso S B p).hom (omega_affine_iso S B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (Forms S B p)) (ModuleCat.of B (Forms S B q))).hom =
    sheafTensorMap (omegaAffinePullbackPresentation R A B p).hom
        (omegaAffinePullbackPresentation R A B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] Forms R A p))
        (ModuleCat.of B (B ⊗[A] Forms R A q))).hom ≫
      tilde.map (R := CommRingCat.of B) (ModuleCat.ofHom (TensorProduct.map
        (relativeFormsBaseChangeEquiv R S A B p).toModuleIso.hom.hom
        (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.hom.hom)) :=
  omegaAffineBaseChangeIso_tensor R S A B p q

example (p q : Nat) :
    sheafTensorMap (omegaAffineBaseChangeIso R S A B p).inv
        (omegaAffineBaseChangeIso R S A B q).inv ≫
      sheafTensorMap (omegaAffinePullbackPresentation R A B p).hom
        (omegaAffinePullbackPresentation R A B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] Forms R A p))
        (ModuleCat.of B (B ⊗[A] Forms R A q))).hom =
    sheafTensorMap (omega_affine_iso S B p).hom (omega_affine_iso S B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (Forms S B p)) (ModuleCat.of B (Forms S B q))).hom ≫
      tilde.map (R := CommRingCat.of B) (ModuleCat.ofHom (TensorProduct.map
        (relativeFormsBaseChangeEquiv R S A B p).toModuleIso.inv.hom
        (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.inv.hom)) :=
  omegaAffineBaseChangeIso_inv_tensor R S A B p q

end Projective.GeometricCohomology

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
namespace Projective.GeometricCohomology
open Projective.DifferentialForms
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

set_option backward.isDefEq.respectTransparency true
variable (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap R B))

example (phi : A →ₐ[R] B)
    (h : Spec.map (CommRingCat.ofHom phi.toRingHom) ≫ pA = pB)
    (q : Nat) (b : B) (w : Forms R A q) :
    (omegaPullback pA pB (Spec.map (CommRingCat.ofHom phi.toRingHom)) h q).val.app (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b •
        (show ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom phi.toRingHom))).obj
          (omega pA q)).val.obj (op ⊤) from
          ((Scheme.Modules.pullbackPushforwardAdjunction
            (Spec.map (CommRingCat.ofHom phi.toRingHom))).unit.app
              (omega pA q)).val.app (op ⊤) ((omega_affine_sections R A q).symm w))) =
      (omega_affine_sections R B q).symm (b • formMapOfHom R A B phi q w) :=
  omegaPullback_affine_tmul R A B phi h q b w

end Projective.GeometricCohomology

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable {R : Type} [CommRing R] {X Y : Scheme}
variable (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
  (g : X ⟶ Y) (h : g ≫ pY = pX)
example :
    omegaPullback pY pX g h 1 ≫ (omegaOneIso pX).hom =
      (Scheme.Modules.pullback g).map (omegaOneIso pY).hom ≫ cotangentPullback pY pX g h :=
  omegaPullback_one pY pX g h

example (q : Nat) :
    (Scheme.Modules.pullback g).map (sheafExteriorMap (omegaOneIso pY).hom q) ≫
        omegaPullback pY pX g h q =
      (sheafExteriorPullbackIso g (omega pY 1) q).hom ≫
        sheafExteriorMap (omegaPullback pY pX g h 1) q ≫
          sheafExteriorMap (omegaOneIso pX).hom q :=
  omegaPullback_exterior_one pY pX g h q

end Projective.GeometricCohomology

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable {R : Type} [CommRing R] {X Y : Scheme}
variable (pX : X ⟶ Spec (CommRingCat.of R)) (j : Y ⟶ X) [IsOpenImmersion j]

example (p q : Nat) :
    sheafTensorMap (omegaRestrictIso pX j p).inv (omegaRestrictIso pX j q).inv ≫
      (sheafTensorRestrictIso j (omega pX p) (omega pX q)).inv ≫
        (Scheme.Modules.restrictFunctor j).map (omegaWedge pX p q) =
      omegaWedge (j ≫ pX) p q ≫ (omegaRestrictIso pX j (p + q)).inv :=
  omegaRestrictIso_inv_wedge pX j p q

example :
    (omegaRestrictIso pX j 0).hom ≫ (omegaZeroIso (j ≫ pX)).hom =
      (Scheme.Modules.restrictFunctor j).map (omegaZeroIso pX).hom ≫
        (Scheme.Modules.restrictUnitIso j).hom :=
  omegaRestrictIso_zero pX j

example :
    (omegaZeroIso (j ≫ pX)).inv ≫ (omegaRestrictIso pX j 0).inv =
      (Scheme.Modules.restrictUnitIso j).inv ≫
        (Scheme.Modules.restrictFunctor j).map (omegaZeroIso pX).inv :=
  omegaRestrictIso_inv_zero pX j

example :
    (omegaRestrictIso pX j 1).hom ≫ (omegaOneIso (j ≫ pX)).hom =
      (Scheme.Modules.restrictFunctor j).map (omegaOneIso pX).hom ≫
        (cotangentRestrictIso pX j).hom :=
  omegaRestrictIso_one pX j

example :
    (omegaRestrictIso pX j 1).inv ≫
        (Scheme.Modules.restrictFunctor j).map (omegaOneIso pX).hom =
      (omegaOneIso (j ≫ pX)).hom ≫ (cotangentRestrictIso pX j).inv :=
  omegaRestrictIso_inv_one pX j

end Projective.GeometricCohomology

noncomputable section
open CategoryTheory AlgebraicGeometry ExteriorAlgebra
open scoped TensorProduct
namespace Projective.GeometricCohomology
open Projective.DifferentialForms
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
set_option backward.isDefEq.respectTransparency true
variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))

example (p q : Nat) :
    omegaWedge pA p q ≫ (omega_affine_iso R A (p + q)).hom =
      sheafTensorMap (omega_affine_iso R A p).hom (omega_affine_iso R A q).hom ≫
        (sheafTensorTildeIso (ModuleCat.of A (Forms R A p))
          (ModuleCat.of A (Forms R A q))).hom ≫
        tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.lift
          (DirectSum.gMulLHom A (fun n : Nat => Forms R A n) (i := p) (j := q)))) :=
  omega_affine_iso_wedge R A p q

example (p q : Nat) :
    (sheafTensorTildeIso (ModuleCat.of A (Forms R A p))
        (ModuleCat.of A (Forms R A q))).inv ≫
      sheafTensorMap (omega_affine_iso R A p).inv (omega_affine_iso R A q).inv ≫
        omegaWedge pA p q =
      tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.lift
        (DirectSum.gMulLHom A (fun n : Nat => Forms R A n) (i := p) (j := q)))) ≫
        (omega_affine_iso R A (p + q)).inv :=
  omega_affine_iso_inv_wedge R A p q

end Projective.GeometricCohomology

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
namespace Projective.GeometricCohomology
open Projective.DifferentialForms
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
set_option backward.isDefEq.respectTransparency true
variable (R S A B C : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B] [Algebra B C]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
local notation "j" => Spec.map (CommRingCat.ofHom (algebraMap B C))

example (q : Nat) [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctor j).map (
    (omegaAffineBaseChangeIso R S A B q).hom ≫ (omega_affine_iso S B q).hom) ≫
      (sheafTildeRestrictIso B C (ModuleCat.of B (Forms S B q))).hom =
    (Scheme.Modules.restrictFunctor j).map (
      (omegaAffinePullbackPresentation R A B q).hom) ≫
      (sheafTildeRestrictIso B C (ModuleCat.of B (B ⊗[A] Forms R A q))).hom ≫
      tilde.map (R := CommRingCat.of C) (ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C)
          ((relativeFormsBaseChangeEquiv R S A B q).toModuleIso.hom).hom)) :=
  omegaAffineBaseChangeIso_open_tilde R S A B C q

example (p q : Nat) [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctor j).map (
    sheafTensorMap (omegaAffineBaseChangeIso R S A B p).hom
        (omegaAffineBaseChangeIso R S A B q).hom ≫
      sheafTensorMap (omega_affine_iso S B p).hom (omega_affine_iso S B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (Forms S B p)) (ModuleCat.of B (Forms S B q))).hom) ≫
      (sheafTildeRestrictIso B C (ModuleCat.of B (Forms S B p ⊗[B] Forms S B q))).hom =
    (Scheme.Modules.restrictFunctor j).map (
    sheafTensorMap (omegaAffinePullbackPresentation R A B p).hom
        (omegaAffinePullbackPresentation R A B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] Forms R A p))
        (ModuleCat.of B (B ⊗[A] Forms R A q))).hom) ≫
      (sheafTildeRestrictIso B C
        (ModuleCat.of B ((B ⊗[A] Forms R A p) ⊗[B] (B ⊗[A] Forms R A q)))).hom ≫
      tilde.map (R := CommRingCat.of C) (ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C)
          ((ModuleCat.ofHom (TensorProduct.map
        (relativeFormsBaseChangeEquiv R S A B p).toModuleIso.hom.hom
        (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.hom.hom))).hom)) :=
  omegaAffineBaseChangeIso_open_tensor R S A B C p q

example (q : Nat) [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctor j).map (
    (omegaAffineBaseChangeIso R S A B q).inv ≫ (omegaAffinePullbackPresentation R A B q).hom) ≫
      (sheafTildeRestrictIso B C (ModuleCat.of B (B ⊗[A] Forms R A q))).hom =
    (Scheme.Modules.restrictFunctor j).map (
      (omega_affine_iso S B q).hom) ≫
      (sheafTildeRestrictIso B C (ModuleCat.of B (Forms S B q))).hom ≫
      tilde.map (R := CommRingCat.of C) (ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C)
          ((relativeFormsBaseChangeEquiv R S A B q).toModuleIso.inv).hom)) :=
  omegaAffineBaseChangeIso_inv_open_tilde R S A B C q

example (p q : Nat) [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctor j).map (
    sheafTensorMap (omegaAffineBaseChangeIso R S A B p).inv
        (omegaAffineBaseChangeIso R S A B q).inv ≫
      sheafTensorMap (omegaAffinePullbackPresentation R A B p).hom
        (omegaAffinePullbackPresentation R A B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] Forms R A p))
        (ModuleCat.of B (B ⊗[A] Forms R A q))).hom) ≫
      (sheafTildeRestrictIso B C
        (ModuleCat.of B ((B ⊗[A] Forms R A p) ⊗[B] (B ⊗[A] Forms R A q)))).hom =
    (Scheme.Modules.restrictFunctor j).map (
    sheafTensorMap (omega_affine_iso S B p).hom (omega_affine_iso S B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (Forms S B p)) (ModuleCat.of B (Forms S B q))).hom) ≫
      (sheafTildeRestrictIso B C (ModuleCat.of B (Forms S B p ⊗[B] Forms S B q))).hom ≫
      tilde.map (R := CommRingCat.of C) (ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C)
          ((ModuleCat.ofHom (TensorProduct.map
        (relativeFormsBaseChangeEquiv R S A B p).toModuleIso.inv.hom
        (relativeFormsBaseChangeEquiv R S A B q).toModuleIso.inv.hom))).hom)) :=
  omegaAffineBaseChangeIso_inv_open_tensor R S A B C p q

end Projective.GeometricCohomology

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
namespace Projective.GeometricCohomology
open Projective.DifferentialForms
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

set_option backward.isDefEq.respectTransparency true
variable (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap R B))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))

example (q : Nat) :
    ModuleCat.of B (B ⊗[A] Forms R A q) ⟶ ModuleCat.of B (Forms R B q) :=
  omegaAffineTensorMap R A B q

example (q : Nat) (b : B) (w : Forms R A q) :
    omegaAffineTensorMap R A B q (b ⊗ₜ[A] w) = b • formMap R A B q w :=
  omegaAffineTensorMap_tmul R A B q b w

example (q : Nat) :
    omegaPullback pA pB g (omega_affine_structure R A B) q ≫ (omega_affine_iso R B q).hom =
      (omegaAffinePullbackPresentation R A B q).hom ≫
        tilde.map (R := CommRingCat.of B) (omegaAffineTensorMap R A B q) :=
  omegaPullback_affine_tilde R A B q

example (q : Nat) :
    tilde.map (R := CommRingCat.of B) (omegaAffineTensorMap R A B q) ≫
        (omega_affine_iso R B q).inv =
      (omegaAffinePullbackPresentation R A B q).inv ≫
        omegaPullback pA pB g (omega_affine_structure R A B) q :=
  omegaPullback_affine_inv_tilde R A B q

example (p q : Nat) :
    sheafTensorMap (omegaPullback pA pB g (omega_affine_structure R A B) p)
        (omegaPullback pA pB g (omega_affine_structure R A B) q) ≫
      sheafTensorMap (omega_affine_iso R B p).hom (omega_affine_iso R B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (Forms R B p)) (ModuleCat.of B (Forms R B q))).hom =
    sheafTensorMap (omegaAffinePullbackPresentation R A B p).hom
        (omegaAffinePullbackPresentation R A B q).hom ≫
      (sheafTensorTildeIso (ModuleCat.of B (B ⊗[A] Forms R A p))
        (ModuleCat.of B (B ⊗[A] Forms R A q))).hom ≫
      tilde.map (R := CommRingCat.of B) (ModuleCat.ofHom (TensorProduct.map
        (omegaAffineTensorMap R A B p).hom (omegaAffineTensorMap R A B q).hom)) :=
  omegaPullback_affine_tensor R A B p q

end Projective.GeometricCohomology


noncomputable section
open CategoryTheory AlgebraicGeometry
open Projective.GeometricCohomology
namespace RelativeFormsRefinementEndpoint

theorem common_refinement_algebras (A B : Type)
    [CommRing A] [CommRing B] {X : Scheme}
    (i : Spec (CommRingCat.of A) ⟶ X) (j : Spec (CommRingCat.of B) ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion j] (x : X)
    (hx : x ∈ i.opensRange ⊓ j.opensRange) :
    ∃ (C : CommRingCat) (a : Algebra A C) (b : Algebra B C),
      letI := a
      letI := b
      IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A C))) ∧
      IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B C))) ∧
      x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ i) ∧
      Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ i =
        Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ j := by
  obtain ⟨C, w, k, l, _, hk, hl, hxw, hki, hlj⟩ :=
    exists_affine_common_refinement i j x hx
  let a : Algebra A C := (Spec.preimage k).hom.toAlgebra
  let b : Algebra B C := (Spec.preimage l).hom.toAlgebra
  letI := a
  letI := b
  have ha : Spec.map (CommRingCat.ofHom (algebraMap A C)) = k := Spec.map_preimage k
  have hb : Spec.map (CommRingCat.ofHom (algebraMap B C)) = l := Spec.map_preimage l
  refine ⟨C, a, b, ?_⟩
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A C))) ∧ _
  rw [ha, hb]
  exact ⟨hk, hl, hki.symm ▸ hxw, hki.trans hlj.symm⟩

end RelativeFormsRefinementEndpoint

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open Projective.GeometricCohomology
namespace RelativeFormsRefinementEndpoint
set_option backward.isDefEq.respectTransparency false

theorem common_refinement_comparisons (A B : Type) [CommRing A] [CommRing B] {X : Scheme}
    (i : Spec (CommRingCat.of A) ⟶ X) (j : Spec (CommRingCat.of B) ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion j] (x : X)
    (hx : x ∈ i.opensRange ⊓ j.opensRange)
    (F G : X.Modules) (M N : ModuleCat A) (M' N' : ModuleCat B) (q : Nat)
    (aF : F.restrict i ≅ tilde (R := CommRingCat.of A) M)
    (aG : G.restrict i ≅ tilde (R := CommRingCat.of A) N)
    (bF : F.restrict j ≅ tilde (R := CommRingCat.of B) M')
    (bG : G.restrict j ≅ tilde (R := CommRingCat.of B) N') :
    ∃ (C : CommRingCat) (a : Algebra A C) (b : Algebra B C),
      letI := a
      letI := b
      ∃ (ha : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A C))))
        (hb : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B C)))),
      letI := ha
      letI := hb
      ∃ (h : Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ i =
        Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ j),
      x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ i) ∧
      (sheafTensorAffineChartIso C (Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ i) F G
      (ModuleCat.of C (C ⊗[A] M)) (ModuleCat.of C (C ⊗[A] N))
      (sheafTildeRefinedChartIso A C i F M aF) (sheafTildeRefinedChartIso A C i G N aG) ≪≫
    (sheafTensorTildeIso (ModuleCat.of C (C ⊗[A] M))
      (ModuleCat.of C (C ⊗[A] N))).symm ≪≫
    sheafTensorMapIso (sheafTildeChartTransitionIso A B C i j h F M M' aF bF)
      (sheafTildeChartTransitionIso A B C i j h G N N' aG bG) ≪≫
    sheafTensorTildeIso (ModuleCat.of C (C ⊗[B] M')) (ModuleCat.of C (C ⊗[B] N')) =
    (Scheme.Modules.restrictFunctorCongr h).app (sheafTensor F G) ≪≫
    sheafTensorAffineChartIso C (Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ j) F G
      (ModuleCat.of C (C ⊗[B] M')) (ModuleCat.of C (C ⊗[B] N'))
      (sheafTildeRefinedChartIso B C j F M' bF) (sheafTildeRefinedChartIso B C j G N' bG)) ∧
      (sheafExteriorAffineChartIso C (Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ i) F
      (ModuleCat.of C (C ⊗[A] M)) q (sheafTildeRefinedChartIso A C i F M aF) ≪≫
    (sheafExteriorTildeIso (ModuleCat.of C (C ⊗[A] M)) q).symm ≪≫
    sheafExteriorMapIso (sheafTildeChartTransitionIso A B C i j h F M M' aF bF) q ≪≫
    sheafExteriorTildeIso (ModuleCat.of C (C ⊗[B] M')) q =
    (Scheme.Modules.restrictFunctorCongr h).app (sheafExterior F q) ≪≫
    sheafExteriorAffineChartIso C (Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ j) F
      (ModuleCat.of C (C ⊗[B] M')) q (sheafTildeRefinedChartIso B C j F M' bF)) := by
  obtain ⟨C, a, b, ha, hb, hxC, h⟩ :=
    common_refinement_algebras A B i j x hx
  letI := a
  letI := b
  letI := ha
  letI := hb
  exact ⟨C, a, b, ha, hb, h, hxC,
    sheafTensorTildeIso_common_refinement A B C i j h F G M N M' N' aF aG bF bG,
    sheafExteriorTildeIso_common_refinement A B C i j h F M M' q aF bF⟩

end RelativeFormsRefinementEndpoint



noncomputable section

set_option backward.isDefEq.respectTransparency true

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

open Projective.GeometricCohomology Projective.DifferentialForms

namespace RelativeFormsFractionEndpoint

local infixr:80 " >> " => CategoryTheory.CategoryStruct.comp

section Generic
variable {R : Type} [CommRing R]
variable (K : Type) [Field K] [Algebra R K]
variable {X Y : Scheme}
variable (pX : Quiver.Hom X (Spec (CommRingCat.of R)))
variable (pY : Quiver.Hom Y (Spec (CommRingCat.of R)))

include R K

def localizationFlat [IsDomain R] [IsFractionRing R K] : Module.Flat R K :=
    IsLocalization.flat K (nonZeroDivisors R)

def fractionComparison [IsDomain R] [IsFractionRing R K] (q : Nat) :=
    omegaFractionFieldBaseChange pX K q

def canonicalFractionComparison [IsDomain R] [IsFractionRing R K] (q : Nat) :=
    omegaFractionFieldBaseChange pX (FractionRing R) q

theorem fraction_eq_flat [IsDomain R] [IsFractionRing R K] (q : Nat) :
    letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
    omegaFractionFieldBaseChange pX K q = omegaFlatBaseChange pX K q := rfl

theorem fraction_hom [IsDomain R] [IsFractionRing R K] (q : Nat) :
    (omegaFractionFieldBaseChange pX K q).hom = omegaBaseChangeHom pX K q := rfl

def fraction_hom_inv [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  (omegaFractionFieldBaseChange pX K q).hom_inv_id

def fraction_inv_hom [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  (omegaFractionFieldBaseChange pX K q).inv_hom_id

def fraction_exterior [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaBaseChangeHom_eq_exterior pX K q

def fraction_wedge [IsDomain R] [IsFractionRing R K] (p q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaBaseChangeHom_wedge pX K p q

def fraction_wedge_inv [IsDomain R] [IsFractionRing R K] (p q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaFlatBaseChange_inv_wedge pX K p q

def fraction_zero [IsDomain R] [IsFractionRing R K]  :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaBaseChangeHom_zero pX K

def fraction_zero_inv [IsDomain R] [IsFractionRing R K]  :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaFlatBaseChange_inv_zero pX K

def fraction_one [IsDomain R] [IsFractionRing R K]  :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaBaseChangeHom_one pX K

def fraction_exterior_one [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaBaseChangeHom_exterior_one pX K q

def fraction_exterior_one_inv [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaFlatBaseChange_inv_exterior_one pX K q

def fraction_scalar_factorization [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaBaseChangeScalar_factorization pX K q

def fraction_self [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaBaseChangeHom_self_unit (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R K)))) q

def fraction_scalar_self [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaBaseChangeScalar_self (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R K)))) q

def fraction_adjoint_self [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaBaseChangeAdjoint_self (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R K)))) q

def fraction_self_inv [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaFlatBaseChange_inv_self_unit
    (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R K)))) q

def fraction_natural [IsDomain R] [IsFractionRing R K] (g : Quiver.Hom X Y) (h : g >> pY = pX)
    (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaBaseChangeHom_natural pY pX g h K q

def fraction_natural_inv [IsDomain R] [IsFractionRing R K] (g : Quiver.Hom X Y) (h : g >> pY = pX)
    (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaFlatBaseChange_inv_natural pY pX g h K q

def fraction_scalar_natural [IsDomain R] [IsFractionRing R K] (g : Quiver.Hom X Y)
    (h : g >> pY = pX) (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaBaseChangeScalar_natural pY pX g h K q

def fraction_adjoint_natural [IsDomain R] [IsFractionRing R K] (g : Quiver.Hom X Y)
    (h : g >> pY = pX) (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaBaseChangeAdjoint_natural pY pX g h K q

def fraction_open [IsDomain R] [IsFractionRing R K] (j : Quiver.Hom X Y) [IsOpenImmersion j]
    (h : j >> pY = pX) (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaFlatBaseChange_open pY pX j h K q

def fraction_open_inv [IsDomain R] [IsFractionRing R K] (j : Quiver.Hom X Y) [IsOpenImmersion j]
    (h : j >> pY = pX) (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaFlatBaseChange_inv_open pY pX j h K q

def fraction_scalar_open [IsDomain R] [IsFractionRing R K] (j : Quiver.Hom X Y) [IsOpenImmersion j]
    (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaBaseChangeScalar_open pY j K q

def fraction_adjoint_generator [IsDomain R] [IsFractionRing R K] (q : Nat) (U : X.Opens)
    (a : X.presheaf.obj (op U)) (t : Fin q -> X.presheaf.obj (op U)) :=
  omegaBaseChangeHom_adjoint_generator pX K q (op U) a t

theorem fraction_inv_eq_flat [IsDomain R] [IsFractionRing R K] (q : Nat) :
    letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
    (omegaFractionFieldBaseChange pX K q).inv = (omegaFlatBaseChange pX K q).inv := rfl

def fraction_self_hom [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  omegaBaseChangeHom_self
    (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R K)))) q

end Generic

section Affine
variable (R K A B : Type) [CommRing R]  [Field K]
  [CommRing A] [CommRing B] [Algebra R K]
  [Algebra R A] [Algebra R B] [Algebra K B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R K B] [Algebra.IsPushout R K A B]

include R K A B

def fraction_affine_cartesian [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaAffineBaseChangeIso_cartesian R K A B q

def fraction_affine_inverse [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaFlatBaseChange_affine_inv R K A B q

def fraction_affine_hom_generator [IsDomain R] [IsFractionRing R K] (q : Nat) (b : B) (a : A)
    (t : Fin q -> A) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaAffineBaseChangeIso_hom_generator R K A B q b a t

def fraction_affine_inv_generator [IsDomain R] [IsFractionRing R K] (q : Nat) (b : B) (a : A)
    (t : Fin q -> A) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaAffineBaseChangeIso_inv_generator R K A B q b a t

def fraction_affine_adjoint_generator [IsDomain R] [IsFractionRing R K] (q : Nat) (a : A)
    (t : Fin q -> A) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaAffineBaseChangeIso_adjoint_generator R K A B q a t

def fraction_affine_tmul [IsDomain R] [IsFractionRing R K] (q : Nat) (b : B) (w : Forms R A q) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaAffineBaseChangeIso_tmul R K A B q b w

def fraction_affine_geometric_tmul [IsDomain R] [IsFractionRing R K] (q : Nat) (b : B)
    (w : Forms R A q) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  omegaBaseChangeHom_affine_tmul R K A B q b w

def fraction_affine_algebraic_generator [IsDomain R] [IsFractionRing R K] (q : Nat) (b : B) (a : A)
    (t : Fin q -> A) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  relativeFormsBaseChangeEquiv_tmul R K A B q b a t

def fraction_affine_hom [IsDomain R] [IsFractionRing R K] (q : Nat) :=
    omegaAffineBaseChangeIso_hom R K A B q

def fraction_affine_tilde [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  omegaAffineBaseChangeIso_tilde R K A B q

def fraction_affine_inv_tilde [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  omegaAffineBaseChangeIso_inv_tilde R K A B q

def fraction_affine_tensor [IsDomain R] [IsFractionRing R K] (p q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  omegaAffineBaseChangeIso_tensor R K A B p q

def fraction_affine_inv_tensor [IsDomain R] [IsFractionRing R K] (p q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  omegaAffineBaseChangeIso_inv_tensor R K A B p q

variable (C : Type) [CommRing C] [Algebra B C]
variable [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B C)))]
include C

def fraction_affine_open_tilde [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  omegaAffineBaseChangeIso_open_tilde R K A B C q

def fraction_affine_inv_open_tilde [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  omegaAffineBaseChangeIso_inv_open_tilde R K A B C q

def fraction_affine_open_tensor [IsDomain R] [IsFractionRing R K] (p q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  omegaAffineBaseChangeIso_open_tensor R K A B C p q

def fraction_affine_inv_open_tensor [IsDomain R] [IsFractionRing R K] (p q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  omegaAffineBaseChangeIso_inv_open_tensor R K A B C p q

end Affine

section SecondLeg
variable {R : Type} [CommRing R]
variable (S K : Type) [CommRing S]  [Field K]
  [Algebra R S]  [Algebra S K]
  [Algebra R K] [IsScalarTower R S K]
variable {X Y : Scheme} (pX : Quiver.Hom X (Spec (CommRingCat.of R)))
variable (pY : Quiver.Hom Y (Spec (CommRingCat.of R)))

include R S K

def compositeFlat [IsDomain S] [IsFractionRing S K] [Module.Flat R S] : Module.Flat R K :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S)
  Module.Flat.trans R S K

def compositeComparison [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaFlatBaseChange pX K q

def second_leg_hom [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaBaseChangeHom_comp S K pX q

def second_leg_inv [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaFlatBaseChange_inv_comp S K pX q

def second_leg_adjoint [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaBaseChangeAdjoint_comp S K pX q

def second_leg_scalar [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaBaseChangeScalar_comp S K pX q

def second_leg_wedge [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (p q : Nat) :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaBaseChangeHom_wedge pX K p q

def second_leg_wedge_inv [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (p q : Nat) :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaFlatBaseChange_inv_wedge pX K p q

def second_leg_exterior_one [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaBaseChangeHom_exterior_one pX K q

def second_leg_exterior_one_inv [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaFlatBaseChange_inv_exterior_one pX K q

def second_leg_scalar_factorization [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaBaseChangeScalar_factorization pX K q

def second_leg_zero [IsDomain S] [IsFractionRing S K] [Module.Flat R S]  :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaBaseChangeHom_zero pX K

def second_leg_zero_inv [IsDomain S] [IsFractionRing S K] [Module.Flat R S]  :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaFlatBaseChange_inv_zero pX K

def second_leg_one [IsDomain S] [IsFractionRing S K] [Module.Flat R S]  :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaBaseChangeHom_one pX K

def second_leg_natural [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (g : Quiver.Hom X Y)
    (h : g >> pY = pX) (q : Nat) :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaBaseChangeHom_natural pY pX g h K q

def second_leg_natural_inv [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (g : Quiver.Hom X Y)
    (h : g >> pY = pX) (q : Nat) :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaFlatBaseChange_inv_natural pY pX g h K q

def second_leg_scalar_natural [IsDomain S] [IsFractionRing S K] [Module.Flat R S]
    (g : Quiver.Hom X Y) (h : g >> pY = pX) (q : Nat) :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaBaseChangeScalar_natural pY pX g h K q

def second_leg_adjoint_natural [IsDomain S] [IsFractionRing S K] [Module.Flat R S]
    (g : Quiver.Hom X Y) (h : g >> pY = pX) (q : Nat) :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaBaseChangeAdjoint_natural pY pX g h K q

def second_leg_open [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (j : Quiver.Hom X Y)
    [IsOpenImmersion j] (h : j >> pY = pX) (q : Nat) :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaFlatBaseChange_open pY pX j h K q

def second_leg_open_inv [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (j : Quiver.Hom X Y)
    [IsOpenImmersion j] (h : j >> pY = pX) (q : Nat) :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaFlatBaseChange_inv_open pY pX j h K q

def second_leg_scalar_open [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (j : Quiver.Hom X Y)
    [IsOpenImmersion j] (q : Nat) :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaBaseChangeScalar_open pY j K q

def second_leg_adjoint_generator [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat)
    (U : X.Opens) (a : X.presheaf.obj (op U)) (t : Fin q -> X.presheaf.obj (op U)) :=
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S);
  letI : Module.Flat R K := Module.Flat.trans R S K;
  omegaBaseChangeHom_adjoint_generator pX K q (op U) a t

def secondFractionComparison [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) :=
  omegaFractionFieldBaseChange (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R S)))) K q

theorem secondFraction_hom [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) :
    (omegaFractionFieldBaseChange
      (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R S)))) K q).hom =
      omegaBaseChangeHom
        (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R S)))) K q := rfl

theorem secondFraction_eq_flat [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) :
    letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S)
    omegaFractionFieldBaseChange
      (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R S)))) K q =
      omegaFlatBaseChange
        (pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R S)))) K q := rfl

end SecondLeg

section FirstLeg
variable {R : Type} [CommRing R]
variable (K T : Type) [Field K] [Algebra R K]
  [CommRing T] [Algebra K T] [Algebra R T] [IsScalarTower R K T]
variable {X : Scheme} (pX : Quiver.Hom X (Spec (CommRingCat.of R)))

include R K T

def first_leg_hom [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  letI : Module.Free K T := Module.Free.of_divisionRing K T;
  letI : Module.Flat K T := Module.Flat.of_free;
  letI : Module.Flat R T := Module.Flat.trans R K T;
  omegaBaseChangeHom_comp K T pX q

def first_leg_inv [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  letI : Module.Free K T := Module.Free.of_divisionRing K T;
  letI : Module.Flat K T := Module.Flat.of_free;
  letI : Module.Flat R T := Module.Flat.trans R K T;
  omegaFlatBaseChange_inv_comp K T pX q

def first_leg_adjoint [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  letI : Module.Free K T := Module.Free.of_divisionRing K T;
  letI : Module.Flat K T := Module.Flat.of_free;
  letI : Module.Flat R T := Module.Flat.trans R K T;
  omegaBaseChangeAdjoint_comp K T pX q

def first_leg_scalar [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R);
  letI : Module.Free K T := Module.Free.of_divisionRing K T;
  letI : Module.Flat K T := Module.Flat.of_free;
  letI : Module.Flat R T := Module.Flat.trans R K T;
  omegaBaseChangeScalar_comp K T pX q

end FirstLeg
end RelativeFormsFractionEndpoint
noncomputable section
set_option backward.isDefEq.respectTransparency true
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.DifferentialForms
namespace RelativeFormsFractionSuccessiveEndpoint
section first
variable (R K T A B C : Type)
  [CommRing R] [Field K] [CommRing T] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R K] [Algebra K T] [Algebra R T] [IsScalarTower R K T]
  [Algebra R A] [Algebra R B] [Algebra R C]
  [Algebra K B] [Algebra K C] [Algebra T C]
  [Algebra A B] [Algebra A C] [Algebra B C]
  [IsScalarTower R A B] [IsScalarTower R K B]
  [IsScalarTower K B C] [IsScalarTower K T C]
  [IsScalarTower R A C] [IsScalarTower R T C] [IsScalarTower A B C]
  [Algebra.IsPushout R K A B] [Algebra.IsPushout K T B C]
include R K T A B C
def first_algebraic [IsDomain R] [IsFractionRing R K] (q : Nat) (c : C) (b : B) (w : Forms R A q) :=
  relativeFormsBaseChangeEquiv_comp R K T A B C q c b w

def first_algebraic_equiv [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  relativeFormsBaseChangeEquiv_comp_iso R K T A B C q

def first_affine [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  omegaAffineBaseChangeIso_comp R K T A B C q

def first_affine_inv [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  omegaAffineBaseChangeIso_inv_comp R K T A B C q

def first_coordinates [IsDomain R] [IsFractionRing R K]  :=
  omegaAffineBaseChangeSpecIso_comp R K T A B C

def first_geometric_tmul [IsDomain R] [IsFractionRing R K] (q : Nat) (c : C) (b : B)
    (w : Forms R A q) :=
  omegaBaseChangeHom_comp_affine_tmul R K T A B C q c b w

def first_derivedPushout [IsDomain R] [IsFractionRing R K] : Algebra.IsPushout R T A C := by
  letI : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq (fun r => by
    rw [IsScalarTower.algebraMap_apply R A B,
      <- IsScalarTower.algebraMap_apply A B C, <- IsScalarTower.algebraMap_apply R A C])
  exact (Algebra.IsPushout.comp_iff R K A B (T := T) (T' := C)).mpr inferInstance

def first_direct_cartesian [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Algebra.IsPushout R T A C := first_derivedPushout R K T A B C
  letI : Module.Free K T := Module.Free.of_divisionRing K T
  letI : Module.Flat K T := Module.Flat.of_free
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  letI : Module.Flat R T := Module.Flat.trans R K T
  omegaAffineBaseChangeIso_cartesian R T A C q

def first_direct_inverse [IsDomain R] [IsFractionRing R K] (q : Nat) :=
  letI : Algebra.IsPushout R T A C := first_derivedPushout R K T A B C
  letI : Module.Free K T := Module.Free.of_divisionRing K T
  letI : Module.Flat K T := Module.Flat.of_free
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  letI : Module.Flat R T := Module.Flat.trans R K T
  omegaFlatBaseChange_affine_inv R T A C q

def first_direct_generator [IsDomain R] [IsFractionRing R K] (q : Nat) (c : C) (a : A)
    (t : Fin q -> A) :=
  letI : Algebra.IsPushout R T A C := first_derivedPushout R K T A B C
  letI : Module.Free K T := Module.Free.of_divisionRing K T
  letI : Module.Flat K T := Module.Flat.of_free
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  letI : Module.Flat R T := Module.Flat.trans R K T
  omegaAffineBaseChangeIso_hom_generator R T A C q c a t

def first_direct_inverse_generator [IsDomain R] [IsFractionRing R K] (q : Nat) (c : C) (a : A)
    (t : Fin q -> A) :=
  letI : Algebra.IsPushout R T A C := first_derivedPushout R K T A B C
  letI : Module.Free K T := Module.Free.of_divisionRing K T
  letI : Module.Flat K T := Module.Flat.of_free
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  letI : Module.Flat R T := Module.Flat.trans R K T
  omegaAffineBaseChangeIso_inv_generator R T A C q c a t

def first_direct_geometric_tmul [IsDomain R] [IsFractionRing R K] (q : Nat) (c : C)
    (w : Forms R A q) :=
  letI : Algebra.IsPushout R T A C := first_derivedPushout R K T A B C
  letI : Module.Free K T := Module.Free.of_divisionRing K T
  letI : Module.Flat K T := Module.Flat.of_free
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  letI : Module.Flat R T := Module.Flat.trans R K T
  omegaBaseChangeHom_affine_tmul R T A C q c w

end first
section second
variable (R S K A B C : Type)
  [CommRing R] [CommRing S] [Field K] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R S] [Algebra S K] [Algebra R K] [IsScalarTower R S K]
  [Algebra R A] [Algebra R B] [Algebra R C]
  [Algebra S B] [Algebra S C] [Algebra K C]
  [Algebra A B] [Algebra A C] [Algebra B C]
  [IsScalarTower R A B] [IsScalarTower R S B]
  [IsScalarTower S B C] [IsScalarTower S K C]
  [IsScalarTower R A C] [IsScalarTower R K C] [IsScalarTower A B C]
  [Algebra.IsPushout R S A B] [Algebra.IsPushout S K B C]
include R S K A B C
def second_algebraic [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) (c : C) (b : B)
    (w : Forms R A q) :=
  relativeFormsBaseChangeEquiv_comp R S K A B C q c b w

def second_algebraic_equiv [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) :=
  relativeFormsBaseChangeEquiv_comp_iso R S K A B C q

def second_affine [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) :=
  omegaAffineBaseChangeIso_comp R S K A B C q

def second_affine_inv [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) :=
  omegaAffineBaseChangeIso_inv_comp R S K A B C q

def second_coordinates [IsDomain S] [IsFractionRing S K] [Module.Flat R S]  :=
  omegaAffineBaseChangeSpecIso_comp R S K A B C

def second_geometric_tmul [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) (c : C)
    (b : B) (w : Forms R A q) :=
  omegaBaseChangeHom_comp_affine_tmul R S K A B C q c b w

def second_derivedPushout [IsDomain S] [IsFractionRing S K] [Module.Flat R S] :
    Algebra.IsPushout R K A C := by
  letI : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq (fun r => by
    rw [IsScalarTower.algebraMap_apply R A B,
      <- IsScalarTower.algebraMap_apply A B C, <- IsScalarTower.algebraMap_apply R A C])
  exact (Algebra.IsPushout.comp_iff R S A B (T := K) (T' := C)).mpr inferInstance
def second_direct_cartesian [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) :=
  letI : Algebra.IsPushout R K A C := second_derivedPushout R S K A B C
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S)
  letI : Module.Flat R K := Module.Flat.trans R S K
  omegaAffineBaseChangeIso_cartesian R K A C q

def second_direct_inverse [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) :=
  letI : Algebra.IsPushout R K A C := second_derivedPushout R S K A B C
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S)
  letI : Module.Flat R K := Module.Flat.trans R S K
  omegaFlatBaseChange_affine_inv R K A C q

def second_direct_generator [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat) (c : C)
    (a : A) (t : Fin q -> A) :=
  letI : Algebra.IsPushout R K A C := second_derivedPushout R S K A B C
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S)
  letI : Module.Flat R K := Module.Flat.trans R S K
  omegaAffineBaseChangeIso_hom_generator R K A C q c a t

def second_direct_inverse_generator [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat)
    (c : C) (a : A) (t : Fin q -> A) :=
  letI : Algebra.IsPushout R K A C := second_derivedPushout R S K A B C
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S)
  letI : Module.Flat R K := Module.Flat.trans R S K
  omegaAffineBaseChangeIso_inv_generator R K A C q c a t

def second_direct_geometric_tmul [IsDomain S] [IsFractionRing S K] [Module.Flat R S] (q : Nat)
    (c : C) (w : Forms R A q) :=
  letI : Algebra.IsPushout R K A C := second_derivedPushout R S K A B C
  letI : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S)
  letI : Module.Flat R K := Module.Flat.trans R S K
  omegaBaseChangeHom_affine_tmul R K A C q c w

end second
end RelativeFormsFractionSuccessiveEndpoint
noncomputable section
set_option backward.isDefEq.respectTransparency true
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.DifferentialForms
namespace RelativeFormsFractionCrossEndpoint
local infixr:80 " >> " => CategoryTheory.CategoryStruct.comp

section FieldAffine
variable (K : Type) [Field K]
variable (M N : ModuleCat K)
def tilde_wedge (p q : Nat) := sheafExteriorTildeIso_wedge M p q
def tilde_wedge_inv (p q : Nat) := sheafExteriorTildeIso_inv_wedge M p q
def tensor_generator (U : (Spec (CommRingCat.of K)).Opens) (m : M) (n : N) :=
  sheafTensorTildeIso_hom_section M N U m n
def tensor_inv_generator (U : (Spec (CommRingCat.of K)).Opens) (m : M) (n : N) :=
  sheafTensorTildeIso_inv_section M N U m n
def exterior_generator (q : Nat) (U : (Spec (CommRingCat.of K)).Opens) (v : Fin q -> M) :=
  sheafExteriorTildeIso_hom_section M q U v
def exterior_inv_generator (q : Nat) (U : (Spec (CommRingCat.of K)).Opens) (v : Fin q -> M) :=
  sheafExteriorTildeIso_inv_section M q U v
def exterior_natural (a : Quiver.Hom M N) (q : Nat) := sheafExteriorTildeIso_natural a q
def exterior_zero := sheafExteriorTildeIso_zero M
def exterior_one := sheafExteriorTildeIso_one M
def tensor_identity := sheafTensorTildeIso_id M N
def exterior_identity (q : Nat) := sheafExteriorTildeIso_id M q
end FieldAffine

section InternalRestriction
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
variable [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
variable (M N : ModuleCat A)
def tensor_open := sheafTensorTildeIso_open A B M N
def tensor_inv_open := sheafTensorTildeIso_inv_open A B M N
def exterior_open (q : Nat) := sheafExteriorTildeIso_open A B M q
def exterior_inv_open (q : Nat) := sheafExteriorTildeIso_inv_open A B M q
def tilde_natural (a : Quiver.Hom M N) := sheafTildeRestrictIso_natural A B a
def tilde_hom_generator (U : (Spec (CommRingCat.of B)).Opens) (m : M) :=
  sheafTildeRestrictIso_hom_toOpen A B M U m
def tilde_inv_generator (U : (Spec (CommRingCat.of B)).Opens) (m : M) :=
  sheafTildeRestrictIso_inv_toOpen A B M U m
end InternalRestriction

section FieldCharts
variable (K A B C : Type) [Field K] [CommRing A] [CommRing B] [CommRing C]
variable [Algebra K A] [Algebra K B] [Algebra K C]
variable {X : Scheme} (pX : Quiver.Hom X (Spec (CommRingCat.of K)))
variable (i : Quiver.Hom (Spec (CommRingCat.of A)) X) [IsOpenImmersion i]
variable (j : Quiver.Hom (Spec (CommRingCat.of B)) X) [IsOpenImmersion j]
variable (l : Quiver.Hom (Spec (CommRingCat.of C)) X) [IsOpenImmersion l]
variable (hi : i >> pX = Spec.map (CommRingCat.ofHom (algebraMap K A)))
variable (hj : j >> pX = Spec.map (CommRingCat.ofHom (algebraMap K B)))
variable (hl : l >> pX = Spec.map (CommRingCat.ofHom (algebraMap K C)))
def chart_wedge (p q : Nat)
    (u : SecR pX (omega pX p) i.opensRange) (v : SecR pX (omega pX q) i.opensRange) :=
  omegaChartSections_wedge pX i hi p q u v
def chart_wedge_inv (p q : Nat) (u : Forms K A p) (v : Forms K A q) :=
  omegaChartSections_symm_wedge pX i hi p q u v
def chart_natural (phi : AlgHom K A B)
    (hf : Spec.map (CommRingCat.ofHom phi.toRingHom) >> i = j)
    (q : Nat) (s : SecR pX (omega pX q) i.opensRange) :=
  omegaChartSections_natural K A B pX i j hi hj phi hf q s
def common_refinement (phi : AlgHom K A C) (psi : AlgHom K B C)
    (hp : Spec.map (CommRingCat.ofHom phi.toRingHom) >> i = l)
    (hs : Spec.map (CommRingCat.ofHom psi.toRingHom) >> j = l)
    (q : Nat) (U : X.Opens) (hiU : i.opensRange <= U) (hjU : j.opensRange <= U)
    (s : SecR pX (omega pX q) U) :=
  omegaChartSections_overlap K A B C pX i j l hi hj hl phi psi hp hs q U hiU hjU s
end FieldCharts

section OrdinaryLocalization
variable (R S K : Type) [CommRing R] [CommRing S] [IsDomain S] [Field K]
variable [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K] [IsFractionRing S K]
def ordinary_localization (q : Nat)
    (s : SecR (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (omega (Spec.map (CommRingCat.ofHom (algebraMap R S))) q) (Top.top)) :=
  omega_affine_localization R S K (nonZeroDivisors S)
    (omega_affine_structure R S K) q s
def localized_module (q : Nat) :=
  omega_affine_localizedModule R S K (nonZeroDivisors S) q
end OrdinaryLocalization
end RelativeFormsFractionCrossEndpoint

open Lean Lean.Elab Lean.Elab.Command in
run_cmd do
  let env ← getEnv
  let prefixes : Array Name := #[`RelativeFormsFractionEndpoint,
    `RelativeFormsFractionSuccessiveEndpoint, `RelativeFormsFractionCrossEndpoint,
    `RelativeFormsRefinementEndpoint]
  let required : Array Name := #[
    `RelativeFormsRefinementEndpoint.common_refinement_algebras,
    `RelativeFormsRefinementEndpoint.common_refinement_comparisons,
    `RelativeFormsFractionEndpoint.localizationFlat,
    `RelativeFormsFractionEndpoint.fractionComparison,
    `RelativeFormsFractionEndpoint.canonicalFractionComparison,
    `RelativeFormsFractionEndpoint.fraction_eq_flat,
    `RelativeFormsFractionEndpoint.fraction_hom,
    `RelativeFormsFractionEndpoint.fraction_hom_inv,
    `RelativeFormsFractionEndpoint.fraction_inv_hom,
    `RelativeFormsFractionEndpoint.fraction_exterior,
    `RelativeFormsFractionEndpoint.fraction_wedge,
    `RelativeFormsFractionEndpoint.fraction_wedge_inv,
    `RelativeFormsFractionEndpoint.fraction_zero,
    `RelativeFormsFractionEndpoint.fraction_zero_inv,
    `RelativeFormsFractionEndpoint.fraction_one,
    `RelativeFormsFractionEndpoint.fraction_exterior_one,
    `RelativeFormsFractionEndpoint.fraction_exterior_one_inv,
    `RelativeFormsFractionEndpoint.fraction_scalar_factorization,
    `RelativeFormsFractionEndpoint.fraction_self,
    `RelativeFormsFractionEndpoint.fraction_scalar_self,
    `RelativeFormsFractionEndpoint.fraction_adjoint_self,
    `RelativeFormsFractionEndpoint.fraction_self_inv,
    `RelativeFormsFractionEndpoint.fraction_natural,
    `RelativeFormsFractionEndpoint.fraction_natural_inv,
    `RelativeFormsFractionEndpoint.fraction_scalar_natural,
    `RelativeFormsFractionEndpoint.fraction_adjoint_natural,
    `RelativeFormsFractionEndpoint.fraction_open,
    `RelativeFormsFractionEndpoint.fraction_open_inv,
    `RelativeFormsFractionEndpoint.fraction_scalar_open,
    `RelativeFormsFractionEndpoint.fraction_adjoint_generator,
    `RelativeFormsFractionEndpoint.fraction_inv_eq_flat,
    `RelativeFormsFractionEndpoint.fraction_self_hom,
    `RelativeFormsFractionEndpoint.fraction_affine_cartesian,
    `RelativeFormsFractionEndpoint.fraction_affine_inverse,
    `RelativeFormsFractionEndpoint.fraction_affine_hom_generator,
    `RelativeFormsFractionEndpoint.fraction_affine_inv_generator,
    `RelativeFormsFractionEndpoint.fraction_affine_adjoint_generator,
    `RelativeFormsFractionEndpoint.fraction_affine_tmul,
    `RelativeFormsFractionEndpoint.fraction_affine_geometric_tmul,
    `RelativeFormsFractionEndpoint.fraction_affine_algebraic_generator,
    `RelativeFormsFractionEndpoint.fraction_affine_hom,
    `RelativeFormsFractionEndpoint.fraction_affine_tilde,
    `RelativeFormsFractionEndpoint.fraction_affine_inv_tilde,
    `RelativeFormsFractionEndpoint.fraction_affine_tensor,
    `RelativeFormsFractionEndpoint.fraction_affine_inv_tensor,
    `RelativeFormsFractionEndpoint.fraction_affine_open_tilde,
    `RelativeFormsFractionEndpoint.fraction_affine_inv_open_tilde,
    `RelativeFormsFractionEndpoint.fraction_affine_open_tensor,
    `RelativeFormsFractionEndpoint.fraction_affine_inv_open_tensor,
    `RelativeFormsFractionEndpoint.compositeFlat,
    `RelativeFormsFractionEndpoint.compositeComparison,
    `RelativeFormsFractionEndpoint.second_leg_hom,
    `RelativeFormsFractionEndpoint.second_leg_inv,
    `RelativeFormsFractionEndpoint.second_leg_adjoint,
    `RelativeFormsFractionEndpoint.second_leg_scalar,
    `RelativeFormsFractionEndpoint.second_leg_wedge,
    `RelativeFormsFractionEndpoint.second_leg_wedge_inv,
    `RelativeFormsFractionEndpoint.second_leg_exterior_one,
    `RelativeFormsFractionEndpoint.second_leg_exterior_one_inv,
    `RelativeFormsFractionEndpoint.second_leg_scalar_factorization,
    `RelativeFormsFractionEndpoint.second_leg_zero,
    `RelativeFormsFractionEndpoint.second_leg_zero_inv,
    `RelativeFormsFractionEndpoint.second_leg_one,
    `RelativeFormsFractionEndpoint.second_leg_natural,
    `RelativeFormsFractionEndpoint.second_leg_natural_inv,
    `RelativeFormsFractionEndpoint.second_leg_scalar_natural,
    `RelativeFormsFractionEndpoint.second_leg_adjoint_natural,
    `RelativeFormsFractionEndpoint.second_leg_open,
    `RelativeFormsFractionEndpoint.second_leg_open_inv,
    `RelativeFormsFractionEndpoint.second_leg_scalar_open,
    `RelativeFormsFractionEndpoint.second_leg_adjoint_generator,
    `RelativeFormsFractionEndpoint.secondFractionComparison,
    `RelativeFormsFractionEndpoint.secondFraction_hom,
    `RelativeFormsFractionEndpoint.secondFraction_eq_flat,
    `RelativeFormsFractionEndpoint.first_leg_hom,
    `RelativeFormsFractionEndpoint.first_leg_inv,
    `RelativeFormsFractionEndpoint.first_leg_adjoint,
    `RelativeFormsFractionEndpoint.first_leg_scalar,
    `RelativeFormsFractionSuccessiveEndpoint.first_algebraic,
    `RelativeFormsFractionSuccessiveEndpoint.first_algebraic_equiv,
    `RelativeFormsFractionSuccessiveEndpoint.first_affine,
    `RelativeFormsFractionSuccessiveEndpoint.first_affine_inv,
    `RelativeFormsFractionSuccessiveEndpoint.first_coordinates,
    `RelativeFormsFractionSuccessiveEndpoint.first_geometric_tmul,
    `RelativeFormsFractionSuccessiveEndpoint.first_derivedPushout,
    `RelativeFormsFractionSuccessiveEndpoint.first_direct_cartesian,
    `RelativeFormsFractionSuccessiveEndpoint.first_direct_inverse,
    `RelativeFormsFractionSuccessiveEndpoint.first_direct_generator,
    `RelativeFormsFractionSuccessiveEndpoint.first_direct_inverse_generator,
    `RelativeFormsFractionSuccessiveEndpoint.first_direct_geometric_tmul,
    `RelativeFormsFractionSuccessiveEndpoint.second_algebraic,
    `RelativeFormsFractionSuccessiveEndpoint.second_algebraic_equiv,
    `RelativeFormsFractionSuccessiveEndpoint.second_affine,
    `RelativeFormsFractionSuccessiveEndpoint.second_affine_inv,
    `RelativeFormsFractionSuccessiveEndpoint.second_coordinates,
    `RelativeFormsFractionSuccessiveEndpoint.second_geometric_tmul,
    `RelativeFormsFractionSuccessiveEndpoint.second_derivedPushout,
    `RelativeFormsFractionSuccessiveEndpoint.second_direct_cartesian,
    `RelativeFormsFractionSuccessiveEndpoint.second_direct_inverse,
    `RelativeFormsFractionSuccessiveEndpoint.second_direct_generator,
    `RelativeFormsFractionSuccessiveEndpoint.second_direct_inverse_generator,
    `RelativeFormsFractionSuccessiveEndpoint.second_direct_geometric_tmul,
    `RelativeFormsFractionCrossEndpoint.tilde_wedge,
    `RelativeFormsFractionCrossEndpoint.tilde_wedge_inv,
    `RelativeFormsFractionCrossEndpoint.tensor_generator,
    `RelativeFormsFractionCrossEndpoint.tensor_inv_generator,
    `RelativeFormsFractionCrossEndpoint.exterior_generator,
    `RelativeFormsFractionCrossEndpoint.exterior_inv_generator,
    `RelativeFormsFractionCrossEndpoint.exterior_natural,
    `RelativeFormsFractionCrossEndpoint.exterior_zero,
    `RelativeFormsFractionCrossEndpoint.exterior_one,
    `RelativeFormsFractionCrossEndpoint.tensor_identity,
    `RelativeFormsFractionCrossEndpoint.exterior_identity,
    `RelativeFormsFractionCrossEndpoint.tensor_open,
    `RelativeFormsFractionCrossEndpoint.tensor_inv_open,
    `RelativeFormsFractionCrossEndpoint.exterior_open,
    `RelativeFormsFractionCrossEndpoint.exterior_inv_open,
    `RelativeFormsFractionCrossEndpoint.tilde_natural,
    `RelativeFormsFractionCrossEndpoint.tilde_hom_generator,
    `RelativeFormsFractionCrossEndpoint.tilde_inv_generator,
    `RelativeFormsFractionCrossEndpoint.chart_wedge,
    `RelativeFormsFractionCrossEndpoint.chart_wedge_inv,
    `RelativeFormsFractionCrossEndpoint.chart_natural,
    `RelativeFormsFractionCrossEndpoint.common_refinement,
    `RelativeFormsFractionCrossEndpoint.ordinary_localization,
    `RelativeFormsFractionCrossEndpoint.localized_module]
  for n in required do
    unless env.contains n do throwError "Missing required fraction consumer {n}"
  let names := env.constants.toList.filterMap fun (n, _) =>
    if prefixes.any (·.isPrefixOf (privateToUserName n)) then some n else none
  unless names.length ≥ required.size do throwError "Incomplete fraction consumer inventory"
  for n in names do
    let some ci := env.find? n | throwError "Missing fraction consumer {n}"
    unless (env.checked.get.find? n).isSome do
      throwError "Unchecked fraction consumer {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe fraction consumer {n}"
    if ci matches .axiomInfo _ then throwError "Axiomatic fraction consumer {n}"
    if (env.find? (Compiler.mkUnsafeRecName n)).isSome ||
        (Compiler.getImplementedBy? env n).isSome || isExtern env n then
      throwError "Nonstandard fraction consumer {n}"
    let axs ← liftCoreM <| collectAxioms n
    unless axs.toList.all [``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Nonstandard fraction axioms {n}: {axs}"
  for n in #[`RelativeFormsFractionEndpoint.fraction_wedge,
      `RelativeFormsFractionEndpoint.fraction_affine_tilde,
      `RelativeFormsFractionEndpoint.fraction_affine_inv_open_tensor,
      `RelativeFormsFractionEndpoint.first_leg_hom,
      `RelativeFormsFractionSuccessiveEndpoint.first_affine] do
    let ci := (env.find? n).get!
    liftTermElabM do
      Lean.Meta.forallTelescope ci.type fun xs _ => do
        let ts : Array Expr ← xs.mapM fun x => do return ← Lean.Meta.inferType x
        unless ts.any (·.isAppOf ``IsDomain) && ts.any (·.isAppOf ``IsFractionRing) do
          throwError "Original fraction hypotheses absent: {n}"
        if ts.any (·.isAppOf ``Module.Flat) then
          throwError "Extra flatness premise on fraction consumer: {n}"
  let ci := (env.find? `RelativeFormsFractionEndpoint.second_leg_hom).get!
  liftTermElabM do
    Lean.Meta.forallTelescope ci.type fun xs _ => do
      let ts : Array Expr ← xs.mapM fun x => do return ← Lean.Meta.inferType x
      unless ts.any (·.isAppOf ``IsDomain) && ts.any (·.isAppOf ``IsFractionRing) &&
          ts.any (·.isAppOf ``Module.Flat) do
        throwError "Original second-leg hypotheses absent"
      unless (ts.filter (·.isAppOf ``IsDomain)).size == 1 &&
          (ts.filter (·.isAppOf ``Module.Flat)).size == 1 do
        throwError "Extra second-leg domain or flatness premise"
  logInfo m!"Fraction consumers: {names.length} checked constants; original hypotheses retained"
