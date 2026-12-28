import PoleReduction.DifferentialForms.SheafFormsAffine.Comparisons
import Lean.Util.CollectAxioms
import PoleReduction.DifferentialForms.SheafExteriorOperations.Tilde
import PoleReduction.DifferentialForms.SheafExteriorOperations.Pullback
import PoleReduction.DifferentialForms.SheafFormsAffine.Cotangent

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency true

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
set_option backward.isDefEq.respectTransparency true in
example (q : Nat) : omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q ≅
    tilde (R := CommRingCat.of A)
      (ModuleCat.of A (Projective.DifferentialForms.Forms R A q)) := omega_affine_iso R A q
example (q : Nat) : SecR (Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q) ⊤ ≃ₗ[R]
      Projective.DifferentialForms.Forms R A q := omega_affine_sections R A q

variable {R} {X Y : Scheme}
  (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
  (g : X ⟶ Y) (h : g ≫ pY = pX)
example (q : Nat) : omegaPullback pY pX g h q =
    (sheafExteriorPullbackIso g (cotangentSheaf pY) q).hom ≫
      sheafExteriorMap (cotangentPullback pY pX g h) q :=
  omegaPullback_eq_exteriorPullback pY pX g h q
example (j : Y ⟶ X) [IsOpenImmersion j] (q : Nat) :
    (omega pX q).restrict j ≅ omega (j ≫ pX) q := omegaRestrictIso pX j q
example (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))) (q : Nat) :
    SecR pX (omega pX q) i.opensRange ≃ₗ[R]
      Projective.DifferentialForms.Forms R A q := omegaChartSections pX i hi q

example (q : Nat) : (omega_affine_iso R A q).hom ≫ (omega_affine_iso R A q).inv = 𝟙 _ :=
  (omega_affine_iso R A q).hom_inv_id
example (q : Nat) : (omega_affine_iso R A q).inv ≫ (omega_affine_iso R A q).hom = 𝟙 _ :=
  (omega_affine_iso R A q).inv_hom_id
example (q : Nat) (s : SecR (Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q) ⊤) :
    (omega_affine_sections R A q).symm (omega_affine_sections R A q s) = s :=
  (omega_affine_sections R A q).symm_apply_apply s
example (q : Nat) (w : Projective.DifferentialForms.Forms R A q) :
    omega_affine_sections R A q ((omega_affine_sections R A q).symm w) = w :=
  (omega_affine_sections R A q).apply_symm_apply w
example (j : Y ⟶ X) [IsOpenImmersion j] (q : Nat) :
    (omegaRestrictIso pX j q).hom ≫ (omegaRestrictIso pX j q).inv = 𝟙 _ :=
  (omegaRestrictIso pX j q).hom_inv_id
example (j : Y ⟶ X) [IsOpenImmersion j] (q : Nat) :
    (omegaRestrictIso pX j q).inv ≫ (omegaRestrictIso pX j q).hom = 𝟙 _ :=
  (omegaRestrictIso pX j q).inv_hom_id
example {M N : X.Modules} (e : M ≅ N) (q : Nat) :
    (sheafExteriorMapIso e q).hom ≫ (sheafExteriorMapIso e q).inv = 𝟙 _ :=
  (sheafExteriorMapIso e q).hom_inv_id
example {M N : X.Modules} (e : M ≅ N) (q : Nat) :
    (sheafExteriorMapIso e q).inv ≫ (sheafExteriorMapIso e q).hom = 𝟙 _ :=
  (sheafExteriorMapIso e q).inv_hom_id

example : omega_affine_iso R A 0 = omega_affine_zero_iso R A := omega_affine_iso_zero

set_option backward.isDefEq.respectTransparency true in
example : omega_affine_iso R A 1 ≪≫
    (tilde.functor (CommRingCat.of A)).mapIso
      (exteriorPower.oneEquiv A (KaehlerDifferential R A)).toModuleIso =
    omegaOneIso (Spec.map (CommRingCat.ofHom (algebraMap R A))) ≪≫ cotangentAffineIso R A := by
  apply Iso.ext
  exact omega_affine_iso_one

example (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))) (q : Nat) :
    Function.LeftInverse (omegaChartSections pX i hi q).invFun
      (omegaChartSections pX i hi q).toFun := (omegaChartSections pX i hi q).left_inv
example (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))) (q : Nat) :
    Function.RightInverse (omegaChartSections pX i hi q).invFun
      (omegaChartSections pX i hi q).toFun := (omegaChartSections pX i hi q).right_inv

section Localization
variable (B : Type) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  (T : Submonoid A) [IsLocalization T B]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap R B))
local notation "kAB" => Spec.map (CommRingCat.ofHom (algebraMap A B))
example (h : kAB ≫ pA = pB) (q : Nat) (s : SecR pA (omega pA q) ⊤) :
    omega_affine_sections R B q (omegaPullbackTopSections pA pB kAB h q s) =
      Projective.DifferentialForms.formMapAlgebraLinear R A B q
        (omega_affine_sections R A q s) := omega_affine_localization R A B T h q s
set_option backward.isDefEq.respectTransparency true in
example (q : Nat) : IsLocalizedModule T
    (Projective.DifferentialForms.formMapAlgebraLinear R A B q) :=
  omega_affine_localizedModule R A B T q
end Localization

example (f : A) (q : Nat) :
    (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q).restrict
        (Scheme.Opens.ι (PrimeSpectrum.basicOpen f)) ≅
      (Scheme.Modules.restrictFunctor (basicOpenIsoSpecAway (R := CommRingCat.of A) f).hom).obj
        (omega (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) q) :=
  omegaAffineBasicChartIso R A f q ≪≫
    (Scheme.Modules.restrictFunctor (basicOpenIsoSpecAway (R := CommRingCat.of A) f).hom).mapIso
      (omega_affine_iso R (Localization.Away f) q).symm

example (q : Nat) :
    (omegaAffineBasicChartIso R A (0 : A) q).hom ≫
      (omegaAffineBasicChartIso R A (0 : A) q).inv = 𝟙 _ :=
  (omegaAffineBasicChartIso R A (0 : A) q).hom_inv_id
example (q : Nat) :
    (omegaAffineBasicChartIso (ZMod 4) (ZMod 4) (2 : ZMod 4) q).inv ≫
      (omegaAffineBasicChartIso (ZMod 4) (ZMod 4) (2 : ZMod 4) q).hom = 𝟙 _ :=
  (omegaAffineBasicChartIso (ZMod 4) (ZMod 4) (2 : ZMod 4) q).inv_hom_id
example (q : Nat) :
    (omega_affine_iso (ZMod 1) (ZMod 1) q).hom ≫
      (omega_affine_iso (ZMod 1) (ZMod 1) q).inv = 𝟙 _ :=
  (omega_affine_iso (ZMod 1) (ZMod 1) q).hom_inv_id
example :
    (omega_affine_iso (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) 2).inv ≫
      (omega_affine_iso (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) 2).hom = 𝟙 _ :=
  (omega_affine_iso (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) 2).inv_hom_id

section ChartSquares
open Projective.DifferentialForms
variable (B C : Type) [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
  (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
  (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
  (l : Spec (CommRingCat.of C) ⟶ X) [IsOpenImmersion l]
  (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
  (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
  (hl : l ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R C)))
  (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C)
  (hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ i = j)
  (hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ j = l)

set_option backward.isDefEq.respectTransparency true in
example (q : Nat) (s : SecR pX (omega pX q) i.opensRange) :
    omegaChartSections pX j hj q
      ((((baseLinear pX).obj (omega pX q)).obj.map
        (homOfLE (omegaChartRange_le i j _ hφ)).op) s) =
      formMapOfHom R A B φ q (omegaChartSections pX i hi q s) :=
  omegaChartSections_natural R A B pX i j hi hj φ hφ q s

include hl hψ in
set_option backward.isDefEq.respectTransparency true in
example (q : Nat) (s : SecR pX (omega pX q) i.opensRange) :
    omegaChartSections pX l hl q
      ((((baseLinear pX).obj (omega pX q)).obj.map
        (homOfLE (omegaChartRange_le j l _ hψ)).op)
        (((((baseLinear pX).obj (omega pX q)).obj.map
          (homOfLE (omegaChartRange_le i j _ hφ)).op)) s)) =
      formMapOfHom R B C ψ q
        (formMapOfHom R A B φ q (omegaChartSections pX i hi q s)) := by
  exact (omegaChartSections_natural R B C pX j l hj hl ψ hψ q _).trans
    (congrArg (formMapOfHom R B C ψ q)
      (omegaChartSections_natural R A B pX i j hi hj φ hφ q s))
end ChartSquares

section DoubleLocalization
open Projective.DifferentialForms
variable (B C : Type) [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
  [Algebra A C] [Algebra B C] [IsScalarTower R A C] [IsScalarTower R B C]
  (TA : Submonoid A) [IsLocalization TA C] (TB : Submonoid B) [IsLocalization TB C]
  (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
  (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
  (l : Spec (CommRingCat.of C) ⟶ X) [hlo : IsOpenImmersion l]
  (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
  (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
  (hl : l ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R C)))
  (hA : Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ i = l)
  (hB : Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ j = l)
include hlo hl hA hB TA TB in
set_option backward.isDefEq.respectTransparency true in
example (q : Nat) (U : X.Opens) (hiU : i.opensRange ≤ U) (hjU : j.opensRange ≤ U)
    (s : SecR pX (omega pX q) U) :
    formMapOfHom R A C (IsScalarTower.toAlgHom R A C) q
      (omegaChartSections pX i hi q
        ((((baseLinear pX).obj (omega pX q)).obj.map (homOfLE hiU).op) s)) =
    formMapOfHom R B C (IsScalarTower.toAlgHom R B C) q
      (omegaChartSections pX j hj q
        ((((baseLinear pX).obj (omega pX q)).obj.map (homOfLE hjU).op) s)) :=
  omegaChartSections_overlap R A B C pX i j l hi hj hl
    (IsScalarTower.toAlgHom R A C) (IsScalarTower.toAlgHom R B C) hA hB q U hiU hjU s
end DoubleLocalization


section GeneratorLaws
local instance (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

example (q : Nat) (a : A) (t : Fin q → A) :
    omega_affine_sections R A q
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
        sheafExteriorSection (cotangentSheaf
          (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q (op ⊤)
          (fun i => (cotangentDerivation _).d
            ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (t i)))) =
      a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i)) :=
  omega_affine_sections_top_generator R A q a t

example (q : Nat) (a : A) (t : Fin q → A) :
    (omega_affine_sections R A q).symm
      (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i))) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
        sheafExteriorSection (cotangentSheaf
          (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q (op ⊤)
          (fun i => (cotangentDerivation _).d
            ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (t i))) :=
  omega_affine_sections_symm_top_generator R A q a t

example (q : Nat) (U : (Spec (CommRingCat.of A)).Opensᵒᵖ)
    (a : (Spec (CommRingCat.of A)).presheaf.obj U)
    (t : Fin q → (Spec (CommRingCat.of A)).presheaf.obj U) :
    (omega_affine_iso R A q).hom.val.app U
      (a • sheafExteriorSection (cotangentSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q U
          (fun i => (cotangentDerivation _).d (t i))) =
      a • (sheafExteriorTildeIso (ModuleCat.of A (KaehlerDifferential R A)) q).hom.val.app U
        (sheafExteriorSection _ q U (fun i => (cotangentAffineDerivation R A).d (t i))) :=
  omega_affine_iso_hom_section q U a t

example (q : Nat) (U : (Spec (CommRingCat.of A)).Opensᵒᵖ)
    (a : (Spec (CommRingCat.of A)).presheaf.obj U)
    (t : Fin q → (Spec (CommRingCat.of A)).presheaf.obj U) :
    (omega_affine_iso R A q).inv.val.app U
      (a • (sheafExteriorTildeIso (ModuleCat.of A (KaehlerDifferential R A)) q).hom.val.app U
        (sheafExteriorSection _ q U (fun i => (cotangentAffineDerivation R A).d (t i)))) =
      a • sheafExteriorSection (cotangentSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q U
          (fun i => (cotangentDerivation _).d (t i)) :=
  omega_affine_iso_inv_section q U a t

example (j : Y ⟶ X) [IsOpenImmersion j] (q : Nat) :
    (omegaRestrictIso pX j q).hom =
      (Scheme.Modules.restrictFunctorIsoPullback j).hom.app (omega pX q) ≫
        omegaPullback pX (j ≫ pX) j rfl q := omegaRestrictIso_hom pX j q

example (j : Y ⟶ X) [IsOpenImmersion j] (q : Nat) (U : Y.Opens)
    (a : Y.presheaf.obj (op U)) (t : Fin q → Y.presheaf.obj (op U)) :
    (omegaRestrictIso pX j q).inv.val.app (op U)
      (a • sheafExteriorSection (cotangentSheaf (j ≫ pX)) q (op U)
        (fun i => (cotangentDerivation (j ≫ pX)).d (t i))) =
      (j.appIso U).inv a • sheafExteriorSection (cotangentSheaf pX) q (op (j ''ᵁ U))
        (fun i => (cotangentDerivation pX).d ((j.appIso U).inv (t i))) :=
  omegaRestrictIso_inv_generator pX j q U a t

example (q : Nat) :
    omegaRestrictIso pX (𝟙 X) q ≪≫
        eqToIso (congrArg (fun p => omega p q) (Category.id_comp pX)) =
      (Scheme.Modules.restrictFunctorId (X := X)).app (omega pX q) :=
  omegaRestrictIso_id pX q

example {Z : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (i : Z ⟶ Y) [IsOpenImmersion i] (q : Nat) :
    omegaRestrictIso pX (i ≫ j) q ≪≫
        eqToIso (congrArg (fun p => omega p q) (Category.assoc i j pX)) =
      (Scheme.Modules.restrictFunctorComp i j).app (omega pX q) ≪≫
        (Scheme.Modules.restrictFunctor i).mapIso (omegaRestrictIso pX j q) ≪≫
          omegaRestrictIso (j ≫ pX) i q := omegaRestrictIso_comp pX j i q
end GeneratorLaws

section AdditionalPublicLaws
open Projective.DifferentialForms
local instance (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule
attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction
variable (j : Y ⟶ X) [IsOpenImmersion j]

example (q : Nat) (U : Y.Opens)
    (t : Fin q → X.presheaf.obj (op (j ''ᵁ U))) :
    (omegaRestrictIso pX j q).hom.val.app (op U)
      (sheafExteriorSection (cotangentSheaf pX) q (op (j ''ᵁ U))
        (fun i => (cotangentDerivation pX).d (t i))) =
      sheafExteriorSection (cotangentSheaf (j ≫ pX)) q (op U)
        (fun i => (cotangentDerivation (j ≫ pX)).d ((j.appIso U).hom (t i))) :=
  omegaRestrictIso_hom_section pX j q U t

example (q : Nat) {U V : Y.Opensᵒᵖ} (f : U ⟶ V)
    (s : ((omega pX q).restrict j).val.obj U) :
    (omega (j ≫ pX) q).val.map f ((omegaRestrictIso pX j q).hom.val.app U s) =
      (omegaRestrictIso pX j q).hom.val.app V (((omega pX q).restrict j).val.map f s) :=
  omegaRestrictIso_hom_restrict pX j q f s

example (q : Nat) {U V : Y.Opensᵒᵖ} (f : U ⟶ V)
    (s : (omega (j ≫ pX) q).val.obj U) :
    ((omega pX q).restrict j).val.map f ((omegaRestrictIso pX j q).inv.val.app U s) =
      (omegaRestrictIso pX j q).inv.val.app V ((omega (j ≫ pX) q).val.map f s) :=
  omegaRestrictIso_inv_restrict pX j q f s

example
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q : Nat) (a : A) (t : Fin q → A) :
    (omegaChartSections pX i hi q).symm
      (a • exteriorPower.ιMulti A q (fun l => KaehlerDifferential.D R A (t l))) =
      (IsOpenImmersion.ΓIsoTop i).hom
          (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) a) •
        sheafExteriorSection (cotangentSheaf pX) q (op i.opensRange)
          (fun l => (cotangentDerivation pX).d ((IsOpenImmersion.ΓIsoTop i).hom
            (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) (t l)))) :=
  omegaChartSections_symm_generator pX i hi q a t

example
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q : Nat) (a : A) (t : Fin q → A) :
    omegaChartSections pX i hi q
      ((IsOpenImmersion.ΓIsoTop i).hom
          (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) a) •
        sheafExteriorSection (cotangentSheaf pX) q (op i.opensRange)
          (fun l => (cotangentDerivation pX).d ((IsOpenImmersion.ΓIsoTop i).hom
            (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) (t l))))) =
      a • exteriorPower.ιMulti A q (fun l => KaehlerDifferential.D R A (t l)) :=
  (omegaChartSections pX i hi q).eq_symm_apply.mp
    (omegaChartSections_symm_generator pX i hi q a t).symm

end AdditionalPublicLaws

section AdditionalAffineLaws
open Projective.DifferentialForms
variable (B C : Type) [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
  (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C)
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap R B))
local notation "pC" => Spec.map (CommRingCat.ofHom (algebraMap R C))
local notation "k" => Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "kAB" => Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "kBC" => Spec.map (CommRingCat.ofHom ψ.toRingHom)

example (h : k ≫ pA = pB) (q : Nat) (s : SecR pA (omega pA q) ⊤) :
    omega_affine_sections R B q (omegaPullbackTopSections pA pB k h q s) =
      formMapOfHom R A B φ q (omega_affine_sections R A q s) :=
  omega_affine_sections_natural R A B φ h q s

example (h : k ≫ pA = pB) (q : Nat)
    (w : Forms R A q) :
    omegaPullbackTopSections pA pB k h q ((omega_affine_sections R A q).symm w) =
      (omega_affine_sections R B q).symm (formMapOfHom R A B φ q w) :=
  omega_affine_sections_inv_natural R A B φ h q w

example (q : Nat) (s : SecR pA (omega pA q) ⊤) :
    omega_affine_sections R A q
      (omegaPullbackTopSections pA pA (𝟙 _) (by simp) q s) = omega_affine_sections R A q s :=
  omega_affine_sections_id R A q s

example (hφ : kAB ≫ pA = pB) (hψ : kBC ≫ pB = pC)
    (q : Nat) (s : SecR pA (omega pA q) ⊤) :
    omega_affine_sections R C q
      (omegaPullbackTopSections pB pC kBC hψ q
        (omegaPullbackTopSections pA pB kAB hφ q s)) =
      formMapOfHom R B C ψ q (formMapOfHom R A B φ q (omega_affine_sections R A q s)) :=
  omega_affine_sections_comp R A B C φ ψ hφ hψ q s

end AdditionalAffineLaws

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `PoleReduction.DifferentialForms.SheafExteriorOperations.Core,
    `PoleReduction.DifferentialForms.SheafFormsAffine.Core,
    `PoleReduction.DifferentialForms.SheafFormsPullback.Core,
    `PoleReduction.DifferentialForms.SheafExteriorOperations.Tilde,
    `PoleReduction.DifferentialForms.SheafExteriorOperations.Pullback,
    `PoleReduction.DifferentialForms.SheafFormsAffine.Cotangent,
    `PoleReduction.DifferentialForms.SheafFormsAffine.Comparisons]
  let mut all : Array Name := #[]
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let stored := env.header.moduleData[idx.toNat]!.constNames
    let mut scanned : Array Name := #[]
    for (n, _) in env.constants.map₁.toList ++ env.constants.map₂.toList do
      if env.getModuleIdxFor? n == some idx then scanned := scanned.push n
    unless !stored.isEmpty && stored.size == scanned.size && stored.all scanned.contains do
      throwError "Empty or mismatched module inventory: {m}"
    all := all ++ scanned
    logInfo (s!"MODULE {m} {scanned.size}")
  let required : Array Name := #[`Projective.GeometricCohomology.omegaPullback_eq_exteriorPullback,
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
    `Projective.GeometricCohomology.omega_affine_sections_symm_top_generator]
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
  unless !(← standard #[`AbsentComparisonControl]) do throwError "Missing constant accepted"
  unless !(← standard #[]) do throwError "Empty axiom audit accepted"
  for m in modules do
    let idx := (env.getModuleIdx? m).get!
    for n in env.header.moduleData[idx.toNat]!.constNames do
      let axioms ← liftCoreM <| collectAxioms n
      logInfo (s!"INVENTORY {m} | {n} | {axioms}")
  logInfo (s!"AUDIT PASS: {all.size} constants and all rejecting controls")
