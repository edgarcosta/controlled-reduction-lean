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

section Affine
variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "T" => tilde (R := CommRingCat.of A) (ModuleCat.of A (KaehlerDifferential R A))
local instance (U : (Spec (CommRingCat.of A)).Opensᵒᵖ) :
    Module ((Spec (CommRingCat.of A)).presheaf.obj U) ((cotangentSheaf pA).val.obj U) :=
  ((cotangentSheaf pA).val.obj U).isModule
local instance (U : (Spec (CommRingCat.of A)).Opensᵒᵖ) :
    Module ((Spec (CommRingCat.of A)).presheaf.obj U) ((T).val.obj U) :=
  ((T).val.obj U).isModule
example : cotangentSheaf pA ≅ T := cotangentAffineIso R A
example (f : A) :
    (cotangentSheaf pA).val.obj (op (PrimeSpectrum.basicOpen f)) →ₗ[
      (Spec (CommRingCat.of A)).presheaf.obj (op (PrimeSpectrum.basicOpen f))]
      (T).val.obj (op (PrimeSpectrum.basicOpen f)) := cotangentAffineBasicHom R A f
example (f : A) :
    (T).val.obj (op (PrimeSpectrum.basicOpen f)) →ₗ[
      (Spec (CommRingCat.of A)).presheaf.obj (op (PrimeSpectrum.basicOpen f))]
      (cotangentSheaf pA).val.obj (op (PrimeSpectrum.basicOpen f)) := cotangentAffineBasicInv R A f
local notation "SX" => Spec (CommRingCat.of A)
local notation "K" => KaehlerDifferential R A
local instance (U : (SX).Opensᵒᵖ) : Algebra A ((SX).presheaf.obj U) :=
  inferInstanceAs (Algebra (CommRingCat.of A) ((Spec.structureSheaf (CommRingCat.of A)).obj.obj U))
local instance (f : A) :
    IsLocalization.Away f ((SX).presheaf.obj (op (PrimeSpectrum.basicOpen f))) :=
  inferInstanceAs (IsLocalization.Away f
    ((Spec.structureSheaf (CommRingCat.of A)).obj.obj (op (PrimeSpectrum.basicOpen f))))
open PrimeSpectrum

local instance (U : (SX).Opensᵒᵖ) :
    Module ((SX).presheaf.obj U) ((modulesSpecToSheaf.obj (T)).presheaf.obj U) :=
  ((T).val.obj U).isModule

example (f : A) :
    (cotangentSheaf pA).val.obj (op (basicOpen f)) →ₗ[(SX).presheaf.obj (op (basicOpen f))]
      (T).val.obj (op (basicOpen f)) := cotangentAffineBasicHom R A f

example (f : A) :
    (T).val.obj (op (basicOpen f)) →ₗ[(SX).presheaf.obj (op (basicOpen f))]
      (cotangentSheaf pA).val.obj (op (basicOpen f)) := cotangentAffineBasicInv R A f

example (f : A) :
    let B := (SX).presheaf.obj (op (basicOpen f))
    letI : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
    KaehlerDifferential R B ≃ₗ[B] (T).val.obj (op (basicOpen f)) := by
  exact cotangentAffineBasicKaehlerEquiv R A f

example (f : A) : (cotangentAffineBasicChartIso R A f).hom ≫
    (cotangentAffineBasicChartIso R A f).inv = 𝟙 _ :=
  (cotangentAffineBasicChartIso R A f).hom_inv_id

example (f : A) : (cotangentAffineBasicChartIso R A f).inv ≫
    (cotangentAffineBasicChartIso R A f).hom = 𝟙 _ :=
  (cotangentAffineBasicChartIso R A f).inv_hom_id

example : (cotangentAffineIso R A).hom ≫ (cotangentAffineIso R A).inv = 𝟙 _ :=
  (cotangentAffineIso R A).hom_inv_id

example : (cotangentAffineIso R A).inv ≫ (cotangentAffineIso R A).hom = 𝟙 _ :=
  (cotangentAffineIso R A).inv_hom_id

example (f : A) :
    (cotangentAffineBasicInv R A f).comp (cotangentAffineBasicHom R A f) = LinearMap.id := by
  apply cotangentAffineBasicHom_inv

example (f : A) :
    (cotangentAffineBasicHom R A f).comp (cotangentAffineBasicInv R A f) = LinearMap.id := by
  apply cotangentAffineBasicInv_hom

example (f g : A) (h : basicOpen g ≤ basicOpen f)
    (s : (cotangentSheaf pA).val.obj (op (basicOpen f))) :
    (T).val.map (homOfLE h).op (cotangentAffineBasicHom R A f s) =
      cotangentAffineBasicHom R A g ((cotangentSheaf pA).val.map (homOfLE h).op s) := by
  apply cotangentAffineBasicHom_restrict

example (f g : A) (h : basicOpen g ≤ basicOpen f)
    (s : (T).val.obj (op (basicOpen f))) :
    (cotangentSheaf pA).val.map (homOfLE h).op (cotangentAffineBasicInv R A f s) =
      cotangentAffineBasicInv R A g ((T).val.map (homOfLE h).op s) := by
  apply cotangentAffineBasicInv_restrict

example (f : A) (a : (SX).presheaf.obj (op (basicOpen f))) :
    cotangentAffineBasicHom R A f ((cotangentDerivation pA).d a) = cotangentAffineBasicDerivation
      R A f a := by
  apply cotangentAffineBasicHom_d

example (f a : A) :
    cotangentAffineBasicInv R A f
      (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A K) (basicOpen f)
        (KaehlerDifferential.D R A a)) =
      (cotangentDerivation pA).d (algebraMap A ((SX).presheaf.obj (op (basicOpen f))) a) := by
  apply cotangentAffineBasicInv_d

example (f a : A) (n : ℕ) :
    let B := (SX).presheaf.obj (op (basicOpen f))
    let u : B := IsLocalization.Away.invSelf f
    cotangentAffineBasicHom R A f
      ((cotangentDerivation pA).d (algebraMap A B a * u ^ n)) =
        u ^ n • tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A K) (basicOpen f)
          (KaehlerDifferential.D R A a) -
        (n : B) • (algebraMap A B a * u ^ (n + 1)) •
          tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A K) (basicOpen f)
            (KaehlerDifferential.D R A f) := by
  apply cotangentAffineBasicHom_fraction

example (U : (SX).Opensᵒᵖ) (a : (SX).presheaf.obj U) :
    (cotangentAffineIso R A).hom.val.app U ((cotangentDerivation pA).d a) =
      (cotangentAffineDerivation R A).d a := by
  apply cotangentAffineIso_hom_d

example (U : (SX).Opens) (a : A) :
    (cotangentAffineIso R A).hom.val.app (op U)
      ((cotangentDerivation pA).d (algebraMap A ((SX).presheaf.obj (op U)) a)) =
        tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A K) U
          (KaehlerDifferential.D R A a) := by
  apply cotangentAffineIso_hom_algebraMap

example (U : (SX).Opens) (a : A) :
    (cotangentAffineIso R A).inv.val.app (op U)
      (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A K) U (KaehlerDifferential.D R A a)) =
        (cotangentDerivation pA).d (algebraMap A ((SX).presheaf.obj (op U)) a) := by
  apply cotangentAffineIso_inv_algebraMap

example (a : A) :
    cotangentAffineSections R A
      ((cotangentDerivation pA).d ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
        KaehlerDifferential.D R A a := by
  apply cotangentAffineSections_d

private theorem affineTestStructure (B : Type) [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] :
    Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ pA =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

section Naturality
variable (B : Type) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap R B))
local notation "kAB" => Spec.map (CommRingCat.ofHom (algebraMap A B))

example (s : SecR pA (cotangentSheaf pA) ⊤) :
    cotangentAffineSections R B
      (cotangentPullbackTopSections pA pB kAB (affineTestStructure R A B) s) =
        KaehlerDifferential.map R R A B (cotangentAffineSections R A s) := by
  apply cotangentAffineSections_natural
end Naturality

example (m : cotangentSheaf pA ⟶ T)
    (h : ∀ f : A, (m.val.app (op (basicOpen f))).hom = cotangentAffineBasicHom R A f) :
    m = (cotangentAffineIso R A).hom := by
  exact cotangentAffineIso_hom_ext R A m h

example (s : SecR pA (cotangentSheaf pA) ⊤) :
    cotangentAffineSections R A
      (cotangentPullbackTopSections pA pA (𝟙 _) (by simp) s) = cotangentAffineSections R A s := by
  apply cotangentAffineSections_id

example (B C : Type) [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] [Algebra A B] [Algebra B C]
    [IsScalarTower R A B] [IsScalarTower R B C]
    (s : SecR pA (cotangentSheaf pA) ⊤) :
    cotangentAffineSections R C
      (cotangentPullbackTopSections pA (Spec.map (CommRingCat.ofHom (algebraMap R C)))
        (Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (by rw [Category.assoc, affineTestStructure R A B, affineTestStructure R B C]) s) =
      KaehlerDifferential.map R R B C
        (KaehlerDifferential.map R R A B (cotangentAffineSections R A s)) := by
  apply cotangentAffineSections_comp

example (U : (SX).Opensᵒᵖ) (a : (SX).presheaf.obj U) :
    (cotangentAffineIso R A).inv.val.app U ((cotangentAffineDerivation R A).d a) =
      (cotangentDerivation pA).d a := by
  apply cotangentAffineIso_inv_d

example (S : Submonoid A) (s : SecR pA (cotangentSheaf pA) ⊤) :
    cotangentAffineSections R (Localization S)
      (cotangentPullbackTopSections pA
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization S))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization S))))
        (affineTestStructure R A (Localization S)) s) =
      KaehlerDifferential.map R R A (Localization S) (cotangentAffineSections R A s) := by
  exact cotangentAffineSections_natural R A (Localization S) s

end Affine

section AffineOpen
variable (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]
  (j : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]
  (h : j ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
    Spec.map (CommRingCat.ofHom (algebraMap R B)))
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap R B))
local notation "TB" => tilde (R := CommRingCat.of B) (ModuleCat.of B (KaehlerDifferential R B))

example : (cotangentSheaf (R := R) pA).restrict j ≅ TB :=
  cotangentAffineOpenIso R A B j h

example : (cotangentAffineOpenIso R A B j h).hom ≫
    (cotangentAffineOpenIso R A B j h).inv = 𝟙 _ :=
  (cotangentAffineOpenIso R A B j h).hom_inv_id

example : (cotangentAffineOpenIso R A B j h).inv ≫
    (cotangentAffineOpenIso R A B j h).hom = 𝟙 _ :=
  (cotangentAffineOpenIso R A B j h).inv_hom_id

example (U : (Spec (CommRingCat.of B)).Opensᵒᵖ)
    (a : (Spec (CommRingCat.of A)).presheaf.obj (op (j ''ᵁ U.unop))) :
    (cotangentAffineOpenIso R A B j h).hom.val.app U
      ((cotangentDerivation (R := R) (X := Spec (CommRingCat.of A)) pA).d a) =
      (cotangentAffineDerivation R B).d ((j.appIso U.unop).hom a) := by
  apply cotangentAffineOpenIso_d

example :
    cotangentAffineOpenIso R A B j h ≪≫ (cotangentAffineIso R B).symm =
      cotangentRestrictIso pA j ≪≫ eqToIso (congrArg (cotangentSheaf (R := R)) h) := by
  apply cotangentAffineOpenIso_cotangent

example
    {U V : (Spec (CommRingCat.of B)).Opensᵒᵖ} (i : U ⟶ V)
    (s : ((cotangentSheaf (R := R) (X := Spec (CommRingCat.of A)) pA).restrict j).val.obj U) :
    (TB).val.map i ((cotangentAffineOpenIso R A B j h).hom.val.app U s) =
      (cotangentAffineOpenIso R A B j h).hom.val.app V
        (((cotangentSheaf (R := R) (X := Spec (CommRingCat.of A)) pA).restrict j).val.map i s) := by
  apply cotangentAffineOpenIso_hom_restrict

example
    {U V : (Spec (CommRingCat.of B)).Opensᵒᵖ} (i : U ⟶ V) (s : (TB).val.obj U) :
    ((cotangentSheaf (R := R) (X := Spec (CommRingCat.of A)) pA).restrict j).val.map i
        ((cotangentAffineOpenIso R A B j h).inv.val.app U s) =
      (cotangentAffineOpenIso R A B j h).inv.val.app V ((TB).val.map i s) := by
  apply cotangentAffineOpenIso_inv_restrict

end AffineOpen

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))

example :
    cotangentAffineOpenIso R A A (𝟙 _) (Category.id_comp pA) =
      (Scheme.Modules.restrictFunctorId (X := Spec (CommRingCat.of A))).app
        (cotangentSheaf (R := R) (X := Spec (CommRingCat.of A)) pA) ≪≫ cotangentAffineIso R A := by
  apply cotangentAffineOpenIso_id

example (B C : Type) [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C]
    (j : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A))
    (i : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of B))
    [IsOpenImmersion j] [IsOpenImmersion i]
    (hj : j ≫ pA = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (hi : i ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
      Spec.map (CommRingCat.ofHom (algebraMap R C))) :
    cotangentAffineOpenIso R A C (i ≫ j) (by rw [Category.assoc, hj, hi]) =
      (Scheme.Modules.restrictFunctorComp i j).app
        (cotangentSheaf (R := R) (X := Spec (CommRingCat.of A)) pA) ≪≫
        (Scheme.Modules.restrictFunctor i).mapIso
          (cotangentAffineOpenIso R A B j hj ≪≫ (cotangentAffineIso R B).symm) ≪≫
        cotangentAffineOpenIso R B C i hi := by
  apply cotangentAffineOpenIso_comp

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
    `Projective.GeometricCohomology.cotangentRestrictIso_comp,
    `Projective.GeometricCohomology.cotangentAffineBasicKaehlerEquiv,
    `Projective.GeometricCohomology.cotangentAffineBasicDerivation,
    `Projective.GeometricCohomology.cotangentAffineDerivation,
    `Projective.GeometricCohomology.cotangentAffineIso,
    `Projective.GeometricCohomology.cotangentAffineBasicHom,
    `Projective.GeometricCohomology.cotangentAffineBasicInv,
    `Projective.GeometricCohomology.cotangentAffineBasicHom_inv,
    `Projective.GeometricCohomology.cotangentAffineBasicInv_hom,
    `Projective.GeometricCohomology.cotangentAffineBasicHom_restrict,
    `Projective.GeometricCohomology.cotangentAffineBasicInv_restrict,
    `Projective.GeometricCohomology.cotangentAffineBasicHom_d,
    `Projective.GeometricCohomology.cotangentAffineBasicInv_d,
    `Projective.GeometricCohomology.cotangentAffineBasicHom_fraction,
    `Projective.GeometricCohomology.cotangentAffineIso_hom_d,
    `Projective.GeometricCohomology.cotangentAffineIso_hom_algebraMap,
    `Projective.GeometricCohomology.cotangentAffineIso_inv_algebraMap,
    `Projective.GeometricCohomology.cotangentAffineSections,
    `Projective.GeometricCohomology.cotangentAffineSections_d,
    `Projective.GeometricCohomology.cotangentAffineSections_natural,
    `Projective.GeometricCohomology.cotangentAffineBasicChartIso,
    `Projective.GeometricCohomology.cotangentAffineIso_hom_ext,
    `Projective.GeometricCohomology.cotangentAffineSections_id,
    `Projective.GeometricCohomology.cotangentAffineSections_comp,
    `Projective.GeometricCohomology.cotangentAffineIso_inv_d,
    `Projective.GeometricCohomology.cotangentAffineOpenIso_d,
    `Projective.GeometricCohomology.cotangentAffineOpenIso_cotangent,
    `Projective.GeometricCohomology.cotangentAffineOpenIso_hom_restrict,
    `Projective.GeometricCohomology.cotangentAffineOpenIso_inv_restrict,
    `Projective.GeometricCohomology.cotangentAffineOpenIso_id,
    `Projective.GeometricCohomology.cotangentAffineOpenIso_comp,
    `Projective.GeometricCohomology.cotangentAffineOpenIso]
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
