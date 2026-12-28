import PoleReduction.DifferentialForms.SheafDeRhamPullback

/-! Public contracts for the relative de Rham differential and its chain maps. -/

open CategoryTheory AlgebraicGeometry
open Projective.GeometricCohomology

noncomputable section
variable {R : Type} [CommRing R] {X Y : Scheme}

example (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) :
    (baseLinear pX).obj (omega pX q) ⟶ (baseLinear pX).obj (omega pX (q + 1)) :=
  omegaDifferential pX q

example (pX : X ⟶ Spec (CommRingCat.of R)) : RSheafComplex R (TopCat.of X) := deRham pX

example {pY : Y ⟶ Spec (CommRingCat.of R)} {pX : X ⟶ Spec (CommRingCat.of R)}
    (g : X ⟶ Y) (h : g ≫ pY = pX) :
    deRham pY ⟶ (rSheafComplexPushforward R g.base).obj (deRham pX) :=
  deRhamPullbackComplex g h

example (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) :
    omegaDifferential pX q ≫ omegaDifferential pX (q+1) = 0 :=
  omegaDifferential_sq pX q

example (pX : X ⟶ Spec (CommRingCat.of R)) :
    omegaDifferential pX 0 =
      (baseLinear pX).map (omegaZeroIso pX).hom ≫ omegaUniversalDifferential pX :=
  omegaDifferential_zero pX

example (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) :
    (deRham pX).X q = (baseLinear pX).obj (omega pX q) := deRham_X pX q

example (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) :
    (deRham pX).d q (q+1) = omegaDifferential pX q := deRham_d pX q

example (pX : X ⟶ Spec (CommRingCat.of R))
    (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S] :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := CategoryTheory.Limits.pullback.fst pX f
    deRham pX ⟶ (rSheafComplexPushforward R pr.base).obj
      (((sheafCompose
        (Opens.grothendieckTopology
          (TopCat.of (CategoryTheory.Limits.pullback pX f : Scheme)))
        (ModuleCat.restrictScalars (algebraMap R S))).mapHomologicalComplex
          (ComplexShape.up Nat)).obj
        (deRham (CategoryTheory.Limits.pullback.snd pX f))) :=
  deRhamFlatBaseChangeComplex pX S

example (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) (U : X.Opens)
    (a : X.ringCatSheaf.obj.obj (Opposite.op U))
    (t : Fin q → X.ringCatSheaf.obj.obj (Opposite.op U)) :
    ((omegaDifferential pX q).hom.app (Opposite.op U)).hom
      (show (sheafExterior (cotangentSheaf pX) q).val.obj (Opposite.op U) from
        a • sheafExteriorSection (cotangentSheaf pX) q (Opposite.op U)
          (fun k => (cotangentDerivation pX).d (t k))) =
    sheafExteriorSection (cotangentSheaf pX) (q+1) (Opposite.op U)
      (fun k => (cotangentDerivation pX).d ((Fin.cons a t : Fin (q+1) → _) k)) :=
  omegaDifferential_generator pX q U a t

set_option backward.isDefEq.respectTransparency false in
theorem relativeDeRhamLeibnizContract (pX : X ⟶ Spec (CommRingCat.of R)) (p q : Nat) (U : X.Opens)
    (x : SecR pX (omega pX p) U) (y : SecR pX (omega pX q) U) :
    let W := fun (i j : Nat) (u : SecR pX (omega pX i) U) (v : SecR pX (omega pX j) U) =>
      (show SecR pX (omega pX (i+j)) U from
        (omegaWedge pX i j).val.app (Opposite.op U)
          (sheafTensorSection (omega pX i) (omega pX j) (Opposite.op U) u v))
    ((omegaDifferential pX (p+q)).hom.app (Opposite.op U)).hom (W p q x y) =
      Eq.ndrec (motive := fun n => SecR pX (omega pX n) U)
        (W (p+1) q (((omegaDifferential pX p).hom.app (Opposite.op U)).hom x) y)
        (Nat.add_right_comm p 1 q) +
      (-1 : R)^p • Eq.ndrec (motive := fun n => SecR pX (omega pX n) U)
        (W p (q+1) x (((omegaDifferential pX q).hom.app (Opposite.op U)).hom y))
        (Nat.add_assoc p q 1).symm :=
  omegaDifferential_leibniz pX p q U x y

section Coefficient
open Projective.DifferentialForms
variable (R S A B : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]
  [Algebra.IsPushout R S A B]

example (q : Nat) (b : B) (w : Forms R A q) :
    generalExteriorDerivative S B q
      (relativeFormsBaseChangeEquiv R S A B q (TensorProduct.tmul A b w)) =
    wedgeLeft S B q (KaehlerDifferential.D S B b)
      (relativeFormsBaseChangeEquiv R S A B q (TensorProduct.tmul A 1 w)) +
      SMul.smul b (relativeFormsBaseChangeEquiv R S A B (q+1)
        (TensorProduct.tmul A 1 (generalExteriorDerivative R A q w))) :=
  relativeFormsBaseChange_differential R S A B q b w

example [Module.Flat R S] (q : Nat) (w : Forms R A q) :
    generalExteriorDerivative S B q
      (relativeFormsBaseChangeEquiv R S A B q (TensorProduct.tmul A 1 w)) =
    relativeFormsBaseChangeEquiv R S A B (q+1)
      (TensorProduct.tmul A 1 (generalExteriorDerivative R A q w)) :=
  relativeFormsBaseChange_differential_unit R S A B q w

example [Module.Flat R S] (q : Nat) (s : S) (w : Forms R A q) :
    generalExteriorDerivative S B q
      (relativeFormsBaseChangeEquiv R S A B q
        (TensorProduct.tmul A (algebraMap S B s) w)) =
    SMul.smul (algebraMap S B s) (relativeFormsBaseChangeEquiv R S A B (q+1)
      (TensorProduct.tmul A 1 (generalExteriorDerivative R A q w))) :=
  relativeFormsBaseChange_differential_scalar R S A B q s w
end Coefficient

open CategoryTheory.Limits Opposite
open Projective.DifferentialForms
variable {Z : Scheme}

set_option backward.isDefEq.respectTransparency false in
example {pY : Y ⟶ Spec (CommRingCat.of R)}
    {pX : X ⟶ Spec (CommRingCat.of R)} (g : X ⟶ Y) (h : g ≫ pY = pX) (q : Nat) :
    (deRhamPullbackComplex g h).f q =
      (baseLinear pY).map
        ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
          (omegaPullback pY pX g h q)) ≫
        (baseLinearPushforwardIso pY pX g h (omega pX q)).hom :=
  deRhamPullbackComplex_f g h q

set_option backward.isDefEq.respectTransparency false in
theorem relativeDeRhamFlatComponentContract (pX : X ⟶ Spec (CommRingCat.of R))
    (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S] (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    (deRhamFlatBaseChangeComplex pX S).f q =
      (baseLinear pX).map
        ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
          (omegaFlatBaseChange pX S q).hom) ≫
        (baseLinearPushforwardIso pX (pr ≫ pX) pr rfl (omega ps q)).hom ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) pr.base).map
          (baseLinearRestrictScalarsIso (pr ≫ pX) ps pullback.condition (omega ps q)).hom :=
  deRhamFlatBaseChangeComplex_f pX S q

set_option backward.isDefEq.respectTransparency false in
theorem relativeDeRhamFlatChainContract (pX : X ⟶ Spec (CommRingCat.of R))
    (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S] (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    let C := sheafCompose (Opens.grothendieckTopology (TopCat.of (pullback pX f : Scheme)))
      (ModuleCat.restrictScalars (algebraMap R S))
    omegaDifferential pX q ≫ (deRhamFlatBaseChangeComplex pX S).f (q+1) =
      (deRhamFlatBaseChangeComplex pX S).f q ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) pr.base).map (C.map (omegaDifferential ps q)) :=
  deRhamFlatBaseChangeComplex_comm pX S q

set_option backward.isDefEq.respectTransparency false in
example (pX : X ⟶ Spec (CommRingCat.of R)) :
    deRhamPullbackComplex (pY := pX) (pX := pX) (𝟙 X) (by simp) = 𝟙 (deRham pX) :=
  deRhamPullbackComplex_id pX

set_option backward.isDefEq.respectTransparency false in
example (pZ : Z ⟶ Spec (CommRingCat.of R))
    (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
    (g : X ⟶ Y) (f : Y ⟶ Z) (hg : g ≫ pY = pX) (hf : f ≫ pZ = pY) :
    deRhamPullbackComplex (g ≫ f) (by rw [Category.assoc, hf, hg]) =
      deRhamPullbackComplex f hf ≫
        (rSheafComplexPushforward R f.base).map (deRhamPullbackComplex g hg) ≫
          (Functor.mapHomologicalComplexCompIso
            (show TopCat.Sheaf.pushforward (ModuleCat R) g.base ⋙
                TopCat.Sheaf.pushforward (ModuleCat R) f.base ≅
                TopCat.Sheaf.pushforward (ModuleCat R) (g ≫ f).base from Iso.refl _)
            (ComplexShape.up Nat)).hom.app (deRham pX) :=
  deRhamPullbackComplex_comp pZ pY pX g f hg hf

set_option backward.isDefEq.respectTransparency false in
example (pY : Y ⟶ Spec (CommRingCat.of R))
    (pX : X ⟶ Spec (CommRingCat.of R)) (j : X ⟶ Y) [IsOpenImmersion j]
    (h : j ≫ pY = pX) (q : Nat) :
    (deRhamPullbackComplex j h).f q =
      (baseLinear pY).map
        ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
          ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app (omega pY q) ≫
            (omegaRestrictIso pY j q).hom ≫ eqToHom (congrArg (fun p => omega p q) h))) ≫
        (baseLinearPushforwardIso pY pX j h (omega pX q)).hom :=
  deRhamPullbackComplex_open_f pY pX j h q

set_option backward.isDefEq.respectTransparency false in
example (A B : Type) [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (phi : A →ₐ[R] B)
    (h : Spec.map (CommRingCat.ofHom phi.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) =
        Spec.map (CommRingCat.ofHom (algebraMap R B))) (q : Nat) (w : Forms R A q) :
    (((deRhamPullbackComplex (Spec.map (CommRingCat.ofHom phi.toRingHom)) h).f q).hom.app
      (op ⊤)).hom ((omega_affine_sections R A q).symm w) =
        (omega_affine_sections R B q).symm (formMapOfHom R A B phi q w) :=
  deRhamPullbackComplex_affine A B phi h q w

set_option backward.isDefEq.respectTransparency false in
example {pY : Y ⟶ Spec (CommRingCat.of R)}
    {pX : X ⟶ Spec (CommRingCat.of R)} (g : X ⟶ Y) (h : g ≫ pY = pX) (p q : Nat) :
    (baseLinear pY).map (omegaWedge pY p q) ≫ (deRhamPullbackComplex g h).f (p+q) =
      (baseLinear pY).map
        ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
          ((sheafTensorPullbackIso g (omega pY p) (omega pY q)).hom ≫
            sheafTensorMap (omegaPullback pY pX g h p) (omegaPullback pY pX g h q) ≫
              omegaWedge pX p q)) ≫
        (baseLinearPushforwardIso pY pX g h (omega pX (p+q))).hom :=
  deRhamPullbackComplex_wedge g h p q

set_option backward.isDefEq.respectTransparency false in
example {pY : Y ⟶ Spec (CommRingCat.of R)}
    {pX : X ⟶ Spec (CommRingCat.of R)} (g : X ⟶ Y) (h : g ≫ pY = pX) :
    (deRhamPullbackComplex g h).f 0 ≫
      (baseLinearPushforwardIso pY pX g h (omega pX 0)).inv ≫
      (baseLinear pY).map ((Scheme.Modules.pushforward g).map (omegaZeroIso pX).hom) =
    (baseLinear pY).map
      ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
        ((Scheme.Modules.pullback g).map (omegaZeroIso pY).hom ≫ (sheafUnitPullbackIso g).hom)) :=
  deRhamPullbackComplex_unit g h

set_option backward.isDefEq.respectTransparency false in
example {pY : Y ⟶ Spec (CommRingCat.of R)}
    {pX : X ⟶ Spec (CommRingCat.of R)} (g : X ⟶ Y) (h : g ≫ pY = pX) (q : Nat) :
    omegaDifferential pY q ≫ (deRhamPullbackComplex g h).f (q+1) =
      (deRhamPullbackComplex g h).f q ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g.base).map (omegaDifferential pX q) :=
  deRhamPullbackComplex_comm g h q

section
variable (S T : Type) [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
  [Algebra R T] [IsScalarTower R S T] [Module.Flat R S] [Module.Flat S T]
  (pX : X ⟶ Spec (CommRingCat.of R))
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
    (deRhamFlatBaseChangeComplex pX S).f q ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (prS).base).map
        ((sheafCompose (Opens.grothendieckTopology (TopCat.of (pullback pX fRS : Scheme)))
          (ModuleCat.restrictScalars (algebraMap R S))).map
            ((deRhamFlatBaseChangeComplex psS T).f q)) =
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
  deRhamFlatBaseChangeComplex_comp_f S T pX q
end

section ConsumerScalarNatural
variable {R : Type} [CommRing R] {X Y : Scheme}
    (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
    (g : X ⟶ Y) (h : g ≫ pY = pX) (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "prY" => pullback.fst pY f
local notation "prX" => pullback.fst pX f
local notation "psY" => pullback.snd pY f
local notation "psX" => pullback.snd pX f
local notation "gS" => pullback.lift (prX ≫ g) psX (Eq.trans (Category.assoc prX g pY)
    (Eq.trans (congrArg (fun k => prX ≫ k) h) pullback.condition))
local notation "hS" => pullback.lift_snd (prX ≫ g) psX (Eq.trans (Category.assoc prX g pY)
    (Eq.trans (congrArg (fun k => prX ≫ k) h) pullback.condition))
local notation "hp" => pullback.lift_fst (prX ≫ g) psX (Eq.trans (Category.assoc prX g pY)
    (Eq.trans (congrArg (fun k => prX ≫ k) h) pullback.condition))


example (q : Nat) :
    (baseLinear pY).map
      ((Scheme.Modules.pullbackPushforwardAdjunction prY).homEquiv _ _
          (omegaBaseChangeHom pY S q) ≫
        (Scheme.Modules.pushforward prY).map (omegaPushforward psY psX (gS) hS q) ≫
        (Scheme.Modules.pushforwardComp (gS) prY).hom.app (omega psX q) ≫
        (Scheme.Modules.pushforwardCongr hp).hom.app (omega psX q)) ≫
      (baseLinearPushforwardIso pY ((prX ≫ g) ≫ pY) (prX ≫ g) rfl (omega psX q)).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (prX ≫ g).base).map
        (baseLinearRestrictScalarsIso ((prX ≫ g) ≫ pY) psX (by
          rw [Category.assoc, h, pullback.condition]) (omega psX q)).hom =
    ((baseLinear pY).map (omegaPushforward pY pX g h q) ≫
      (baseLinearPushforwardIso pY pX g h (omega pX q)).hom) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g.base).map
        ((deRhamFlatBaseChangeComplex pX S).f q) :=
  deRhamFlatBaseChangeComplex_natural_f pY pX g h S q
end ConsumerScalarNatural

section ConsumerFlatAffine
variable (S A B : Type) [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]
  [Algebra.IsPushout R S A B] [Module.Flat R S]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap S B))
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => pullback.fst pA f
local notation "ps" => pullback.snd pA f
local notation "e" => omegaAffineBaseChangeSpecIso R S A B

set_option backward.isDefEq.respectTransparency true in
example (q : Nat) (w : Forms R A q) :
    (((deRhamPullbackComplex (e).hom (omegaAffineBaseChangeSpecIso_snd R S A B)).f q).hom.app
      (op ⊤)).hom
        ((((deRhamFlatBaseChangeComplex pA S).f q).hom.app (op ⊤)).hom
          ((omega_affine_sections R A q).symm w)) =
    (omega_affine_sections S B q).symm
      (relativeFormsBaseChangeEquiv R S A B q (TensorProduct.tmul A 1 w)) :=
  deRhamFlatBaseChangeComplex_affine S A B q w
end ConsumerFlatAffine

set_option backward.isDefEq.respectTransparency false in
example (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat)
    (d : (baseLinear pX).obj (omega pX q) ⟶ (baseLinear pX).obj (omega pX (q + 1)))
    (h : ∀ (A : Type) [CommRing A] [Algebra R A]
      (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
      (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))),
      d.hom.app (op i.opensRange) ≫ (omegaChartSections pX i hi (q + 1)).toModuleIso.hom =
        (omegaChartSections pX i hi q).toModuleIso.hom ≫
          ModuleCat.ofHom (generalExteriorDerivative R A q)) :
    d = omegaDifferential pX q :=
  omegaDifferential_unique pX q d h

set_option backward.isDefEq.respectTransparency false in
example {A : Type} [CommRing A] [Algebra R A]
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))) (q : Nat) :
    (omegaDifferential pX q).hom.app (op i.opensRange) ≫
      (omegaChartSections pX i hi (q + 1)).toModuleIso.hom =
    (omegaChartSections pX i hi q).toModuleIso.hom ≫
      ModuleCat.ofHom (generalExteriorDerivative R A q) :=
  omegaDifferential_affine_map pX i hi q

set_option backward.isDefEq.respectTransparency false in
example (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat)
    {U V : X.Opens} (f : U ⟶ V) :
    ((baseLinear pX).obj (omega pX q)).obj.map f.op ≫
      (omegaDifferential pX q).hom.app (op U) =
    (omegaDifferential pX q).hom.app (op V) ≫
      ((baseLinear pX).obj (omega pX (q + 1))).obj.map f.op :=
  omegaDifferential_restrict pX q f

set_option backward.isDefEq.respectTransparency false in
example (pX : X ⟶ Spec (CommRingCat.of R)) (U : X.Opens) :
    (((baseLinear pX).map (omegaZeroIso pX).inv ≫ omegaDifferential pX 0).hom.app
      (op U)).hom (1 : X.presheaf.obj (op U)) = 0 :=
  omegaDifferential_unit pX U

set_option backward.isDefEq.respectTransparency false in
example (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) :
    letI : Algebra R R := Algebra.id R
    let f := Spec.map (CommRingCat.ofHom (algebraMap R R))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    let e := omegaBaseChangeSelfSpecIso pX
    (deRhamFlatBaseChangeComplex pX R).f q ≫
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
  deRhamFlatBaseChangeComplex_self_f pX q

set_option backward.isDefEq.respectTransparency false in
example
    (pX : X ⟶ Spec (CommRingCat.of R)) (j : Y ⟶ X) [IsOpenImmersion j]
    (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S] (q : Nat) :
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
    haveI : IsOpenImmersion jS := MorphismProperty.of_isPullback sq.flip inferInstance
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
        ((deRhamFlatBaseChangeComplex (j ≫ pX) S).f q) :=
  deRhamFlatBaseChangeComplex_open_f pX j S q

example (pX : X ⟶ Spec (CommRingCat.of (ZMod 2))) :
    omegaDifferential pX 1 ≫ omegaDifferential pX 2 = 0 := omegaDifferential_sq pX 1

example (A : Type) [CommRing A] [Algebra R A] (I : Ideal A) :
    let p := Spec.map (CommRingCat.ofHom (algebraMap R (A ⧸ I)))
    (deRham p).d 0 1 = omegaDifferential p 0 := deRham_d _ 0

example (pX : X ⟶ Spec (CommRingCat.of (ZMod 2))) :
    letI : Algebra (ZMod 2) (ZMod 2) := Algebra.id _
    let f := Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (ZMod 2)))
    omegaDifferential pX 1 ≫ (deRhamFlatBaseChangeComplex pX (ZMod 2)).f 2 =
      (deRhamFlatBaseChangeComplex pX (ZMod 2)).f 1 ≫
        (TopCat.Sheaf.pushforward (ModuleCat (ZMod 2)) (pullback.fst pX f).base).map
          ((sheafCompose (Opens.grothendieckTopology (TopCat.of (pullback pX f : Scheme)))
            (ModuleCat.restrictScalars (algebraMap (ZMod 2) (ZMod 2)))).map
              (omegaDifferential (pullback.snd pX f) 1)) :=
  deRhamFlatBaseChangeComplex_comm pX (ZMod 2) 1
