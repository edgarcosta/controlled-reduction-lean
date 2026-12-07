import PoleReduction.DifferentialForms.SheafLogForms
import PoleReduction.DifferentialForms.SheafFormsPullback
import PoleReduction.DifferentialForms.ClosedExactForms

/-! Public consumers of the universal Cartier-frame construction. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology

namespace PaperSheaves.GenericLogForms

variable {R : Type} [CommRing R] {X : Scheme}
  (pX : Quiver.Hom X (Spec (CommRingCat.of R)))

local instance (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

def forms (B : LabelledCartierBoundary.{0, 3} X) (q : Nat) : X.Modules :=
  omegaLog pX B q

def universal (B : LabelledCartierBoundary.{0, 3} X) (M : X.Modules) :
    (Quiver.Hom (omegaLog pX B 1) M) ≃ LogDerivation pX B M :=
  omegaLogHomEquiv pX B M

def exterior (B : LabelledCartierBoundary X) (q : Nat) :
    omegaLog pX B q ≅ sheafExterior (omegaLog pX B 1) q :=
  omegaLog_exterior pX B q

def zero (B : LabelledCartierBoundary X) :
    omegaLog pX B 0 ≅ SheafOfModules.unit X.ringCatSheaf := omegaLog_zero pX B

def empty (q : Nat) : omegaLog pX (emptyBoundary.{0, 3} X) q ≅ omega pX q :=
  omegaLog_empty pX q

def relabel (B : LabelledCartierBoundary.{0, 1} X) (C : LabelledCartierBoundary.{0, 2} X)
    (e : B.J ≃ C.J) (h : forall j, C.component (e j) = B.component j) (q : Nat) :
    omegaLog pX B q ≅ omegaLog pX C q :=
  omegaLog_relabel pX B C e h q

def omitUnit (B : LabelledCartierBoundary X) (q : Nat) :
    omegaLog pX (adjoinBoundary B (zeroCartierData X)) q ≅ omegaLog pX B q :=
  omegaLog_omitUnit pX B q

theorem frame_equation (B : LabelledCartierBoundary X) (U : X.Opensᵒᵖ)
    (f : LogFrame B U.unop) :
    f.value • (omegaLogDerivation pX B).logValue U f =
      (omegaLogDerivation pX B).ordinary.d f.value := omegaLog_frame_relation pX B U f

theorem unit_frame (B : LabelledCartierBoundary X) (U : X.Opensᵒᵖ)
    (f g : LogFrame B U.unop) (h : f.label = g.label) (u : (X.presheaf.obj U)ˣ)
    (e : f.value = (u : X.presheaf.obj U) * g.value) :
    (omegaLogDerivation pX B).logValue U f =
      (omegaLogDerivation pX B).logValue U g +
        (↑u⁻¹ : X.presheaf.obj U) • (omegaLogDerivation pX B).ordinary.d u :=
  omegaLog_unitFrame pX B U f g h u e

theorem dlog_one (B : LabelledCartierBoundary X) (U : X.Opensᵒᵖ)
    (f : LogFrame B U.unop) (h : f.value = 1) :
    (omegaLogDerivation pX B).logValue U f = 0 := omegaLog_dlog_one pX B U f h

theorem restriction (B : LabelledCartierBoundary X) {U V : X.Opensᵒᵖ}
    (i : U ⟶ V) (f : LogFrame B U.unop) :
    (omegaLog pX B 1).val.map i ((omegaLogDerivation pX B).logValue U f) =
      (omegaLogDerivation pX B).logValue V (f.restrict (leOfHom i.unop)) :=
  omegaLog_dlog_restrict pX B i f

theorem empty_wedge (p q : Nat) :
    sheafTensorMap (omegaLog_empty pX p).hom (omegaLog_empty pX q).hom ≫ omegaWedge pX p q =
      omegaLogWedge pX (emptyBoundary X) p q ≫ (omegaLog_empty pX (p + q)).hom :=
  omegaLog_empty_wedge pX p q

theorem relabel_wedge (B C : LabelledCartierBoundary X) (e : B.J ≃ C.J)
    (h : forall j, C.component (e j) = B.component j) (p q : Nat) :
    sheafTensorMap (omegaLog_relabel pX B C e h p).hom (omegaLog_relabel pX B C e h q).hom ≫
        omegaLogWedge pX C p q =
      omegaLogWedge pX B p q ≫ (omegaLog_relabel pX B C e h (p + q)).hom :=
  omegaLog_relabel_wedge pX B C e h p q

theorem omitUnit_wedge (B : LabelledCartierBoundary X) (p q : Nat) :
    sheafTensorMap (omegaLog_omitUnit pX B p).hom (omegaLog_omitUnit pX B q).hom ≫
        omegaLogWedge pX B p q =
      omegaLogWedge pX (adjoinBoundary B (zeroCartierData X)) p q ≫
        (omegaLog_omitUnit pX B (p + q)).hom := omegaLog_omitUnit_wedge pX B p q

def boundaryPullback {Y : Scheme} (B : LabelledCartierBoundary.{0, 3} X)
    (i : Y ⟶ X) (h : forall j, IsEffectiveCartierIdeal Y ((B.component j).val.comap i))
    (q : Nat) :
    Quiver.Hom ((Scheme.Modules.pullback i).obj (omegaLog pX B q))
      (omegaLog (i ≫ pX) (restrictBoundary B i h) q) :=
  omegaLog_restrictBoundary pX B i h q

def openForms {Y : Scheme} (B : LabelledCartierBoundary.{0, 3} X)
    (j : Y ⟶ X) [IsOpenImmersion j] (q : Nat) :
    (omegaLog pX B q).restrict j ≅ omegaLog (j ≫ pX) (flatPullbackBoundary B j) q :=
  omegaLogRestrictIso pX B j q

def closedBoundaryPullback (B : LabelledCartierBoundary.{0, 3} X)
    (D : EffectiveCartierData X)
    (h : forall j, IsEffectiveCartierIdeal D.val.subscheme
      ((B.component j).val.comap D.val.subschemeι)) (q : Nat) :
    Quiver.Hom ((Scheme.Modules.pullback D.val.subschemeι).obj (omegaLog pX B q))
      (omegaLog (D.val.subschemeι ≫ pX) (restrictBoundary B D.val.subschemeι h) q) :=
  omegaLog_restrictBoundary pX B D.val.subschemeι h q

theorem closedConormal (B : LabelledCartierBoundary.{0, 3} X)
    (D : EffectiveCartierData X)
    (h : forall j, IsEffectiveCartierIdeal D.val.subscheme
      ((B.component j).val.comap D.val.subschemeι))
    (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) (ha : D.val.subschemeι.app U.unop a = 0) :
    ((Scheme.Modules.pullbackPushforwardAdjunction D.val.subschemeι).unit.app (omegaLog pX B 1) ≫
      (Scheme.Modules.pushforward D.val.subschemeι).map
        (closedBoundaryPullback pX B D h 1)).val.app U
          ((omegaLogDerivation pX B).ordinary.d a) = 0 :=
  omegaLog_restrictBoundary_conormal pX D.val.subschemeι B h U a ha

def affineOpenChart (A : Type) [CommRing A] [Algebra R A]
    (B : LabelledCartierBoundary.{0, 3} X) (j : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion j] (hp : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (y : Fin (Nat.card B.J) -> A)
    (hy : forall a, ((flatPullbackBoundary B j).component
      ((Finite.equivFin B.J).symm a)).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a)})
    (hr : forall a, Function.Injective (fun z => y a * z)) (q : Nat) :
    (omegaLog pX B q).restrict j ≅ tilde (R := CommRingCat.of A)
      (ModuleCat.of A (_root_.Projective.CommonResidue.LogForms R A y q)) :=
  omegaLog_affineChart pX B A j hp y hy hr q

def coefficientChange (S : Type) [CommRing S] [Algebra R S]
    (pS : X ⟶ Spec (CommRingCat.of S))
    (h : pX = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (B : LabelledCartierBoundary.{0, 3} X) (q : Nat) : omegaLog pX B q ⟶ omegaLog pS B q :=
  omegaLogRestrictBase pX pS h B q

theorem coefficientChange_identity (B : LabelledCartierBoundary.{0, 3} X) (q : Nat) :
    coefficientChange pX R pX (by simp) B q = 𝟙 _ :=
  omegaLogRestrictBase_id pX B q

def cartesianBaseChangeMap (B : LabelledCartierBoundary.{0, 3} X)
    (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S] (q : Nat) :=
  omegaLogBaseChangeHom pX B S q

def fractionFieldMap [IsDomain R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (B : LabelledCartierBoundary.{0, 3} X) (q : Nat) :=
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  omegaLogBaseChangeHom pX B K q

def divisorBaseChangeMap (B : LabelledCartierBoundary.{0, 3} X) (D : EffectiveCartierData X)
    (h : forall a, IsEffectiveCartierIdeal D.val.subscheme
      ((B.component a).val.comap D.val.subschemeι))
    (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S] (q : Nat) :=
  omegaLogBaseChangeHom (D.val.subschemeι ≫ pX) (restrictBoundary B D.val.subschemeι h) S q

variable (R)

variable (A : Type) [CommRing A] [Algebra R A]
  (B : LabelledCartierBoundary.{0, 3} (Spec (CommRingCat.of A))) (y : Fin (Nat.card B.J) -> A)
  (hy : forall j, (B.component ((Finite.equivFin B.J).symm j)).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
    Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y j)})
  (hr : forall j, Function.Injective (fun a => y j * a))

def affine (q : Nat) :
    omegaLog (Spec.map (CommRingCat.ofHom (algebraMap R A))) B q ≅
      tilde (R := CommRingCat.of A)
        (ModuleCat.of A (_root_.Projective.CommonResidue.LogForms R A y q)) :=
  omegaLog_affine R A B y hy hr q

theorem affine_zero :
    (affine R A B y hy hr 0).hom ≫ tilde.map (R := CommRingCat.of A)
      (exteriorPower.zeroEquiv A
        (_root_.Projective.CommonResidue.LogCotangent R A y)).toModuleIso.hom ≫
      (tildeSelf (R := CommRingCat.of A)).hom =
      (omegaLog_zero (Spec.map (CommRingCat.ofHom (algebraMap R A))) B).hom :=
  omegaLog_affine_zero R A B y hy hr

local instance (U : (Spec (CommRingCat.of A)).Opens) :
    Algebra A ((Spec (CommRingCat.of A)).presheaf.obj (op U)) :=
  inferInstanceAs (Algebra A ((Spec.structureSheaf A).obj.obj (op U)))

def affineCotangent :
    logCotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A))) B ≅
      tilde (R := CommRingCat.of A)
        (ModuleCat.of A (_root_.Projective.CommonResidue.LogCotangent R A y)) :=
  logCotangentAffineIso R A B y hy hr

theorem affine_d (U : (Spec (CommRingCat.of A)).Opens) (a : A) :
    (affineCotangent R A B y hy hr).hom.val.app (op U)
      (logCotangentD (Spec.map (CommRingCat.ofHom (algebraMap R A))) B (op U)
        (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op U)) a)) =
      tilde.toOpen (R := CommRingCat.of A)
        (ModuleCat.of A (_root_.Projective.CommonResidue.LogCotangent R A y)) U
        (_root_.Projective.CommonResidue.LogCotangent.d R A y a) :=
  logCotangentAffineIso_hom_d R A B y hy hr U a

theorem affine_dlog (U : (Spec (CommRingCat.of A)).Opens) (j : Fin (Nat.card B.J)) :
    (affineCotangent R A B y hy hr).hom.val.app (op U)
      (logCotangentDlog (Spec.map (CommRingCat.ofHom (algebraMap R A))) B (op U)
        ((logCotangentAffineFrame A B y hy hr j).restrict le_top)) =
      tilde.toOpen (R := CommRingCat.of A)
        (ModuleCat.of A (_root_.Projective.CommonResidue.LogCotangent R A y)) U
        (_root_.Projective.CommonResidue.LogCotangent.dlog R A y j) :=
  logCotangentAffineIso_hom_dlog R A B y hy hr U j

theorem affine_exterior_generator (q : Nat) (U : (Spec (CommRingCat.of A)).Opens)
    (w : Fin q -> _root_.Projective.CommonResidue.LogCotangent R A y) :
    (affine R A B y hy hr q).hom.val.app (op U)
      (sheafExteriorSection
        (logCotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A))) B) q (op U)
        (fun j => (affineCotangent R A B y hy hr).inv.val.app (op U)
          (tilde.toOpen (R := CommRingCat.of A)
            (ModuleCat.of A (_root_.Projective.CommonResidue.LogCotangent R A y)) U (w j)))) =
      tilde.toOpen (R := CommRingCat.of A)
        (ModuleCat.of A (_root_.Projective.CommonResidue.LogForms R A y q)) U
        (exteriorPower.ιMulti A q w) :=
  omegaLog_affine_generator R A B y hy hr q U w

variable {σ : Type} (b : Module.Basis σ A (KaehlerDifferential R A))
  (e : Fin (Nat.card B.J) ↪ σ) (x : σ -> A)
  (hb : forall j, b j = KaehlerDifferential.D R A (x j)) (hxy : forall j, y j = x (e j))

def affineCoordinateBasis : Module.Basis σ A
    ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj
      (logCotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A))) B)) :=
  logCotangentAffineBasis R A B y hy hr b e x hb hxy

theorem affineCoordinateBasis_dlog (j : Fin (Nat.card B.J)) :
    affineCoordinateBasis R A B y hy hr b e x hb hxy (e j) =
      logCotangentAffineSymbol R A B y hy hr j :=
  logCotangentAffineBasis_boundary R A B y hy hr b e x hb hxy j

def affineExteriorBasis [LinearOrder σ] (q : Nat) : Module.Basis (Set.powersetCard σ q) A
    ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj
      (omegaLog (Spec.map (CommRingCat.ofHom (algebraMap R A))) B q)) :=
  omegaLogAffineBasis R A B y hy hr b e x hb hxy q

section AffineScalarChange

variable (S V : Type) [CommRing S] [CommRing V]
  [Algebra R S] [Algebra R V] [Algebra S V] [Algebra A V]
  [IsScalarTower R A V] [IsScalarTower R S V] [Algebra.IsPushout R S A V]
  (g : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of A)) [Flat g]
  (hg : g = Spec.map (CommRingCat.ofHom (algebraMap A V)))
  (hyS : forall a, ((flatPullbackBoundary B g).component
    ((Finite.equivFin B.J).symm a)).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of V)).inv (algebraMap A V (y a))})
  (hrS : forall a, Function.Injective (fun z => algebraMap A V (y a) * z))

def affineScalarChange (q : Nat) :=
  omegaLogAffineBaseChangeIso R S A V B g hg y hy hr hyS hrS q

end AffineScalarChange

section LocalizedCoordinates

variable [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (hcoord : forall j, y j = algebraMap (MvPolynomial σ R) A (MvPolynomial.X (e j)))

def localizedCoordinateBasis : Module.Basis σ A
    ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj
      (logCotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A))) B)) :=
  logCotangentAffineBasis R A B y hy hr
    (_root_.Projective.DifferentialForms.localizedCoordinateBasis R A f) e
      (fun j => algebraMap (MvPolynomial σ R) A (MvPolynomial.X j))
      (_root_.Projective.DifferentialForms.localizedCoordinateBasis_apply R A f) hcoord

end LocalizedCoordinates

end PaperSheaves.GenericLogForms

namespace PaperSheaves.GenericLogForms.AffineBaseChange
universe v
variable (R S A V : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing V]
  [Algebra R S] [Algebra R A] [Algebra R V] [Algebra S V] [Algebra A V]
  [IsScalarTower R A V] [IsScalarTower R S V] [Algebra.IsPushout R S A V]
  (B : LabelledCartierBoundary.{0, v} (Spec (CommRingCat.of A)))
  (g : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of A))
  (hg : g = Spec.map (CommRingCat.ofHom (algebraMap A V))) [Flat g]
  (y : Fin (Nat.card B.J) -> A)
  (hy : forall a, (B.component ((Finite.equivFin B.J).symm a)).val.ideal
    ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a)})
  (hr : forall a, Function.Injective (fun z => y a * z))
  (hyS : forall a, ((flatPullbackBoundary B
    g).component
    ((Finite.equivFin B.J).symm a)).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of V)).inv (algebraMap A V (y a))})
  (hrS : forall a, Function.Injective (fun z => algebraMap A V (y a) * z))


set_option backward.isDefEq.respectTransparency true in
theorem affine_base_change_top (q : Nat)
    (w : _root_.Projective.CommonResidue.LogForms R A y q) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (omegaLogAffineBaseChangeIso R S A V B g hg y hy hr hyS hrS q).hom).val.app (op ⊤)
        ((omegaLog_affine R A B y hy hr q).inv.val.app (op ⊤)
          ((tilde.isoTop (R := CommRingCat.of A)
            (ModuleCat.of A (_root_.Projective.CommonResidue.LogForms R A y q))).hom w)) =
      (omegaLog_affine S V (flatPullbackBoundary B g)
        (fun a => algebraMap A V (y a)) hyS hrS q).inv.val.app (op ⊤)
          ((tilde.isoTop (R := CommRingCat.of V)
            (ModuleCat.of V (_root_.Projective.CommonResidue.LogForms S V
              (fun a => algebraMap A V (y a)) q))).hom
                (_root_.Projective.CommonResidue.logBaseChangeEquiv R S A V y q
                  ((1 : V) ⊗ₜ[A] w))) :=
  omegaLogAffineBaseChangeIso_adjoint_top R S A V B g hg y hy hr hyS hrS q w
end PaperSheaves.GenericLogForms.AffineBaseChange

namespace PaperSheaves.GenericLogForms
universe v
variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)

theorem boundary_identity :
    logCotangentPushforwardTo pX B (𝟙 X) pX (Category.id_comp pX) B id
      (fun j => (Scheme.IdealSheafData.comap_id (B.component j).val).symm) =
      (Scheme.Modules.pushforwardId X).inv.app (logCotangentSheaf pX B) :=
  logCotangentPushforwardTo_id pX B
    (fun j => (Scheme.IdealSheafData.comap_id (B.component j).val).symm)
end PaperSheaves.GenericLogForms

namespace PaperSheaves.GenericLogForms.PullbackCoherence
universe v w x
variable {R : Type} [CommRing R] {X Y : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X) (i : Y ⟶ X)

variable (pY : Y ⟶ Spec (CommRingCat.of R)) (hp : i ≫ pX = pY)
  (C : LabelledCartierBoundary.{0, w} Y) (k : B.J -> C.J)
  (hC : forall j, (C.component (k j)).val = (B.component j).val.comap i)

theorem boundary_composition {Z : Scheme} (g : Z ⟶ Y)
    (pZ : Z ⟶ Spec (CommRingCat.of R)) (hq : g ≫ pY = pZ)
    (E : LabelledCartierBoundary.{0, x} Z) (l : C.J -> E.J)
    (hE : forall j, (E.component (l j)).val = (C.component j).val.comap g)
    (hpq : (g ≫ i) ≫ pX = pZ)
    (hBE : forall j, (E.component ((l ∘ k) j)).val = (B.component j).val.comap (g ≫ i))
    (q : Nat) :
    omegaLogPushforwardTo pX B i pY hp C k hC q ≫
      (Scheme.Modules.pushforward i).map (omegaLogPushforwardTo pY C g pZ hq E l hE q) ≫
        (Scheme.Modules.pushforwardComp g i).hom.app (omegaLog pZ E q) =
      omegaLogPushforwardTo pX B (g ≫ i) pZ hpq E (l ∘ k) hBE q :=
  omegaLogPushforwardTo_comp pX B i pY hp C k hC g pZ hq E l hE hpq hBE q
end PaperSheaves.GenericLogForms.PullbackCoherence

namespace PaperSheaves.GenericLogForms.Coefficients
universe v
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] {X : Scheme}
  (pR : X ⟶ Spec (CommRingCat.of R)) (pS : X ⟶ Spec (CommRingCat.of S))
  (pT : X ⟶ Spec (CommRingCat.of T)) (B : LabelledCartierBoundary.{0, v} X)
  (hRS : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
  (hST : pS = pT ≫ Spec.map (CommRingCat.ofHom (algebraMap S T)))
  (hRT : pR = pT ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)))

theorem coefficient_composition (q : Nat) :
    omegaLogRestrictBase pR pS hRS B q ≫ omegaLogRestrictBase pS pT hST B q =
      omegaLogRestrictBase pR pT hRT B q :=
  omegaLogRestrictBase_comp pR B pS pT hRS hST hRT q
end PaperSheaves.GenericLogForms.Coefficients

namespace PaperSheaves.GenericLogForms.Scalar
universe v
variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => CategoryTheory.Limits.pullback.fst pX f
local notation "ps" => CategoryTheory.Limits.pullback.snd pX f
local notation "BS" => flatPullbackBoundary B pr

theorem flat_base_change_adjoint (q : Nat) :
    ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
      (omegaLogBaseChangeHom pX B S q)) =
      omegaLogScalarPushforwardTo pX B pr ps CategoryTheory.Limits.pullback.condition
        BS id (fun _ => rfl) q :=
  omegaLogBaseChangeHom_adjoint_scalar pX B S q
end PaperSheaves.GenericLogForms.Scalar

namespace PaperSheaves.GenericLogForms.Flat
universe v
open CategoryTheory.Limits
variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))

def flatForms (q : Nat) :
    (Scheme.Modules.pullback (pullback.fst pX f)).obj (omegaLog pX B q) ≅
      omegaLog (pullback.snd pX f) (flatPullbackBoundary B (pullback.fst pX f)) q :=
  omegaLog_flatBaseChange pX B S q

theorem flatForms_hom (q : Nat) :
    (flatForms pX B S q).hom = omegaLogBaseChangeHom pX B S q :=
  omegaLog_flatBaseChange_hom pX B S q

example (p q : Nat) := omegaLog_flatBaseChange_inv_wedge pX B S p q

example := omegaLog_flatBaseChange_zero pX B S

example (U : X.Opensᵒᵖ) (t t' : LogFrame B U.unop) (hl : t.label = t'.label)
    (u : (X.presheaf.obj U)ˣ) (he : t.value = (u : X.presheaf.obj U) * t'.value) :=
  logCotangentBaseChangeHom_adjoint_unitFrame pX B S U t t' hl u he

example {U : Scheme} (j : U ⟶ X) [IsOpenImmersion j] (q : Nat) :=
  omegaLogBaseChangeHom_natural pX B S j (j ≫ pX) rfl (flatPullbackBoundary B j) id
    (fun _ => rfl)
    (pullback.lift (pullback.fst (j ≫ pX) f ≫ j) (pullback.snd (j ≫ pX) f)
      (by rw [Category.assoc]; exact pullback.condition))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) q

example (T : Type) [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Module.Flat S T] [Module.Flat R T] (q : Nat) :=
  omegaLogBaseChangeHom_comp S T pX B q
end PaperSheaves.GenericLogForms.Flat

namespace PaperSheaves.GenericLogForms.Boundary
universe v
open CategoryTheory.Limits
variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (D : EffectiveCartierData X)
  (h : forall a, IsEffectiveCartierIdeal D.val.subscheme
    ((B.component a).val.comap D.val.subschemeι))

example (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S] (q : Nat) :=
  omegaLog_restrictBoundary_flatBaseChange pX B S D.val.subschemeι h
    (pullback.lift
      (pullback.fst (D.val.subschemeι ≫ pX) (Spec.map (CommRingCat.ofHom (algebraMap R S))) ≫
        D.val.subschemeι)
      (pullback.snd (D.val.subschemeι ≫ pX) (Spec.map (CommRingCat.ofHom (algebraMap R S))))
      (by rw [Category.assoc]; exact pullback.condition))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) q

example {U : Scheme} (j : U ⟶ X) [IsOpenImmersion j] (q : Nat) :=
  omegaLog_restrictBoundary_open pX B D.val.subschemeι h j
    (pullback.fst D.val.subschemeι j) (pullback.snd D.val.subschemeι j)
    (pullback.fst D.val.subschemeι j ≫ D.val.subschemeι ≫ pX) rfl
    (by rw [← Category.assoc, ← pullback.condition, Category.assoc])
    (flatPullbackBoundary (restrictBoundary B D.val.subschemeι h)
      (pullback.fst D.val.subschemeι j)) id (fun _ => rfl)
    (fun c => by
      change ((B.component c).val.comap D.val.subschemeι).comap _ =
        ((B.component c).val.comap j).comap _
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        pullback.condition])
    pullback.condition q

example {U V : Scheme} (j₁ : U ⟶ X) [IsOpenImmersion j₁] (j₂ : V ⟶ U) [IsOpenImmersion j₂]
    (q : Nat) :=
  omegaLogRestrictIso_comp pX B j₁ j₂ q
end PaperSheaves.GenericLogForms.Boundary

namespace PaperSheaves.GenericLogForms.Fibres
variable {R : Type} [CommRing R] [IsDomain R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (B : LabelledCartierBoundary.{0, 3} X) (D : EffectiveCartierData X)
  (h : forall a, IsEffectiveCartierIdeal D.val.subscheme
    ((B.component a).val.comap D.val.subschemeι))

def fibreForms (q : Nat) := omegaLog_fractionFieldBaseChange pX B K q

def fibreAdjoinedForms (q : Nat) :=
  omegaLog_fractionFieldBaseChange pX (adjoinBoundary B D) K q

def fibreDivisorForms (q : Nat) :=
  omegaLog_fractionFieldBaseChange (D.val.subschemeι ≫ pX)
    (restrictBoundary B D.val.subschemeι h) K q
end PaperSheaves.GenericLogForms.Fibres

namespace PaperSheaves.GenericLogForms.Restriction
variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, 3} X)

example (q : Nat) := omegaLogRestrictIso_id pX B q (omegaLog_identityTransport pX B q)
end PaperSheaves.GenericLogForms.Restriction
