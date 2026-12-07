import PoleReduction.DifferentialForms.SheafLogForms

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

end PaperSheaves.GenericLogForms
