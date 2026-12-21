import PoleReduction.DifferentialForms.CommonResidue.StrictSNCCoordinates
import PoleReduction.DifferentialForms.CommonResidue.SNCFiniteAtlas
import PoleReduction.DifferentialForms.SheafLogBoundary
import PoleReduction.DifferentialForms.CommonResidue.GeometricLogSections
import PoleReduction.DifferentialForms.CommonResidue.DivisorFlat
import PoleReduction.DifferentialForms.CommonResidue.LogResidueOne
import PoleReduction.DifferentialForms.SheafLogForms
import PoleReduction.DifferentialForms.SheafCartierTwist
import PoleReduction.DifferentialForms.SheafExteriorOperations.Pullback
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Flat.TorsionFree
import PoleReduction.DifferentialForms.CommonResidue.GeometricGenericFiber
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicChartResidue
import Mathlib.Topology.Sheaves.SheafCondition.Sites


/-! The actual pair ideals give the shared Cartier inputs for the residue sequence.
On the transverse divisor, smooth boundary coordinates preserve regular multiplication. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

def pairTwistData : EffectiveCartierData G.X :=
  Subtype.mk G.transverse G.transverseCartier

def pairLogBoundary : LabelledCartierBoundary G.X where
  J := G.J
  component j := Subtype.mk (G.boundary j) (G.boundaryCartier j)

def pairAugmentedBoundary : LabelledCartierBoundary G.X :=
  adjoinBoundary (pairLogBoundary G) (pairTwistData G)

private instance {X : Scheme} (U : X.Opens) : IsOpenImmersion (openInclusion U) := by
  rw [openInclusion, Scheme.Opens.over_def]
  infer_instance

private theorem ideal_comap_top {X Y : Scheme} [IsAffine X] [IsAffine Y]
    (I : Y.IdealSheafData) (f : Quiver.Hom X Y) :
    (I.comap f).ideal (Subtype.mk Top.top (isAffineOpen_top X)) =
      (I.ideal (Subtype.mk Top.top (isAffineOpen_top Y))).map f.appTop.hom := by
  apply le_antisymm
  next =>
    have h : I.comap f <= Scheme.IdealSheafData.ofIdealTop
        ((I.ideal (Subtype.mk Top.top (isAffineOpen_top Y))).map f.appTop.hom) := by
      rw [<- Scheme.IdealSheafData.le_map_iff_comap_le]
      apply Scheme.IdealSheafData.le_of_isAffine
      rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
      convert! (Ideal.le_comap_map (I := I.ideal (Subtype.mk Top.top (isAffineOpen_top Y)))
        (f := f.appTop.hom)) using 1
      simp
      rfl
    simpa using h (Subtype.mk Top.top (isAffineOpen_top X))
  next =>
    rw [Ideal.map_le_iff_le_comap]
    have h := I.le_map_comap f
    have hh := h (Subtype.mk Top.top (isAffineOpen_top Y))
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom] at hh
    exact hh

private theorem ideal_comap_open_top {X : Scheme} (I : X.IdealSheafData)
    (U : X.affineOpens) :
    (I.comap (openInclusion U.1)).ideal
        (show U.1.toScheme.affineOpens from Subtype.mk Top.top (isAffineOpen_top U.1.toScheme)) =
      (I.ideal U).map U.1.topIso.inv.hom := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have hIso : (openInclusion U.1).appIso (Top.top : U.1.toScheme.Opens) = Iso.refl _ :=
    X.ofRestrict_appIso _ _
  rw [hIso]
  simp only [Iso.refl_inv]
  have himage : (openInclusion U.1).opensFunctor.obj Top.top = U.1 :=
    U.1.isOpenEmbedding_obj_top
  convert! (I.map_ideal
    (U := Subtype.mk ((openInclusion U.1).opensFunctor.obj Top.top)
      ((isAffineOpen_top U.1.toScheme).image_of_isOpenImmersion
        (openInclusion U.1)))
    (V := U) (show (Subtype.mk _ _ : X.affineOpens) <= U from himage.le)).symm using 1

private theorem ideal_comap_affine {X Y : Scheme} (I : Y.IdealSheafData)
    (f : Quiver.Hom X Y) (U : Y.affineOpens) (V : X.affineOpens)
    (e : V.1 <= (TopologicalSpace.Opens.map f.base).obj U.1) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U V e).hom := by
  have h := ideal_comap_top (I.comap (openInclusion U.1)) (f.resLE U V e)
  have he : CategoryStruct.comp (f.resLE U V e) (openInclusion U.1) =
      CategoryStruct.comp (openInclusion V.1) f := by simp [openInclusion]
  rw [<- Scheme.IdealSheafData.comap_comp, he,
    Scheme.IdealSheafData.comap_comp, ideal_comap_open_top, ideal_comap_open_top] at h
  have hh := congrArg (Ideal.map V.1.topIso.hom.hom) h
  simp only [Ideal.map_map, <- CommRingCat.hom_comp, Scheme.Hom.appTop,
    Scheme.Hom.resLE_app_top, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, CommRingCat.hom_id, Ideal.map_id] at hh
  exact hh

private theorem adapted_boundary_regular_on_quotient
    (U : G.X.affineOpens) (C : AdaptedChartOn G U) (k : Fin C.r) :
    Function.Injective (fun a : HasQuotient.Quotient (AffineSections G.X U)
      (Ideal.span {C.t}) => Ideal.Quotient.mk (Ideal.span {C.t}) (C.y k) * a) := by
  let phi := (Ideal.Quotient.mk (Ideal.span {C.t})).comp
    (evalTwoHom (baseOn (beta G) U) C.y)
  let := phi.toAlgebra
  have : Algebra.Smooth (MvPolynomial (Fin C.r) R)
      (HasQuotient.Quotient (AffineSections G.X U) (Ideal.span {C.t})) :=
    C.transverseSmooth
  have hx : IsSMulRegular (MvPolynomial (Fin C.r) R)
      (MvPolynomial.X k : MvPolynomial (Fin C.r) R) :=
    (MvPolynomial.isRegular_X (R := R) (n := k)).left.isSMulRegular
  have h := IsSMulRegular.of_flat
    (S := HasQuotient.Quotient (AffineSections G.X U) (Ideal.span {C.t})) hx
  simpa only [IsSMulRegular, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
    phi, RingHom.comp_apply, evalTwoHom, MvPolynomial.map_X, MvPolynomial.eval_X,
    RingHom.id_apply] using h

theorem divisor_boundaryCartier (j : G.J) :
    CartierIdeal G.transverse.subscheme
      ((G.boundary j).comap (closedInclusion G.transverse)) := by
  classical
  intro x
  let i := closedInclusion G.transverse
  choose U hx hC using sncAt_exists_good_affine (beta G) G.boundary G.transverse
    (i x) (relativeStrictSNC_SNCAt G (i x))
  let C := Classical.choice hC
  have : IsClosedImmersion (closedInclusion G.transverse) := by
    dsimp [closedInclusion, Scheme.IdealSheafData.subschemeFunctor]
    infer_instance
  have : IsAffineHom (closedInclusion G.transverse) := inferInstance
  let V : G.transverse.subscheme.affineOpens :=
    Subtype.mk ((TopologicalSpace.Opens.map i.base).obj U.val) (U.property.preimage i)
  let phi := (i.app U.val).hom
  have hideal : ((G.boundary j).comap i).ideal V = ((G.boundary j).ideal U).map phi :=
    by simpa only [V, Scheme.Hom.appLE_eq_app] using
      ideal_comap_affine (G.boundary j) i U V le_rfl
  by_cases hj : Membership.mem (Set.range C.labels) j
  next =>
    choose k hk using hj
    subst j
    refine Exists.intro V (And.intro hx (Exists.intro (phi (C.y k)) (And.intro ?_ ?_)))
    next =>
      rw [hideal, C.boundaryIdeal, Ideal.map_span, Set.image_singleton]
    next =>
      have hkerI : i.ker = G.transverse := by
        simp [i, closedInclusion, Scheme.IdealSheafData.subschemeFunctor]
      have hker : RingHom.ker phi = G.transverse.ideal U := by
        change RingHom.ker (i.app U.val).hom = _
        rw [<- Scheme.Hom.ker_apply, hkerI]
      let e := phi.quotientKerEquivOfSurjective (i.app_surjective U.val U.property)
      have hreg : Function.Injective
          (fun a : HasQuotient.Quotient (AffineSections G.X U) (RingHom.ker phi) =>
            Ideal.Quotient.mk (RingHom.ker phi) (C.y k) * a) := by
        generalize hy : C.y k = y
        rw [hker, C.transverseIdeal]
        rw [<- hy]
        exact adapted_boundary_regular_on_quotient G U C k
      intro a b hab
      apply e.symm.injective
      apply hreg
      simpa only [e, map_mul, RingHom.quotientKerEquivOfSurjective_symm_apply] using
        congrArg e.symm hab
  next =>
    refine Exists.intro V (And.intro hx (Exists.intro 1 (And.intro ?_ ?_)))
    next => rw [hideal, C.omittedIdeal j hj, Ideal.map_top, Ideal.span_singleton_one]
    next => intro a b h; simpa only [one_mul] using h

def pairDivisorBoundary : LabelledCartierBoundary G.transverse.subscheme :=
  restrictBoundary (pairLogBoundary G) (closedInclusion G.transverse)
    (divisor_boundaryCartier G)

end Projective.CommonResidue.GeometricSNC

noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section PartAFrames

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

def M (q : Nat) : G.X.Modules := omegaLog G.toBase (pairLogBoundary G) q

@[reducible]
def L (q : Nat) : G.X.Modules := omegaLog G.toBase (pairAugmentedBoundary G) q

def divisorLogSheaf (q : Nat) : G.transverse.subscheme.Modules :=
  omegaLog (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
    (pairDivisorBoundary G) q

def N (q : Nat) : G.X.Modules :=
  (Scheme.Modules.pushforward (closedInclusion G.transverse)).obj (divisorLogSheaf G q)

def PoleSheaf (q s : Nat) : G.X.Modules :=
  sheafTensor (M G q) (cartierTwist (pairTwistData G) s)

def poleTransition (q s : Nat) : Quiver.Hom (PoleSheaf G q s) (PoleSheaf G q (s + 1)) :=
  sheafTensorMap (CategoryStruct.id (M G q)) (cartierTwistSucc (pairTwistData G) s)

def poleDiagram (q : Nat) : CategoryTheory.Functor Nat G.X.Modules :=
  Functor.ofSequence (poleTransition G q)

def E (q : Nat) : G.X.Modules := Limits.colimit (poleDiagram G q)

def poleToESheaf (q s : Nat) : Quiver.Hom (PoleSheaf G q s) (E G q) := by
  change Quiver.Hom ((poleDiagram G q).obj s) (Limits.colimit (poleDiagram G q))
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    goal.apply (<- Lean.Meta.mkConstWithFreshMVarLevels
      (Lean.Name.str `CategoryTheory.Limits.colimit "\u03b9"))

abbrev MS (U : G.X.Opens) (q : Nat) := Sec G (M G q) U
abbrev LS (U : G.X.Opens) (q : Nat) := Sec G (L G q) U
abbrev NS (U : G.X.Opens) (q : Nat) := Sec G (N G q) U
abbrev ES (U : G.X.Opens) (q : Nat) := Sec G (E G q) U
abbrev PS (U : G.X.Opens) (q s : Nat) := Sec G (PoleSheaf G q s) U

def poleToE (U : G.X.Opens) (q s : Nat) :
    LinearMap (RingHom.id R) (PS G U q s) (ES G U q) :=
  (((baseLinear G.toBase).map (poleToESheaf G q s)).hom.app (op U)).hom

theorem poleToE_apply (U : G.X.Opens) (q s : Nat) (x : PS G U q s) :
    poleToE G U q s x = (poleToESheaf G q s).app U x := rfl

theorem poleToE_succ (U : G.X.Opens) (q s : Nat) (x : PS G U q s) :
    poleToE G U q (s + 1) ((poleTransition G q s).app U x) =
      poleToE G U q s x := by
  have h : CategoryStruct.comp (poleTransition G q s) (poleToESheaf G q (s + 1)) =
      poleToESheaf G q s := by
    simpa only [poleToESheaf, poleDiagram, Functor.ofSequence_map_homOfLE_succ,
      Functor.ofSequence_obj, id_eq] using
      Limits.colimit.w (poleDiagram G q) (homOfLE (Nat.le_add_right s 1))
  exact congrArg (fun f : Quiver.Hom (PoleSheaf G q s) (E G q) => f.app U x) h

variable (U : G.X.affineOpens) (C : AdaptedChartOn G U)

private theorem adapted_boundary_regular (i : Fin C.r) :
    Function.Injective (fun a : AffineSections G.X U => C.y i * a) := by
  let phi := evalTwoHom (baseOn (beta G) U) C.y
  letI := phi.toAlgebra
  haveI : Algebra.Smooth (MvPolynomial (Fin C.r) R) (AffineSections G.X U) :=
    C.ambientSmooth
  have hx : IsSMulRegular (MvPolynomial (Fin C.r) R)
      (MvPolynomial.X i : MvPolynomial (Fin C.r) R) :=
    (MvPolynomial.isRegular_X (R := R) (n := i)).left.isSMulRegular
  have h := IsSMulRegular.of_flat (S := AffineSections G.X U) hx
  simpa only [IsSMulRegular, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
    phi, RingHom.comp_apply, evalTwoHom, MvPolynomial.map_X, MvPolynomial.eval_X,
    RingHom.id_apply] using h

def adaptedLogFrame (i : Fin C.r) : LogFrame (pairLogBoundary G) U.val where
  label := Finite.equivFin G.J (C.labels i)
  domain := U
  equation := C.y i
  ideal := by
    simpa only [pairLogBoundary, Equiv.symm_apply_apply] using C.boundaryIdeal i
  regular := adapted_boundary_regular G U C i
  contains := le_rfl

def adaptedLogSlot :
    Sum (AffineSections G.X U) (Fin C.r) ->
      (logCotangentSheaf G.toBase (pairLogBoundary G)).val.obj (op U.val)
  | Sum.inl a => logCotangentD G.toBase (pairLogBoundary G) (op U.val) a
  | Sum.inr i => logCotangentDlog G.toBase (pairLogBoundary G) (op U.val)
      (adaptedLogFrame G U C i)

def adaptedLogWedgeSection (q : Nat) (a : AffineSections G.X U)
    (v : Fin q -> Sum (AffineSections G.X U) (Fin C.r)) :
    Sec G (omegaLog G.toBase (pairLogBoundary G) q) U.val := by
  let F := omegaLog G.toBase (pairLogBoundary G) q
  letI : Module (AffineSections G.X U) (F.val.obj (op U.val)) :=
    (F.val.obj (op U.val)).isModule
  exact show F.val.obj (op U.val) from
    SMul.smul a
      (sheafExteriorSection (logCotangentSheaf G.toBase (pairLogBoundary G))
        q (op U.val) (fun j => adaptedLogSlot G U C (v j)))

private instance unitOverCommRing {X : Scheme} (W : X.Opens) (V : Over W) :
    CommRing ((SheafOfModules.unit (X.ringCatSheaf.over W)).val.obj (op V)) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V.left)))

def adaptedTwistFrame (s : Nat) :
    (cartierTwist (pairTwistData G) s).val.obj (op U.val) :=
  (cartierTwist_affine (pairTwistData G) U C.t C.transverseIdeal C.transverseRegular s).inv.val.app
    (op (Over.mk (CategoryStruct.id U.val))) 1

def adaptedTransverseFrame : LogFrame (pairAugmentedBoundary G) U.val where
  label := Finite.equivFin (pairAugmentedBoundary G).J none
  domain := U
  equation := C.t
  ideal := by
    simp only [pairAugmentedBoundary, adjoinBoundary, Equiv.symm_apply_apply]
    exact C.transverseIdeal
  regular := C.transverseRegular
  contains := le_rfl

def transverseLogSection : (L G 1).val.obj (op U.val) :=
  (omegaLogDerivation G.toBase (pairAugmentedBoundary G)).logValue (op U.val)
    (adaptedTransverseFrame G U C)

def regToLSheaf (q : Nat) : Quiver.Hom (M G q) (L G q) :=
  sheafExteriorMap (logCotangentMapLabels G.toBase (pairLogBoundary G)
    (pairAugmentedBoundary G) Option.some (fun _ => rfl)) q

def leftWedgeL (W : G.X.Opens) (q : Nat) (w : (L G 1).val.obj (op W))
    (x : (L G q).val.obj (op W)) : (L G (q + 1)).val.obj (op W) :=
  (eqToHom (congrArg (L G) (Nat.add_comm 1 q))).val.app (op W)
    ((omegaLogWedge G.toBase (pairAugmentedBoundary G) 1 q).val.app (op W)
      (sheafTensorSection (L G 1) (L G q) (op W) w x))

namespace FrameRestriction

variable {X Y : Scheme} (f : Quiver.Hom Y X) [IsOpenImmersion f]
  (W : X.Opens) (hf : forall V : Y.Opens, f.opensFunctor.obj V <= W)

private def map {F H : X.Modules} (b : Quiver.Hom (F.over W) (H.over W)) :
    Quiver.Hom (F.restrict f) (H.restrict f) where
  val :=
    { app := fun V =>
        (ModuleCat.restrictScalars (f.appIso V.unop).inv.hom).map
          (b.val.app (op (Over.mk (homOfLE (hf V.unop)))))
      naturality := by
        intro V Z i
        let k : Quiver.Hom
            (Over.mk (homOfLE (hf Z.unop))) (Over.mk (homOfLE (hf V.unop))) :=
          Over.homMk (f.opensFunctor.map i.unop) (Subsingleton.elim _ _)
        ext x
        exact PresheafOfModules.naturality_apply b.val k.op x }

private def iso {F H : X.Modules} (e : Iso (F.over W) (H.over W)) :
    Iso (F.restrict f) (H.restrict f) where
  hom := map f W hf e.hom
  inv := map f W hf e.inv
  hom_inv_id := by
    apply Scheme.Modules.hom_ext
    intro V
    ext x
    exact congrArg
      (fun b : Quiver.Hom (F.over W) (F.over W) =>
        b.val.app (op (Over.mk (homOfLE (hf V)))) x) e.hom_inv_id
  inv_hom_id := by
    apply Scheme.Modules.hom_ext
    intro V
    ext x
    exact congrArg
      (fun b : Quiver.Hom (H.over W) (H.over W) =>
        b.val.app (op (Over.mk (homOfLE (hf V)))) x) e.inv_hom_id

end FrameRestriction

private theorem fromSpec_image_le {X : Scheme} (U : X.affineOpens)
    (V : (Spec (CommRingCat.of (AffineSections X U))).Opens) :
    U.property.fromSpec.opensFunctor.obj V <= U.val := by
  have htop : U.property.fromSpec.opensFunctor.obj Top.top = U.val := by
    rw [Scheme.Hom.image_top_eq_opensRange, U.property.opensRange_fromSpec]
  exact (Scheme.Hom.image_mono U.property.fromSpec (show V <= Top.top from le_top)).trans htop.le

private def cartierTwistFromSpecIso {X : Scheme} (D : EffectiveCartierData X)
    (U : X.affineOpens) (t : X.presheaf.obj (op U.val))
    (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.val) => t * a)) (s : Nat) :
    Iso ((cartierTwist D s).restrict U.property.fromSpec)
      (SheafOfModules.unit
        (Spec (CommRingCat.of (AffineSections X U))).ringCatSheaf) :=
  Iso.trans
    (FrameRestriction.iso U.property.fromSpec U.val (fromSpec_image_le U)
      (show Iso ((cartierTwist D s).over U.val)
          ((SheafOfModules.unit X.ringCatSheaf).over U.val) from
        cartierTwist_affine D U t ht hreg s))
    (Scheme.Modules.restrictUnitIso U.property.fromSpec)

private theorem cartierTwistFromSpecIso_apply {X : Scheme} (D : EffectiveCartierData X)
    (U : X.affineOpens) (t : X.presheaf.obj (op U.val))
    (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.val) => t * a)) (s : Nat)
    (V : (Spec (CommRingCat.of (AffineSections X U))).Opens)
    (hV : U.property.fromSpec.opensFunctor.obj V <= U.val)
    (x : ((cartierTwist D s).restrict U.property.fromSpec).val.obj (op V)) :
    (show (Spec (CommRingCat.of (AffineSections X U))).presheaf.obj (op V) from
      (cartierTwistFromSpecIso D U t ht hreg s).hom.val.app (op V) x) =
    (U.property.fromSpec.appIso V).hom
      ((cartierTwist_affine D U t ht hreg s).hom.val.app
        (op (Over.mk (homOfLE hV)))
        (((cartierTwist D s).restrictAppIso U.property.fromSpec V).hom x)) := by
  rfl

theorem cartierTwist_fromSpecFrame {X : Scheme} (D : EffectiveCartierData X)
    (U : X.affineOpens) (t : X.presheaf.obj (op U.val))
    (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.val) => t * a))
    (s : Nat) :
    exists e : Iso ((cartierTwist D s).restrict U.property.fromSpec)
        (SheafOfModules.unit
          (Spec (CommRingCat.of (AffineSections X U))).ringCatSheaf),
      forall (V : (Spec (CommRingCat.of (AffineSections X U))).Opens)
        (hV : U.property.fromSpec.opensFunctor.obj V <= U.val)
        (x : ((cartierTwist D s).restrict U.property.fromSpec).val.obj (op V)),
        (show (Spec (CommRingCat.of (AffineSections X U))).presheaf.obj (op V) from
          e.hom.val.app (op V) x) =
        (U.property.fromSpec.appIso V).hom
          ((cartierTwist_affine D U t ht hreg s).hom.val.app
            (op (Over.mk (homOfLE hV)))
            (((cartierTwist D s).restrictAppIso U.property.fromSpec V).hom x)) := by
  exact Exists.intro (cartierTwistFromSpecIso D U t ht hreg s)
    (cartierTwistFromSpecIso_apply D U t ht hreg s)

end PartAFrames

section PartAAffineSections

/- ASCII names for two existing Unicode-named constants. -/
macro "sncSpecIso" : term =>
  pure (Lean.mkIdent (Lean.Name.str `AlgebraicGeometry.Scheme "\u0393SpecIso"))

macro "sncWedge" : term =>
  pure (Lean.mkIdent (Lean.Name.str `exteriorPower "\u03b9Multi"))

macro "sncMapWedge" : term =>
  pure (Lean.mkIdent (Lean.Name.str `exteriorPower "map_apply_\u03b9Multi"))

set_option backward.isDefEq.respectTransparency false

private abbrev chartSpecSectionsIso (A : CommRingCat) : Iso (GlobalSections (Spec A)) A := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    goal.apply (<- Lean.Meta.mkConstWithFreshMVarLevels
      (Lean.Name.str `AlgebraicGeometry.Scheme "\u0393SpecIso"))

/-- The affine-chart function map is the canonical spectrum section map. -/
private theorem affineFromSpec_appLE {X : Scheme} (U : X.affineOpens)
    (h : (Top.top : (Spec (AffineSections X U)).Opens) <=
      (TopologicalSpace.Opens.map U.property.fromSpec.base).obj U.val) :
    U.property.fromSpec.appLE U.val Top.top h =
      (chartSpecSectionsIso (AffineSections X U)).inv := by
  rw [Scheme.Hom.appLE, U.property.fromSpec_app_self, Category.assoc,
    <- Functor.map_comp]
  have hi : CategoryStruct.comp (eqToHom U.property.fromSpec_preimage_self).op
      (homOfLE h).op = CategoryStruct.id (op (Top.top : (Spec (AffineSections X U)).Opens)) :=
    Subsingleton.elim _ _
  rw [hi, CategoryTheory.Functor.map_id, Category.comp_id]

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

section NativeAffineSections

variable {X : Scheme} (U : X.affineOpens)

/-- The image of the whole spectrum of the affine section ring is the given open. -/
private theorem affineFromSpec_image :
    U.property.fromSpec.opensFunctor.obj Top.top = U.val :=
  U.property.fromSpec.image_top_eq_opensRange.trans U.property.opensRange_fromSpec

/-- The function isomorphism of the native restriction is the canonical affine map. -/
private theorem affineFromSpec_appIso_comp :
    CategoryStruct.comp
      (X.presheaf.map (eqToHom (affineFromSpec_image U)).op)
      (U.property.fromSpec.appIso Top.top).hom =
        (chartSpecSectionsIso (AffineSections X U)).inv := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  exact affineFromSpec_appLE U _

/-- The inverse affine function comparison sends the section of a function to itself. -/
private theorem affineFromSpec_scalar (a : AffineSections X U) :
    X.presheaf.map (eqToHom (affineFromSpec_image U).symm).op
      ((U.property.fromSpec.appIso Top.top).inv
        ((chartSpecSectionsIso (AffineSections X U)).inv a)) = a := by
  have h : Iso.trans
      (X.presheaf.mapIso (eqToIso (affineFromSpec_image U)).op)
      (U.property.fromSpec.appIso Top.top) =
        (chartSpecSectionsIso (AffineSections X U)).symm := by
    apply Iso.ext
    exact affineFromSpec_appIso_comp U
  have hi := congrArg Iso.inv h
  change CategoryStruct.comp (U.property.fromSpec.appIso Top.top).inv
    (X.presheaf.map (eqToHom (affineFromSpec_image U).symm).op) =
      (chartSpecSectionsIso (AffineSections X U)).hom at hi
  change (CategoryStruct.comp (U.property.fromSpec.appIso Top.top).inv
    (X.presheaf.map (eqToHom (affineFromSpec_image U).symm).op))
      ((chartSpecSectionsIso (AffineSections X U)).inv a) = a
  rw [hi]
  exact ConcreteCategory.congr_hom
    (chartSpecSectionsIso (AffineSections X U)).inv_hom_id a

variable (F : X.Modules)

/-- On top sections of a spectrum, the scalar is its canonical global function. -/
private theorem affineSpecTop_smul (Q : CommRingCat) (H : (Spec Q).Modules)
    (a : Q) (x : (modulesSpecToSheaf.obj H).obj.obj (op Top.top)) :
    HSMul.hSMul a x =
      HSMul.hSMul ((chartSpecSectionsIso Q).inv a)
        (show H.val.obj (op Top.top) from x) := by
  change HSMul.hSMul ((Spec Q).presheaf.map
    (homOfLE (show (Top.top : (Spec Q).Opens) <= Top.top from le_top)).op
      ((chartSpecSectionsIso Q).inv a)) (show H.val.obj (op Top.top) from x) = _
  rw [show (homOfLE (show (Top.top : (Spec Q).Opens) <= Top.top from le_top)).op =
    CategoryStruct.id (op (Top.top : (Spec Q).Opens)) from Subsingleton.elim _ _]
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- Top sections of the native restriction are the actual affine sections. -/
private def affineRestrictionTopMap :
    LinearMap (RingHom.id (AffineSections X U))
      ((modulesSpecToSheaf.obj (F.restrict U.property.fromSpec)).obj.obj (op Top.top))
      (F.val.obj (op U.val)) where
  toFun x := F.presheaf.map (eqToHom (affineFromSpec_image U).symm).op
    ((F.restrictAppIso U.property.fromSpec Top.top).hom x)
  map_add' x y := by simp only [map_add]
  map_smul' a x := by
    change F.presheaf.map (eqToHom (affineFromSpec_image U).symm).op
      ((F.restrictAppIso U.property.fromSpec Top.top).hom (HSMul.hSMul a x)) =
        HSMul.hSMul a (F.presheaf.map (eqToHom (affineFromSpec_image U).symm).op
          ((F.restrictAppIso U.property.fromSpec Top.top).hom x))
    rw [affineSpecTop_smul, Scheme.Modules.smul_restrictAppIso_hom_apply,
      Scheme.Modules.map_smul, affineFromSpec_scalar]

private theorem affineRestrictionTopMap_bijective :
    Function.Bijective (affineRestrictionTopMap U F) :=
  (ConcreteCategory.bijective_of_isIso
    (F.presheaf.map (eqToHom (affineFromSpec_image U).symm).op)).comp
      (ConcreteCategory.bijective_of_isIso
        (F.restrictAppIso U.property.fromSpec Top.top).hom)

variable (V : Type) [AddCommGroup V] [Module (AffineSections X U) V]
  (e : Iso (F.restrict U.property.fromSpec)
    (tilde (R := AffineSections X U) (ModuleCat.of (AffineSections X U) V)))

/-- Top sections after the given actual sheaf comparison. -/
private def affineModelTopIso :
    Iso (ModuleCat.of (AffineSections X U) V)
      ((modulesSpecToSheaf.obj (F.restrict U.property.fromSpec)).obj.obj (op Top.top)) :=
  Iso.trans (tilde.isoTop (R := AffineSections X U) (ModuleCat.of (AffineSections X U) V))
    ((CategoryTheory.Functor.comp (modulesSpecToSheaf (R := AffineSections X U))
      (CategoryTheory.Functor.comp
        (TopCat.Sheaf.forget (ModuleCat.{0} (AffineSections X U))
          (TopCat.of (Spec (AffineSections X U))))
        ((evaluation _ _).obj (op (Top.top : (Spec (AffineSections X U)).Opens))))).mapIso
      e.symm)

/-- The affine model map with the structure-sheaf action on its actual target. -/
private def affineModelRawMap :
    LinearMap (RingHom.id (AffineSections X U)) V (F.val.obj (op U.val)) :=
  (affineRestrictionTopMap U F).comp (affineModelTopIso U F V e).hom.hom

private theorem affineModelRawMap_bijective : Function.Bijective (affineModelRawMap U F V e) :=
  (affineRestrictionTopMap_bijective U F).comp
    (ConcreteCategory.bijective_of_isIso (affineModelTopIso U F V e).hom)

private theorem affineModelRawMap_apply (x : V) :
    affineModelRawMap U F V e x =
      F.presheaf.map (eqToHom (affineFromSpec_image U).symm).op
        ((F.restrictAppIso U.property.fromSpec Top.top).hom
          (e.inv.val.app (op Top.top)
            (tilde.toOpen (R := AffineSections X U)
              (ModuleCat.of (AffineSections X U) V) Top.top x))) := rfl

end NativeAffineSections

private theorem affineFromSpec_base {R : Type} [CommRing R] {X : Scheme}
    (pX : Quiver.Hom X (Spec (CommRingCat.of R))) (U : X.affineOpens) :
    CategoryStruct.comp U.property.fromSpec pX =
      Spec.map (CommRingCat.ofHom (baseOn (baseScalarMap pX) U)) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec pX
    (isAffineOpen_top _) U.property
    (show U.val <= (TopologicalSpace.Opens.map pX.base).obj Top.top from le_top)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, <- Spec.map_comp] at h
  rw [<- h]
  congr 1

private def affineSectionFunction {X : Scheme} (U : X.affineOpens)
    (F : X.Modules) (V : ModuleCat.{0} (AffineSections X U))
    (e : Iso (F.restrict U.property.fromSpec)
      (tilde (R := CommRingCat.of (AffineSections X U)) V)) (x : V) :
    F.val.obj (op U.val) :=
  F.presheaf.map (eqToHom (affineFromSpec_image U).symm).op
    ((F.restrictAppIso U.property.fromSpec Top.top).hom
      (e.inv.val.app (op Top.top)
        (tilde.toOpen (R := CommRingCat.of (AffineSections X U)) V Top.top x)))

private theorem affineSectionFunction_add {X : Scheme} (U : X.affineOpens)
    (F : X.Modules) (V : ModuleCat.{0} (AffineSections X U))
    (e : Iso (F.restrict U.property.fromSpec) (tilde V)) (x y : V) :
    affineSectionFunction U F V e (x + y) =
      affineSectionFunction U F V e x + affineSectionFunction U F V e y :=
  (affineModelRawMap U F V e).map_add x y

private theorem affineSectionFunction_bijective {X : Scheme} (U : X.affineOpens)
    (F : X.Modules) (V : ModuleCat.{0} (AffineSections X U))
    (e : Iso (F.restrict U.property.fromSpec) (tilde V)) :
    Function.Bijective (affineSectionFunction U F V e) :=
  affineModelRawMap_bijective U F V e

private theorem affineSectionFunction_smul {X : Scheme} (U : X.affineOpens)
    (F : X.Modules) (V : ModuleCat.{0} (AffineSections X U))
    (e : Iso (F.restrict U.property.fromSpec) (tilde V))
    (a : AffineSections X U) (x : V) :
    affineSectionFunction U F V e (HSMul.hSMul a x) =
      HSMul.hSMul a (affineSectionFunction U F V e x) :=
  (affineModelRawMap U F V e).map_smul a x

/-- Split an inverse comparison before evaluating its component. -/
private theorem sncSheafIsoTrans_inv_apply {X : Scheme} {F H K : X.Modules}
    (e : Iso F H) (f : Iso H K) (W : X.Opens) (x : K.val.obj (op W)) :
    (Iso.trans e f).inv.val.app (op W) x =
      e.inv.val.app (op W) (f.inv.val.app (op W) x) := rfl

private theorem sncTildeMap_toOpen {P : Type} [CommRing P]
    {V W : ModuleCat.{0} P} (f : Quiver.Hom V W)
    (Z : (Spec (CommRingCat.of P)).Opens) (x : V) :
    (tilde.map (R := CommRingCat.of P) f).val.app (op Z)
        (tilde.toOpen (R := CommRingCat.of P) V Z x) =
      tilde.toOpen (R := CommRingCat.of P) W Z (f x) := by
  have h := tilde.toOpen_map_app (R := CommRingCat.of P) f Z
  exact congrArg (fun k => k x) h

private theorem affineSectionFunction_mapIso {X : Scheme} (U : X.affineOpens)
    (F : X.Modules) (V W : ModuleCat.{0} (AffineSections X U))
    (e : Iso (F.restrict U.property.fromSpec) (tilde V)) (d : Iso V W) (x : W) :
    affineSectionFunction U F W
        (Iso.trans e ((tilde.functor (CommRingCat.of (AffineSections X U))).mapIso d)) x =
      affineSectionFunction U F V e (d.inv x) := by
  change affineRestrictionTopMap U F
      ((Iso.trans e ((tilde.functor (CommRingCat.of (AffineSections X U))).mapIso d)).inv.val.app
        (op Top.top) (tilde.toOpen (R := CommRingCat.of (AffineSections X U)) W Top.top x)) = _
  change affineRestrictionTopMap U F
      (e.inv.val.app (op Top.top)
        ((tilde.map (R := CommRingCat.of (AffineSections X U)) d.inv).val.app (op Top.top)
          (tilde.toOpen (R := CommRingCat.of (AffineSections X U)) W Top.top x))) = _
  exact congrArg
    (fun z => affineRestrictionTopMap U F (e.inv.val.app (op Top.top) z))
    (sncTildeMap_toOpen d.inv Top.top x)

/-- Orient the module equivalence before specializing the sheaf comparison. -/
private theorem affineSectionFunction_linearEquiv {X : Scheme} (U : X.affineOpens)
    (F : X.Modules) (V W : ModuleCat.{0} (AffineSections X U))
    (e : Iso (F.restrict U.property.fromSpec) (tilde V))
    (d : LinearEquiv (RingHom.id (AffineSections X U)) W V) (x : W) :
    affineSectionFunction U F W
        (Iso.trans e
          ((tilde.functor (CommRingCat.of (AffineSections X U))).mapIso
            d.symm.toModuleIso)) x =
      affineSectionFunction U F V e (d x) := by
  exact affineSectionFunction_mapIso U F V W e d.symm.toModuleIso x

private theorem affineRestrictionTopMap_exterior {X : Scheme} (U : X.affineOpens)
    (F : X.Modules) (q : Nat)
    (v : Fin q -> (F.restrict U.property.fromSpec).val.obj (op Top.top)) :
    affineRestrictionTopMap U (sheafExterior F q)
        ((sheafExteriorRestrictIso U.property.fromSpec F q).inv.val.app (op Top.top)
          (sheafExteriorSection (F.restrict U.property.fromSpec) q (op Top.top) v)) =
      sheafExteriorSection F q (op U.val) (fun i => affineRestrictionTopMap U F (v i)) := by
  dsimp only [affineRestrictionTopMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sheafExteriorRestrictIso_inv_section]
  exact sheafExteriorSection_restrict F q _ _

private theorem affineSectionFunction_exterior {X : Scheme} (U : X.affineOpens)
    (F : X.Modules) (V : ModuleCat.{0} (AffineSections X U))
    (e : Iso (F.restrict U.property.fromSpec) (tilde V))
    (q : Nat) (v : Fin q -> V) :
    affineSectionFunction U (sheafExterior F q) (V.exteriorPower q)
        (Iso.trans (sheafExteriorRestrictIso U.property.fromSpec F q)
          (Iso.trans (sheafExteriorMapIso e q) (sheafExteriorTildeIso V q)))
        (sncWedge (AffineSections X U) q v) =
      sheafExteriorSection F q (op U.val)
        (fun i => affineSectionFunction U F V e (v i)) := by
  change affineRestrictionTopMap U (sheafExterior F q)
      ((Iso.trans (sheafExteriorRestrictIso U.property.fromSpec F q)
        (Iso.trans (sheafExteriorMapIso e q) (sheafExteriorTildeIso V q))).inv.val.app
        (op Top.top)
        (tilde.toOpen (R := CommRingCat.of (AffineSections X U)) (V.exteriorPower q)
          Top.top (sncWedge (AffineSections X U) q v))) = _
  change affineRestrictionTopMap U (sheafExterior F q)
      ((sheafExteriorRestrictIso U.property.fromSpec F q).inv.val.app (op Top.top)
        ((sheafExteriorMap e.inv q).val.app (op Top.top)
          ((sheafExteriorTildeIso V q).inv.val.app (op Top.top)
            (tilde.toOpen (R := CommRingCat.of (AffineSections X U)) (V.exteriorPower q)
              Top.top (sncWedge (AffineSections X U) q v))))) = _
  rw [sheafExteriorTildeIso_inv_section]
  change affineRestrictionTopMap U (sheafExterior F q)
      ((sheafExteriorRestrictIso U.property.fromSpec F q).inv.val.app (op Top.top)
        ((sheafExteriorMap e.inv q).val.app (op Top.top)
          (sheafExteriorSection (tilde V) q (op Top.top)
            (fun i => tilde.toOpen (R := CommRingCat.of (AffineSections X U)) V Top.top
              (v i))))) = _
  rw [sheafExteriorMap_section, affineRestrictionTopMap_exterior]
  rfl

section AffineSectionLinear

variable {R : Type} [CommRing R] {X : Scheme}
  (pX : Quiver.Hom X (Spec (CommRingCat.of R))) (U : X.affineOpens)

variable (F : X.Modules) (V : ModuleCat.{0} (AffineSections X U)) [Module R V]
  [baseTowerV : letI : Algebra R (AffineSections X U) :=
    (baseOn (baseScalarMap pX) U).toAlgebra
    IsScalarTower R (AffineSections X U) V]
  (e : Iso (F.restrict U.property.fromSpec) (tilde V))

private def affineSectionMap :
    LinearMap (RingHom.id R) V (SecR pX F U.val) where
  toFun := affineSectionFunction U F V e
  map_add' := affineSectionFunction_add U F V e
  map_smul' r x := by
    letI : Algebra R (AffineSections X U) := (baseOn (baseScalarMap pX) U).toAlgebra
    change affineModelRawMap U F V e (HSMul.hSMul r x) =
      HSMul.hSMul ((baseOn (baseScalarMap pX) U) r) (affineModelRawMap U F V e x)
    rw [<- IsScalarTower.algebraMap_smul (AffineSections X U) r x]
    exact (affineModelRawMap U F V e).map_smul _ x

/-- Expose the value while the sheaf and its comparison are still parameters. -/
private theorem affineSectionMap_apply (x : V) :
    affineSectionMap pX U F V e x = affineSectionFunction U F V e x := rfl

private theorem affineSectionMap_bijective :
    Function.Bijective (affineSectionMap pX U F V e) :=
  affineSectionFunction_bijective U F V e

private theorem affineSectionMap_smul (a : AffineSections X U) (x : V) :
    affineSectionMap pX U F V e (HSMul.hSMul a x) =
      (show SecR pX F U.val from HSMul.hSMul a
        (show F.val.obj (op U.val) from affineSectionMap pX U F V e x)) :=
  affineSectionFunction_smul U F V e a x

end AffineSectionLinear

private theorem affineSectionMap_natural
    {R : Type} [CommRing R] {X : Scheme}
    (pX : Quiver.Hom X (Spec (CommRingCat.of R))) (U : X.affineOpens)
    {F F' : X.Modules}
    (V V' : ModuleCat.{0} (AffineSections X U))
    [Module R V]
    [letI : Algebra R (AffineSections X U) := (baseOn (baseScalarMap pX) U).toAlgebra
     IsScalarTower R (AffineSections X U) V]
    [Module R V']
    [letI : Algebra R (AffineSections X U) := (baseOn (baseScalarMap pX) U).toAlgebra
     IsScalarTower R (AffineSections X U) V']
    (e : Iso (F.restrict U.property.fromSpec) (tilde V))
    (e' : Iso (F'.restrict U.property.fromSpec) (tilde V'))
    (f : Quiver.Hom F F') (l : Quiver.Hom V V')
    (h : CategoryStruct.comp e.hom (tilde.map l) =
      CategoryStruct.comp ((Scheme.Modules.restrictFunctor U.property.fromSpec).map f) e'.hom)
    (x : V) :
    f.app U.val (affineSectionMap pX U F V e x) =
      affineSectionMap pX U F' V' e' (l x) := by
  have he : CategoryStruct.comp e.inv
      ((Scheme.Modules.restrictFunctor U.property.fromSpec).map f) =
      CategoryStruct.comp (tilde.map l) e'.inv := by
    apply (cancel_mono e'.hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      <- h, Iso.inv_hom_id_assoc]
  have he' := ConcreteCategory.congr_hom
    (congrArg (fun k => k.val.app (op Top.top)) he)
    (tilde.toOpen (R := CommRingCat.of (AffineSections X U)) V Top.top x)
  have ht := ConcreteCategory.congr_hom (tilde.toOpen_map_app l Top.top) x
  change f.val.app (op U.val)
      (F.val.map (eqToHom (affineFromSpec_image U).symm).op
        (e.inv.val.app (op Top.top)
          (tilde.toOpen (R := AffineSections X U) V Top.top x))) =
    F'.val.map (eqToHom (affineFromSpec_image U).symm).op
      (e'.inv.val.app (op Top.top)
        (tilde.toOpen (R := AffineSections X U) V' Top.top (l x)))
  rw [PresheafOfModules.naturality_apply]
  apply congrArg (F'.val.map (eqToHom (affineFromSpec_image U).symm).op)
  exact he'.trans (congrArg (e'.inv.val.app (op Top.top)) ht)

section LabelCompletion

variable (R P : Type) [CommRing R] [CommRing P] [Algebra R P]
  {I K : Type} (y : I -> P) (z : K -> P) (k : I -> K)
  (hk : Function.Injective k) (hy : forall i, z (k i) = y i)
  (hz : forall j, Not (Membership.mem (Set.range k) j) -> z j = 1)

private def relabelCotangentForward :
    LinearMap (RingHom.id P) (LogCotangent R P y) (LogCotangent R P z) :=
  LogCotangent.lift (LogCotangent.d R P z)
    (fun i => LogCotangent.dlog R P z (k i)) (by
      intro i
      rw [<- hy i]
      exact LogCotangent.relation R P z (k i))

private def relabelCotangentBackSymbol (j : K) : LogCotangent R P y := by
  classical
  exact if h : Membership.mem (Set.range k) j then LogCotangent.dlog R P y h.choose else 0

include hk in
private theorem relabelCotangentBackSymbol_image (i : I) :
    relabelCotangentBackSymbol R P y k (k i) = LogCotangent.dlog R P y i := by
  classical
  simp only [relabelCotangentBackSymbol, dite_eq_left (Set.mem_range_self i)]
  congr 1
  exact hk (Exists.choose_spec (Set.mem_range_self i))

private theorem relabelCotangentBackSymbol_omitted (j : K)
    (hj : Not (Membership.mem (Set.range k) j)) :
    relabelCotangentBackSymbol R P y k j = 0 := by
  classical
  simp only [relabelCotangentBackSymbol, dite_eq_right hj]

private def relabelCotangentBackward :
    LinearMap (RingHom.id P) (LogCotangent R P z) (LogCotangent R P y) :=
  LogCotangent.lift (LogCotangent.d R P y) (relabelCotangentBackSymbol R P y k) (by
    classical
    intro j
    by_cases hj : Membership.mem (Set.range k) j
    next =>
      choose i hi using hj
      subst j
      rw [hy, relabelCotangentBackSymbol_image R P y k hk]
      exact LogCotangent.relation R P y i
    next =>
      rw [hz j hj, relabelCotangentBackSymbol_omitted R P y k j hj]
      simp only [smul_zero, Derivation.map_one_eq_zero])

include hz in
private theorem relabel_dlog_omitted (j : K) (hj : Not (Membership.mem (Set.range k) j)) :
    LogCotangent.dlog R P z j = 0 := by
  have h := LogCotangent.relation R P z j
  simpa only [hz j hj, one_smul, Derivation.map_one_eq_zero] using h

private def relabelCotangentEquiv :
    LinearEquiv (RingHom.id P) (LogCotangent R P y) (LogCotangent R P z) := by
  let f := relabelCotangentForward R P y z k hy
  let g := relabelCotangentBackward R P y z k hk hy hz
  refine LinearEquiv.ofLinearMap f g ?_ ?_
  next =>
    apply LogCotangent.linearMap_ext_d
    next => intro a; simp only [LinearMap.comp_apply, LinearMap.id_apply, f, g,
      relabelCotangentForward, relabelCotangentBackward, LogCotangent.lift_d]
    next =>
      intro j
      by_cases hj : Membership.mem (Set.range k) j
      next =>
        choose i hi using hj
        subst j
        simp only [LinearMap.comp_apply, LinearMap.id_apply, f, g,
          relabelCotangentForward, relabelCotangentBackward, LogCotangent.lift_dlog,
          relabelCotangentBackSymbol_image R P y k hk]
      next =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, f, g,
          relabelCotangentBackward, LogCotangent.lift_dlog,
          relabelCotangentBackSymbol_omitted R P y k j hj, map_zero,
          relabel_dlog_omitted R P z k hz j hj]
  next =>
    apply LogCotangent.linearMap_ext_d
    next => intro a; simp only [LinearMap.comp_apply, LinearMap.id_apply, f, g,
      relabelCotangentForward, relabelCotangentBackward, LogCotangent.lift_d]
    next =>
      intro i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, f, g,
        relabelCotangentForward, relabelCotangentBackward, LogCotangent.lift_dlog,
        relabelCotangentBackSymbol_image R P y k hk]

private theorem relabelCotangentEquiv_d (a : P) :
    relabelCotangentEquiv R P y z k hk hy hz (LogCotangent.d R P y a) =
      LogCotangent.d R P z a := by
  change relabelCotangentForward R P y z k hy (LogCotangent.d R P y a) = _
  simp only [relabelCotangentForward, LogCotangent.lift_d]

private theorem relabelCotangentEquiv_dlog (i : I) :
    relabelCotangentEquiv R P y z k hk hy hz (LogCotangent.dlog R P y i) =
      LogCotangent.dlog R P z (k i) := by
  change relabelCotangentForward R P y z k hy (LogCotangent.dlog R P y i) = _
  simp only [relabelCotangentForward, LogCotangent.lift_dlog]

private def relabelFormsEquiv (q : Nat) :
    LinearEquiv (RingHom.id P) (LogForms R P y q) (LogForms R P z q) :=
  exteriorEquiv P (relabelCotangentEquiv R P y z k hk hy hz) q

private theorem relabelFormsEquiv_wedge (q : Nat)
    (v : Fin q -> LogCotangent R P y) :
    relabelFormsEquiv R P y z k hk hy hz q (sncWedge P q v) =
      sncWedge P q (fun i => relabelCotangentEquiv R P y z k hk hy hz (v i)) := by
  exact sncMapWedge _ _

private theorem relabelFormsEquiv_generator (q : Nat) (a : P)
    (v : Fin q -> Sum P I) :
    relabelFormsEquiv R P y z k hk hy hz q (weightedLogWedge R P y q a v) =
      weightedLogWedge R P z q a (fun i => Sum.map id k (v i)) := by
  rw [weightedLogWedge, map_smul, relabelFormsEquiv_wedge]
  congr 1
  congr 1
  funext i
  simp only [Function.comp_apply]
  cases v i with
  | inl b => exact relabelCotangentEquiv_d R P y z k hk hy hz b
  | inr j => exact relabelCotangentEquiv_dlog R P y z k hk hy hz j

end LabelCompletion

end PartAAffineSections

section PartALogAffine

private theorem affineFromSpec_algebraMap_scalar {X : Scheme} (U : X.affineOpens)
    (a : AffineSections X U) :
    X.presheaf.map (eqToHom (affineFromSpec_image U).symm).op
      ((U.property.fromSpec.appIso Top.top).inv
        (algebraMap (AffineSections X U)
          ((Spec (CommRingCat.of (AffineSections X U))).presheaf.obj (op Top.top)) a)) = a := by
  simp only [IsAffineOpen.algebraMap_Spec_obj, homOfLE_refl, op_id,
    CategoryTheory.Functor.map_id, Category.comp_id]
  exact affineFromSpec_scalar U a

/- Construct the affine comparison after eliminating an equality of variable base
morphisms.  In particular, no equality between two constructed logarithmic sheaves
is normalized at a concrete chart. -/
section AffineCotangentOver

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
  (B : LabelledCartierBoundary (Spec (CommRingCat.of A)))
  (p : Quiver.Hom (Spec (CommRingCat.of A)) (Spec (CommRingCat.of R)))
  (hp : p = Spec.map (CommRingCat.ofHom (algebraMap R A)))
  (y : Fin (Nat.card B.J) -> A)
  (hy : forall i, (B.component ((Finite.equivFin B.J).symm i)).val.ideal
    (Subtype.mk Top.top (isAffineOpen_top _)) =
      Ideal.span {(sncSpecIso (CommRingCat.of A)).inv (y i)})
  (hr : forall i, Function.Injective (fun a => y i * a))

private local instance affineOverSectionAlgebra (W : (Spec (CommRingCat.of A)).Opens) :
    Algebra A ((Spec (CommRingCat.of A)).presheaf.obj (op W)) :=
  inferInstanceAs (Algebra A ((Spec.structureSheaf A).obj.obj (op W)))

private def logCotangentAffineOverIso :
    Iso (logCotangentSheaf p B)
      (tilde (R := CommRingCat.of A) (ModuleCat.of A (LogCotangent R A y))) := by
  subst p
  exact logCotangentAffineIso R A B y hy hr

private theorem logCotangentAffineOverIso_inv_d
    (W : (Spec (CommRingCat.of A)).Opens) (a : A) :
    (logCotangentAffineOverIso R A B p hp y hy hr).inv.val.app (op W)
      (tilde.toOpen (R := CommRingCat.of A)
        (ModuleCat.of A (LogCotangent R A y)) W (LogCotangent.d R A y a)) =
      logCotangentD p B (op W)
        (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op W)) a) := by
  subst p
  exact logCotangentAffineIso_inv_d R A B y hy hr W a

private theorem logCotangentAffineOverIso_inv_dlog
    (W : (Spec (CommRingCat.of A)).Opens) (i : Fin (Nat.card B.J)) :
    (logCotangentAffineOverIso R A B p hp y hy hr).inv.val.app (op W)
      (tilde.toOpen (R := CommRingCat.of A)
        (ModuleCat.of A (LogCotangent R A y)) W (LogCotangent.dlog R A y i)) =
      logCotangentDlog p B (op W)
        ((logCotangentAffineFrame A B y hy hr i).restrict le_top) := by
  subst p
  exact logCotangentAffineIso_inv_dlog R A B y hy hr W i

end AffineCotangentOver

/- Split a composite while its sheaf objects are still parameters. -/
private theorem affineSectionFunction_trans {X : Scheme} (U : X.affineOpens)
    (F : X.Modules) (H : (Spec (CommRingCat.of (AffineSections X U))).Modules)
    (V : ModuleCat.{0} (AffineSections X U))
    (e : Iso (F.restrict U.property.fromSpec) H)
    (f : Iso H (tilde (R := CommRingCat.of (AffineSections X U)) V)) (x : V) :
    affineSectionFunction U F V (Iso.trans e f) x =
      affineRestrictionTopMap U F
        (e.inv.val.app (op Top.top)
          (f.inv.val.app (op Top.top)
            (tilde.toOpen (R := CommRingCat.of (AffineSections X U)) V Top.top x))) := by
  rfl

section LogAffineSections

variable {R : Type} [CommRing R] {X : Scheme}
  (pX : Quiver.Hom X (Spec (CommRingCat.of R)))
  (B : LabelledCartierBoundary X) (U : X.affineOpens)

variable [Algebra R (AffineSections X U)]
  (hbase : algebraMap R (AffineSections X U) = baseOn (baseScalarMap pX) U)

variable (y : Fin (Nat.card B.J) -> AffineSections X U)
  (hy : forall i, (B.component ((Finite.equivFin B.J).symm i)).val.ideal U =
    Ideal.span {y i})
  (hr : forall i, Function.Injective (fun a => y i * a))

private def logAffineFrame (i : Fin (Nat.card B.J)) : LogFrame B U.val where
  label := i
  domain := U
  equation := y i
  ideal := hy i
  regular := hr i
  contains := le_rfl

private theorem logAffineFrame_value (i : Fin (Nat.card B.J)) :
    (logAffineFrame B U y hy hr i).value = y i := by
  change X.presheaf.map (CategoryStruct.id (op U.val)) (y i) = y i
  rw [CategoryTheory.Functor.map_id]
  rfl

include hy in
private theorem logAffineIdeals (i : Fin (Nat.card B.J)) :
    ((flatPullbackBoundary B U.property.fromSpec).component
      ((Finite.equivFin B.J).symm i)).val.ideal
        (Subtype.mk Top.top (isAffineOpen_top _)) =
      Ideal.span {(sncSpecIso (CommRingCat.of (AffineSections X U))).inv (y i)} := by
  let j := U.property.fromSpec
  have h : (Top.top : (Spec (CommRingCat.of (AffineSections X U))).Opens) <=
      (TopologicalSpace.Opens.map j.base).obj U.val :=
    U.property.fromSpec_preimage_self.ge
  change ((B.component ((Finite.equivFin B.J).symm i)).val.comap j).ideal _ = _
  rw [ideal_comap_affine _ j U (Subtype.mk Top.top (isAffineOpen_top _)) h,
    hy, Ideal.map_span, Set.image_singleton, affineFromSpec_appLE U h]
  rfl

include hbase in
private theorem logAffineBase :
    CategoryStruct.comp U.property.fromSpec pX =
      Spec.map (CommRingCat.ofHom (algebraMap R (AffineSections X U))) := by
  rw [hbase]
  exact affineFromSpec_base pX U

private def logAffineCotangentIso :
    Iso ((logCotangentSheaf pX B).restrict U.property.fromSpec)
      (tilde (R := CommRingCat.of (AffineSections X U))
        (ModuleCat.of (AffineSections X U) (LogCotangent R (AffineSections X U) y))) :=
  Iso.trans (logCotangentRestrictIso pX B U.property.fromSpec)
    (logCotangentAffineOverIso R (AffineSections X U)
      (flatPullbackBoundary B U.property.fromSpec)
      (CategoryStruct.comp U.property.fromSpec pX) (logAffineBase pX U hbase)
      y (logAffineIdeals B U y hy) hr)

/- Exterior powers of the actual cotangent affine comparison. -/
private def logAffineIso (q : Nat) :
    Iso ((omegaLog pX B q).restrict U.property.fromSpec)
      (tilde (R := CommRingCat.of (AffineSections X U))
        (ModuleCat.of (AffineSections X U) (LogForms R (AffineSections X U) y q))) :=
  Iso.trans (sheafExteriorRestrictIso U.property.fromSpec (logCotangentSheaf pX B) q)
    (Iso.trans (sheafExteriorMapIso (logAffineCotangentIso pX B U hbase y hy hr) q)
      (sheafExteriorTildeIso
        (ModuleCat.of (AffineSections X U) (LogCotangent R (AffineSections X U) y)) q))

private def logAffineCotangentSection
    (x : LogCotangent R (AffineSections X U) y) :
    (logCotangentSheaf pX B).val.obj (op U.val) :=
  affineSectionFunction U (logCotangentSheaf pX B)
    (ModuleCat.of (AffineSections X U) (LogCotangent R (AffineSections X U) y))
    (logAffineCotangentIso pX B U hbase y hy hr) x

/-- The two inverse components are split by a lemma with abstract sheaf arguments. -/
private theorem logAffineCotangentSection_split
    (x : LogCotangent R (AffineSections X U) y) :
    logAffineCotangentSection pX B U hbase y hy hr x =
      affineRestrictionTopMap U (logCotangentSheaf pX B)
        ((logCotangentRestrictIso pX B U.property.fromSpec).inv.val.app (op Top.top)
          ((logCotangentAffineOverIso R (AffineSections X U)
            (flatPullbackBoundary B U.property.fromSpec)
            (CategoryStruct.comp U.property.fromSpec pX) (logAffineBase pX U hbase)
            y (logAffineIdeals B U y hy) hr).inv.val.app (op Top.top)
              (tilde.toOpen (R := CommRingCat.of (AffineSections X U))
                (ModuleCat.of (AffineSections X U) (LogCotangent R (AffineSections X U) y))
                Top.top x))) := by
  exact affineSectionFunction_trans U (logCotangentSheaf pX B)
    (logCotangentSheaf (CategoryStruct.comp U.property.fromSpec pX)
      (flatPullbackBoundary B U.property.fromSpec))
    (ModuleCat.of (AffineSections X U) (LogCotangent R (AffineSections X U) y))
    (logCotangentRestrictIso pX B U.property.fromSpec)
    (logCotangentAffineOverIso R (AffineSections X U)
      (flatPullbackBoundary B U.property.fromSpec)
      (CategoryStruct.comp U.property.fromSpec pX) (logAffineBase pX U hbase)
      y (logAffineIdeals B U y hy) hr) x

private theorem logCotangentD_map_local {V W : Opposite X.Opens}
    (i : Quiver.Hom V W) (a : X.presheaf.obj V) :
    (logCotangentSheaf pX B).val.map i (logCotangentD pX B V a) =
      logCotangentD pX B W (X.presheaf.map i a) :=
  ((logCotangentDerivation pX B).ordinary.d_map i a).symm

private theorem logCotangentDlog_map_local {V W : Opposite X.Opens}
    (i : Quiver.Hom V W) (f : LogFrame B V.unop) :
    (logCotangentSheaf pX B).val.map i (logCotangentDlog pX B V f) =
      logCotangentDlog pX B W (f.restrict (leOfHom i.unop)) :=
  (logCotangentDerivation pX B).natural i f

private theorem logAffineCotangentSection_d (a : AffineSections X U) :
    logAffineCotangentSection pX B U hbase y hy hr
      (LogCotangent.d R (AffineSections X U) y a) =
      logCotangentD pX B (op U.val) a := by
  rw [logAffineCotangentSection_split]
  erw [logCotangentAffineOverIso_inv_d R (AffineSections X U)
    (flatPullbackBoundary B U.property.fromSpec)
    (CategoryStruct.comp U.property.fromSpec pX) (logAffineBase pX U hbase)
    y (logAffineIdeals B U y hy) hr Top.top a]
  dsimp only [affineRestrictionTopMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [logCotangentRestrictIso_inv_d]
  change (logCotangentSheaf pX B).val.map
      (eqToHom (affineFromSpec_image U).symm).op
      (logCotangentD pX B (op (U.property.fromSpec.opensFunctor.obj Top.top)) _) = _
  refine (logCotangentD_map_local pX B _ _).trans ?_
  exact congrArg (logCotangentD pX B (op U.val))
    (affineFromSpec_algebraMap_scalar U a)

private theorem logAffineCotangentSection_dlog (i : Fin (Nat.card B.J)) :
    logAffineCotangentSection pX B U hbase y hy hr
      (LogCotangent.dlog R (AffineSections X U) y i) =
      logCotangentDlog pX B (op U.val) (logAffineFrame B U y hy hr i) := by
  rw [logAffineCotangentSection_split]
  erw [logCotangentAffineOverIso_inv_dlog R (AffineSections X U)
    (flatPullbackBoundary B U.property.fromSpec)
    (CategoryStruct.comp U.property.fromSpec pX) (logAffineBase pX U hbase)
    y (logAffineIdeals B U y hy) hr Top.top i]
  dsimp only [affineRestrictionTopMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [logCotangentRestrictIso_inv_dlog]
  change (logCotangentSheaf pX B).val.map
      (eqToHom (affineFromSpec_image U).symm).op
      (logCotangentDlog pX B (op (U.property.fromSpec.opensFunctor.obj Top.top)) _) = _
  refine (logCotangentDlog_map_local pX B _ _).trans ?_
  apply logCotangentDlog_congr
  next =>
    change Finite.equivFin B.J ((Finite.equivFin B.J).symm i) = i
    exact Equiv.apply_symm_apply _ i
  next =>
    rw [LogFrame.value_restrict, LogFrame.imageOpen_value,
      LogFrame.value_restrict, logAffineFrame_value]
    change X.presheaf.map (eqToHom (affineFromSpec_image U).symm).op
      ((U.property.fromSpec.appIso Top.top).inv
        ((Spec (CommRingCat.of (AffineSections X U))).presheaf.map
          (homOfLE (show (Top.top : (Spec (CommRingCat.of (AffineSections X U))).Opens)
            <= Top.top from le_rfl)).op
          ((Spec (CommRingCat.of (AffineSections X U))).presheaf.map
            (homOfLE (show (Top.top : (Spec (CommRingCat.of (AffineSections X U))).Opens)
              <= Top.top from le_rfl)).op
            ((sncSpecIso (CommRingCat.of (AffineSections X U))).inv
              (y (Finite.equivFin B.J ((Finite.equivFin B.J).symm i))))))) = y i
    simp only [Equiv.apply_symm_apply, homOfLE_refl, op_id, CategoryTheory.Functor.map_id,
      CommRingCat.id_apply]
    exact affineFromSpec_scalar U (y i)

include hbase in
private def logAffineSectionMap (q : Nat) :
    LinearMap (RingHom.id R) (LogForms R (AffineSections X U) y q)
      (SecR pX (omegaLog pX B q) U.val) where
  toFun := affineSectionFunction U (omegaLog pX B q)
    (ModuleCat.of (AffineSections X U) (LogForms R (AffineSections X U) y q))
    (logAffineIso pX B U hbase y hy hr q)
  map_add' x z := affineSectionFunction_add U _ _ (logAffineIso pX B U hbase y hy hr q) x z
  map_smul' r x := by
    change affineModelRawMap U (omegaLog pX B q) _ (logAffineIso pX B U hbase y hy hr q)
        (HSMul.hSMul r x) =
      HSMul.hSMul ((baseOn (baseScalarMap pX) U) r)
        (affineModelRawMap U (omegaLog pX B q) _ (logAffineIso pX B U hbase y hy hr q) x)
    rw [<- hbase, <- IsScalarTower.algebraMap_smul (AffineSections X U) r x]
    exact
      (affineModelRawMap U (omegaLog pX B q) _ (logAffineIso pX B U hbase y hy hr q)).map_smul _ x

/-- Only the function field is projected; the logarithmic sheaf stays opaque. -/
private theorem logAffineSectionMap_apply (q : Nat)
    (x : LogForms R (AffineSections X U) y q) :
    logAffineSectionMap pX B U hbase y hy hr q x =
      affineSectionFunction U (omegaLog pX B q)
        (ModuleCat.of (AffineSections X U) (LogForms R (AffineSections X U) y q))
        (logAffineIso pX B U hbase y hy hr q) x := rfl

private theorem logAffineSectionMap_bijective (q : Nat) :
    Function.Bijective (logAffineSectionMap pX B U hbase y hy hr q) :=
  affineSectionFunction_bijective U (omegaLog pX B q) _ (logAffineIso pX B U hbase y hy hr q)

private theorem logAffineSectionMap_smul (q : Nat) (a : AffineSections X U)
    (x : LogForms R (AffineSections X U) y q) :
    logAffineSectionMap pX B U hbase y hy hr q (HSMul.hSMul a x) =
      (show SecR pX (omegaLog pX B q) U.val from
        HSMul.hSMul a (show (omegaLog pX B q).val.obj (op U.val) from
          logAffineSectionMap pX B U hbase y hy hr q x)) :=
  affineSectionFunction_smul U (omegaLog pX B q) _ (logAffineIso pX B U hbase y hy hr q) a x

private theorem logAffineSectionMap_wedge (q : Nat)
    (v : Fin q -> LogCotangent R (AffineSections X U) y) :
    logAffineSectionMap pX B U hbase y hy hr q (sncWedge (AffineSections X U) q v) =
      sheafExteriorSection (logCotangentSheaf pX B) q (op U.val)
        (fun i => logAffineCotangentSection pX B U hbase y hy hr (v i)) := by
  exact affineSectionFunction_exterior U (logCotangentSheaf pX B)
    (ModuleCat.of (AffineSections X U) (LogCotangent R (AffineSections X U) y))
    (logAffineCotangentIso pX B U hbase y hy hr) q v

private def logAffineSlot :
    Sum (AffineSections X U) (Fin (Nat.card B.J)) ->
      (logCotangentSheaf pX B).val.obj (op U.val)
  | Sum.inl a => logCotangentD pX B (op U.val) a
  | Sum.inr i => logCotangentDlog pX B (op U.val) (logAffineFrame B U y hy hr i)

private theorem logAffineSectionMap_generator (q : Nat) (a : AffineSections X U)
    (v : Fin q -> Sum (AffineSections X U) (Fin (Nat.card B.J))) :
    logAffineSectionMap pX B U hbase y hy hr q
      (weightedLogWedge R (AffineSections X U) y q a v) =
      (show SecR pX (omegaLog pX B q) U.val from
        HSMul.hSMul a (sheafExteriorSection (logCotangentSheaf pX B) q (op U.val)
          (fun i => logAffineSlot pX B U y hy hr (v i)))) := by
  have hfun : (fun i => logAffineCotangentSection pX B U hbase y hy hr
      (Function.comp (logDifferentialGenerator R (AffineSections X U) y) v i)) =
        fun i => logAffineSlot pX B U y hy hr (v i) := by
    funext i
    simp only [Function.comp_apply]
    cases v i with
    | inl b => exact logAffineCotangentSection_d pX B U hbase y hy hr b
    | inr k => exact logAffineCotangentSection_dlog pX B U hbase y hy hr k
  rw [weightedLogWedge, logAffineSectionMap_smul, logAffineSectionMap_wedge, hfun]

end LogAffineSections

end PartALogAffine

section PartAM

section AdaptedM

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
  (U : G.X.affineOpens) (C : AdaptedChartOn G U)

local instance adaptedBaseAlgebra : Algebra R (AffineSections G.X U) :=
  (baseOn (beta G) U).toAlgebra

private def adaptedLabel (i : Fin C.r) : Fin (Nat.card G.J) :=
  Finite.equivFin G.J (C.labels i)

private theorem adaptedLabel_injective : Function.Injective (adaptedLabel G U C) :=
  (Finite.equivFin G.J).injective.comp C.labels.injective

private def adaptedEquation (j : Fin (Nat.card G.J)) : AffineSections G.X U := by
  classical
  exact if h : Membership.mem (Set.range C.labels) ((Finite.equivFin G.J).symm j)
    then C.y h.choose else 1

private theorem adaptedEquation_label (i : Fin C.r) :
    adaptedEquation G U C (adaptedLabel G U C i) = C.y i := by
  classical
  simp only [adaptedEquation, adaptedLabel, Equiv.symm_apply_apply,
    dite_eq_left (Set.mem_range_self i)]
  congr 1
  exact C.labels.injective (Exists.choose_spec (Set.mem_range_self i))

private theorem adaptedEquation_omitted (j : Fin (Nat.card G.J))
    (hj : Not (Membership.mem (Set.range (adaptedLabel G U C)) j)) :
    adaptedEquation G U C j = 1 := by
  classical
  have h : Not (Membership.mem (Set.range C.labels) ((Finite.equivFin G.J).symm j)) := by
    intro hmem
    choose i hi using hmem
    apply hj
    refine Exists.intro i ?_
    simpa only [adaptedLabel, Equiv.apply_symm_apply] using
      congrArg (Finite.equivFin G.J) hi
  exact dite_eq_right h

private theorem adaptedEquation_ideal (j : Fin (Nat.card G.J)) :
    ((pairLogBoundary G).component ((Finite.equivFin G.J).symm j)).val.ideal U =
      Ideal.span {adaptedEquation G U C j} := by
  classical
  by_cases hj : Membership.mem (Set.range C.labels) ((Finite.equivFin G.J).symm j)
  next =>
    have hh := Exists.choose_spec hj
    change (G.boundary ((Finite.equivFin G.J).symm j)).ideal U = _
    rw [<- hh, C.boundaryIdeal]
    simp only [adaptedEquation, dite_eq_left hj]
  next =>
    change (G.boundary ((Finite.equivFin G.J).symm j)).ideal U = _
    rw [C.omittedIdeal _ hj]
    simp only [adaptedEquation, dite_eq_right hj, Ideal.span_singleton_one]

private theorem adaptedEquation_regular (j : Fin (Nat.card G.J)) :
    Function.Injective (fun a : AffineSections G.X U => adaptedEquation G U C j * a) := by
  classical
  unfold adaptedEquation
  split
  next h => exact adapted_boundary_regular G U C h.choose
  next => intro a b h; simpa only [one_mul] using h

private def adaptedRelabel (q : Nat) :
    LinearEquiv (RingHom.id (AffineSections G.X U))
      (LocalM (localChart G U C) q)
      (LogForms R (AffineSections G.X U) (adaptedEquation G U C) q) :=
  relabelFormsEquiv R (AffineSections G.X U) C.y (adaptedEquation G U C)
    (adaptedLabel G U C) (adaptedLabel_injective G U C)
    (adaptedEquation_label G U C) (adaptedEquation_omitted G U C) q

private def adaptedMIso (q : Nat) :
    Iso ((M G q).restrict U.property.fromSpec)
      (tilde (R := CommRingCat.of (AffineSections G.X U))
        (ModuleCat.of (AffineSections G.X U) (LocalM (localChart G U C) q))) :=
  Iso.trans (logAffineIso G.toBase (pairLogBoundary G) U rfl
    (adaptedEquation G U C) (adaptedEquation_ideal G U C)
    (adaptedEquation_regular G U C) q)
    ((tilde.functor (CommRingCat.of (AffineSections G.X U))).mapIso
      (adaptedRelabel G U C q).symm.toModuleIso)

def chartMMap (q : Nat) : LinearMap (RingHom.id R)
    (LocalM (localChart G U C) q) (MS G U.val q) :=
  affineSectionMap G.toBase U (M G q)
    (ModuleCat.of (AffineSections G.X U) (LocalM (localChart G U C) q))
    (adaptedMIso G U C q)

theorem chartMMap_bijective (q : Nat) : Function.Bijective (chartMMap G U C q) :=
  affineSectionMap_bijective G.toBase U _ _ _

theorem chartMMap_smul (q : Nat) (a : AffineSections G.X U)
    (x : LocalM (localChart G U C) q) :
    chartMMap G U C q (SMul.smul a x) =
      functionSMul G (M G q) U a (chartMMap G U C q x) := by
  exact affineSectionMap_smul G.toBase U (M G q)
    (ModuleCat.of (AffineSections G.X U) (LocalM (localChart G U C) q))
    (adaptedMIso G U C q) a x

private theorem chartMMap_eq (q : Nat) (x : LocalM (localChart G U C) q) :
    chartMMap G U C q x =
      logAffineSectionMap G.toBase (pairLogBoundary G) U rfl (adaptedEquation G U C)
        (adaptedEquation_ideal G U C) (adaptedEquation_regular G U C) q
        (adaptedRelabel G U C q x) := by
  unfold chartMMap
  rw [affineSectionMap_apply, logAffineSectionMap_apply]
  dsimp only [adaptedMIso]
  exact affineSectionFunction_linearEquiv U (M G q)
    (ModuleCat.of (AffineSections G.X U)
      (LogForms R (AffineSections G.X U) (adaptedEquation G U C) q))
    (ModuleCat.of (AffineSections G.X U) (LocalM (localChart G U C) q))
    (logAffineIso G.toBase (pairLogBoundary G) U rfl
      (adaptedEquation G U C) (adaptedEquation_ideal G U C)
      (adaptedEquation_regular G U C) q)
    (adaptedRelabel G U C q) x

theorem chartMMap_generator (q : Nat) (a : AffineSections G.X U)
    (v : Fin q -> Sum (AffineSections G.X U) (Fin C.r)) :
    chartMMap G U C q
      (Projective.CommonResidue.weightedLogWedge R
        (localChart G U C).P (localChart G U C).y q a v) =
      adaptedLogWedgeSection G U C q a v := by
  have hslots :
      (fun i => logAffineSlot G.toBase (pairLogBoundary G) U (adaptedEquation G U C)
        (adaptedEquation_ideal G U C) (adaptedEquation_regular G U C)
        (Sum.map id (adaptedLabel G U C) (v i))) =
      (fun i => adaptedLogSlot G U C (v i)) := by
    funext i
    cases v i with
    | inl b => rfl
    | inr k =>
        apply logCotangentDlog_congr
        next => rfl
        next =>
          rw [logAffineFrame_value, adaptedEquation_label]
          change C.y k = G.X.presheaf.map (CategoryStruct.id (op U.val)) (C.y k)
          rw [CategoryTheory.Functor.map_id]
          rfl
  rw [chartMMap_eq]
  change logAffineSectionMap G.toBase (pairLogBoundary G) U rfl (adaptedEquation G U C)
    (adaptedEquation_ideal G U C) (adaptedEquation_regular G U C) q
    (relabelFormsEquiv R (AffineSections G.X U) C.y (adaptedEquation G U C)
      (adaptedLabel G U C) (adaptedLabel_injective G U C)
      (adaptedEquation_label G U C) (adaptedEquation_omitted G U C) q
      (weightedLogWedge R (AffineSections G.X U) C.y q a v)) = _
  rw [relabelFormsEquiv_generator, logAffineSectionMap_generator, hslots]
  rfl

end AdaptedM

end PartAM

section PartAPoles

private def sncTensorMapIso {X : Scheme} {F F' H H' : X.Modules}
    (e : Iso F F') (d : Iso H H') :
    Iso (sheafTensor F H) (sheafTensor F' H') where
  hom := sheafTensorMap e.hom d.hom
  inv := sheafTensorMap e.inv d.inv
  hom_inv_id := by
    rw [<- sheafTensorMap_comp, Iso.hom_inv_id, Iso.hom_inv_id, sheafTensorMap_id]
  inv_hom_id := by
    rw [<- sheafTensorMap_comp, Iso.inv_hom_id, Iso.inv_hom_id, sheafTensorMap_id]

private theorem affineRestrictionTopMap_tensor {X : Scheme} (U : X.affineOpens)
    (F H : X.Modules)
    (x : (F.restrict U.property.fromSpec).val.obj (op Top.top))
    (y : (H.restrict U.property.fromSpec).val.obj (op Top.top)) :
    affineRestrictionTopMap U (sheafTensor F H)
        ((sheafTensorRestrictIso U.property.fromSpec F H).inv.val.app (op Top.top)
          (sheafTensorSection (F.restrict U.property.fromSpec)
            (H.restrict U.property.fromSpec) (op Top.top) x y)) =
      sheafTensorSection F H (op U.val)
        (affineRestrictionTopMap U F x) (affineRestrictionTopMap U H y) := by
  dsimp only [affineRestrictionTopMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sheafTensorRestrictIso_inv_section]
  exact sheafTensorSection_restrict F H _ _ _

private theorem affineSectionFunction_tensorUnit {X : Scheme} (U : X.affineOpens)
    (F H : X.Modules) (V : ModuleCat.{0} (AffineSections X U))
    (e : Iso (F.restrict U.property.fromSpec) (tilde V))
    (d : Iso (H.restrict U.property.fromSpec)
      (tilde (ModuleCat.of (AffineSections X U) (AffineSections X U)))) (x : V) :
    affineSectionFunction U (sheafTensor F H) V
        (Iso.trans (sheafTensorRestrictIso U.property.fromSpec F H)
          (Iso.trans (sncTensorMapIso e d)
            (Iso.trans
              (sheafTensorTildeIso V (ModuleCat.of (AffineSections X U) (AffineSections X U)))
              ((tilde.functor (CommRingCat.of (AffineSections X U))).mapIso
                (TensorProduct.rid (AffineSections X U) V).toModuleIso)))) x =
      sheafTensorSection F H (op U.val)
        (affineSectionFunction U F V e x)
        (affineSectionFunction U H
          (ModuleCat.of (AffineSections X U) (AffineSections X U)) d 1) := by
  change affineRestrictionTopMap U (sheafTensor F H)
      ((Iso.trans (sheafTensorRestrictIso U.property.fromSpec F H)
        (Iso.trans (sncTensorMapIso e d)
          (Iso.trans
            (sheafTensorTildeIso V (ModuleCat.of (AffineSections X U) (AffineSections X U)))
            ((tilde.functor (CommRingCat.of (AffineSections X U))).mapIso
              (TensorProduct.rid (AffineSections X U) V).toModuleIso)))).inv.val.app
        (op Top.top) (tilde.toOpen (R := CommRingCat.of (AffineSections X U)) V Top.top x)) = _
  change affineRestrictionTopMap U (sheafTensor F H)
      ((sheafTensorRestrictIso U.property.fromSpec F H).inv.val.app (op Top.top)
        ((sheafTensorMap e.inv d.inv).val.app (op Top.top)
          ((sheafTensorTildeIso V
            (ModuleCat.of (AffineSections X U) (AffineSections X U))).inv.val.app (op Top.top)
            ((tilde.map (R := CommRingCat.of (AffineSections X U))
              (TensorProduct.rid (AffineSections X U) V).toModuleIso.inv).val.app (op Top.top)
              (tilde.toOpen (R := CommRingCat.of (AffineSections X U)) V Top.top x))))) = _
  rw [sncTildeMap_toOpen]
  change affineRestrictionTopMap U (sheafTensor F H)
      ((sheafTensorRestrictIso U.property.fromSpec F H).inv.val.app (op Top.top)
        ((sheafTensorMap e.inv d.inv).val.app (op Top.top)
          ((sheafTensorTildeIso V
            (ModuleCat.of (AffineSections X U) (AffineSections X U))).inv.val.app (op Top.top)
            (tilde.toOpen (R := CommRingCat.of (AffineSections X U))
              (ModuleCat.of (AffineSections X U)
                (TensorProduct (AffineSections X U) V (AffineSections X U))) Top.top
              (TensorProduct.tmul (AffineSections X U) x 1))))) = _
  rw [sheafTensorTildeIso_inv_section, sheafTensorMap_section,
    affineRestrictionTopMap_tensor]
  rfl

section AdaptedPoles

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
  (U : G.X.affineOpens) (C : AdaptedChartOn G U)

local instance poleBaseAlgebra : Algebra R (AffineSections G.X U) :=
  (baseOn (beta G) U).toAlgebra

private def adaptedTwistIso (s : Nat) :
    Iso ((cartierTwist (pairTwistData G) s).restrict U.property.fromSpec)
      (tilde (R := CommRingCat.of (AffineSections G.X U))
        (ModuleCat.of (AffineSections G.X U) (AffineSections G.X U))) :=
  Iso.trans (cartierTwistFromSpecIso (pairTwistData G) U C.t
    C.transverseIdeal C.transverseRegular s) tildeSelf.symm

private theorem adaptedTwistIso_one (s : Nat) :
    affineSectionFunction U (cartierTwist (pairTwistData G) s)
      (ModuleCat.of (AffineSections G.X U) (AffineSections G.X U))
      (adaptedTwistIso G U C s) 1 = adaptedTwistFrame G U C s := by
  let e := cartierTwist_affine (pairTwistData G) U C.t
    C.transverseIdeal C.transverseRegular s
  let j := U.property.fromSpec
  let W := j.opensFunctor.obj Top.top
  let hW : W <= U.val := fromSpec_image_le U Top.top
  let k : Quiver.Hom (Over.mk (CategoryStruct.id U.val))
      (Over.mk (homOfLE hW)) :=
    Over.homMk (eqToHom (affineFromSpec_image U).symm) (Subsingleton.elim _ _)
  have hone : (j.appIso Top.top).inv
      ((tildeSelf (R := CommRingCat.of (AffineSections G.X U))).hom.val.app (op Top.top)
        (tilde.toOpen (ModuleCat.of (AffineSections G.X U) (AffineSections G.X U)) Top.top 1)) =
      (1 : G.X.presheaf.obj (op W)) := by
    change (j.appIso Top.top).inv
      (algebraMap (AffineSections G.X U)
        ((Spec (CommRingCat.of (AffineSections G.X U))).presheaf.obj (op Top.top)) 1) = 1
    rw [map_one, map_one]
  change (cartierTwist (pairTwistData G) s).val.map
      (eqToHom (affineFromSpec_image U).symm).op
      (e.inv.val.app (op (Over.mk (homOfLE hW)))
        ((j.appIso Top.top).inv
          ((tildeSelf (R := CommRingCat.of (AffineSections G.X U))).hom.val.app (op Top.top)
            (tilde.toOpen (ModuleCat.of (AffineSections G.X U) (AffineSections G.X U))
              Top.top 1)))) = e.inv.val.app (op (Over.mk (CategoryStruct.id U.val)))
        (1 : AffineSections G.X U)
  rw [hone]
  have hn := PresheafOfModules.naturality_apply e.inv.val k.op
    (1 : G.X.presheaf.obj (op W))
  change e.inv.val.app (op (Over.mk (CategoryStruct.id U.val)))
      (G.X.presheaf.map (eqToHom (affineFromSpec_image U).symm).op
        (1 : G.X.presheaf.obj (op W))) =
    (cartierTwist (pairTwistData G) s).val.map
      (eqToHom (affineFromSpec_image U).symm).op
      (e.inv.val.app (op (Over.mk (homOfLE hW))) (1 : G.X.presheaf.obj (op W))) at hn
  rw [map_one] at hn
  exact hn.symm

private def adaptedPoleIso (q s : Nat) :
    Iso ((PoleSheaf G q s).restrict U.property.fromSpec)
      (tilde (R := CommRingCat.of (AffineSections G.X U))
        (ModuleCat.of (AffineSections G.X U) (LocalM (localChart G U C) q))) :=
  Iso.trans
    (sheafTensorRestrictIso U.property.fromSpec (M G q) (cartierTwist (pairTwistData G) s))
    (Iso.trans (sncTensorMapIso (adaptedMIso G U C q) (adaptedTwistIso G U C s))
      (Iso.trans
        (sheafTensorTildeIso
          (ModuleCat.of (AffineSections G.X U) (LocalM (localChart G U C) q))
          (ModuleCat.of (AffineSections G.X U) (AffineSections G.X U)))
        ((tilde.functor (CommRingCat.of (AffineSections G.X U))).mapIso
          (TensorProduct.rid (AffineSections G.X U) (LocalM (localChart G U C) q)).toModuleIso)))

def chartPoleMap (q s : Nat) : LinearMap (RingHom.id R)
    (LocalM (localChart G U C) q) (PS G U.val q s) :=
  affineSectionMap G.toBase U (PoleSheaf G q s)
    (ModuleCat.of (AffineSections G.X U) (LocalM (localChart G U C) q))
    (adaptedPoleIso G U C q s)

theorem chartPoleMap_bijective (q s : Nat) :
    Function.Bijective (chartPoleMap G U C q s) :=
  affineSectionMap_bijective G.toBase U _ _ _

theorem chartPoleMap_smul (q s : Nat) (a : AffineSections G.X U)
    (x : LocalM (localChart G U C) q) :
    chartPoleMap G U C q s (SMul.smul a x) =
      functionSMul G (PoleSheaf G q s) U a (chartPoleMap G U C q s x) :=
  affineSectionMap_smul G.toBase U (PoleSheaf G q s)
    (ModuleCat.of (AffineSections G.X U) (LocalM (localChart G U C) q))
    (adaptedPoleIso G U C q s) a x

theorem chartPoleMap_generator (q s : Nat) (a : LocalM (localChart G U C) q) :
    chartPoleMap G U C q s a =
      sheafTensorSection (M G q) (cartierTwist (pairTwistData G) s) (op U.val)
        (chartMMap G U C q a) (adaptedTwistFrame G U C s) := by
  have h := affineSectionFunction_tensorUnit U (M G q) (cartierTwist (pairTwistData G) s)
    (ModuleCat.of (AffineSections G.X U) (LocalM (localChart G U C) q))
    (adaptedMIso G U C q) (adaptedTwistIso G U C s) a
  rw [adaptedTwistIso_one] at h
  exact h

end AdaptedPoles

end PartAPoles

section PartAE

open CategoryTheory.Limits

section LocalizationColimit

variable {P : Type} [CommRing P] (t : P)
  {V W : Type} [AddCommGroup V] [Module P V]
  [AddCommGroup W] [Module P W]

private def polePower (s : Nat) : Submonoid.powers t :=
  Subtype.mk (t ^ s) ((Submonoid.powers t).pow_mem (Submonoid.mem_powers t) s)

private def poleModuleSequence (V : Type) [AddCommGroup V] [Module P V] :
    Functor Nat (ModuleCat P) where
  obj _ := ModuleCat.of P V
  map {i j} _ := ModuleCat.ofHom
    (HSMul.hSMul (t ^ (j - i)) (LinearMap.id : LinearMap (RingHom.id P) V V))
  map_id i := by
    ext x
    change V at x
    change HSMul.hSMul (t ^ (i - i)) x = x
    simp only [Nat.sub_self, pow_zero, one_smul]
  map_comp {i j k} f g := by
    ext x
    change V at x
    change HSMul.hSMul (t ^ (k - i)) x =
      HSMul.hSMul (t ^ (k - j)) (HSMul.hSMul (t ^ (j - i)) x)
    rw [<- mul_smul, <- pow_add]
    have hij : i <= j := leOfHom f
    have hjk : j <= k := leOfHom g
    rw [show k - j + (j - i) = k - i by omega]

private theorem poleModuleSequence_succ (s : Nat) :
    (poleModuleSequence t V).map (homOfLE (Nat.le_add_right s 1)) =
      ModuleCat.ofHom (HSMul.hSMul t (LinearMap.id : LinearMap (RingHom.id P) V V)) := by
  ext x
  change HSMul.hSMul (t ^ (s + 1 - s)) x = HSMul.hSMul t x
  simp only [Nat.add_sub_cancel_left, pow_one]

variable (f : LinearMap (RingHom.id P) V W) [IsLocalizedModule (Submonoid.powers t) f]

private def poleFraction (s : Nat) : LinearMap (RingHom.id P) V W where
  toFun x := IsLocalizedModule.mk' f x (polePower t s)
  map_add' x y := IsLocalizedModule.mk'_add f x y (polePower t s)
  map_smul' a x := IsLocalizedModule.mk'_smul f a x (polePower t s)

private theorem poleFraction_denom (s : Nat) (x : V) :
    HSMul.hSMul (t ^ s) (poleFraction t f s x) = f x :=
  IsLocalizedModule.mk'_cancel' f x (polePower t s)

private theorem poleFraction_succ (s : Nat) (x : V) :
    poleFraction t f (s + 1) (HSMul.hSMul t x) = poleFraction t f s x := by
  apply IsLocalizedModule.mk'_eq_iff.mpr
  change f (HSMul.hSMul t x) = HSMul.hSMul (t ^ (s + 1)) (poleFraction t f s x)
  rw [map_smul, pow_succ', mul_smul, poleFraction_denom]

private def poleModuleCocone : Cocone (poleModuleSequence t V) :=
  Cocone.mk (ModuleCat.of P W)
    { app := fun s => ModuleCat.ofHom (poleFraction t f s)
      naturality := by
        intro i j a
        ext x
        change V at x
        change poleFraction t f j (HSMul.hSMul (t ^ (j - i)) x) = poleFraction t f i x
        apply IsLocalizedModule.mk'_eq_iff.mpr
        change f (HSMul.hSMul (t ^ (j - i)) x) =
          HSMul.hSMul (t ^ j) (poleFraction t f i x)
        have hij : i <= j := leOfHom a
        calc
          f (HSMul.hSMul (t ^ (j - i)) x) = HSMul.hSMul (t ^ (j - i)) (f x) :=
            f.map_smul _ _
          _ = HSMul.hSMul (t ^ (j - i))
                (HSMul.hSMul (t ^ i) (poleFraction t f i x)) := by
            rw [poleFraction_denom]
          _ = HSMul.hSMul (t ^ j) (poleFraction t f i x) := by
            rw [<- mul_smul, <- pow_add, Nat.sub_add_cancel hij] }

private theorem poleFraction_surjective (x : W) :
    exists s : Nat, exists a : V, x = poleFraction t f s a := by
  have hh := IsLocalizedModule.surj (Submonoid.powers t) f x
  let a := hh.choose.1
  let d := hh.choose.2
  have hpair : HSMul.hSMul d x = f a := hh.choose_spec
  have hp := (Submonoid.mem_powers_iff d.val t).mp d.property
  let s := hp.choose
  have hs : t ^ s = d.val := hp.choose_spec
  refine Exists.intro s (Exists.intro a ?_)
  symm
  apply IsLocalizedModule.mk'_eq_iff.mpr
  change f a = HSMul.hSMul (t ^ s) x
  rw [hs]
  exact hpair.symm

private theorem poleFraction_eventually_equal (s : Nat) (x y : V)
    (h : poleFraction t f s x = poleFraction t f s y) :
    exists k : Nat, exists a : Quiver.Hom s k,
      (poleModuleSequence t V).map a x = (poleModuleSequence t V).map a y := by
  have hf : f x = f y := by
    rw [<- poleFraction_denom t f s x, <- poleFraction_denom t f s y, h]
  have hh := (IsLocalizedModule.eq_iff_exists (Submonoid.powers t) f).mp hf
  let d := hh.choose
  have hd : HSMul.hSMul d x = HSMul.hSMul d y := hh.choose_spec
  have hp := (Submonoid.mem_powers_iff d.val t).mp d.property
  let k := hp.choose
  have hk : t ^ k = d.val := hp.choose_spec
  refine Exists.intro (s + k) (Exists.intro (homOfLE (Nat.le_add_right s k)) ?_)
  change HSMul.hSMul (t ^ (s + k - s)) x = HSMul.hSMul (t ^ (s + k - s)) y
  simpa only [Nat.add_sub_cancel_left, hk, Submonoid.smul_def] using hd

private def poleModuleCoconeIsColimit : IsColimit (poleModuleCocone t f) := by
  apply isColimitOfReflects (forget (ModuleCat P))
  apply Types.FilteredColimit.isColimitOf'
  next =>
    intro x
    exact poleFraction_surjective t f x
  next =>
    intro s a b h
    exact poleFraction_eventually_equal t f s a b h

end LocalizationColimit

private theorem tildeHom_ext_top {A : CommRingCat} (V : ModuleCat.{0} A)
    (F : (Spec A).Modules) (f g : Quiver.Hom (tilde V) F)
    (h : forall x : V,
      f.val.app (op Top.top) (tilde.toOpen V Top.top x) =
        g.val.app (op Top.top) (tilde.toOpen V Top.top x)) : f = g := by
  apply ((tilde.adjunction (R := A)).homEquiv V F).injective
  ext x
  exact h x

private theorem affineSectionFunction_square {X : Scheme} (U : X.affineOpens)
    {F F' : X.Modules} (V V' : ModuleCat.{0} (AffineSections X U))
    (e : Iso (F.restrict U.property.fromSpec) (tilde V))
    (e' : Iso (F'.restrict U.property.fromSpec) (tilde V'))
    (f : Quiver.Hom F F') (l : Quiver.Hom V V')
    (h : forall x : V,
      f.app U.val (affineSectionFunction U F V e x) =
        affineSectionFunction U F' V' e' (l x)) :
    CategoryStruct.comp e.hom (tilde.map l) =
      CategoryStruct.comp ((Scheme.Modules.restrictFunctor U.property.fromSpec).map f) e'.hom := by
  have he : CategoryStruct.comp e.inv
      ((Scheme.Modules.restrictFunctor U.property.fromSpec).map f) =
      CategoryStruct.comp (tilde.map l) e'.inv := by
    apply tildeHom_ext_top V (F'.restrict U.property.fromSpec)
    intro x
    apply (ConcreteCategory.bijective_of_isIso
      (F'.presheaf.map (eqToHom (affineFromSpec_image U).symm).op)).1
    have hx := h x
    have ht := ConcreteCategory.congr_hom (tilde.toOpen_map_app l Top.top) x
    change (tilde.map l).val.app (op Top.top)
        (tilde.toOpen (R := AffineSections X U) V Top.top x) =
      tilde.toOpen (R := AffineSections X U) V' Top.top (l x) at ht
    change f.val.app (op U.val)
        (F.val.map (eqToHom (affineFromSpec_image U).symm).op
          (e.inv.val.app (op Top.top)
            (tilde.toOpen (R := AffineSections X U) V Top.top x))) =
      F'.val.map (eqToHom (affineFromSpec_image U).symm).op
        (e'.inv.val.app (op Top.top)
          (tilde.toOpen (R := AffineSections X U) V' Top.top (l x))) at hx
    rw [PresheafOfModules.naturality_apply] at hx
    change F'.presheaf.map (eqToHom (affineFromSpec_image U).symm).op
        (((Scheme.Modules.restrictFunctor U.property.fromSpec).map f).val.app
          (op Top.top) (e.inv.val.app (op Top.top) _)) =
      F'.presheaf.map (eqToHom (affineFromSpec_image U).symm).op
        (e'.inv.val.app (op Top.top) ((tilde.map l).val.app (op Top.top) _))
    rw [ht]
    exact hx
  calc
    CategoryStruct.comp e.hom (tilde.map l) =
        CategoryStruct.comp (CategoryStruct.comp e.hom
          (CategoryStruct.comp (tilde.map l) e'.inv)) e'.hom := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = CategoryStruct.comp (CategoryStruct.comp e.hom
          (CategoryStruct.comp e.inv
            ((Scheme.Modules.restrictFunctor U.property.fromSpec).map f))) e'.hom := by
      rw [<- he]
    _ = CategoryStruct.comp
          ((Scheme.Modules.restrictFunctor U.property.fromSpec).map f) e'.hom := by
      simp only [<- Category.assoc, Iso.hom_inv_id, Category.id_comp]

private theorem adaptedTwistFrame_succ
    {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
    (U : G.X.affineOpens) (C : AdaptedChartOn G U) (s : Nat) :
    (cartierTwistSucc (pairTwistData G) s).val.app (op U.val)
        (adaptedTwistFrame G U C s) =
      HSMul.hSMul C.t (adaptedTwistFrame G U C (s + 1)) := by
  let e0 := cartierTwist_affine (pairTwistData G) U C.t
    C.transverseIdeal C.transverseRegular s
  let e1 := cartierTwist_affine (pairTwistData G) U C.t
    C.transverseIdeal C.transverseRegular (s + 1)
  let W := op (Over.mk (CategoryStruct.id U.val))
  have hi (z : (cartierTwist (pairTwistData G) (s + 1)).val.obj (op U.val)) :
      e1.inv.val.app W (e1.hom.val.app W z) = z := by
    exact congrArg (fun a => a.val.app W z) e1.hom_inv_id
  have hinj : Function.Injective (e1.hom.val.app W) :=
    Function.LeftInverse.injective hi
  have h0 : e0.hom.val.app W (adaptedTwistFrame G U C s) = 1 := by
    exact congrArg (fun a => a.val.app W (1 : AffineSections G.X U)) e0.inv_hom_id
  have h1 : e1.hom.val.app W (adaptedTwistFrame G U C (s + 1)) = 1 := by
    exact congrArg (fun a => a.val.app W (1 : AffineSections G.X U)) e1.inv_hom_id
  apply hinj
  have hs := cartierTwistSucc_affine (pairTwistData G) U C.t
    C.transverseIdeal C.transverseRegular s (adaptedTwistFrame G U C s)
  -- Identify both unit-sheaf values with functions before using multiplication.
  change (show AffineSections G.X U from e1.hom.val.app W
      ((cartierTwistSucc (pairTwistData G) s).val.app (op U.val)
        (adaptedTwistFrame G U C s))) =
    C.t * (show AffineSections G.X U from e0.hom.val.app W
      (adaptedTwistFrame G U C s)) at hs
  have hl : (show AffineSections G.X U from e1.hom.val.app W
      ((cartierTwistSucc (pairTwistData G) s).val.app (op U.val)
        (adaptedTwistFrame G U C s))) = C.t := by
    exact hs.trans ((congrArg (fun z : AffineSections G.X U => C.t * z) h0).trans
      (mul_one C.t))
  have hr : (show AffineSections G.X U from e1.hom.val.app W
      (HSMul.hSMul C.t (adaptedTwistFrame G U C (s + 1)))) = C.t := by
    have hm := (e1.hom.val.app W).hom.map_smul C.t
      (adaptedTwistFrame G U C (s + 1))
    change (show AffineSections G.X U from e1.hom.val.app W
      (HSMul.hSMul C.t (adaptedTwistFrame G U C (s + 1)))) =
        C.t * (show AffineSections G.X U from e1.hom.val.app W
          (adaptedTwistFrame G U C (s + 1))) at hm
    exact hm.trans ((congrArg (fun z : AffineSections G.X U => C.t * z) h1).trans
      (mul_one C.t))
  exact hl.trans hr.symm

private theorem chartPoleMap_succ
    {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
    (U : G.X.affineOpens) (C : AdaptedChartOn G U) (q s : Nat)
    (x : LocalM (localChart G U C) q) :
    (poleTransition G q s).app U.val (chartPoleMap G U C q s x) =
      chartPoleMap G U C q (s + 1) (HSMul.hSMul C.t x) := by
  rw [chartPoleMap_generator, chartPoleMap_generator]
  change (sheafTensorMap (CategoryStruct.id (M G q))
      (cartierTwistSucc (pairTwistData G) s)).val.app (op U.val) _ = _
  rw [sheafTensorMap_section, adaptedTwistFrame_succ]
  have hm := chartMMap_smul G U C q C.t x
  change chartMMap G U C q (HSMul.hSMul C.t x) =
    HSMul.hSMul C.t (show (M G q).val.obj (op U.val) from chartMMap G U C q x) at hm
  rw [hm]
  change sheafTensorSection (M G q) (cartierTwist (pairTwistData G) (s + 1))
      (op U.val) (chartMMap G U C q x)
      (HSMul.hSMul C.t (adaptedTwistFrame G U C (s + 1))) = _
  unfold sheafTensorSection
  rw [map_smul, map_smul, LinearMap.smul_apply]

section AdaptedPoleColimit

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
  (U : G.X.affineOpens) (C : AdaptedChartOn G U)

private theorem adaptedPoleIso_succ (q s : Nat) :
    CategoryStruct.comp (adaptedPoleIso G U C q s).hom
      (tilde.map (ModuleCat.ofHom
        (HSMul.hSMul C.t (LinearMap.id : LinearMap (RingHom.id (AffineSections G.X U))
          (LocalM (localChart G U C) q) (LocalM (localChart G U C) q))))) =
      CategoryStruct.comp
        ((Scheme.Modules.restrictFunctor U.property.fromSpec).map (poleTransition G q s))
        (adaptedPoleIso G U C q (s + 1)).hom := by
  apply affineSectionFunction_square U
    (ModuleCat.of (AffineSections G.X U) (LocalM (localChart G U C) q))
    (ModuleCat.of (AffineSections G.X U) (LocalM (localChart G U C) q))
  intro x
  exact chartPoleMap_succ G U C q s x

private def adaptedPoleDiagramIso (q : Nat) :
    Iso
      (Functor.comp (poleDiagram G q) (Scheme.Modules.restrictFunctor U.property.fromSpec))
      (Functor.comp (poleModuleSequence C.t (LocalM (localChart G U C) q))
        (tilde.functor (CommRingCat.of (AffineSections G.X U)))) := by
  let a := NatTrans.ofSequence
    (F := Functor.comp (poleDiagram G q)
      (Scheme.Modules.restrictFunctor U.property.fromSpec))
    (G := Functor.comp (poleModuleSequence C.t (LocalM (localChart G U C) q))
      (tilde.functor (CommRingCat.of (AffineSections G.X U))))
    (fun s => (adaptedPoleIso G U C q s).hom)
    (by
      intro s
      simpa only [Functor.comp_map, poleDiagram,
        Functor.ofSequence_map_homOfLE_succ, poleModuleSequence_succ,
        tilde.functor_map] using (adaptedPoleIso_succ G U C q s).symm)
  letI (s : Nat) : IsIso (a.app s) := by
    change IsIso (adaptedPoleIso G U C q s).hom
    infer_instance
  letI : IsIso a := NatIso.isIso_of_isIso_app a
  exact asIso a

/-- Use the chart's existing function action; no action is added to `SecR`. -/
private instance adaptedLocalEModule (q : Nat) :
    Module (AffineSections G.X U) (LocalE (localChart G U C) q) := by
  exact inferInstanceAs
    (Module (localChart G U C).P (LocalE (localChart G U C) q))

private instance adaptedLocalETower (q : Nat) :
    letI : Algebra R (AffineSections G.X U) :=
      (baseOn (baseScalarMap G.toBase) U).toAlgebra
    IsScalarTower R (AffineSections G.X U) (LocalE (localChart G U C) q) := by
  exact inferInstanceAs
    (IsScalarTower R (localChart G U C).P (LocalE (localChart G U C) q))

private instance localReg_isLocalized (q : Nat) :
    IsLocalizedModule (Submonoid.powers C.t)
      (Projective.CommonResidue.reg R (localChart G U C).P
        (Localization.Away (localChart G U C).t) (localChart G U C).y q) :=
  Projective.CommonResidue.reg_isLocalizedModule R (localChart G U C).P
    (Localization.Away (localChart G U C).t) (localChart G U C).y
    (localChart G U C).t q

private theorem adaptedPoleFraction_eq_divide (q s : Nat)
    (x : LocalM (localChart G U C) q) :
    poleFraction C.t
        (Projective.CommonResidue.reg R (localChart G U C).P
          (Localization.Away (localChart G U C).t) (localChart G U C).y q) s x =
      Projective.CommonResidue.divide R (localChart G U C).P
        (Localization.Away (localChart G U C).t) (localChart G U C).y
        (localChart G U C).t q s x := by
  apply IsLocalizedModule.mk'_eq_iff.mpr
  exact (Projective.CommonResidue.divide_denom R (localChart G U C).P
    (Localization.Away (localChart G U C).t) (localChart G U C).y
    (localChart G U C).t q s x).symm

private def adaptedECocone (q : Nat) :
    Limits.Cocone (Functor.comp (poleDiagram G q)
      (Scheme.Modules.restrictFunctor U.property.fromSpec)) :=
  (Limits.Cocone.precompose (adaptedPoleDiagramIso G U C q).hom).obj
    ((tilde.functor (CommRingCat.of (AffineSections G.X U))).mapCocone
      (poleModuleCocone C.t
        (Projective.CommonResidue.reg R (localChart G U C).P
          (Localization.Away (localChart G U C).t) (localChart G U C).y q)))

private def adaptedECoconeIsColimit (q : Nat) :
    Limits.IsColimit (adaptedECocone G U C q) :=
  (Limits.IsColimit.precomposeHomEquiv (adaptedPoleDiagramIso G U C q) _).symm
    (Limits.isColimitOfPreserves
      (tilde.functor (CommRingCat.of (AffineSections G.X U)))
      (poleModuleCoconeIsColimit C.t
        (Projective.CommonResidue.reg R (localChart G U C).P
          (Localization.Away (localChart G U C).t) (localChart G U C).y q)))

private def adaptedEIso (q : Nat) :
    Iso ((E G q).restrict U.property.fromSpec)
      (tilde (R := CommRingCat.of (AffineSections G.X U))
        (ModuleCat.of (AffineSections G.X U) (LocalE (localChart G U C) q))) :=
  (Limits.isColimitOfPreserves (Scheme.Modules.restrictFunctor U.property.fromSpec)
      (Limits.colimit.isColimit (poleDiagram G q))).coconePointUniqueUpToIso
    (adaptedECoconeIsColimit G U C q)

private theorem adaptedEIso_stage (q s : Nat) :
    CategoryStruct.comp (adaptedPoleIso G U C q s).hom
      (tilde.map (ModuleCat.ofHom
        (Projective.CommonResidue.divide R (localChart G U C).P
          (Localization.Away (localChart G U C).t) (localChart G U C).y
          (localChart G U C).t q s))) =
      CategoryStruct.comp
        ((Scheme.Modules.restrictFunctor U.property.fromSpec).map (poleToESheaf G q s))
        (adaptedEIso G U C q).hom := by
  have h := Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
    (Limits.isColimitOfPreserves (Scheme.Modules.restrictFunctor U.property.fromSpec)
      (Limits.colimit.isColimit (poleDiagram G q)))
    (adaptedECoconeIsColimit G U C q) s
  have hd : poleFraction C.t
      (Projective.CommonResidue.reg R (localChart G U C).P
        (Localization.Away (localChart G U C).t) (localChart G U C).y q) s =
      Projective.CommonResidue.divide R (localChart G U C).P
        (Localization.Away (localChart G U C).t) (localChart G U C).y
        (localChart G U C).t q s := by
    apply LinearMap.ext
    intro x
    exact adaptedPoleFraction_eq_divide G U C q s x
  change CategoryStruct.comp
      ((Scheme.Modules.restrictFunctor U.property.fromSpec).map (poleToESheaf G q s))
      (adaptedEIso G U C q).hom =
    CategoryStruct.comp (adaptedPoleIso G U C q s).hom
      (tilde.map (ModuleCat.ofHom (poleFraction C.t
        (Projective.CommonResidue.reg R (localChart G U C).P
          (Localization.Away (localChart G U C).t) (localChart G U C).y q) s))) at h
  rw [hd] at h
  exact h.symm

/-- The actual affine sections of the pole colimit, obtained after both left adjoints. -/
def chartEMap (q : Nat) : LinearMap (RingHom.id R)
    (LocalE (localChart G U C) q) (ES G U.val q) :=
  affineSectionMap G.toBase U (E G q)
    (ModuleCat.of (AffineSections G.X U) (LocalE (localChart G U C) q))
    (adaptedEIso G U C q)

theorem chartEMap_bijective (q : Nat) : Function.Bijective (chartEMap G U C q) :=
  affineSectionMap_bijective G.toBase U (E G q)
    (ModuleCat.of (AffineSections G.X U) (LocalE (localChart G U C) q))
    (adaptedEIso G U C q)

theorem chartEMap_smul (q : Nat) (a : AffineSections G.X U)
    (x : LocalE (localChart G U C) q) :
    chartEMap G U C q (SMul.smul a x) =
      functionSMul G (E G q) U a (chartEMap G U C q x) := by
  exact affineSectionMap_smul G.toBase U (E G q)
    (ModuleCat.of (AffineSections G.X U) (LocalE (localChart G U C) q))
    (adaptedEIso G U C q) a x

theorem chart_poleToE (q s : Nat) (x : LocalM (localChart G U C) q) :
    poleToE G U.val q s (chartPoleMap G U C q s x) =
      chartEMap G U C q
        (Projective.CommonResidue.divide R (localChart G U C).P
          (Localization.Away (localChart G U C).t) (localChart G U C).y
          (localChart G U C).t q s x) := by
  rw [poleToE_apply]
  exact affineSectionMap_natural G.toBase U
    (ModuleCat.of (AffineSections G.X U) (LocalM (localChart G U C) q))
    (ModuleCat.of (AffineSections G.X U) (LocalE (localChart G U C) q))
    (adaptedPoleIso G U C q s) (adaptedEIso G U C q)
    (poleToESheaf G q s)
    (ModuleCat.ofHom (Projective.CommonResidue.divide R (localChart G U C).P
      (Localization.Away (localChart G U C).t) (localChart G U C).y
      (localChart G U C).t q s))
    (adaptedEIso_stage G U C q s) x

end AdaptedPoleColimit

end PartAE

section PartAAugmentedAlgebra

open KaehlerDifferential

private def principalIdealMultiplication {P : Type} [CommRing P]
    (t : P) (ht : Function.Injective (fun a : P => t * a))
    (J : Ideal P) (hJ : J = Ideal.span {t}) :
    LinearEquiv (RingHom.id P) P J := by
  classical
  let m : LinearMap (RingHom.id P) P J :=
    { toFun := fun a => Subtype.mk (t * a) (by
        rw [hJ]
        exact Ideal.mem_span_singleton.mpr (Exists.intro a rfl))
      map_add' := by intro a b; apply Subtype.ext; exact mul_add _ _ _
      map_smul' := by intro a b; apply Subtype.ext; change t * (a * b) = a * (t * b); ring }
  refine LinearEquiv.ofBijective m (And.intro ?_ ?_)
  next =>
    intro a b h
    exact ht (congrArg Subtype.val h)
  next =>
    intro x
    have hx : Membership.mem (Ideal.span {t}) x.val := by rw [<- hJ]; exact x.property
    choose a ha using Ideal.mem_span_singleton.mp hx
    exact Exists.intro a (Subtype.ext ha.symm)

private def principalCotangentFunctional {P : Type} [CommRing P]
    (t : P) (ht : Function.Injective (fun a : P => t * a))
    (J : Ideal P) (hJ : J = Ideal.span {t}) :
    LinearMap (RingHom.id P) J.Cotangent (HasQuotient.Quotient P (Ideal.span {t})) := by
  let f := (Ideal.span {t}).mkQ.comp (principalIdealMultiplication t ht J hJ).symm.toLinearMap
  refine (HSMul.hSMul J (Top.top : Submodule P J)).liftQ f ?_
  intro x hx
  refine Submodule.smul_induction_on (p := fun z => Membership.mem (LinearMap.ker f) z) hx ?_ ?_
  next =>
    intro a ha b _
    rw [LinearMap.mem_ker, map_smul]
    change HSMul.hSMul a (f b) = 0
    have ha' : Membership.mem (Ideal.span {t}) a := by rw [<- hJ]; exact ha
    have haz : Ideal.Quotient.mk (Ideal.span {t}) a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ha'
    change (Ideal.Quotient.mk (Ideal.span {t}) a) * f b = 0
    rw [haz, zero_mul]
  next =>
    intro a b ha hb
    exact (LinearMap.ker f).add_mem ha hb

private theorem principalCotangentFunctional_generator {P : Type} [CommRing P]
    (t : P) (ht : Function.Injective (fun a : P => t * a))
    (J : Ideal P) (hJ : J = Ideal.span {t})
    (htJ : Membership.mem J t) :
    principalCotangentFunctional t ht J hJ (J.toCotangent (Subtype.mk t htJ)) = 1 := by
  have he : (principalIdealMultiplication t ht J hJ).symm (Subtype.mk t htJ) = 1 := by
    apply (principalIdealMultiplication t ht J hJ).injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    exact (mul_one t).symm
  change (Ideal.span {t}).mkQ
    ((principalIdealMultiplication t ht J hJ).symm (Subtype.mk t htJ)) = 1
  rw [he]
  rfl

private theorem exists_normal_functional
    (S P : Type) [CommRing S] [CommRing P] [Algebra S P]
    [Algebra.FormallySmooth S P] (t : P)
    (ht : Function.Injective (fun a : P => t * a))
    [Algebra.FormallySmooth S (HasQuotient.Quotient P (Ideal.span {t}))] :
    exists (f : LinearMap (RingHom.id P) (KaehlerDifferential S P) P) (c : P),
      f (D S P t) = 1 + t * c := by
  let B := HasQuotient.Quotient P (Ideal.span {t})
  let J := RingHom.ker (algebraMap P B)
  have hJ : J = Ideal.span {t} := Ideal.mk_ker
  have htJ : Membership.mem J t := by
    rw [hJ]
    exact Ideal.subset_span (Set.mem_singleton t)
  choose ell hell using
    (Algebra.FormallySmooth.iff_split_injection
      (R := S) (P := P) (A := B) Ideal.Quotient.mk_surjective).mp
        (inferInstance : Algebra.FormallySmooth S B)
  let cot := principalCotangentFunctional t ht J hJ
  let lam : LinearMap (RingHom.id P) (KaehlerDifferential S P) B :=
    cot.comp (ell.comp (TensorProduct.mk P B (KaehlerDifferential S P) 1))
  have hlam : lam (D S P t) = 1 := by
    have h := LinearMap.congr_fun hell (J.toCotangent (Subtype.mk t htJ))
    change ell (kerCotangentToTensor S P B (J.toCotangent (Subtype.mk t htJ))) = _ at h
    rw [kerCotangentToTensor_toCotangent] at h
    change cot (ell (TensorProduct.tmul P (1 : B) (D S P t))) = 1
    rw [h]
    exact principalCotangentFunctional_generator t ht J hJ htJ
  choose f hf using Module.projective_lifting_property
    (Ideal.span {t}).mkQ lam (Ideal.span {t}).mkQ_surjective
  have hft : (Ideal.span {t}).mkQ (f (D S P t)) = 1 :=
    (LinearMap.congr_fun hf (D S P t)).trans hlam
  have hmem : Membership.mem (Ideal.span {t}) (f (D S P t) - 1) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (Ideal.span {t}).mkQ (f (D S P t) - 1) = 0
    change Ideal.Quotient.mk (Ideal.span {t}) (f (D S P t) - 1) = 0
    rw [map_sub, show Ideal.Quotient.mk (Ideal.span {t}) (f (D S P t)) = 1 from hft,
      map_one, sub_self]
  choose c hc using Ideal.mem_span_singleton.mp hmem
  exact Exists.intro f (Exists.intro c (by
    calc
      f (D S P t) = (f (D S P t) - 1) + 1 := by abel
      _ = 1 + t * c := by rw [hc]; ring))

private theorem logCotangent_adjoin_projective_of_functional
    (R P : Type) [CommRing R] [CommRing P] [Algebra R P]
    {I : Type} (y : I -> P) (t : P)
    [Module.Projective P (LogCotangent R P y)]
    (lam : LinearMap (RingHom.id P) (LogCotangent R P y) P)
    (c : P) (hlam : lam (LogCotangent.d R P y t) = 1 + t * c) :
    Module.Projective P (LogCotangent R P (LogResidueOne.boundary P y t)) := by
  let O := LogCotangent R P y
  let Oplus := LogCotangent R P (LogResidueOne.boundary P y t)
  let dt : O := LogCotangent.d R P y t
  let e : Oplus := LogCotangent.dlog R P (LogResidueOne.boundary P y t) none
  let inc : LinearMap (RingHom.id P) O Oplus := LogResidueOne.inclusion R P y t
  let psi : LinearMap (RingHom.id P) (Prod O P) Oplus :=
    inc.coprod (LinearMap.smulRight (LinearMap.id : LinearMap (RingHom.id P) P P) e)
  let v : Prod O P := (-dt, t)
  let F : LinearMap (RingHom.id P) (Prod O P) P :=
    (-lam).coprod (HSMul.hSMul (-c) (LinearMap.id : LinearMap (RingHom.id P) P P))
  have hF : F v = 1 := by
    change -lam (-dt) + -c * t = 1
    rw [map_neg]
    change - -lam (LogCotangent.d R P y t) + -c * t = 1
    rw [hlam]
    ring
  have hpsi : psi v = 0 := by
    change inc (-dt) + HSMul.hSMul t e = 0
    rw [map_neg]
    change -(inc (LogCotangent.d R P y t)) +
      HSMul.hSMul t (LogCotangent.dlog R P (LogResidueOne.boundary P y t) none) = 0
    rw [LogResidueOne.inclusion_d]
    have hrel := LogCotangent.relation R P (LogResidueOne.boundary P y t) none
    change HSMul.hSMul t (LogCotangent.dlog R P (LogResidueOne.boundary P y t) none) =
      LogCotangent.d R P (LogResidueOne.boundary P y t) t at hrel
    rw [hrel, neg_add_cancel]
  let proj : LinearMap (RingHom.id P) (Prod O P) (Prod O P) :=
    LinearMap.id - LinearMap.smulRight F v
  have hpv : proj v = 0 := by
    change v - HSMul.hSMul (F v) v = 0
    rw [hF, one_smul, sub_self]
  have hproj (z : Prod O P) : psi (proj z) = psi z := by
    change psi (z - HSMul.hSMul (F z) v) = psi z
    rw [map_sub, map_smul, hpsi, smul_zero, sub_zero]
  let k : LinearMap (RingHom.id P) O (Prod O P) :=
    proj.comp (LinearMap.inl P O P)
  let j : LinearMap (RingHom.id P) (KaehlerDifferential R P) (Prod O P) :=
    k.comp (LogCotangent.ofKaehler R P y)
  let logs : Option I -> Prod O P := fun i =>
    i.elim (proj (0, 1)) (fun a => k (LogCotangent.dlog R P y a))
  have hlogs (i : Option I) :
      HSMul.hSMul (LogResidueOne.boundary P y t i) (logs i) =
        j (D R P (LogResidueOne.boundary P y t i)) := by
    cases i with
    | none =>
      change HSMul.hSMul t (proj (0, 1)) = proj (dt, 0)
      have hz : proj ((dt, 0) - HSMul.hSMul t ((0, 1) : Prod O P)) = 0 := by
        have hv : (dt, 0) - HSMul.hSMul t ((0, 1) : Prod O P) = -v := by
          apply Prod.ext
          next =>
            change dt - HSMul.hSMul t (0 : O) = - -dt
            rw [smul_zero, sub_zero, neg_neg]
          next =>
            change (0 : P) - t * 1 = -t
            ring
        rw [hv, map_neg, hpv, neg_zero]
      rw [map_sub, map_smul, sub_eq_zero] at hz
      exact hz.symm
    | some a =>
      change HSMul.hSMul (y a) (k (LogCotangent.dlog R P y a)) =
        k (LogCotangent.d R P y (y a))
      rw [<- map_smul, LogCotangent.relation]
  let sectionMap : LinearMap (RingHom.id P) Oplus (Prod O P) :=
    LogCotangent.liftLinear j logs hlogs
  apply Module.Projective.of_split sectionMap psi
  apply LogCotangent.linearMap_ext_d
  next =>
    intro a
    change psi (sectionMap (LogCotangent.d R P (LogResidueOne.boundary P y t) a)) =
      LogCotangent.d R P (LogResidueOne.boundary P y t) a
    rw [LogCotangent.d_apply, LogCotangent.liftLinear_ofKaehler]
    change psi (proj (LogCotangent.d R P y a, 0)) = _
    rw [hproj]
    change inc (LogCotangent.d R P y a) + HSMul.hSMul (0 : P) e = _
    rw [zero_smul, add_zero, LogResidueOne.inclusion_d]
    rfl
  next =>
    intro i
    change psi (sectionMap (LogCotangent.dlog R P (LogResidueOne.boundary P y t) i)) = _
    rw [LogCotangent.liftLinear_dlog]
    cases i with
    | none =>
      change psi (proj (0, 1)) = e
      rw [hproj]
      change inc 0 + HSMul.hSMul (1 : P) e = e
      rw [map_zero, one_smul, zero_add]
    | some a =>
      change psi (proj (LogCotangent.dlog R P y a, 0)) = _
      rw [hproj]
      change inc (LogCotangent.dlog R P y a) + HSMul.hSMul (0 : P) e = _
      rw [zero_smul, add_zero, LogResidueOne.inclusion_dlog]
      rfl

private theorem logCotangent_adjoin_projective
    (R P : Type) [CommRing R] [CommRing P] [Algebra R P]
    {I : Type} [Algebra (MvPolynomial I R) P]
    [IsScalarTower R (MvPolynomial I R) P]
    [Algebra.FormallySmooth (MvPolynomial I R) P]
    (y : I -> P) (hy : forall i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
    (t : P) (ht : Function.Injective (fun a : P => t * a))
    [Algebra.FormallySmooth (MvPolynomial I R) (HasQuotient.Quotient P (Ideal.span {t}))] :
    Module.Projective P (LogCotangent R P (LogResidueOne.boundary P y t)) := by
  let S := MvPolynomial I R
  letI : Module.Projective P (LogCotangent R P y) := by
    have h : Module.Projective P
        (LogCotangent R P (fun i : I => algebraMap S P (MvPolynomial.X i))) :=
      logCotangent_projective_of_formallySmooth
    exact Module.Projective.of_equiv
      (LogCotangent.boundaryEquiv R P (fun i : I => algebraMap S P (MvPolynomial.X i))
        (funext hy))
  let nu : LinearMap (RingHom.id P) (LogCotangent R P y) (KaehlerDifferential S P) :=
    LogCotangent.liftLinear (KaehlerDifferential.map R S P P) (fun _ => 0) (by
      intro i
      rw [smul_zero, KaehlerDifferential.map_D, Algebra.algebraMap_self_apply]
      rw [<- hy i]
      exact ((D S P).map_algebraMap (MvPolynomial.X i)).symm)
  choose f c hc using exists_normal_functional S P t ht
  apply logCotangent_adjoin_projective_of_functional R P y t (f.comp nu) c
  change f (nu (LogCotangent.ofKaehler R P y (D R P t))) = _
  rw [LogCotangent.liftLinear_ofKaehler, KaehlerDifferential.map_D,
    Algebra.algebraMap_self_apply]
  exact hc

private theorem exteriorPower_projective
    (P V : Type) [CommRing P] [AddCommGroup V] [Module P V]
    [Module.Projective P V] (q : Nat) :
    Module.Projective P (ExteriorAlgebra.exteriorPower P q V) := by
  choose i hi using (Module.projective_def' (R := P) (P := V)).mp inferInstance
  apply Module.Projective.of_split (exteriorPower.map q i)
    (exteriorPower.map q (Finsupp.linearCombination P id))
  rw [<- exteriorPower.map_comp, hi, exteriorPower.map_id]

macro "lPureWedge" : term =>
  pure (Lean.mkIdent (Lean.Name.str `exteriorPower "\u03b9Multi"))
macro "lPureWedgeSpan" : term =>
  pure (Lean.mkIdent (Lean.Name.str `exteriorPower "\u03b9Multi_span"))
macro "lMapPureWedge" : term =>
  pure (Lean.mkIdent (Lean.Name.str `exteriorPower "map_apply_\u03b9Multi"))
macro "lAlternatingPureWedge" : term =>
  pure (Lean.mkIdent (Lean.Name.str `exteriorPower "alternatingMapLinearEquiv_apply_\u03b9Multi"))

private def exteriorLeft (P V : Type) [CommRing P] [AddCommGroup V] [Module P V]
    (q : Nat) : LinearMap (RingHom.id P) V
      (LinearMap (RingHom.id P) (ExteriorAlgebra.exteriorPower P q V)
        (ExteriorAlgebra.exteriorPower P (q + 1) V)) :=
  exteriorPower.alternatingMapLinearEquiv.toLinearMap.comp
    (lPureWedge P (q + 1)).curryLeft

private theorem exteriorLeft_pure
    (P V : Type) [CommRing P] [AddCommGroup V] [Module P V]
    (q : Nat) (a : V) (v : Fin q -> V) :
    exteriorLeft P V q a (lPureWedge P q v) =
      lPureWedge P (q + 1) (Fin.cons a v) := by
  simp only [exteriorLeft, LinearMap.comp_apply, LinearEquiv.coe_coe,
    lAlternatingPureWedge, AlternatingMap.curryLeft_apply_apply, Matrix.vecCons]

private theorem exteriorLeft_natural
    (P V W : Type) [CommRing P] [AddCommGroup V] [Module P V]
    [AddCommGroup W] [Module P W] (f : LinearMap (RingHom.id P) V W)
    (q : Nat) (a : V) (x : ExteriorAlgebra.exteriorPower P q V) :
    exteriorPower.map (q + 1) f (exteriorLeft P V q a x) =
      exteriorLeft P W q (f a) (exteriorPower.map q f x) := by
  have h : (exteriorPower.map (q + 1) f).comp (exteriorLeft P V q a) =
      (exteriorLeft P W q (f a)).comp (exteriorPower.map q f) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      exteriorLeft_pure, lMapPureWedge]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h x

private theorem exteriorLeft_square
    (P V : Type) [CommRing P] [AddCommGroup V] [Module P V]
    (q : Nat) (a : V) (x : ExteriorAlgebra.exteriorPower P q V) :
    exteriorLeft P V (q + 1) a (exteriorLeft P V q a x) = 0 := by
  have h : (exteriorLeft P V (q + 1) a).comp (exteriorLeft P V q a) = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, exteriorLeft_pure]
    exact (lPureWedge P (q + 1 + 1)).map_eq_zero_of_eq _
      (i := 0) (j := Fin.succ 0) rfl (Ne.symm (Fin.succ_ne_zero _))
  exact LinearMap.congr_fun h x

private theorem exteriorLeft_swap
    (P V : Type) [CommRing P] [AddCommGroup V] [Module P V]
    (q : Nat) (a b : V) (x : ExteriorAlgebra.exteriorPower P q V) :
    exteriorLeft P V (q + 1) a (exteriorLeft P V q b x) =
      -(exteriorLeft P V (q + 1) b (exteriorLeft P V q a x)) := by
  have h : (exteriorLeft P V (q + 1) a).comp (exteriorLeft P V q b) =
      -((exteriorLeft P V (q + 1) b).comp (exteriorLeft P V q a)) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearMap.neg_apply, exteriorLeft_pure]
    have hv : (Fin.cons b (Fin.cons a v)).comp
        (Equiv.swap (0 : Fin (q + 1 + 1)) (Fin.succ 0)) = Fin.cons a (Fin.cons b v) := by
      funext i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
      next => simp only [Function.comp_apply, Equiv.swap_apply_left, Fin.cons_succ, Fin.cons_zero]
      next => simp only [Function.comp_apply, Equiv.swap_apply_right, Fin.cons_zero, Fin.cons_succ]
      next =>
        have h0 : Ne k.succ.succ (0 : Fin (q + 1 + 1)) := Fin.succ_ne_zero _
        have h1 : Ne k.succ.succ (Fin.succ 0 : Fin (q + 1 + 1)) := by
          intro h
          exact Fin.succ_ne_zero k (Fin.succ_inj.mp h)
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h0 h1]
        rfl
    rw [<- hv]
    exact (lPureWedge P (q + 1 + 1)).map_swap _ (Ne.symm (Fin.succ_ne_zero _))
  exact LinearMap.congr_fun h x

private def exteriorGeneratedStage
    (P V W : Type) [CommRing P] [AddCommGroup V] [Module P V]
    [AddCommGroup W] [Module P W] (f : LinearMap (RingHom.id P) V W)
    (e : W) : (q : Nat) -> Submodule P (ExteriorAlgebra.exteriorPower P q W)
  | 0 => LinearMap.range (exteriorPower.map 0 f)
  | q + 1 => Max.max (LinearMap.range (exteriorPower.map (q + 1) f))
      (LinearMap.range ((exteriorLeft P W q e).comp (exteriorPower.map q f)))

private theorem exteriorGeneratedStage_top
    (P V W : Type) [CommRing P] [AddCommGroup V] [Module P V]
    [AddCommGroup W] [Module P W] (f : LinearMap (RingHom.id P) V W)
    (e : W) (h : forall w : W, exists (v : V) (a : P), f v + HSMul.hSMul a e = w)
    (q : Nat) : exteriorGeneratedStage P V W f e q = Top.top := by
  classical
  have hzero (x : ExteriorAlgebra.exteriorPower P 0 W) :
      Membership.mem (exteriorGeneratedStage P V W f e 0) x := by
    refine Exists.intro ((exteriorPower.zeroEquiv P V).symm
      ((exteriorPower.zeroEquiv P W) x)) ?_
    apply (exteriorPower.zeroEquiv P W).injective
    change (exteriorPower.zeroEquiv P W)
        (exteriorPower.map 0 f ((exteriorPower.zeroEquiv P V).symm _)) = _
    have hz := LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality (R := P) f)
      ((exteriorPower.zeroEquiv P V).symm ((exteriorPower.zeroEquiv P W) x))
    exact hz.trans ((exteriorPower.zeroEquiv P V).apply_symm_apply _)
  have hstep (m : Nat) (w : W) (x : ExteriorAlgebra.exteriorPower P m W)
      (hx : Membership.mem (exteriorGeneratedStage P V W f e m) x) :
      Membership.mem (exteriorGeneratedStage P V W f e (m + 1))
        (exteriorLeft P W m w x) := by
    choose v a ha using h w
    rw [<- ha, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
    cases m with
    | zero =>
      choose z hz using hx
      rw [<- hz]
      apply Submodule.add_mem _
      next =>
        apply Submodule.mem_sup_left
        exact Exists.intro (exteriorLeft P V 0 v z) (exteriorLeft_natural P V W f 0 v z)
      next =>
        apply Submodule.smul_mem _ a
        apply Submodule.mem_sup_right
        exact Exists.intro z rfl
    | succ m =>
      choose x1 hx1 x2 hx2 he using
        Submodule.mem_sup.mp hx
      choose z1 hz1 using hx1
      choose z2 hz2 using hx2
      rw [<- hz1, <- hz2] at he
      rw [<- he, map_add, map_add, smul_add]
      apply Submodule.add_mem _
      next =>
        apply Submodule.add_mem _
        next =>
          apply Submodule.mem_sup_left
          exact Exists.intro (exteriorLeft P V (m + 1) v z1)
            (exteriorLeft_natural P V W f (m + 1) v z1)
        next =>
          change Membership.mem _
            (exteriorLeft P W (m + 1) (f v)
              (exteriorLeft P W m e (exteriorPower.map m f z2)))
          rw [exteriorLeft_swap]
          apply Submodule.neg_mem _
          apply Submodule.mem_sup_right
          refine Exists.intro (exteriorLeft P V m v z2) ?_
          change exteriorLeft P W (m + 1) e
              (exteriorPower.map (m + 1) f (exteriorLeft P V m v z2)) = _
          rw [exteriorLeft_natural]
      next =>
        apply Submodule.add_mem _
        next =>
          apply Submodule.smul_mem _ a
          apply Submodule.mem_sup_right
          exact Exists.intro z1 rfl
        next =>
          change Membership.mem _
            (HSMul.hSMul a (exteriorLeft P W (m + 1) e
              (exteriorLeft P W m e (exteriorPower.map m f z2))))
          rw [exteriorLeft_square, smul_zero]
          exact Submodule.zero_mem _
  have hpure : forall m (v : Fin m -> W),
      Membership.mem (exteriorGeneratedStage P V W f e m) (lPureWedge P m v) := by
    intro m
    induction m with
    | zero => intro v; exact hzero _
    | succ m ih =>
      intro v
      have he : v = Fin.cons (v 0) (fun i => v i.succ) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      rw [he, <- exteriorLeft_pure]
      exact hstep m (v 0) _ (ih _)
  apply top_unique
  rw [<- lPureWedgeSpan P q W]
  apply Submodule.span_le.mpr
  intro x hx
  choose v hv using hx
  rw [<- hv]
  exact hpure q v

macro "lLogFormPure" : term =>
  pure (Lean.mkIdent (Lean.Name.str `Projective.CommonResidue "logFormMap_\u03b9Multi"))
macro "lLogBoundaryPure" : term =>
  pure (Lean.mkIdent (Lean.Name.str `Projective.CommonResidue "logFormsBoundaryEquiv_\u03b9Multi"))
macro "lLogWedgePure" : term =>
  pure (Lean.mkIdent (Lean.Name.str `Projective.CommonResidue "logWedgeLeft_\u03b9Multi"))

section AugmentedAlgebra
variable (R P A : Type) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type} (y : I -> P) (t : P) [IsLocalization.Away t A]

private def augmentedCotangentMap :
    LinearMap (RingHom.id P) (LogCotangent R P (LogResidueOne.boundary P y t))
      (LogCotangent R A (fun i => algebraMap P A (y i))) :=
  LogCotangent.lift
    (((LogCotangent.d R A (fun i => algebraMap P A (y i))).restrictScalars R).compAlgebraMap P)
    (fun i => i.elim
      (HSMul.hSMul (IsLocalization.Away.invSelf (S := A) t)
        (LogCotangent.d R A (fun i => algebraMap P A (y i)) (algebraMap P A t)))
      (LogCotangent.dlog R A (fun i => algebraMap P A (y i)))) (by
        intro i
        cases i with
        | none =>
          change HSMul.hSMul t
            (HSMul.hSMul (IsLocalization.Away.invSelf (S := A) t)
              (LogCotangent.d R A (fun i => algebraMap P A (y i)) (algebraMap P A t))) = _
          rw [<- algebraMap_smul A t, smul_smul, IsLocalization.Away.mul_invSelf, one_smul]
          rfl
        | some i =>
          change HSMul.hSMul (y i)
            (LogCotangent.dlog R A (fun i => algebraMap P A (y i)) i) = _
          calc
            _ = HSMul.hSMul (algebraMap P A (y i))
                (LogCotangent.dlog R A (fun i => algebraMap P A (y i)) i) :=
              (algebraMap_smul A (y i) _).symm
            _ = LogCotangent.d R A (fun i => algebraMap P A (y i))
                (algebraMap P A (y i)) :=
              LogCotangent.relation R A (fun i => algebraMap P A (y i)) i
            _ = _ := rfl)

private theorem augmentedCotangentMap_d (a : P) :
    augmentedCotangentMap R P A y t
      (LogCotangent.d R P (LogResidueOne.boundary P y t) a) =
        LogCotangent.d R A (fun i => algebraMap P A (y i)) (algebraMap P A a) := by
  exact LogCotangent.lift_d _ _ _ a

private theorem augmentedCotangentMap_some (i : I) :
    augmentedCotangentMap R P A y t
      (LogCotangent.dlog R P (LogResidueOne.boundary P y t) (some i)) =
        LogCotangent.dlog R A (fun i => algebraMap P A (y i)) i := by
  exact LogCotangent.lift_dlog _ _ _ (some i)

private theorem augmentedCotangentMap_none :
    augmentedCotangentMap R P A y t
      (LogCotangent.dlog R P (LogResidueOne.boundary P y t) none) =
        HSMul.hSMul (IsLocalization.Away.invSelf (S := A) t)
          (LogCotangent.d R A (fun i => algebraMap P A (y i)) (algebraMap P A t)) := by
  exact LogCotangent.lift_dlog _ _ _ none

private theorem augmentedCotangentMap_inclusion (w : LogCotangent R P y) :
    augmentedCotangentMap R P A y t (LogResidueOne.inclusion R P y t w) =
      LogCotangent.restrictionLinear R P y A w := by
  have h : (augmentedCotangentMap R P A y t).comp (LogResidueOne.inclusion R P y t) =
      LogCotangent.restrictionLinear R P y A := by
    apply LogCotangent.linearMap_ext_d
    next => intro a; simp only [LinearMap.comp_apply, LogResidueOne.inclusion_d,
      augmentedCotangentMap_d, LogCotangent.restrictionLinear_d]
    next => intro i; simp only [LinearMap.comp_apply, LogResidueOne.inclusion_dlog,
      augmentedCotangentMap_some, LogCotangent.restrictionLinear_dlog]
  exact LinearMap.congr_fun h w

private def augmentedFormsMap (q : Nat) :
    LinearMap (RingHom.id P) (LogForms R P (LogResidueOne.boundary P y t) q)
      (LogForms R A (fun i => algebraMap P A (y i)) q) :=
  exteriorPower.alternatingMapLinearEquiv
    ((logTargetWedge R P y A q).compLinearMap (augmentedCotangentMap R P A y t))

private theorem augmentedFormsMap_pure (q : Nat)
    (v : Fin q -> LogCotangent R P (LogResidueOne.boundary P y t)) :
    augmentedFormsMap R P A y t q (lPureWedge P q v) =
      lPureWedge A q (fun i => augmentedCotangentMap R P A y t (v i)) := by
  rw [augmentedFormsMap, lAlternatingPureWedge]
  rfl

private theorem augmentedFormsMap_reg (q : Nat) (w : LogForms R P y q) :
    augmentedFormsMap R P A y t q
      (exteriorPower.map q (LogResidueOne.inclusion R P y t) w) = reg R P A y q w := by
  have h : (augmentedFormsMap R P A y t q).comp
      (exteriorPower.map q (LogResidueOne.inclusion R P y t)) = reg R P A y q := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, lMapPureWedge,
      augmentedFormsMap_pure, Function.comp_apply, augmentedCotangentMap_inclusion, reg,
      lLogFormPure]
  exact LinearMap.congr_fun h w

private theorem augmentedFormsMap_left (q : Nat)
    (a : LogCotangent R P (LogResidueOne.boundary P y t))
    (w : LogForms R P (LogResidueOne.boundary P y t) q) :
    augmentedFormsMap R P A y t (q + 1)
      (logWedgeLeft R P (LogResidueOne.boundary P y t) q a w) =
        logWedgeLeft R A (fun i => algebraMap P A (y i)) q
          (augmentedCotangentMap R P A y t a) (augmentedFormsMap R P A y t q w) := by
  have h : (augmentedFormsMap R P A y t (q + 1)).comp
      (logWedgeLeft R P (LogResidueOne.boundary P y t) q a) =
      (((logWedgeLeft R A (fun i => algebraMap P A (y i)) q
        (augmentedCotangentMap R P A y t a)).restrictScalars P).comp
          (augmentedFormsMap R P A y t q)) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, lLogWedgePure, augmentedFormsMap_pure]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h w

private theorem reg_left (q : Nat) (a : LogCotangent R P y) (w : LogForms R P y q) :
    reg R P A y (q + 1) (logWedgeLeft R P y q a w) =
      logWedgeLeft R A (fun i => algebraMap P A (y i)) q
        (LogCotangent.restrictionLinear R P y A a) (reg R P A y q w) := by
  have h : (reg R P A y (q + 1)).comp (logWedgeLeft R P y q a) =
      ((logWedgeLeft R A (fun i => algebraMap P A (y i)) q
        (LogCotangent.restrictionLinear R P y A a)).restrictScalars P).comp
          (reg R P A y q) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, lLogWedgePure, reg, lLogFormPure]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h w

private theorem augmentedFormsMap_logWedge (q : Nat) (w : LogForms R P y q) :
    augmentedFormsMap R P A y t (q + 1)
      (logWedgeLeft R P (LogResidueOne.boundary P y t) q
        (LogCotangent.dlog R P (LogResidueOne.boundary P y t) none)
        (exteriorPower.map q (LogResidueOne.inclusion R P y t) w)) =
          logWedge R P A y t q w := by
  rw [augmentedFormsMap_left, augmentedCotangentMap_none, augmentedFormsMap_reg,
    map_smul, LinearMap.smul_apply]
  change HSMul.hSMul (IsLocalization.Away.invSelf (S := A) t) _ =
    HSMul.hSMul (IsLocalization.Away.invSelf (S := A) t ^ 1)
      (reg R P A y (q + 1) (logWedgeLeft R P y q (LogCotangent.d R P y t) w))
  rw [pow_one, reg_left, LogCotangent.restrictionLinear_d]

private theorem augmentedCotangent_decomposition
    (x : LogCotangent R P (LogResidueOne.boundary P y t)) :
    exists (w : LogCotangent R P y) (a : P),
      LogResidueOne.inclusion R P y t w + HSMul.hSMul a
        (LogCotangent.dlog R P (LogResidueOne.boundary P y t) none) = x := by
  choose a ha using Ideal.Quotient.mk_surjective (LogResidueOne.residue R P y t x)
  have hx : Membership.mem (LinearMap.ker (LogResidueOne.residue R P y t))
      (x - HSMul.hSMul a (LogCotangent.dlog R P (LogResidueOne.boundary P y t) none)) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, LogResidueOne.residue_dlog_none]
    change LogResidueOne.residue R P y t x - Ideal.Quotient.mk (Ideal.span {t}) a * 1 = 0
    rw [ha, mul_one, sub_self]
  rw [LogResidueOne.ker_residue] at hx
  choose w hw using hx
  exact Exists.intro w (Exists.intro a (by rw [hw]; exact sub_add_cancel _ _))

private theorem augmentedFormsMap_range (q : Nat) :
    LinearMap.range (augmentedFormsMap R P A y t q) =
      Projective.CommonResidue.L R P A y t q := by
  let i := LogResidueOne.inclusion R P y t
  let e := LogCotangent.dlog R P (LogResidueOne.boundary P y t) none
  have hs := exteriorGeneratedStage_top P (LogCotangent R P y)
    (LogCotangent R P (LogResidueOne.boundary P y t)) i e
      (augmentedCotangent_decomposition R P y t) q
  have hreg : forall q, (augmentedFormsMap R P A y t q).comp (exteriorPower.map q i) =
      reg R P A y q := by
    intro q
    exact LinearMap.ext (augmentedFormsMap_reg R P A y t q)
  have hlog : forall q,
      (augmentedFormsMap R P A y t (q + 1)).comp
        ((exteriorLeft P (LogCotangent R P (LogResidueOne.boundary P y t)) q e).comp
          (exteriorPower.map q i)) = logWedge R P A y t q := by
    intro q
    exact LinearMap.ext (augmentedFormsMap_logWedge R P A y t q)
  rw [LinearMap.range_eq_map, <- hs]
  cases q with
  | zero =>
    change Submodule.map (augmentedFormsMap R P A y t 0) (LinearMap.range (exteriorPower.map 0 i)) =
      LinearMap.range (divide R P A y t 0 0)
    rw [<- LinearMap.range_comp, hreg]
    congr 1
    apply LinearMap.ext
    intro w
    change reg R P A y 0 w = HSMul.hSMul (IsLocalization.Away.invSelf (S := A) t ^ 0) _
    rw [pow_zero, one_smul]
  | succ q =>
    change Submodule.map (augmentedFormsMap R P A y t (q + 1))
      (Max.max (LinearMap.range (exteriorPower.map (q + 1) i))
        (LinearMap.range
          ((exteriorLeft P (LogCotangent R P (LogResidueOne.boundary P y t)) q e).comp
          (exteriorPower.map q i)))) = _
    rw [Submodule.map_sup, <- LinearMap.range_comp, <- LinearMap.range_comp, hreg, hlog]
    rfl

private def localizedAugmentedCotangentEquiv :
    LinearEquiv (RingHom.id A)
      (LogCotangent R A (fun i => algebraMap P A (LogResidueOne.boundary P y t i)))
      (LogCotangent R A (fun i => algebraMap P A (y i))) :=
  (LogCotangent.boundaryEquiv R A
    (fun i => algebraMap P A (LogResidueOne.boundary P y t i))
    (show (fun i => algebraMap P A (LogResidueOne.boundary P y t i)) =
        LogResidueOne.boundary A (fun i => algebraMap P A (y i)) (algebraMap P A t) by
      funext i
      cases i <;> rfl)).trans
    (LogResidueOne.unitEquiv R A (fun i => algebraMap P A (y i)) (algebraMap P A t)
      (IsLocalization.Away.algebraMap_isUnit t)).symm

private theorem localizedAugmentedCotangentEquiv_restrict
    (w : LogCotangent R P (LogResidueOne.boundary P y t)) :
    localizedAugmentedCotangentEquiv R P A y t
      (LogCotangent.restrictionLinear R P (LogResidueOne.boundary P y t) A w) =
        augmentedCotangentMap R P A y t w := by
  let eu := LogResidueOne.unitEquiv R A (fun i => algebraMap P A (y i)) (algebraMap P A t)
    (IsLocalization.Away.algebraMap_isUnit t)
  have h : ((localizedAugmentedCotangentEquiv R P A y t).toLinearMap.restrictScalars P).comp
      (LogCotangent.restrictionLinear R P (LogResidueOne.boundary P y t) A) =
        augmentedCotangentMap R P A y t := by
    apply LogCotangent.linearMap_ext_d
    next =>
      intro a
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
        LogCotangent.restrictionLinear_d, augmentedCotangentMap_d]
      change eu.symm
        (LogCotangent.boundaryEquiv R A _ _ (LogCotangent.d R A _ (algebraMap P A a))) = _
      rw [LogCotangent.boundaryEquiv_d]
      apply eu.injective
      rw [LinearEquiv.apply_symm_apply]
      exact (LogResidueOne.inclusion_d R A (fun i => algebraMap P A (y i))
        (algebraMap P A t) (algebraMap P A a)).symm
    next =>
      intro i
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
        LogCotangent.restrictionLinear_dlog]
      change eu.symm (LogCotangent.boundaryEquiv R A _ _ (LogCotangent.dlog R A _ i)) = _
      rw [LogCotangent.boundaryEquiv_dlog]
      apply eu.injective
      rw [LinearEquiv.apply_symm_apply]
      cases i with
      | some i =>
        rw [augmentedCotangentMap_some]
        exact (LogResidueOne.inclusion_dlog R A (fun i => algebraMap P A (y i))
          (algebraMap P A t) i).symm
      | none =>
        rw [augmentedCotangentMap_none, map_smul]
        change LogCotangent.dlog R A _ none =
          HSMul.hSMul (IsLocalization.Away.invSelf (S := A) t)
            (LogResidueOne.inclusion R A (fun i => algebraMap P A (y i)) (algebraMap P A t)
              (LogCotangent.d R A (fun i => algebraMap P A (y i)) (algebraMap P A t)))
        rw [LogResidueOne.inclusion_d]
        have hrel := LogCotangent.relation R A
          (LogResidueOne.boundary A (fun i => algebraMap P A (y i)) (algebraMap P A t)) none
        change HSMul.hSMul (algebraMap P A t) (LogCotangent.dlog R A _ none) =
          LogCotangent.d R A _ (algebraMap P A t) at hrel
        rw [<- hrel]
        rw [smul_smul, mul_comm (IsLocalization.Away.invSelf (S := A) t),
          IsLocalization.Away.mul_invSelf, one_smul]
  exact LinearMap.congr_fun h w

private theorem augmentedFormsMap_factor (q : Nat)
    (w : LogForms R P (LogResidueOne.boundary P y t) q) :
    augmentedFormsMap R P A y t q w =
      exteriorEquiv A (localizedAugmentedCotangentEquiv R P A y t) q
        (reg R P A (LogResidueOne.boundary P y t) q w) := by
  have h : augmentedFormsMap R P A y t q =
      (((exteriorEquiv A (localizedAugmentedCotangentEquiv R P A y t)
        q).toLinearMap.restrictScalars P).comp
        (reg R P A (LogResidueOne.boundary P y t) q)) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, augmentedFormsMap_pure, reg,
      lLogFormPure]
    change _ = exteriorPower.map q (localizedAugmentedCotangentEquiv R P A y t).toLinearMap _
    rw [lMapPureWedge]
    congr 1
    funext i
    exact (localizedAugmentedCotangentEquiv_restrict R P A y t (v i)).symm
  exact LinearMap.congr_fun h w

private theorem augmentedFormsMap_injective (q : Nat)
    (ht : Function.Injective (fun a : P => t * a))
    [Module.Projective P (LogCotangent R P (LogResidueOne.boundary P y t))] :
    Function.Injective (augmentedFormsMap R P A y t q) := by
  letI : Module.Projective P (LogForms R P (LogResidueOne.boundary P y t) q) :=
    exteriorPower_projective P _ q
  letI := reg_isLocalizedModule R P A (LogResidueOne.boundary P y t) t q
  have hreg : IsSMulRegular (LogForms R P (LogResidueOne.boundary P y t) q) t :=
    Module.Flat.isSMulRegular_of_isRegular
      { left := ht
        right := by
          intro a b h
          apply ht
          simpa only [mul_comm] using h }
  intro w z hwz
  rw [augmentedFormsMap_factor, augmentedFormsMap_factor] at hwz
  have h := (exteriorEquiv A (localizedAugmentedCotangentEquiv R P A y t) q).injective hwz
  choose s hs using (IsLocalizedModule.eq_iff_exists (Submonoid.powers t)
    (reg R P A (LogResidueOne.boundary P y t) q)).mp h
  choose m hm using s.property
  change t ^ m = s.val at hm
  change HSMul.hSMul s.val w = HSMul.hSMul s.val z at hs
  have hsmul : HSMul.hSMul (t ^ m) w = HSMul.hSMul (t ^ m) z := by
    rw [hm]
    exact hs
  exact hreg.pow m hsmul

private def augmentedFormsEquiv (q : Nat)
    (ht : Function.Injective (fun a : P => t * a))
    [Module.Projective P (LogCotangent R P (LogResidueOne.boundary P y t))] :
    LinearEquiv (RingHom.id P) (LogForms R P (LogResidueOne.boundary P y t) q)
      (Projective.CommonResidue.L R P A y t q) := by
  let f := (augmentedFormsMap R P A y t q).codRestrict
    (Projective.CommonResidue.L R P A y t q) (fun w => by
      rw [<- augmentedFormsMap_range R P A y t q]
      exact LinearMap.mem_range_self _ w)
  refine LinearEquiv.ofBijective f (And.intro ?_ ?_)
  next =>
    intro w z h
    exact augmentedFormsMap_injective R P A y t q ht (congrArg Subtype.val h)
  next =>
    intro z
    have hz : Membership.mem (LinearMap.range (augmentedFormsMap R P A y t q)) z.val :=
      (SetLike.ext_iff.mp (augmentedFormsMap_range R P A y t q) z.val).mpr z.property
    choose w hw using hz
    exact Exists.intro w (Subtype.ext hw)

private theorem augmentedFormsEquiv_reg (q : Nat)
    (ht : Function.Injective (fun a : P => t * a))
    [Module.Projective P (LogCotangent R P (LogResidueOne.boundary P y t))]
    (w : LogForms R P y q)
    (hw : Membership.mem (Projective.CommonResidue.L R P A y t q) (reg R P A y q w)) :
    augmentedFormsEquiv R P A y t q ht
      (exteriorPower.map q (LogResidueOne.inclusion R P y t) w) = Subtype.mk _ hw := by
  apply Subtype.ext
  exact augmentedFormsMap_reg R P A y t q w

private theorem augmentedFormsEquiv_logWedge (q : Nat)
    (ht : Function.Injective (fun a : P => t * a))
    [Module.Projective P (LogCotangent R P (LogResidueOne.boundary P y t))]
    (w : LogForms R P y q)
    (hw : Membership.mem (Projective.CommonResidue.L R P A y t (q + 1))
      (logWedge R P A y t q w)) :
    augmentedFormsEquiv R P A y t (q + 1) ht
      (logWedgeLeft R P (LogResidueOne.boundary P y t) q
        (LogCotangent.dlog R P (LogResidueOne.boundary P y t) none)
        (exteriorPower.map q (LogResidueOne.inclusion R P y t) w)) = Subtype.mk _ hw := by
  apply Subtype.ext
  exact augmentedFormsMap_logWedge R P A y t q w

end AugmentedAlgebra

end PartAAugmentedAlgebra

section PartAWedgeNormalization

section AffineWedgeNormalization

set_option backward.isDefEq.respectTransparency false

local instance affineWedgeSectionsModule {X : Scheme} (F : X.Modules) (W : X.Opens) :
    Module (X.presheaf.obj (op W)) (F.val.obj (op W)) := (F.val.obj (op W)).isModule

private theorem sheafExteriorSection_degree {X : Scheme} (F : X.Modules)
    {p q : Nat} (h : p = q) (W : X.Opens) (v : Fin p -> F.val.obj (op W)) :
    (eqToHom (congrArg (sheafExterior F) h)).val.app (op W)
        (sheafExteriorSection F p (op W) v) =
      sheafExteriorSection F q (op W) (fun i => v (Fin.cast h.symm i)) := by
  cases h
  rfl

private theorem sheafExteriorOneIso_inv_section {X : Scheme} (F : X.Modules)
    (W : X.Opens) (x : F.val.obj (op W)) :
    (sheafExteriorOneIso F).inv.val.app (op W) x =
      sheafExteriorSection F 1 (op W) (fun _ => x) := by
  have h := sheafExteriorOneIso_section F (op W) (fun _ => x)
  have h2 := congrArg ((sheafExteriorOneIso F).inv.val.app (op W)) h
  rw [<- h2]
  change (CategoryStruct.comp (sheafExteriorOneIso F).hom
    (sheafExteriorOneIso F).inv).val.app (op W) _ = _
  rw [Iso.hom_inv_id]
  rfl

private theorem sheafExteriorComparison_left
    {X : Scheme} (F : X.Modules) (W : X.Opens) (V : Type)
    [AddCommGroup V] [Module (X.presheaf.obj (op W)) V]
    (c : V -> F.val.obj (op W))
    (e : forall q : Nat, LinearMap (RingHom.id (X.presheaf.obj (op W)))
      (ExteriorAlgebra.exteriorPower (X.presheaf.obj (op W)) q V)
      ((sheafExterior F q).val.obj (op W)))
    (he : forall (q : Nat) (v : Fin q -> V),
      e q (lPureWedge (X.presheaf.obj (op W)) q v) =
        sheafExteriorSection F q (op W) (fun i => c (v i)))
    (q : Nat) (v : V)
    (w : ExteriorAlgebra.exteriorPower (X.presheaf.obj (op W)) q V) :
    e (q + 1) (exteriorLeft (X.presheaf.obj (op W)) V q v w) =
      (eqToHom (congrArg (sheafExterior F) (Nat.add_comm 1 q))).val.app (op W)
        ((sheafExteriorWedge F 1 q).val.app (op W)
          (sheafTensorSection (sheafExterior F 1) (sheafExterior F q) (op W)
            ((sheafExteriorOneIso F).inv.val.app (op W) (c v)) (e q w))) := by
  let f := (eqToHom (congrArg (sheafExterior F) (Nat.add_comm 1 q))).val.app (op W)
  let b := sheafExteriorWedgeBilinear F 1 q (op W)
    ((sheafExteriorOneIso F).inv.val.app (op W) (c v))
  have h : (e (q + 1)).comp (exteriorLeft (X.presheaf.obj (op W)) V q v) =
      f.hom.comp (b.comp (e q)) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro z
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply]
    rw [exteriorLeft_pure, he, he]
    change _ = (eqToHom (congrArg (sheafExterior F) (Nat.add_comm 1 q))).val.app
      (op W) (sheafExteriorWedgeBilinear F 1 q (op W)
        ((sheafExteriorOneIso F).inv.val.app (op W) (c v))
        (sheafExteriorSection F q (op W) (fun i => c (z i))))
    rw [<- sheafExteriorWedge_tmul, sheafExteriorOneIso_inv_section,
      sheafExteriorWedge_section, sheafExteriorSection_degree F (Nat.add_comm 1 q)]
    congr 1
    funext i
    rw [Fin.append_left_eq_cons]
    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
    exact Fin.cases rfl (fun _ => rfl) i
  have h' := LinearMap.congr_fun h w
  simpa only [LinearMap.comp_apply, f, b, sheafExteriorWedge_tmul] using h'

section LogAffineLeft

variable {R : Type} [CommRing R] {X : Scheme}
  (pX : Quiver.Hom X (Spec (CommRingCat.of R)))
  (B : LabelledCartierBoundary X) (U : X.affineOpens)
  [Algebra R (AffineSections X U)]
  (hbase : algebraMap R (AffineSections X U) = baseOn (baseScalarMap pX) U)
  (y : Fin (Nat.card B.J) -> AffineSections X U)
  (hy : forall i, (B.component ((Finite.equivFin B.J).symm i)).val.ideal U =
    Ideal.span {y i})
  (hr : forall i, Function.Injective (fun a => y i * a))

private def logAffineCotangentFunctionLinearMap :
    LinearMap (RingHom.id (AffineSections X U))
      (LogCotangent R (AffineSections X U) y)
      ((logCotangentSheaf pX B).val.obj (op U.val)) where
  toFun := logAffineCotangentSection pX B U hbase y hy hr
  map_add' x z :=
    affineSectionFunction_add U (logCotangentSheaf pX B)
      (ModuleCat.of (AffineSections X U) (LogCotangent R (AffineSections X U) y))
      (logAffineCotangentIso pX B U hbase y hy hr) x z
  map_smul' a x :=
    affineSectionFunction_smul U (logCotangentSheaf pX B)
      (ModuleCat.of (AffineSections X U) (LogCotangent R (AffineSections X U) y))
      (logAffineCotangentIso pX B U hbase y hy hr) a x

private def logAffineFunctionLinearMap (q : Nat) :
    LinearMap (RingHom.id (AffineSections X U)) (LogForms R (AffineSections X U) y q)
      ((omegaLog pX B q).val.obj (op U.val)) where
  toFun := logAffineSectionMap pX B U hbase y hy hr q
  map_add' := (logAffineSectionMap pX B U hbase y hy hr q).map_add
  map_smul' a x := logAffineSectionMap_smul pX B U hbase y hy hr q a x

private theorem logAffineCotangentFunctionLinearMap_apply
    (x : LogCotangent R (AffineSections X U) y) :
    logAffineCotangentFunctionLinearMap pX B U hbase y hy hr x =
      logAffineCotangentSection pX B U hbase y hy hr x := rfl

private theorem logAffineFunctionLinearMap_apply (q : Nat)
    (x : LogForms R (AffineSections X U) y q) :
    logAffineFunctionLinearMap pX B U hbase y hy hr q x =
      logAffineSectionMap pX B U hbase y hy hr q x := rfl

private theorem logAffineFunctionLinearMap_bijective (q : Nat) :
    Function.Bijective (logAffineFunctionLinearMap pX B U hbase y hy hr q) := by
  constructor
  next =>
    intro x z hxz
    apply (logAffineSectionMap_bijective pX B U hbase y hy hr q).1
    exact (logAffineFunctionLinearMap_apply pX B U hbase y hy hr q x).symm.trans
      (hxz.trans (logAffineFunctionLinearMap_apply pX B U hbase y hy hr q z))
  next =>
    intro z
    choose x hx using (logAffineSectionMap_bijective pX B U hbase y hy hr q).2 z
    exact Exists.intro x
      ((logAffineFunctionLinearMap_apply pX B U hbase y hy hr q x).trans hx)

private theorem logAffineSectionMap_logWedgeLeft (q : Nat)
    (v : LogCotangent R (AffineSections X U) y)
    (w : LogForms R (AffineSections X U) y q) :
    logAffineSectionMap pX B U hbase y hy hr (q + 1)
        (logWedgeLeft R (AffineSections X U) y q v w) =
      (eqToHom (congrArg (fun d => omegaLog pX B d) (Nat.add_comm 1 q))).val.app (op U.val)
        ((omegaLogWedge pX B 1 q).val.app (op U.val)
          (sheafTensorSection (omegaLog pX B 1) (omegaLog pX B q) (op U.val)
            ((omegaLogOneIso pX B).inv.val.app (op U.val)
              (logAffineCotangentSection pX B U hbase y hy hr v))
            (logAffineSectionMap pX B U hbase y hy hr q w))) := by
  exact sheafExteriorComparison_left (logCotangentSheaf pX B) U.val
    (LogCotangent R (AffineSections X U) y)
    (logAffineCotangentSection pX B U hbase y hy hr)
    (logAffineFunctionLinearMap pX B U hbase y hy hr)
    (logAffineSectionMap_wedge pX B U hbase y hy hr) q v w

end LogAffineLeft

private theorem relabelFormsEquiv_logWedgeLeft
    (R P : Type) [CommRing R] [CommRing P] [Algebra R P]
    {I K : Type} (y : I -> P) (z : K -> P) (k : I -> K)
    (hk : Function.Injective k) (hy : forall i, z (k i) = y i)
    (hz : forall j, Not (Membership.mem (Set.range k) j) -> z j = 1)
    (q : Nat) (v : LogCotangent R P y) (w : LogForms R P y q) :
    relabelFormsEquiv R P y z k hk hy hz (q + 1) (logWedgeLeft R P y q v w) =
      logWedgeLeft R P z q (relabelCotangentEquiv R P y z k hk hy hz v)
        (relabelFormsEquiv R P y z k hk hy hz q w) := by
  exact exteriorLeft_natural P (LogCotangent R P y) (LogCotangent R P z)
    (relabelCotangentEquiv R P y z k hk hy hz).toLinearMap q v w

end AffineWedgeNormalization

end PartAWedgeNormalization

section PartAL

section AdaptedL

local instance adaptedLSectionsModule {X : Scheme} (F : X.Modules) (W : X.Opens) :
    Module (X.presheaf.obj (op W)) (F.val.obj (op W)) := (F.val.obj (op W)).isModule

section RawBaseLinear

variable {R : Type} [CommRing R] {X : Scheme}
  (pX : Quiver.Hom X (Spec (CommRingCat.of R))) (U : X.affineOpens)
  (F : X.Modules) (V : ModuleCat.{0} (AffineSections X U)) [Module R V]
  [letI : Algebra R (AffineSections X U) :=
    (baseOn (baseScalarMap pX) U).toAlgebra;
    IsScalarTower R (AffineSections X U) V]
  (f : LinearMap (RingHom.id (AffineSections X U)) V (F.val.obj (op U.val)))

/-- Change only the scalar action on the target; all scalar calculations use a variable sheaf. -/
private def rawSectionBaseLinear : LinearMap (RingHom.id R) V (SecR pX F U.val) where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    letI : Algebra R (AffineSections X U) := (baseOn (baseScalarMap pX) U).toAlgebra
    change f (HSMul.hSMul r x) =
      HSMul.hSMul ((baseOn (baseScalarMap pX) U) r) (f x)
    rw [<- IsScalarTower.algebraMap_smul (AffineSections X U) r x]
    exact f.map_smul _ x

private theorem rawSectionBaseLinear_apply (x : V) :
    rawSectionBaseLinear pX U F V f x = f x := rfl

private theorem rawSectionBaseLinear_bijective (hf : Function.Bijective f) :
    Function.Bijective (rawSectionBaseLinear pX U F V f) := hf

private theorem rawSectionBaseLinear_smul (a : AffineSections X U) (x : V) :
    rawSectionBaseLinear pX U F V f (HSMul.hSMul a x) =
      (show SecR pX F U.val from HSMul.hSMul a
        (show F.val.obj (op U.val) from rawSectionBaseLinear pX U F V f x)) :=
  f.map_smul a x

end RawBaseLinear

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
  (U : G.X.affineOpens) (C : AdaptedChartOn G U)

local instance adaptedLBaseAlgebra : Algebra R (AffineSections G.X U) :=
  (baseOn (beta G) U).toAlgebra

private theorem adaptedLBase :
    algebraMap R (AffineSections G.X U) = baseOn (baseScalarMap G.toBase) U := rfl

private instance adaptedLocalLModule (q : Nat) :
    Module (AffineSections G.X U) (LocalL (localChart G U C) q) :=
  inferInstanceAs (Module (localChart G U C).P (LocalL (localChart G U C) q))

private instance adaptedLocalLTower (q : Nat) :
    IsScalarTower R (AffineSections G.X U) (LocalL (localChart G U C) q) :=
  inferInstanceAs (IsScalarTower R (localChart G U C).P (LocalL (localChart G U C) q))

private def adaptedAugmentedLabel (i : Option (Fin C.r)) :
    Fin (Nat.card (pairAugmentedBoundary G).J) :=
  Finite.equivFin (Option G.J) (Option.map C.labels i)

private theorem adaptedAugmentedLabel_injective :
    Function.Injective (adaptedAugmentedLabel G U C) := by
  intro i j h
  have hh := (Finite.equivFin (Option G.J)).injective h
  cases i with
  | none =>
      cases j with
      | none => rfl
      | some j => cases hh
  | some i =>
      cases j with
      | none => cases hh
      | some j =>
          exact congrArg Option.some (C.labels.injective (Option.some.inj hh))

private def adaptedAugmentedEquation (j : Fin (Nat.card (pairAugmentedBoundary G).J)) :
    AffineSections G.X U :=
  Option.elim ((Finite.equivFin (Option G.J)).symm j) C.t
    (fun k : G.J => adaptedEquation G U C (Finite.equivFin G.J k))

private theorem adaptedAugmentedEquation_label (i : Option (Fin C.r)) :
    adaptedAugmentedEquation G U C (adaptedAugmentedLabel G U C i) =
      LogResidueOne.boundary (AffineSections G.X U) C.y C.t i := by
  cases i with
  | none =>
      simp only [adaptedAugmentedEquation, adaptedAugmentedLabel,
        Option.map_none, Equiv.symm_apply_apply, Option.elim_none, LogResidueOne.boundary]
  | some i =>
      simpa only [adaptedAugmentedEquation, adaptedAugmentedLabel,
        Option.map_some, Equiv.symm_apply_apply, Option.elim_some,
        LogResidueOne.boundary, adaptedLabel] using adaptedEquation_label G U C i

private theorem adaptedAugmentedEquation_omitted
    (j : Fin (Nat.card (pairAugmentedBoundary G).J))
    (hj : Not (Membership.mem (Set.range (adaptedAugmentedLabel G U C)) j)) :
    adaptedAugmentedEquation G U C j = 1 := by
  classical
  generalize he : (Finite.equivFin (Option G.J)).symm j = k
  have hjk : Finite.equivFin (Option G.J) k = j := by
    rw [<- he, Equiv.apply_symm_apply]
  cases k with
  | none =>
      exact False.elim (hj (Exists.intro none (by
        simpa only [adaptedAugmentedLabel, Option.map_none] using hjk)))
  | some k =>
      change Option.elim ((Finite.equivFin (Option G.J)).symm j) C.t
        (fun k : G.J => adaptedEquation G U C (Finite.equivFin G.J k)) = 1
      rw [he]
      apply adaptedEquation_omitted G U C
      intro hmem
      choose i hi using hmem
      have hki : C.labels i = k := (Finite.equivFin G.J).injective hi
      apply hj
      refine Exists.intro (some i) ?_
      simpa only [adaptedAugmentedLabel, Option.map_some, hki] using hjk

private theorem adaptedAugmentedEquation_ideal
    (j : Fin (Nat.card (pairAugmentedBoundary G).J)) :
    ((pairAugmentedBoundary G).component
      ((Finite.equivFin (pairAugmentedBoundary G).J).symm j)).val.ideal U =
        Ideal.span {adaptedAugmentedEquation G U C j} := by
  change
    (Option.elim ((Finite.equivFin (Option G.J)).symm j)
      (pairTwistData G) (pairLogBoundary G).component).val.ideal U =
      Ideal.span {Option.elim ((Finite.equivFin (Option G.J)).symm j) C.t
        (fun k : G.J => adaptedEquation G U C (Finite.equivFin G.J k))}
  cases h : (Finite.equivFin (Option G.J)).symm j with
  | none => exact C.transverseIdeal
  | some k =>
      try simp only [Option.elim]
      simpa only [Equiv.symm_apply_apply] using
        adaptedEquation_ideal G U C (Finite.equivFin G.J k)

private theorem adaptedAugmentedEquation_regular
    (j : Fin (Nat.card (pairAugmentedBoundary G).J)) :
    Function.Injective
      (fun a : AffineSections G.X U => adaptedAugmentedEquation G U C j * a) := by
  unfold adaptedAugmentedEquation
  cases (Finite.equivFin (Option G.J)).symm j with
  | none => exact C.transverseRegular
  | some k => exact adaptedEquation_regular G U C (Finite.equivFin G.J k)

private def adaptedAugmentedCotangentEquiv :
    LinearEquiv (RingHom.id (AffineSections G.X U))
      (LogCotangent R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t))
      (LogCotangent R (AffineSections G.X U) (adaptedAugmentedEquation G U C)) :=
  relabelCotangentEquiv R (AffineSections G.X U)
    (LogResidueOne.boundary (AffineSections G.X U) C.y C.t)
    (adaptedAugmentedEquation G U C) (adaptedAugmentedLabel G U C)
    (adaptedAugmentedLabel_injective G U C) (adaptedAugmentedEquation_label G U C)
    (adaptedAugmentedEquation_omitted G U C)

private def adaptedAugmentedRelabel (q : Nat) :
    LinearEquiv (RingHom.id (AffineSections G.X U))
      (LogForms R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q)
      (LogForms R (AffineSections G.X U) (adaptedAugmentedEquation G U C) q) :=
  relabelFormsEquiv R (AffineSections G.X U)
    (LogResidueOne.boundary (AffineSections G.X U) C.y C.t)
    (adaptedAugmentedEquation G U C) (adaptedAugmentedLabel G U C)
    (adaptedAugmentedLabel_injective G U C) (adaptedAugmentedEquation_label G U C)
    (adaptedAugmentedEquation_omitted G U C) q

private instance adaptedAugmentedCotangentProjective :
    Module.Projective (AffineSections G.X U)
      (LogCotangent R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t)) := by
  let C0 := localChart G U C
  letI : Algebra.Smooth (MvPolynomial C0.I R) C0.P := C0.ambientSmooth
  letI : Algebra.Smooth (MvPolynomial C0.I R)
      (HasQuotient.Quotient C0.P (Ideal.span {C0.t})) := C0.transverseSmooth
  -- Smooth boundary coordinates give projectivity of the augmented logarithmic cotangent.
  exact logCotangent_adjoin_projective R C0.P C0.y C0.hy C0.t C0.transverseRegular

private def adaptedLocalLEquiv (q : Nat) :
    LinearEquiv (RingHom.id (AffineSections G.X U))
      (LogForms R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q)
      (LocalL (localChart G U C) q) :=
  augmentedFormsEquiv R (AffineSections G.X U) (Localization.Away C.t) C.y C.t q
    C.transverseRegular

private def adaptedAugmentedCotangentRaw :
    LinearMap (RingHom.id (AffineSections G.X U))
      (LogCotangent R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t))
      ((logCotangentSheaf G.toBase (pairAugmentedBoundary G)).val.obj (op U.val)) :=
  (logAffineCotangentFunctionLinearMap G.toBase (pairAugmentedBoundary G) U (adaptedLBase G U)
    (adaptedAugmentedEquation G U C) (adaptedAugmentedEquation_ideal G U C)
    (adaptedAugmentedEquation_regular G U C)).comp
      (adaptedAugmentedCotangentEquiv G U C).toLinearMap

private def adaptedMCotangentRaw :
    LinearMap (RingHom.id (AffineSections G.X U))
      (LogCotangent R (AffineSections G.X U) C.y)
      ((logCotangentSheaf G.toBase (pairLogBoundary G)).val.obj (op U.val)) :=
  (logAffineCotangentFunctionLinearMap G.toBase (pairLogBoundary G) U (adaptedLBase G U)
    (adaptedEquation G U C) (adaptedEquation_ideal G U C)
    (adaptedEquation_regular G U C)).comp
      (relabelCotangentEquiv R (AffineSections G.X U) C.y (adaptedEquation G U C)
        (adaptedLabel G U C) (adaptedLabel_injective G U C)
        (adaptedEquation_label G U C) (adaptedEquation_omitted G U C)).toLinearMap

private def adaptedAugmentedFormsRaw (q : Nat) :
    LinearMap (RingHom.id (AffineSections G.X U))
      (LogForms R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q)
      ((L G q).val.obj (op U.val)) :=
  (logAffineFunctionLinearMap G.toBase (pairAugmentedBoundary G) U (adaptedLBase G U)
    (adaptedAugmentedEquation G U C) (adaptedAugmentedEquation_ideal G U C)
    (adaptedAugmentedEquation_regular G U C) q).comp
      (adaptedAugmentedRelabel G U C q).toLinearMap

private def adaptedMFormsRaw (q : Nat) :
    LinearMap (RingHom.id (AffineSections G.X U))
      (LocalM (localChart G U C) q) ((M G q).val.obj (op U.val)) :=
  (logAffineFunctionLinearMap G.toBase (pairLogBoundary G) U (adaptedLBase G U)
    (adaptedEquation G U C) (adaptedEquation_ideal G U C)
    (adaptedEquation_regular G U C) q).comp
      (adaptedRelabel G U C q).toLinearMap

private theorem adaptedMCotangentRaw_apply
    (w : LogCotangent R (AffineSections G.X U) C.y) :
    adaptedMCotangentRaw G U C w =
      logAffineCotangentSection G.toBase (pairLogBoundary G) U (adaptedLBase G U)
        (adaptedEquation G U C) (adaptedEquation_ideal G U C)
        (adaptedEquation_regular G U C)
        (relabelCotangentEquiv R (AffineSections G.X U) C.y (adaptedEquation G U C)
          (adaptedLabel G U C) (adaptedLabel_injective G U C)
          (adaptedEquation_label G U C) (adaptedEquation_omitted G U C) w) := by
  rfl

private theorem adaptedAugmentedCotangentRaw_apply
    (w : LogCotangent R (AffineSections G.X U)
      (LogResidueOne.boundary (AffineSections G.X U) C.y C.t)) :
    adaptedAugmentedCotangentRaw G U C w =
      logAffineCotangentSection G.toBase (pairAugmentedBoundary G) U (adaptedLBase G U)
        (adaptedAugmentedEquation G U C) (adaptedAugmentedEquation_ideal G U C)
        (adaptedAugmentedEquation_regular G U C)
        (adaptedAugmentedCotangentEquiv G U C w) := by
  rfl

private theorem adaptedAugmentedFormsRaw_apply (q : Nat)
    (w : LogForms R (AffineSections G.X U)
      (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q) :
    adaptedAugmentedFormsRaw G U C q w =
      logAffineSectionMap G.toBase (pairAugmentedBoundary G) U (adaptedLBase G U)
        (adaptedAugmentedEquation G U C) (adaptedAugmentedEquation_ideal G U C)
        (adaptedAugmentedEquation_regular G U C) q
        (adaptedAugmentedRelabel G U C q w) := by
  rfl

private theorem adaptedMFormsRaw_apply (q : Nat) (w : LocalM (localChart G U C) q) :
    adaptedMFormsRaw G U C q w =
      logAffineSectionMap G.toBase (pairLogBoundary G) U (adaptedLBase G U)
        (adaptedEquation G U C) (adaptedEquation_ideal G U C)
        (adaptedEquation_regular G U C) q (adaptedRelabel G U C q w) := by
  rfl

private theorem adaptedMFormsRaw_chartMMap (q : Nat) (w : LocalM (localChart G U C) q) :
    adaptedMFormsRaw G U C q w = chartMMap G U C q w :=
  (adaptedMFormsRaw_apply G U C q w).trans (chartMMap_eq G U C q w).symm

private theorem adaptedAugmentedCotangentEquiv_d (a : AffineSections G.X U) :
    adaptedAugmentedCotangentEquiv G U C
      (LogCotangent.d R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) a) =
      LogCotangent.d R (AffineSections G.X U) (adaptedAugmentedEquation G U C) a :=
  relabelCotangentEquiv_d R (AffineSections G.X U)
    (LogResidueOne.boundary (AffineSections G.X U) C.y C.t)
    (adaptedAugmentedEquation G U C) (adaptedAugmentedLabel G U C)
    (adaptedAugmentedLabel_injective G U C) (adaptedAugmentedEquation_label G U C)
    (adaptedAugmentedEquation_omitted G U C) a

private theorem adaptedAugmentedCotangentEquiv_dlog (i : Option (Fin C.r)) :
    adaptedAugmentedCotangentEquiv G U C
      (LogCotangent.dlog R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) i) =
      LogCotangent.dlog R (AffineSections G.X U) (adaptedAugmentedEquation G U C)
        (adaptedAugmentedLabel G U C i) :=
  relabelCotangentEquiv_dlog R (AffineSections G.X U)
    (LogResidueOne.boundary (AffineSections G.X U) C.y C.t)
    (adaptedAugmentedEquation G U C) (adaptedAugmentedLabel G U C)
    (adaptedAugmentedLabel_injective G U C) (adaptedAugmentedEquation_label G U C)
    (adaptedAugmentedEquation_omitted G U C) i

private theorem adaptedMCotangentRaw_d (a : AffineSections G.X U) :
    adaptedMCotangentRaw G U C (LogCotangent.d R (AffineSections G.X U) C.y a) =
      logCotangentD G.toBase (pairLogBoundary G) (op U.val) a := by
  rw [adaptedMCotangentRaw_apply, relabelCotangentEquiv_d]
  exact logAffineCotangentSection_d G.toBase (pairLogBoundary G) U (adaptedLBase G U)
    (adaptedEquation G U C) (adaptedEquation_ideal G U C)
    (adaptedEquation_regular G U C) a

private theorem adaptedMCotangentRaw_dlog (i : Fin C.r) :
    adaptedMCotangentRaw G U C (LogCotangent.dlog R (AffineSections G.X U) C.y i) =
      logCotangentDlog G.toBase (pairLogBoundary G) (op U.val)
        (adaptedLogFrame G U C i) := by
  rw [adaptedMCotangentRaw_apply, relabelCotangentEquiv_dlog]
  refine (logAffineCotangentSection_dlog G.toBase (pairLogBoundary G) U (adaptedLBase G U)
    (adaptedEquation G U C) (adaptedEquation_ideal G U C)
    (adaptedEquation_regular G U C) (adaptedLabel G U C i)).trans ?_
  apply logCotangentDlog_congr
  next => rfl
  next =>
    rw [logAffineFrame_value, adaptedEquation_label]
    change C.y i = G.X.presheaf.map (CategoryStruct.id (op U.val)) (C.y i)
    rw [CategoryTheory.Functor.map_id]
    rfl

private theorem adaptedAugmentedCotangentRaw_d (a : AffineSections G.X U) :
    adaptedAugmentedCotangentRaw G U C
      (LogCotangent.d R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) a) =
      logCotangentD G.toBase (pairAugmentedBoundary G) (op U.val) a := by
  rw [adaptedAugmentedCotangentRaw_apply, adaptedAugmentedCotangentEquiv_d]
  exact logAffineCotangentSection_d G.toBase (pairAugmentedBoundary G) U (adaptedLBase G U)
    (adaptedAugmentedEquation G U C) (adaptedAugmentedEquation_ideal G U C)
    (adaptedAugmentedEquation_regular G U C) a

private theorem adaptedAugmentedCotangentRaw_some (i : Fin C.r) :
    adaptedAugmentedCotangentRaw G U C
      (LogCotangent.dlog R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) (some i)) =
      (logCotangentMapLabels G.toBase (pairLogBoundary G) (pairAugmentedBoundary G)
        Option.some (fun _ => rfl)).val.app (op U.val)
          (adaptedMCotangentRaw G U C (LogCotangent.dlog R (AffineSections G.X U) C.y i)) := by
  rw [adaptedMCotangentRaw_dlog, logCotangentMapLabels_dlog,
    adaptedAugmentedCotangentRaw_apply, adaptedAugmentedCotangentEquiv_dlog]
  refine (logAffineCotangentSection_dlog G.toBase (pairAugmentedBoundary G) U (adaptedLBase G U)
    (adaptedAugmentedEquation G U C) (adaptedAugmentedEquation_ideal G U C)
    (adaptedAugmentedEquation_regular G U C)
    (adaptedAugmentedLabel G U C (some i))).trans ?_
  apply logCotangentDlog_congr
  next =>
    change Finite.equivFin (Option G.J) (some (C.labels i)) =
      Finite.equivFin (Option G.J)
        (some ((Finite.equivFin G.J).symm (Finite.equivFin G.J (C.labels i))))
    rw [Equiv.symm_apply_apply]
  next =>
    rw [logAffineFrame_value, adaptedAugmentedEquation_label]
    change C.y i = G.X.presheaf.map (CategoryStruct.id (op U.val)) (C.y i)
    rw [CategoryTheory.Functor.map_id]
    rfl

private theorem adaptedAugmentedCotangentRaw_none :
    adaptedAugmentedCotangentRaw G U C
      (LogCotangent.dlog R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) none) =
      logCotangentDlog G.toBase (pairAugmentedBoundary G) (op U.val)
        (adaptedTransverseFrame G U C) := by
  rw [adaptedAugmentedCotangentRaw_apply, adaptedAugmentedCotangentEquiv_dlog]
  refine (logAffineCotangentSection_dlog G.toBase (pairAugmentedBoundary G) U (adaptedLBase G U)
    (adaptedAugmentedEquation G U C) (adaptedAugmentedEquation_ideal G U C)
    (adaptedAugmentedEquation_regular G U C)
    (adaptedAugmentedLabel G U C none)).trans ?_
  apply logCotangentDlog_congr
  next => rfl
  next =>
    rw [logAffineFrame_value, adaptedAugmentedEquation_label]
    change C.t = G.X.presheaf.map (CategoryStruct.id (op U.val)) C.t
    rw [CategoryTheory.Functor.map_id]
    rfl

private theorem adaptedAugmentedCotangentRaw_inclusion
    (w : LogCotangent R (AffineSections G.X U) C.y) :
    adaptedAugmentedCotangentRaw G U C
      (LogResidueOne.inclusion R (AffineSections G.X U) C.y C.t w) =
      (logCotangentMapLabels G.toBase (pairLogBoundary G) (pairAugmentedBoundary G)
        Option.some (fun _ => rfl)).val.app (op U.val) (adaptedMCotangentRaw G U C w) := by
  letI : Module R
      ((logCotangentSheaf G.toBase (pairAugmentedBoundary G)).val.obj (op U.val)) :=
    Module.compHom _ (algebraMap R (AffineSections G.X U))
  letI : IsScalarTower R (AffineSections G.X U)
      ((logCotangentSheaf G.toBase (pairAugmentedBoundary G)).val.obj (op U.val)) :=
    IsScalarTower.of_compHom R (AffineSections G.X U) _
  have h : (adaptedAugmentedCotangentRaw G U C).comp
      (LogResidueOne.inclusion R (AffineSections G.X U) C.y C.t) =
      ((logCotangentMapLabels G.toBase (pairLogBoundary G) (pairAugmentedBoundary G)
        Option.some (fun _ => rfl)).val.app (op U.val)).hom.comp
          (adaptedMCotangentRaw G U C) := by
    apply LogCotangent.linearMap_ext_d
    next =>
      intro a
      change adaptedAugmentedCotangentRaw G U C
          (LogResidueOne.inclusion R (AffineSections G.X U) C.y C.t
            (LogCotangent.d R (AffineSections G.X U) C.y a)) =
        (logCotangentMapLabels G.toBase (pairLogBoundary G) (pairAugmentedBoundary G)
          Option.some (fun _ => rfl)).val.app (op U.val)
            (adaptedMCotangentRaw G U C (LogCotangent.d R (AffineSections G.X U) C.y a))
      rw [LogResidueOne.inclusion_d]
      exact (adaptedAugmentedCotangentRaw_d G U C a).trans
        ((logCotangentMapLabels_d G.toBase (pairLogBoundary G) (pairAugmentedBoundary G)
          Option.some (fun _ => rfl) (op U.val) a).symm.trans
            (congrArg
              ((logCotangentMapLabels G.toBase (pairLogBoundary G)
                (pairAugmentedBoundary G) Option.some (fun _ => rfl)).val.app (op U.val))
              (adaptedMCotangentRaw_d G U C a).symm))
    next =>
      intro i
      simpa only [LinearMap.comp_apply, LogResidueOne.inclusion_dlog] using
        adaptedAugmentedCotangentRaw_some G U C i
  exact LinearMap.congr_fun h w

private theorem adaptedAugmentedRelabel_wedge (q : Nat)
    (v : Fin q -> LogCotangent R (AffineSections G.X U)
      (LogResidueOne.boundary (AffineSections G.X U) C.y C.t)) :
    adaptedAugmentedRelabel G U C q (sncWedge (AffineSections G.X U) q v) =
      sncWedge (AffineSections G.X U) q
        (fun i => adaptedAugmentedCotangentEquiv G U C (v i)) :=
  relabelFormsEquiv_wedge R (AffineSections G.X U)
    (LogResidueOne.boundary (AffineSections G.X U) C.y C.t)
    (adaptedAugmentedEquation G U C) (adaptedAugmentedLabel G U C)
    (adaptedAugmentedLabel_injective G U C) (adaptedAugmentedEquation_label G U C)
    (adaptedAugmentedEquation_omitted G U C) q v

private theorem adaptedAugmentedFormsRaw_wedge (q : Nat)
    (v : Fin q -> LogCotangent R (AffineSections G.X U)
      (LogResidueOne.boundary (AffineSections G.X U) C.y C.t)) :
    adaptedAugmentedFormsRaw G U C q (sncWedge (AffineSections G.X U) q v) =
      sheafExteriorSection (logCotangentSheaf G.toBase (pairAugmentedBoundary G)) q
        (op U.val) (fun i => adaptedAugmentedCotangentRaw G U C (v i)) := by
  rw [adaptedAugmentedFormsRaw_apply, adaptedAugmentedRelabel_wedge]
  refine (logAffineSectionMap_wedge G.toBase (pairAugmentedBoundary G) U (adaptedLBase G U)
    (adaptedAugmentedEquation G U C) (adaptedAugmentedEquation_ideal G U C)
    (adaptedAugmentedEquation_regular G U C) q
    (fun i => adaptedAugmentedCotangentEquiv G U C (v i))).trans ?_
  apply congrArg
    (sheafExteriorSection (logCotangentSheaf G.toBase (pairAugmentedBoundary G)) q
      (op U.val))
  funext i
  exact (adaptedAugmentedCotangentRaw_apply G U C (v i)).symm

private theorem adaptedMFormsRaw_wedge (q : Nat)
    (v : Fin q -> LogCotangent R (AffineSections G.X U) C.y) :
    adaptedMFormsRaw G U C q (sncWedge (AffineSections G.X U) q v) =
      sheafExteriorSection (logCotangentSheaf G.toBase (pairLogBoundary G)) q
        (op U.val) (fun i => adaptedMCotangentRaw G U C (v i)) := by
  let e := relabelCotangentEquiv R (AffineSections G.X U) C.y (adaptedEquation G U C)
    (adaptedLabel G U C) (adaptedLabel_injective G U C)
    (adaptedEquation_label G U C) (adaptedEquation_omitted G U C)
  have hrel : adaptedRelabel G U C q (sncWedge (AffineSections G.X U) q v) =
      sncWedge (AffineSections G.X U) q (fun i => e (v i)) :=
    relabelFormsEquiv_wedge R (AffineSections G.X U) C.y (adaptedEquation G U C)
      (adaptedLabel G U C) (adaptedLabel_injective G U C)
      (adaptedEquation_label G U C) (adaptedEquation_omitted G U C) q v
  rw [adaptedMFormsRaw_apply, hrel]
  refine (logAffineSectionMap_wedge G.toBase (pairLogBoundary G) U (adaptedLBase G U)
    (adaptedEquation G U C) (adaptedEquation_ideal G U C)
    (adaptedEquation_regular G U C) q (fun i => e (v i))).trans ?_
  apply congrArg
    (sheafExteriorSection (logCotangentSheaf G.toBase (pairLogBoundary G)) q (op U.val))
  funext i
  exact (adaptedMCotangentRaw_apply G U C (v i)).symm

private theorem adaptedAugmentedFormsRaw_reg (q : Nat) (w : LocalM (localChart G U C) q) :
    adaptedAugmentedFormsRaw G U C q
      (exteriorPower.map q (LogResidueOne.inclusion R (AffineSections G.X U) C.y C.t) w) =
      (regToLSheaf G q).app U.val (chartMMap G U C q w) := by
  have h : (adaptedAugmentedFormsRaw G U C q).comp
      (exteriorPower.map q (LogResidueOne.inclusion R (AffineSections G.X U) C.y C.t)) =
      ((regToLSheaf G q).val.app (op U.val)).hom.comp (adaptedMFormsRaw G U C q) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change adaptedAugmentedFormsRaw G U C q
        (exteriorPower.map q (LogResidueOne.inclusion R (AffineSections G.X U) C.y C.t)
          (sncWedge (AffineSections G.X U) q v)) =
      (regToLSheaf G q).val.app (op U.val)
        (adaptedMFormsRaw G U C q (sncWedge (AffineSections G.X U) q v))
    rw [sncMapWedge]
    calc
      adaptedAugmentedFormsRaw G U C q
          (sncWedge (AffineSections G.X U) q
            (fun i => LogResidueOne.inclusion R (AffineSections G.X U) C.y C.t (v i))) =
          sheafExteriorSection (logCotangentSheaf G.toBase (pairAugmentedBoundary G)) q
            (op U.val) (fun i => adaptedAugmentedCotangentRaw G U C
              (LogResidueOne.inclusion R (AffineSections G.X U) C.y C.t (v i))) :=
        adaptedAugmentedFormsRaw_wedge G U C q _
      _ = sheafExteriorSection (logCotangentSheaf G.toBase (pairAugmentedBoundary G)) q
          (op U.val) (fun i =>
            (logCotangentMapLabels G.toBase (pairLogBoundary G) (pairAugmentedBoundary G)
              Option.some (fun _ => rfl)).val.app (op U.val)
                (adaptedMCotangentRaw G U C (v i))) := by
        apply congrArg
          (sheafExteriorSection (logCotangentSheaf G.toBase (pairAugmentedBoundary G)) q
            (op U.val))
        funext i
        exact adaptedAugmentedCotangentRaw_inclusion G U C (v i)
      _ = (regToLSheaf G q).val.app (op U.val)
          (sheafExteriorSection (logCotangentSheaf G.toBase (pairLogBoundary G)) q
            (op U.val) (fun i => adaptedMCotangentRaw G U C (v i))) :=
        (sheafExteriorMap_section
          (logCotangentMapLabels G.toBase (pairLogBoundary G) (pairAugmentedBoundary G)
            Option.some (fun _ => rfl)) q (op U.val)
          (fun i => adaptedMCotangentRaw G U C (v i))).symm
      _ = (regToLSheaf G q).val.app (op U.val)
          (adaptedMFormsRaw G U C q (sncWedge (AffineSections G.X U) q v)) :=
        congrArg ((regToLSheaf G q).val.app (op U.val))
          (adaptedMFormsRaw_wedge G U C q v).symm
  have h' := LinearMap.congr_fun h w
  exact h'.trans
    (congrArg ((regToLSheaf G q).app U.val) (adaptedMFormsRaw_chartMMap G U C q w))

private theorem adaptedAugmentedFormsRaw_bijective (q : Nat) :
    Function.Bijective (adaptedAugmentedFormsRaw G U C q) :=
  (logAffineFunctionLinearMap_bijective G.toBase (pairAugmentedBoundary G) U (adaptedLBase G U)
    (adaptedAugmentedEquation G U C) (adaptedAugmentedEquation_ideal G U C)
    (adaptedAugmentedEquation_regular G U C) q).comp
      (adaptedAugmentedRelabel G U C q).bijective

private def chartLRawMap (q : Nat) :
    LinearMap (RingHom.id (AffineSections G.X U))
      (LocalL (localChart G U C) q) ((L G q).val.obj (op U.val)) :=
  (adaptedAugmentedFormsRaw G U C q).comp (adaptedLocalLEquiv G U C q).symm.toLinearMap

private theorem chartLRawMap_apply (q : Nat) (x : LocalL (localChart G U C) q) :
    chartLRawMap G U C q x =
      adaptedAugmentedFormsRaw G U C q ((adaptedLocalLEquiv G U C q).symm x) := by
  simp only [chartLRawMap, LinearMap.comp_apply, LinearEquiv.coe_coe]

def chartLMap (q : Nat) : LinearMap (RingHom.id R)
    (LocalL (localChart G U C) q) (LS G U.val q) :=
  rawSectionBaseLinear G.toBase U (L G q)
    (ModuleCat.of (AffineSections G.X U) (LocalL (localChart G U C) q))
    (chartLRawMap G U C q)

private theorem chartLMap_apply (q : Nat) (x : LocalL (localChart G U C) q) :
    chartLMap G U C q x =
      adaptedAugmentedFormsRaw G U C q ((adaptedLocalLEquiv G U C q).symm x) :=
  (rawSectionBaseLinear_apply G.toBase U (L G q)
    (ModuleCat.of (AffineSections G.X U) (LocalL (localChart G U C) q))
    (chartLRawMap G U C q) x).trans (chartLRawMap_apply G U C q x)

theorem chartLMap_bijective (q : Nat) : Function.Bijective (chartLMap G U C q) := by
  have hraw : Function.Bijective (chartLRawMap G U C q) :=
    (adaptedAugmentedFormsRaw_bijective G U C q).comp
      (adaptedLocalLEquiv G U C q).symm.bijective
  exact rawSectionBaseLinear_bijective G.toBase U (L G q)
    (ModuleCat.of (AffineSections G.X U) (LocalL (localChart G U C) q))
    (chartLRawMap G U C q) hraw

theorem chartLMap_smul (q : Nat) (a : AffineSections G.X U)
    (x : LocalL (localChart G U C) q) :
    chartLMap G U C q (SMul.smul a x) =
      functionSMul G (L G q) U a (chartLMap G U C q x) :=
  rawSectionBaseLinear_smul G.toBase U (L G q)
    (ModuleCat.of (AffineSections G.X U) (LocalL (localChart G U C) q))
    (chartLRawMap G U C q) a x

private theorem adaptedLocalLEquiv_reg (q : Nat) (w : LocalM (localChart G U C) q)
    (hw : Membership.mem (LocalL (localChart G U C) q)
      (Projective.CommonResidue.reg R (localChart G U C).P
        (Localization.Away (localChart G U C).t) (localChart G U C).y q w)) :
    adaptedLocalLEquiv G U C q
      (exteriorPower.map q (LogResidueOne.inclusion R (AffineSections G.X U) C.y C.t) w) =
      Subtype.mk _ hw :=
  augmentedFormsEquiv_reg R (AffineSections G.X U) (Localization.Away C.t)
    C.y C.t q C.transverseRegular w hw

theorem chartLMap_reg (q : Nat) (w : LocalM (localChart G U C) q)
    (hw : Membership.mem (LocalL (localChart G U C) q)
      (Projective.CommonResidue.reg R (localChart G U C).P
        (Localization.Away (localChart G U C).t) (localChart G U C).y q w)) :
    chartLMap G U C q (Subtype.mk _ hw) =
      (regToLSheaf G q).app U.val (chartMMap G U C q w) := by
  let e := adaptedLocalLEquiv G U C q
  let z := exteriorPower.map q (LogResidueOne.inclusion R (AffineSections G.X U) C.y C.t) w
  have hz : e z = Subtype.mk _ hw := adaptedLocalLEquiv_reg G U C q w hw
  have hx : e.symm (Subtype.mk _ hw) = z :=
    (congrArg e.symm hz).symm.trans (e.symm_apply_apply z)
  exact (chartLMap_apply G U C q (Subtype.mk _ hw)).trans
    ((congrArg (adaptedAugmentedFormsRaw G U C q) hx).trans
      (adaptedAugmentedFormsRaw_reg G U C q w))

private theorem adaptedAugmentedFormsRaw_left (q : Nat)
    (v : LogCotangent R (AffineSections G.X U)
      (LogResidueOne.boundary (AffineSections G.X U) C.y C.t))
    (w : LogForms R (AffineSections G.X U)
      (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q) :
    adaptedAugmentedFormsRaw G U C (q + 1)
      (logWedgeLeft R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q v w) =
      leftWedgeL G U.val q
        ((omegaLogOneIso G.toBase (pairAugmentedBoundary G)).inv.val.app (op U.val)
          (adaptedAugmentedCotangentRaw G U C v))
        (adaptedAugmentedFormsRaw G U C q w) := by
  exact sheafExteriorComparison_left
    (logCotangentSheaf G.toBase (pairAugmentedBoundary G)) U.val
    (LogCotangent R (AffineSections G.X U)
      (LogResidueOne.boundary (AffineSections G.X U) C.y C.t))
    (adaptedAugmentedCotangentRaw G U C) (adaptedAugmentedFormsRaw G U C)
    (adaptedAugmentedFormsRaw_wedge G U C) q v w

private theorem adaptedLocalLEquiv_logWedge (q : Nat)
    (w : LocalM (localChart G U C) q)
    (hw : Membership.mem (LocalL (localChart G U C) (q + 1))
      (Projective.CommonResidue.logWedge R (localChart G U C).P
        (Localization.Away (localChart G U C).t) (localChart G U C).y
        (localChart G U C).t q w)) :
    adaptedLocalLEquiv G U C (q + 1)
      (logWedgeLeft R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q
        (LogCotangent.dlog R (AffineSections G.X U)
          (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) none)
        (exteriorPower.map q (LogResidueOne.inclusion R (AffineSections G.X U) C.y C.t) w)) =
      Subtype.mk _ hw :=
  augmentedFormsEquiv_logWedge R (AffineSections G.X U) (Localization.Away C.t)
    C.y C.t q C.transverseRegular w hw

private theorem transverseLogSection_eq :
    transverseLogSection G U C =
      (omegaLogOneIso G.toBase (pairAugmentedBoundary G)).inv.val.app (op U.val)
        (logCotangentDlog G.toBase (pairAugmentedBoundary G) (op U.val)
          (adaptedTransverseFrame G U C)) := rfl

theorem chartLMap_logWedge (q : Nat) (w : LocalM (localChart G U C) q)
    (hw : Membership.mem (LocalL (localChart G U C) (q + 1))
      (Projective.CommonResidue.logWedge R (localChart G U C).P
        (Localization.Away (localChart G U C).t) (localChart G U C).y
        (localChart G U C).t q w)) :
    chartLMap G U C (q + 1) (Subtype.mk _ hw) =
      leftWedgeL G U.val q (transverseLogSection G U C)
        ((regToLSheaf G q).app U.val (chartMMap G U C q w)) := by
  let e := adaptedLocalLEquiv G U C (q + 1)
  let v := LogCotangent.dlog R (AffineSections G.X U)
    (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) none
  let z := exteriorPower.map q (LogResidueOne.inclusion R (AffineSections G.X U) C.y C.t) w
  let a := logWedgeLeft R (AffineSections G.X U)
    (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q v z
  have ha : e a = Subtype.mk _ hw := adaptedLocalLEquiv_logWedge G U C q w hw
  have hx : e.symm (Subtype.mk _ hw) = a :=
    (congrArg e.symm ha).symm.trans (e.symm_apply_apply a)
  have hleft :
      (omegaLogOneIso G.toBase (pairAugmentedBoundary G)).inv.val.app (op U.val)
        (adaptedAugmentedCotangentRaw G U C v) = transverseLogSection G U C :=
    (congrArg ((omegaLogOneIso G.toBase (pairAugmentedBoundary G)).inv.val.app (op U.val))
      (adaptedAugmentedCotangentRaw_none G U C)).trans (transverseLogSection_eq G U C).symm
  have hright : adaptedAugmentedFormsRaw G U C q z =
      (regToLSheaf G q).app U.val (chartMMap G U C q w) :=
    adaptedAugmentedFormsRaw_reg G U C q w
  exact (chartLMap_apply G U C (q + 1) (Subtype.mk _ hw)).trans
    ((congrArg (adaptedAugmentedFormsRaw G U C (q + 1)) hx).trans
      ((adaptedAugmentedFormsRaw_left G U C q v z).trans
        (by rw [hleft, hright])))

end AdaptedL

end PartAL

section PartAN

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

section RingTransport

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
  {I : Type} (y : I -> A)

private theorem logFormsBoundaryEquiv_refl_apply (q : Nat) (x : LogForms R A y q) :
    logFormsBoundaryEquiv R A y rfl q x = x := by
  change exteriorPower.map q (LinearMap.id : LinearMap (RingHom.id A)
    (LogCotangent R A y) (LogCotangent R A y)) x = x
  rw [exteriorPower.map_id]
  rfl

variable (B : Type) [CommRing B] [Algebra R B] [Algebra A B]
  [IsScalarTower R A B]

private theorem logFormMap_boundaryEquiv {y' : I -> A} (h : y = y')
    (q : Nat) (x : LogForms R A y q) :
    logFormMap R A y' B q (logFormsBoundaryEquiv R A y h q x) =
      logFormsBoundaryEquiv R B (fun i => algebraMap A B (y i))
        (congrArg (fun u : I -> A => fun i => algebraMap A B (u i)) h) q
        (logFormMap R A y B q x) := by
  subst y'
  simp only [logFormsBoundaryEquiv_refl_apply]

end RingTransport

section RingEquivalence

variable (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] (e : AlgEquiv R A B) {I : Type} (y : I -> A)

private def logFormsRingEquiv (q : Nat) :
    LinearEquiv (RingHom.id R) (LogForms R A y q)
      (LogForms R B (fun i => e (y i)) q) := by
  letI : Algebra A B := e.toRingHom.toAlgebra
  letI : Algebra B A := e.symm.toRingHom.toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' (by
    ext r
    exact (e.commutes r).symm)
  letI : IsScalarTower R B A := IsScalarTower.of_algebraMap_eq' (by
    ext r
    exact (e.symm.commutes r).symm)
  letI : IsScalarTower A B A := IsScalarTower.of_algebraMap_eq' (by
    ext a
    exact (e.symm_apply_apply a).symm)
  letI : IsScalarTower B A B := IsScalarTower.of_algebraMap_eq' (by
    ext b
    exact (e.apply_symm_apply b).symm)
  let h : (fun i => e.symm (e (y i))) = y := funext (fun i => e.symm_apply_apply (y i))
  let f := (logFormMap R A y B q).restrictScalars R
  let g :=
    ((logFormsBoundaryEquiv R A (fun i => e.symm (e (y i))) h q).toLinearMap.restrictScalars R).comp
    ((logFormMap R B (fun i => e (y i)) A q).restrictScalars R)
  refine LinearEquiv.ofLinearMap f g ?_ ?_
  next =>
    apply LinearMap.ext
    intro x
    change logFormMap R A y B q
      (logFormsBoundaryEquiv R A (fun i => e.symm (e (y i))) h q
        (logFormMap R B (fun i => e (y i)) A q x)) = x
    rw [logFormMap_boundaryEquiv R A (fun i => e.symm (e (y i))) B h q]
    have hh := LinearMap.congr_fun
      (logFormMap_comp R B (fun i => e (y i)) A B q) x
    simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearEquiv.coe_coe, logFormMap_self, LinearMap.id_apply,
      Algebra.algebraMap_self, RingHom.id_apply, RingHom.algebraMap_toAlgebra,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv] using hh
  next =>
    apply LinearMap.ext
    intro x
    have hh := LinearMap.congr_fun (logFormMap_comp R A y B A q) x
    simpa only [f, g, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearEquiv.coe_coe, logFormMap_self, LinearMap.id_apply,
      Algebra.algebraMap_self, RingHom.id_apply, RingHom.algebraMap_toAlgebra,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv] using hh

private theorem logFormsRingEquiv_smul (q : Nat) (a : A) (x : LogForms R A y q) :
    logFormsRingEquiv R A B e y q (SMul.smul a x) =
      SMul.smul (e a) (logFormsRingEquiv R A B e y q x) := by
  letI : Algebra A B := e.toRingHom.toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' (by
    ext r
    exact (e.commutes r).symm)
  change logFormMap R A y B q (HSMul.hSMul a x) =
    HSMul.hSMul (algebraMap A B a) (logFormMap R A y B q x)
  rw [map_smul, algebraMap_smul]

end RingEquivalence

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
  (U : G.X.affineOpens) (C : AdaptedChartOn G U)

private instance transverseInclusionClosed : IsClosedImmersion (closedInclusion G.transverse) := by
  dsimp [closedInclusion, Scheme.IdealSheafData.subschemeFunctor]
  infer_instance

private def divisorAffineOpen : G.transverse.subscheme.affineOpens :=
  Subtype.mk ((TopologicalSpace.Opens.map (closedInclusion G.transverse).base).obj U.val)
    (U.property.preimage (closedInclusion G.transverse))

private instance divisorAffineOpenAlgebra :
    Algebra R (AffineSections G.transverse.subscheme (divisorAffineOpen G U)) :=
  affineDivisorSectionsAlgebra G U

local instance adaptedNBaseAlgebra : Algebra R (AffineSections G.X U) :=
  (baseOn (beta G) U).toAlgebra

private instance adaptedLocalNModule (q : Nat) :
    Module (AffineSections G.X U) (LocalN (localChart G U C) q) :=
  inferInstanceAs (Module (localChart G U C).P (LocalN (localChart G U C) q))

private instance adaptedLocalNScalarTower (q : Nat) :
    IsScalarTower R (AffineSections G.X U) (LocalN (localChart G U C) q) :=
  inferInstanceAs (IsScalarTower R (localChart G U C).P (LocalN (localChart G U C) q))

private theorem divisorAffineOpen_base :
    algebraMap R (AffineSections G.transverse.subscheme (divisorAffineOpen G U)) =
      baseOn (baseScalarMap
        (CategoryStruct.comp (closedInclusion G.transverse) G.toBase))
        (divisorAffineOpen G U) := rfl

private theorem sectionFunctionSMul_base (F : G.X.Modules) (r : R)
    (x : Sec G F U.val) :
    functionSMul G F U (baseOn (beta G) U r) x = HSMul.hSMul r x :=
  (baseLinear_smul G.toBase F U.val r x).symm

private def divisorAlgEquiv :
    AlgEquiv R (LocalDivRing (localChart G U C)) (AffineDivisorSections G U) :=
  AlgEquiv.ofBijective (divisorRingMap G U C) (divisorRingMap_bijective G U C)

private theorem divisorAlgEquiv_mk (a : AffineSections G.X U) :
    divisorAlgEquiv G U C (Ideal.Quotient.mk (Ideal.span {C.t}) a) =
      restrictFunctionToD G U a :=
  divisorRingMap_mk G U C a

private def divisorLabelIndex (i : Fin C.r) : Fin (Nat.card G.J) :=
  Finite.equivFin G.J (C.labels i)

private theorem divisorLabelIndex_injective : Function.Injective (divisorLabelIndex G U C) :=
  (Finite.equivFin G.J).injective.comp C.labels.injective

private def divisorChartY (i : Fin C.r) : AffineDivisorSections G U :=
  divisorAlgEquiv G U C (Ideal.Quotient.mk (Ideal.span {C.t}) (C.y i))

private def divisorFullY (j : Fin (Nat.card G.J)) : AffineDivisorSections G U := by
  classical
  exact if h : Membership.mem (Set.range (divisorLabelIndex G U C)) j then
    divisorChartY G U C h.choose else 1

private theorem divisorFullY_image (i : Fin C.r) :
    divisorFullY G U C (divisorLabelIndex G U C i) = divisorChartY G U C i := by
  classical
  simp only [divisorFullY, dite_eq_left (Set.mem_range_self i)]
  congr 1
  exact divisorLabelIndex_injective G U C (Exists.choose_spec (Set.mem_range_self i))

private theorem divisorFullY_omitted (j : Fin (Nat.card G.J))
    (hj : Not (Membership.mem (Set.range (divisorLabelIndex G U C)) j)) :
    divisorFullY G U C j = 1 := by
  classical
  exact dite_eq_right hj

private theorem divisorChartY_regular (i : Fin C.r) :
    Function.Injective (fun a : AffineDivisorSections G U => divisorChartY G U C i * a) := by
  intro a b hab
  apply (divisorAlgEquiv G U C).symm.injective
  apply adapted_boundary_regular_on_quotient G U C i
  have h := congrArg (divisorAlgEquiv G U C).symm hab
  simpa only [map_mul, divisorChartY, AlgEquiv.symm_apply_apply] using h

private theorem divisorFullY_regular (j : Fin (Nat.card G.J)) :
    Function.Injective (fun a : AffineDivisorSections G U => divisorFullY G U C j * a) := by
  classical
  by_cases hj : Membership.mem (Set.range (divisorLabelIndex G U C)) j
  next =>
    choose i hi using hj
    subst j
    rw [divisorFullY_image]
    exact divisorChartY_regular G U C i
  next =>
    rw [divisorFullY_omitted G U C j hj]
    intro a b hab
    simpa only [one_mul] using hab

private theorem divisorFullY_ideal (j : Fin (Nat.card G.J)) :
    ((pairDivisorBoundary G).component ((Finite.equivFin G.J).symm j)).val.ideal
        (divisorAffineOpen G U) = Ideal.span {divisorFullY G U C j} := by
  classical
  have hideal : ((G.boundary ((Finite.equivFin G.J).symm j)).comap
      (closedInclusion G.transverse)).ideal (divisorAffineOpen G U) =
      ((G.boundary ((Finite.equivFin G.J).symm j)).ideal U).map
        (restrictFunctionToD G U) := by
    simpa only [divisorAffineOpen, restrictFunctionToD, Scheme.Hom.appLE_eq_app] using
      ideal_comap_affine (G.boundary ((Finite.equivFin G.J).symm j))
        (closedInclusion G.transverse) U (divisorAffineOpen G U) le_rfl
  change ((G.boundary ((Finite.equivFin G.J).symm j)).comap
      (closedInclusion G.transverse)).ideal (divisorAffineOpen G U) = _
  rw [hideal]
  by_cases hj : Membership.mem (Set.range (divisorLabelIndex G U C)) j
  next =>
    choose i hi using hj
    subst j
    rw [divisorFullY_image]
    simp only [divisorLabelIndex, Equiv.symm_apply_apply]
    rw [C.boundaryIdeal i, Ideal.map_span, Set.image_singleton]
    congr 1
    congr 1
    exact (divisorAlgEquiv_mk G U C (C.y i)).symm
  next =>
    have hj' : Not (Membership.mem (Set.range C.labels) ((Finite.equivFin G.J).symm j)) := by
      intro hjLabel
      choose i hi using hjLabel
      apply hj
      refine Exists.intro i ?_
      exact (congrArg (Finite.equivFin G.J) hi).trans ((Finite.equivFin G.J).apply_symm_apply j)
    rw [C.omittedIdeal _ hj', Ideal.map_top, divisorFullY_omitted G U C j hj,
      Ideal.span_singleton_one]

private def divisorRelabelEquiv (q : Nat) :
    LinearEquiv (RingHom.id (AffineDivisorSections G U))
      (LogForms R (AffineDivisorSections G U) (divisorChartY G U C) q)
      (LogForms R (AffineDivisorSections G U) (divisorFullY G U C) q) :=
  relabelFormsEquiv R (AffineDivisorSections G U) (divisorChartY G U C)
    (divisorFullY G U C) (divisorLabelIndex G U C)
    (divisorLabelIndex_injective G U C) (divisorFullY_image G U C)
    (divisorFullY_omitted G U C) q

private def divisorFormTransport (q : Nat) :
    LinearEquiv (RingHom.id R) (LocalN (localChart G U C) q)
      (LogForms R (AffineDivisorSections G U) (divisorChartY G U C) q) :=
  logFormsRingEquiv R (LocalDivRing (localChart G U C)) (AffineDivisorSections G U)
    (divisorAlgEquiv G U C)
    (fun i => Ideal.Quotient.mk (Ideal.span {C.t}) (C.y i)) q

private def chartNFunction (q : Nat) (x : LocalN (localChart G U C) q) :
    (N G q).val.obj (op U.val) :=
  logAffineSectionMap (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
    (pairDivisorBoundary G) (divisorAffineOpen G U) (divisorAffineOpen_base G U)
    (divisorFullY G U C)
    (divisorFullY_ideal G U C) (divisorFullY_regular G U C) q
    (divisorRelabelEquiv G U C q (divisorFormTransport G U C q x))

private theorem chartNFunction_add (q : Nat) (x y : LocalN (localChart G U C) q) :
    chartNFunction G U C q (x + y) = chartNFunction G U C q x + chartNFunction G U C q y := by
  simp only [chartNFunction, map_add]

private theorem chartNFunction_smul (q : Nat) (a : AffineSections G.X U)
    (x : LocalN (localChart G U C) q) :
    chartNFunction G U C q (SMul.smul a x) =
      functionSMul G (N G q) U a (chartNFunction G U C q x) := by
  letI : Module (AffineDivisorSections G U)
      ((divisorLogSheaf G q).val.obj (op (divisorAffineOpen G U).val)) :=
    ((divisorLogSheaf G q).val.obj (op (divisorAffineOpen G U).val)).isModule
  let aD := divisorAlgEquiv G U C (Ideal.Quotient.mk (Ideal.span {C.t}) a)
  let T := divisorFormTransport G U C q
  let K := divisorRelabelEquiv G U C q
  let S := logAffineSectionMap
    (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
    (pairDivisorBoundary G) (divisorAffineOpen G U) (divisorAffineOpen_base G U)
    (divisorFullY G U C)
    (divisorFullY_ideal G U C) (divisorFullY_regular G U C) q
  have hT : T (SMul.smul a x) = HSMul.hSMul aD (T x) :=
    logFormsRingEquiv_smul R (LocalDivRing (localChart G U C)) (AffineDivisorSections G U)
      (divisorAlgEquiv G U C)
      (fun i => Ideal.Quotient.mk (Ideal.span {C.t}) (C.y i)) q
      (Ideal.Quotient.mk (Ideal.span {C.t}) a) x
  have hK := K.map_smul aD (T x)
  have hS := logAffineSectionMap_smul
    (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
    (pairDivisorBoundary G) (divisorAffineOpen G U) (divisorAffineOpen_base G U)
    (divisorFullY G U C)
    (divisorFullY_ideal G U C) (divisorFullY_regular G U C) q aD (K (T x))
  calc
    _ = S (K (HSMul.hSMul aD (T x))) := congrArg (fun z => S (K z)) hT
    _ = S (HSMul.hSMul aD (K (T x))) := congrArg S hK
    _ = HSMul.hSMul aD
        (show (divisorLogSheaf G q).val.obj (op (divisorAffineOpen G U).val) from
          S (K (T x))) := hS
    _ = _ := by
      change HSMul.hSMul aD _ = HSMul.hSMul (restrictFunctionToD G U a) _
      exact congrArg (fun c => HSMul.hSMul c
        (show (divisorLogSheaf G q).val.obj (op (divisorAffineOpen G U).val) from
          S (K (T x)))) (divisorAlgEquiv_mk G U C a)

private theorem chartNFunction_bijective (q : Nat) :
    Function.Bijective (chartNFunction G U C q) :=
  (logAffineSectionMap_bijective
    (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
    (pairDivisorBoundary G) (divisorAffineOpen G U) (divisorAffineOpen_base G U)
    (divisorFullY G U C)
    (divisorFullY_ideal G U C) (divisorFullY_regular G U C) q).comp
    ((divisorRelabelEquiv G U C q).bijective.comp
      (divisorFormTransport G U C q).bijective)

private theorem chartNFunction_base_smul (q : Nat) (r : R)
    (x : LocalN (localChart G U C) q) :
    chartNFunction G U C q (HSMul.hSMul r x) =
      HSMul.hSMul r
        (show NS G U.val q from chartNFunction G U C q x) := by
  have hx : HSMul.hSMul ((baseOn (beta G) U) r) x = HSMul.hSMul r x :=
    IsScalarTower.algebraMap_smul (AffineSections G.X U) r x
  exact (congrArg (chartNFunction G U C q) hx.symm).trans
    ((chartNFunction_smul G U C q ((baseOn (beta G) U) r) x).trans
      (sectionFunctionSMul_base G U (N G q) r
        (show NS G U.val q from chartNFunction G U C q x)))

def chartNMap (q : Nat) : LinearMap (RingHom.id R)
    (LocalN (localChart G U C) q) (NS G U.val q) where
  toFun := chartNFunction G U C q
  map_add' := chartNFunction_add G U C q
  map_smul' r x := chartNFunction_base_smul G U C q r x

theorem chartNMap_bijective (q : Nat) : Function.Bijective (chartNMap G U C q) :=
  chartNFunction_bijective G U C q

theorem chartNMap_smul (q : Nat) (a : AffineSections G.X U)
    (x : LocalN (localChart G U C) q) :
    chartNMap G U C q (SMul.smul a x) =
      functionSMul G (N G q) U a (chartNMap G U C q x) :=
  chartNFunction_smul G U C q a x

end PartAN

end Projective.CommonResidue.GeometricSNC


noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

private theorem bUnitOfEqualPrincipal {A : Type} [CommRing A] (x y : A)
    (hy : Function.Injective (fun a : A => y * a))
    (h : Ideal.span ({x} : Set A) = Ideal.span {y}) :
    exists u : Units A, x = u.val * y := by
  have hx : Membership.mem (Ideal.span ({y} : Set A)) x := by
    rw [<- h]
    exact Ideal.subset_span (Set.mem_singleton x)
  have hy' : Membership.mem (Ideal.span ({x} : Set A)) y := by
    rw [h]
    exact Ideal.subset_span (Set.mem_singleton y)
  choose a ha using Ideal.mem_span_singleton.mp hx
  choose b hb using Ideal.mem_span_singleton.mp hy'
  have hab : a * b = 1 := by
    apply hy
    calc
      y * (a * b) = (y * a) * b := (mul_assoc _ _ _).symm
      _ = x * b := congrArg (fun c => c * b) ha.symm
      _ = y := hb.symm
      _ = y * 1 := (mul_one _).symm
  let u : Units A :=
    { val := a
      inv := b
      val_inv := hab
      inv_val := (mul_comm b a).trans hab }
  exact Exists.intro u (ha.trans (mul_comm y a))

private def bRestrictionAlg {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) :
    AlgHom R (localChart G U C).P (localChart G V C').P where
  toRingHom := (G.X.presheaf.map (homOfLE h).op).hom
  commutes' r := by
    have hrho : (G.X.presheaf.map (homOfLE h).op).hom.comp (baseOn (beta G) U) =
        baseOn (beta G) V := by
      dsimp [baseOn]
      rw [<- RingHom.comp_assoc, <- CommRingCat.hom_comp,
        <- CategoryTheory.Functor.map_comp] <;> rfl
    exact congrArg (fun f : RingHom R (AffineSections G.X V) => f r) hrho

private def bBoundaryTarget {U V : G.X.affineOpens}
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (i : Fin C.r) :
    Option (Fin C'.r) := by
  classical
  exact if hj : exists j : Fin C'.r, C'.labels j = C.labels i then
    some (Classical.choose hj) else none

private theorem bBoundaryTarget_some {U V : G.X.affineOpens}
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V)
    (i : Fin C.r) (j : Fin C'.r) :
    bBoundaryTarget G C C' i = some j <-> C'.labels j = C.labels i := by
  classical
  by_cases hj : exists k : Fin C'.r, C'.labels k = C.labels i
  next =>
    rw [bBoundaryTarget, dite_eq_left hj]
    constructor
    next =>
      intro e
      have hkj : Classical.choose hj = j := Option.some.inj e
      simpa only [hkj] using Classical.choose_spec hj
    next =>
      intro e
      exact congrArg Option.some (C'.labels.injective ((Classical.choose_spec hj).trans e.symm))
  next =>
    rw [bBoundaryTarget, dite_eq_right hj]
    constructor
    next => intro e; cases e
    next => intro e; exact False.elim (hj (Exists.intro j e))

private theorem bBoundaryUnit_exists {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (i : Fin C.r) :
    exists u : Units (AffineSections G.X V),
      (show AffineSections G.X V from bRestrictionAlg G h C C' (C.y i)) = u.val *
        (match bBoundaryTarget G C C' i with | none => 1 | some j => C'.y j) := by
  classical
  have hs : Ideal.span ({bRestrictionAlg G h C C' (C.y i)} :
      Set (AffineSections G.X V)) = (G.boundary (C.labels i)).ideal V := by
    calc
      _ = (Ideal.span {C.y i}).map
          (G.X.presheaf.map (homOfLE h).op).hom := by
        rw [Ideal.map_span, Set.image_singleton]
        rfl
      _ = ((G.boundary (C.labels i)).ideal U).map
          (G.X.presheaf.map (homOfLE h).op).hom :=
        congrArg (Ideal.map (G.X.presheaf.map (homOfLE h).op).hom)
          (C.boundaryIdeal i).symm
      _ = _ := (G.boundary (C.labels i)).map_ideal (U := V) (V := U) h
  cases ht : bBoundaryTarget G C C' i with
  | some j =>
      have hj := (bBoundaryTarget_some G C C' i j).mp ht
      have hs' : Ideal.span ({bRestrictionAlg G h C C' (C.y i)} :
          Set (AffineSections G.X V)) = Ideal.span {C'.y j} :=
        hs.trans ((congrArg (fun k => (G.boundary k).ideal V) hj.symm).trans
          (C'.boundaryIdeal j))
      exact bUnitOfEqualPrincipal _ _ (adapted_boundary_regular G V C' j) hs'
  | none =>
      have hj : Not (Membership.mem (Set.range C'.labels) (C.labels i)) := by
        intro e
        choose j hj using e
        have he := (bBoundaryTarget_some G C C' i j).mpr hj
        rw [ht] at he
        cases he
      have hu : IsUnit (bRestrictionAlg G h C C' (C.y i)) := by
        apply Ideal.span_singleton_eq_top.mp
        exact hs.trans (C'.omittedIdeal _ hj)
      choose u hu using hu
      exact Exists.intro u (by simpa only [mul_one] using hu.symm)

private theorem bTransverseUnit_exists {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) :
    exists u : Units (AffineSections G.X V),
      (show AffineSections G.X V from bRestrictionAlg G h C C' C.t) = u.val * C'.t := by
  apply bUnitOfEqualPrincipal _ _ C'.transverseRegular
  calc
    _ = (Ideal.span {C.t}).map (G.X.presheaf.map (homOfLE h).op).hom := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    _ = (G.transverse.ideal U).map (G.X.presheaf.map (homOfLE h).op).hom :=
      congrArg (Ideal.map (G.X.presheaf.map (homOfLE h).op).hom) C.transverseIdeal.symm
    _ = G.transverse.ideal V := G.transverse.map_ideal (U := V) (V := U) h
    _ = _ := C'.transverseIdeal

def chartRestriction {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) :
    LocalChartMap (localChart G U C) (localChart G V C') where
  phi := bRestrictionAlg G h C C'
  boundary :=
    { target := bBoundaryTarget G C C'
      unit := fun i => Classical.choose (bBoundaryUnit_exists G h C C' i)
      equation := by
        intro i
        refine (Classical.choose_spec (bBoundaryUnit_exists G h C C' i)).trans ?_
        apply congrArg (fun z : AffineSections G.X V =>
          (Classical.choose (bBoundaryUnit_exists G h C C' i)).val * z)
        cases bBoundaryTarget G C C' i <;> rfl }
  transverseUnit := Classical.choose (bTransverseUnit_exists G h C C')
  transverseEquation := Classical.choose_spec (bTransverseUnit_exists G h C C')

theorem chartRestriction_phi {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (a : (localChart G U C).P) :
    (chartRestriction G h C C').phi a = G.X.presheaf.map (homOfLE h).op a := rfl

theorem chartRestriction_target {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (i : Fin C.r) (j : Fin C'.r) :
    (chartRestriction G h C C').boundary.target i = some j <-> C'.labels j = C.labels i :=
  bBoundaryTarget_some G C C' i j

section BRestrictionSections

local instance bSectionModule {X : Scheme} (F : X.Modules) (U : X.Opens) :
    Module (X.presheaf.obj (op U)) (F.val.obj (op U)) := (F.val.obj (op U)).isModule

theorem adaptedTwistFrame_restrict {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (s : Nat) :
    (cartierTwist (pairTwistData G) s).val.map (homOfLE h).op (adaptedTwistFrame G U C s) =
      SMul.smul ((Inv.inv (chartRestriction G h C C').transverseUnit).val ^ s)
        (adaptedTwistFrame G V C' s) := by
  let v : Units (AffineSections G.X V) :=
    (chartRestriction G h C C').transverseUnit
  let e := cartierTwist_affine (pairTwistData G) V C'.t
    C'.transverseIdeal C'.transverseRegular s
  let eV := ((SheafOfModules.evaluation (G.X.ringCatSheaf.over V.val)
    (op (Over.mk (CategoryStruct.id V.val)))).mapIso e).toLinearEquiv
  apply eV.injective
  change eV ((cartierTwist (pairTwistData G) s).val.map (homOfLE h).op
    (adaptedTwistFrame G U C s)) =
      eV (HSMul.hSMul ((Inv.inv v).val ^ s) (adaptedTwistFrame G V C' s))
  have hv : G.X.presheaf.map (homOfLE h).op C.t = v.val * C'.t :=
    (chartRestriction G h C C').transverseEquation
  have ht := cartierTwist_affine_transition (pairTwistData G) U V h C.t C'.t v
    C.transverseIdeal C'.transverseIdeal C.transverseRegular C'.transverseRegular hv s 1
  have he : eV (adaptedTwistFrame G V C' s) = (1 : AffineSections G.X V) := by
    exact congrArg (fun f : Quiver.Hom (SheafOfModules.unit (G.X.ringCatSheaf.over V.val))
      (SheafOfModules.unit (G.X.ringCatSheaf.over V.val)) =>
        f.val.app (op (Over.mk (CategoryStruct.id V.val)))
          (1 : AffineSections G.X V)) e.inv_hom_id
  rw [map_smul, he]
  change (show AffineSections G.X V from
    e.hom.val.app (op (Over.mk (CategoryStruct.id V.val)))
      ((cartierTwist (pairTwistData G) s).val.map (homOfLE h).op
        (adaptedTwistFrame G U C s))) = (Inv.inv v).val ^ s * 1
  simpa only [map_one, mul_one, e, adaptedTwistFrame, Units.inv_eq_val_inv] using ht

local instance bAdaptedAlgebra (U : G.X.affineOpens) : Algebra R (AffineSections G.X U) :=
  (baseOn (beta G) U).toAlgebra

private theorem bAdaptedFrame_value (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (i : Fin C.r) :
    (adaptedLogFrame G U C i).value = C.y i := by
  change G.X.presheaf.map (CategoryStruct.id (op U.val)) (C.y i) = C.y i
  rw [CategoryTheory.Functor.map_id] <;> rfl

private def bChartCotangent (U : G.X.affineOpens) (C : AdaptedChartOn G U) :
    LinearMap (RingHom.id (AffineSections G.X U))
      (LogCotangent R (localChart G U C).P (localChart G U C).y)
      ((logCotangentSheaf G.toBase (pairLogBoundary G)).val.obj (op U.val)) :=
  adaptedMCotangentRaw G U C

private theorem bChartCotangent_d (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (a : AffineSections G.X U) :
    bChartCotangent G U C (LogCotangent.d R (localChart G U C).P
      (localChart G U C).y a) =
      logCotangentD G.toBase (pairLogBoundary G) (op U.val) a := by
  exact adaptedMCotangentRaw_d G U C a

private theorem bChartCotangent_dlog (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (i : Fin C.r) :
    bChartCotangent G U C (LogCotangent.dlog R (localChart G U C).P
      (localChart G U C).y i) =
      logCotangentDlog G.toBase (pairLogBoundary G) (op U.val)
        (adaptedLogFrame G U C i) := by
  exact adaptedMCotangentRaw_dlog G U C i

private theorem bChartCotangent_generator (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (v : Sum (AffineSections G.X U) (Fin C.r)) :
    bChartCotangent G U C (logDifferentialGenerator R (localChart G U C).P
      (localChart G U C).y v) = adaptedLogSlot G U C v := by
  cases v with
  | inl a => exact bChartCotangent_d G U C a
  | inr i => exact bChartCotangent_dlog G U C i

private def bChartMLinear (U : G.X.affineOpens) (C : AdaptedChartOn G U) (q : Nat) :
    LinearMap (RingHom.id (AffineSections G.X U)) (LocalM (localChart G U C) q)
      ((M G q).val.obj (op U.val)) where
  toFun := chartMMap G U C q
  map_add' := (chartMMap G U C q).map_add
  map_smul' a x := chartMMap_smul G U C q a x

private theorem bChartM_hsmul (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : AffineSections G.X U) (x : LocalM (localChart G U C) q) :
    (show (M G q).val.obj (op U.val) from
      chartMMap G U C q (HSMul.hSMul a x)) =
      HSMul.hSMul a (show (M G q).val.obj (op U.val) from chartMMap G U C q x) :=
  chartMMap_smul G U C q a x

private theorem bAlternating_wedge
    {A T N : Type} [CommRing A] [AddCommGroup T] [Module A T]
    [AddCommGroup N] [Module A N] (q : Nat)
    (f : AlternatingMap A T N (Fin q)) (v : Fin q -> T) :
    exteriorPower.alternatingMapLinearEquiv f
      ((exteriorPower.alternatingMapLinearEquiv.symm
        (LinearMap.id : LinearMap (RingHom.id A)
          (ExteriorAlgebra.exteriorPower A q T) (ExteriorAlgebra.exteriorPower A q T)))
            v) = f v := by
  have hf := congrArg (fun a : AlternatingMap A T N (Fin q) => a v)
    (exteriorPower.alternatingMapLinearEquiv.symm_apply_apply f)
  simpa only [exteriorPower.alternatingMapLinearEquiv_symm_apply,
    LinearMap.compAlternatingMap_apply, LinearMap.id_apply] using hf

private theorem bWeighted_asWedge (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : AffineSections G.X U)
    (v : Fin q -> Sum (AffineSections G.X U) (Fin C.r)) :
    weightedLogWedge R (localChart G U C).P (localChart G U C).y q a v =
      HSMul.hSMul a (wedgeFin q
        (Function.comp (logDifferentialGenerator R (localChart G U C).P
          (localChart G U C).y) v)) := by
  simp only [weightedLogWedge, wedgeFin,
    exteriorPower.alternatingMapLinearEquiv_symm_apply,
    LinearMap.compAlternatingMap_apply, LinearMap.id_apply]

private theorem bChartM_wedge (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (v : Fin q -> LogCotangent R (localChart G U C).P (localChart G U C).y) :
    chartMMap G U C q (wedgeFin q v) =
      sheafExteriorSection (logCotangentSheaf G.toBase (pairLogBoundary G)) q (op U.val)
        (fun i => bChartCotangent G U C (v i)) := by
  have hw := (adaptedMFormsRaw_chartMMap G U C q
    (sncWedge (AffineSections G.X U) q v)).symm.trans
      (adaptedMFormsRaw_wedge G U C q v)
  simp only [wedgeFin, exteriorPower.alternatingMapLinearEquiv_symm_apply,
    LinearMap.compAlternatingMap_apply, LinearMap.id_apply, bChartCotangent]
  change (show (M G q).val.obj (op U.val) from
    chartMMap G U C q (sncWedge (AffineSections G.X U) q v)) =
      sheafExteriorSection (logCotangentSheaf G.toBase (pairLogBoundary G)) q (op U.val)
        (fun i => adaptedMCotangentRaw G U C (v i))
  exact hw

private def bOmittedFrame (V : G.X.affineOpens) (C' : AdaptedChartOn G V)
    (j : G.J) (hj : Not (Membership.mem (Set.range C'.labels) j)) :
    LogFrame (pairLogBoundary G) V.val where
  label := Finite.equivFin G.J j
  domain := V
  equation := 1
  ideal := by
    simpa only [pairLogBoundary, Equiv.symm_apply_apply, Ideal.span_singleton_one] using
      C'.omittedIdeal j hj
  regular := by intro a b hab; simpa only [one_mul] using hab
  contains := le_rfl

private theorem bOmittedFrame_value (V : G.X.affineOpens) (C' : AdaptedChartOn G V)
    (j : G.J) (hj : Not (Membership.mem (Set.range C'.labels) j)) :
    (bOmittedFrame G V C' j hj).value = 1 := by
  change G.X.presheaf.map (CategoryStruct.id (op V.val)) (1 : AffineSections G.X V) = 1
  exact map_one _

private theorem bAdaptedSlot_restrict {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V)
    (a : Sum (AffineSections G.X U) (Fin C.r)) :
    (logCotangentSheaf G.toBase (pairLogBoundary G)).val.map (homOfLE h).op
      (adaptedLogSlot G U C a) =
        bChartCotangent G V C' (slot (chartRestriction G h C C').boundary a) := by
  let f := chartRestriction G h C C'
  let d := logCotangentDerivation G.toBase (pairLogBoundary G)
  cases a with
  | inl a =>
      change (logCotangentSheaf G.toBase (pairLogBoundary G)).val.map (homOfLE h).op
        (d.ordinary.d a) = _
      refine (logCotangentD_map_local G.toBase (pairLogBoundary G)
        (homOfLE h).op a).trans ?_
      exact (bChartCotangent_d G V C'
        ((chartRestriction G h C C').phi a)).symm
  | inr i =>
      change (logCotangentSheaf G.toBase (pairLogBoundary G)).val.map (homOfLE h).op
        (d.logValue (op U.val) (adaptedLogFrame G U C i)) = _
      refine (logCotangentDlog_map_local G.toBase (pairLogBoundary G)
        (homOfLE h).op (adaptedLogFrame G U C i)).trans ?_
      cases ht : f.boundary.target i with
      | some j =>
          have hj : C'.labels j = C.labels i :=
            (chartRestriction_target G h C C' i j).mp ht
          have he : ((adaptedLogFrame G U C i).restrict h).value =
              (show Units (AffineSections G.X V) from f.boundary.unit i).val *
                (adaptedLogFrame G V C' j).value := by
            rw [LogFrame.value_restrict, bAdaptedFrame_value, bAdaptedFrame_value]
            have he := f.boundary.equation i
            rw [ht] at he
            exact he
          have hu := d.unitChange (op V.val) ((adaptedLogFrame G U C i).restrict h)
            (adaptedLogFrame G V C' j)
            (congrArg (Finite.equivFin G.J) hj.symm) (f.boundary.unit i) he
          rw [slot, ht, map_add, map_smul, bChartCotangent_dlog, bChartCotangent_d]
          exact hu
      | none =>
          have hj : Not (Membership.mem (Set.range C'.labels) (C.labels i)) := by
            intro he
            choose j he using he
            have hs := (chartRestriction_target G h C C' i j).mpr he
            rw [show (chartRestriction G h C C').boundary.target i = none from ht] at hs
            cases hs
          let g := bOmittedFrame G V C' (C.labels i) hj
          have he : ((adaptedLogFrame G U C i).restrict h).value =
              (show Units (AffineSections G.X V) from f.boundary.unit i).val * g.value := by
            rw [LogFrame.value_restrict, bAdaptedFrame_value, bOmittedFrame_value]
            have he := f.boundary.equation i
            rw [ht] at he
            exact he
          have hg : d.logValue (op V.val) g = 0 := by
            have hg := d.boundary (op V.val) g
            rw [bOmittedFrame_value, one_smul, d.ordinary.d_one] at hg
            exact hg
          have hu := d.unitChange (op V.val) ((adaptedLogFrame G U C i).restrict h)
            g rfl (f.boundary.unit i) he
          rw [hg, zero_add] at hu
          rw [slot, ht, zero_add, map_smul, bChartCotangent_d]
          exact hu

theorem chartMMap_restrict {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (q : Nat)
    (a : LocalM (localChart G U C) q) :
    (M G q).presheaf.map (homOfLE h).op (chartMMap G U C q a) =
      chartMMap G V C' q ((chartRestriction G h C C').pullM q a) := by
  induction a using logForms_induction R (localChart G U C).P (localChart G U C).y q with
  | hz => simp only [map_zero]
  | ha a b ha hb => simp only [map_add, ha, hb]
  | hv a v =>
      rw [chartMMap_generator]
      change (M G q).val.map (homOfLE h).op
        (HSMul.hSMul a (sheafExteriorSection
          (logCotangentSheaf G.toBase (pairLogBoundary G)) q (op U.val)
            (fun j => adaptedLogSlot G U C (v j)))) = _
      rw [PresheafOfModules.map_smul]
      refine (congrArg (fun z : (M G q).val.obj (op V.val) =>
        HSMul.hSMul (G.X.presheaf.map (homOfLE h).op a) z)
        (sheafExteriorSection_restrict
          (logCotangentSheaf G.toBase (pairLogBoundary G)) q (homOfLE h).op
          (fun j => adaptedLogSlot G U C (v j)))).trans ?_
      have hp := pull_generator (chartRestriction G h C C').boundary
        (localChart G V C').boundary_regular q a v
      change (chartRestriction G h C C').pullM q
        (weightedLogWedge R (localChart G U C).P (localChart G U C).y q a v) = _ at hp
      rw [hp]
      refine Eq.trans ?_ (bChartM_hsmul G V C' q
        ((chartRestriction G h C C').phi a)
        (wedgeFin q (fun j => slot (chartRestriction G h C C').boundary (v j)))).symm
      apply congrArg (fun z : (M G q).val.obj (op V.val) =>
        HSMul.hSMul (G.X.presheaf.map (homOfLE h).op a) z)
      refine Eq.trans ?_ (bChartM_wedge G V C' q
        (fun j => slot (chartRestriction G h C C').boundary (v j))).symm
      apply congrArg (sheafExteriorSection (logCotangentSheaf G.toBase (pairLogBoundary G))
        q (op V.val))
      funext j
      exact bAdaptedSlot_restrict G h C C' (v j)

private theorem bTensor_smul_left_right {X : Scheme} (F H : X.Modules) (W : X.Opens)
    (a : X.presheaf.obj (op W)) (x : F.val.obj (op W)) (y : H.val.obj (op W)) :
    sheafTensorSection F H (op W) x (HSMul.hSMul a y) =
      sheafTensorSection F H (op W) (HSMul.hSMul a x) y := by
  change ((sheafTensorBilinearEquiv F H (sheafTensor F H)
    (CategoryStruct.id _)).val (op W) x) (HSMul.hSMul a y) =
    ((sheafTensorBilinearEquiv F H (sheafTensor F H)
      (CategoryStruct.id _)).val (op W) (HSMul.hSMul a x)) y
  rw [map_smul, map_smul] <;> rfl

theorem chartPoleMap_restrict {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (q s : Nat)
    (a : LocalM (localChart G U C) q) :
    (PoleSheaf G q s).presheaf.map (homOfLE h).op (chartPoleMap G U C q s a) =
      chartPoleMap G V C' q s
        (SMul.smul ((Inv.inv (chartRestriction G h C C').transverseUnit).val ^ s)
          ((chartRestriction G h C C').pullM q a)) := by
  rw [chartPoleMap_generator]
  change (sheafTensor (M G q) (cartierTwist (pairTwistData G) s)).val.map
    (homOfLE h).op
      (sheafTensorSection (M G q) (cartierTwist (pairTwistData G) s) (op U.val)
        (chartMMap G U C q a) (adaptedTwistFrame G U C s)) = _
  rw [sheafTensorSection_restrict]
  have hm := chartMMap_restrict G h C C' q a
  change (M G q).val.map (homOfLE h).op (chartMMap G U C q a) = _ at hm
  refine (congrArg₂
    (sheafTensorSection (M G q) (cartierTwist (pairTwistData G) s) (op V.val))
    hm (adaptedTwistFrame_restrict G h C C' s)).trans ?_
  change sheafTensorSection (M G q) (cartierTwist (pairTwistData G) s) (op V.val)
    (chartMMap G V C' q ((chartRestriction G h C C').pullM q a))
    (HSMul.hSMul ((Inv.inv (chartRestriction G h C C').transverseUnit).val ^ s)
      (adaptedTwistFrame G V C' s)) =
    chartPoleMap G V C' q s
      (HSMul.hSMul ((Inv.inv (chartRestriction G h C C').transverseUnit).val ^ s)
        ((chartRestriction G h C C').pullM q a))
  rw [bTensor_smul_left_right, chartPoleMap_generator]
  exact congrArg (fun z : (M G q).val.obj (op V.val) =>
    sheafTensorSection (M G q) (cartierTwist (pairTwistData G) s) (op V.val)
      z (adaptedTwistFrame G V C' s))
    (bChartM_hsmul G V C' q
      ((Inv.inv (chartRestriction G h C C').transverseUnit).val ^ s)
      ((chartRestriction G h C C').pullM q a)).symm

end BRestrictionSections

end Projective.CommonResidue.GeometricSNC

noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

section PartBRestrictionSquares

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

local instance partBSquaresSectionsModule {X : Scheme} (F : X.Modules)
    (W : X.Opens) : Module (X.presheaf.obj (op W)) (F.val.obj (op W)) :=
  (F.val.obj (op W)).isModule

theorem poleToE_natural {U V : G.X.Opens} (h : V <= U) (q s : Nat)
    (a : PS G U q s) :
    (E G q).presheaf.map (homOfLE h).op (poleToE G U q s a) =
      poleToE G V q s ((PoleSheaf G q s).presheaf.map (homOfLE h).op a) := by
  rw [poleToE_apply, poleToE_apply]
  exact (PresheafOfModules.naturality_apply (poleToESheaf G q s).val
    (homOfLE h).op a).symm

private theorem localE_exists_divide (C : SmoothLogChart R) (q : Nat)
    (x : LocalE C q) :
    exists s : Nat, exists a : LocalM C q,
      Projective.CommonResidue.divide R C.P (Localization.Away C.t)
        C.y C.t q s a = x := by
  letI := Projective.CommonResidue.reg_isLocalizedModule R C.P
    (Localization.Away C.t) C.y C.t q
  have hh := IsLocalizedModule.surj (Submonoid.powers C.t)
    (Projective.CommonResidue.reg R C.P (Localization.Away C.t) C.y q) x
  let a := hh.choose.1
  let d := hh.choose.2
  have hd : HSMul.hSMul d x =
      Projective.CommonResidue.reg R C.P (Localization.Away C.t) C.y q a :=
    hh.choose_spec
  have hs := (Submonoid.mem_powers_iff d.val C.t).mp d.property
  let s := hs.choose
  have hpow : C.t ^ s = d.val := hs.choose_spec
  refine Exists.intro s (Exists.intro a ?_)
  have ht : IsSMulRegular (LocalE C q) (C.t ^ s) := by
    apply (isSMulRegular_algebraMap_iff (Localization.Away C.t)).mp
    rw [map_pow]
    exact ((IsLocalization.Away.algebraMap_isUnit C.t).pow s).isSMulRegular _
  apply ht
  change HSMul.hSMul (C.t ^ s)
      (Projective.CommonResidue.divide R C.P (Localization.Away C.t) C.y C.t q s a) =
    HSMul.hSMul (C.t ^ s) x
  rw [Projective.CommonResidue.divide_denom]
  simpa only [hpow, Submonoid.smul_def] using hd.symm

private theorem localChartMap_pullE_divide {C C' : SmoothLogChart R}
    (f : LocalChartMap C C') (q s : Nat) (a : LocalM C q) :
    f.pullE q (Projective.CommonResidue.divide R C.P (Localization.Away C.t)
      C.y C.t q s a) =
      Projective.CommonResidue.divide R C'.P (Localization.Away C'.t)
        C'.y C'.t q s
        (HSMul.hSMul ((Inv.inv f.transverseUnit).val ^ s) (f.pullM q a)) := by
  let w : LocalM C q := a
  let a : C'.P := (Inv.inv f.transverseUnit).val ^ s
  have hva : f.transverseUnit.val ^ s * a = 1 := by
    dsimp only [a]
    rw [<- mul_pow, Units.mul_inv, one_pow]
  have hu : IsUnit
      (algebraMap C'.P (Localization.Away C'.t) ((f.phi C.t) ^ s)) := by
    rw [map_pow]
    exact (localizationTransport_isUnit f.phi C.t C'.t
      f.transverseUnit f.transverseEquation).pow s
  have hcancel : Function.Injective
      (fun z : LocalE C' q => SMul.smul ((f.phi C.t) ^ s) z) := by
    intro z1 z2 hz
    apply hu.isSMulRegular (LocalE C' q)
    simpa only [SMul.smul_eq_hSMul, IsScalarTower.algebraMap_smul] using hz
  symm
  apply hcancel
  calc
    SMul.smul ((f.phi C.t) ^ s)
        (divide R C'.P (Localization.Away C'.t) C'.y C'.t q s
          (SMul.smul a (f.pullM q w))) =
        SMul.smul (f.transverseUnit.val ^ s)
          (SMul.smul (C'.t ^ s)
            (divide R C'.P (Localization.Away C'.t) C'.y C'.t q s
              (SMul.smul a (f.pullM q w)))) := by
      let z := divide R C'.P (Localization.Away C'.t) C'.y C'.t q s
        (SMul.smul a (f.pullM q w))
      have ht : (f.phi C.t) ^ s = f.transverseUnit.val ^ s * C'.t ^ s :=
        (congrArg (fun c : C'.P => c ^ s) f.transverseEquation).trans
          (mul_pow f.transverseUnit.val C'.t s)
      exact (congrArg (fun c : C'.P => SMul.smul c z) ht).trans
        (mul_smul (f.transverseUnit.val ^ s) (C'.t ^ s) z)
    _ = SMul.smul (f.transverseUnit.val ^ s)
        (reg R C'.P (Localization.Away C'.t) C'.y q
          (SMul.smul a (f.pullM q w))) := by
      exact congrArg (fun z : LocalE C' q => SMul.smul (f.transverseUnit.val ^ s) z)
        (divide_denom R C'.P (Localization.Away C'.t) C'.y C'.t q s
          (SMul.smul a (f.pullM q w)))
    _ = reg R C'.P (Localization.Away C'.t) C'.y q (f.pullM q w) := by
      let z := reg R C'.P (Localization.Away C'.t) C'.y q (f.pullM q w)
      have hm := (reg R C'.P (Localization.Away C'.t) C'.y q).map_smul a (f.pullM q w)
      exact (congrArg (fun v : LocalE C' q => SMul.smul (f.transverseUnit.val ^ s) v) hm).trans
        (((mul_smul (f.transverseUnit.val ^ s) a z).symm).trans
          ((congrArg (fun c : C'.P => SMul.smul c z) hva).trans (one_smul C'.P z)))
    _ = f.pullE q (reg R C.P (Localization.Away C.t) C.y q w) :=
      (f.pullE_reg q w).symm
    _ = f.pullE q
        (SMul.smul (C.t ^ s)
          (divide R C.P (Localization.Away C.t) C.y C.t q s w)) := by
      exact congrArg (f.pullE q)
        (divide_denom R C.P (Localization.Away C.t) C.y C.t q s w).symm
    _ = SMul.smul ((f.phi C.t) ^ s)
        (f.pullE q (divide R C.P (Localization.Away C.t) C.y C.t q s w)) := by
      exact (f.pullE_smul q (C.t ^ s)
        (divide R C.P (Localization.Away C.t) C.y C.t q s w)).trans
          (congrArg
            (fun c : C'.P => SMul.smul c
              (f.pullE q (divide R C.P (Localization.Away C.t) C.y C.t q s w)))
            (map_pow f.phi C.t s))

theorem chartEMap_restrict {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (q : Nat)
    (x : LocalE (localChart G U C) q) :
    (E G q).presheaf.map (homOfLE h).op (chartEMap G U C q x) =
      chartEMap G V C' q ((chartRestriction G h C C').pullE q x) := by
  obtain ⟨s, a, rfl⟩ := localE_exists_divide (localChart G U C) q x
  let f := chartRestriction G h C C'
  have h0 := congrArg ((E G q).presheaf.map (homOfLE h).op)
    (chart_poleToE G U C q s a).symm
  have h1 := poleToE_natural G h q s (chartPoleMap G U C q s a)
  have h2 := congrArg (poleToE G V.val q s) (chartPoleMap_restrict G h C C' q s a)
  have h3 := chart_poleToE G V C' q s
    (SMul.smul ((Inv.inv f.transverseUnit).val ^ s) (f.pullM q a))
  have h4 := congrArg (chartEMap G V C' q) (localChartMap_pullE_divide f q s a).symm
  exact h0.trans (h1.trans (h2.trans (h3.trans h4)))

private theorem bSquare_reg_mem (C : SmoothLogChart R) (q : Nat)
    (a : LocalM C q) :
    Membership.mem (LocalL C q)
      (Projective.CommonResidue.reg R C.P (Localization.Away C.t) C.y q a) := by
  cases q with
  | zero =>
      refine Exists.intro a ?_
      simp only [Projective.CommonResidue.divide, LinearMap.coe_mk,
        AddHom.coe_mk, pow_zero, one_smul]
  | succ q => exact Submodule.mem_sup_left (Exists.intro a rfl)

private def bSquare_reg (C : SmoothLogChart R) (q : Nat) :
    LinearMap (RingHom.id C.P) (LocalM C q) (LocalL C q) :=
  (Projective.CommonResidue.reg R C.P (Localization.Away C.t) C.y q).codRestrict
    (LocalL C q) (bSquare_reg_mem C q)

private def bSquare_log (C : SmoothLogChart R) (q : Nat) :
    LinearMap (RingHom.id C.P) (LocalM C q) (LocalL C (q + 1)) :=
  (Projective.CommonResidue.logWedge R C.P (Localization.Away C.t)
    C.y C.t q).codRestrict (LocalL C (q + 1))
    (fun w => Submodule.mem_sup_right (Exists.intro w rfl))

private theorem bSquare_chartL_reg (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat) (a : LocalM (localChart G U C) q) :
    chartLMap G U C q (bSquare_reg (localChart G U C) q a) =
      (regToLSheaf G q).app U.val (chartMMap G U C q a) :=
  chartLMap_reg G U C q a (bSquare_reg_mem (localChart G U C) q a)

private theorem bSquare_chartL_log (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat) (a : LocalM (localChart G U C) q) :
    chartLMap G U C (q + 1) (bSquare_log (localChart G U C) q a) =
      leftWedgeL G U.val q (transverseLogSection G U C)
        ((regToLSheaf G q).app U.val (chartMMap G U C q a)) :=
  chartLMap_logWedge G U C q a
    (Submodule.mem_sup_right (Exists.intro a rfl))

private theorem bSquare_pullLog_reg {C C' : SmoothLogChart R}
    (f : LocalChartMap C C') (q : Nat) (a : LocalM C q) :
    f.pullLog q (bSquare_reg C q a) = bSquare_reg C' q (f.pullM q a) := by
  apply Subtype.ext
  exact f.pullE_reg q a

private theorem bSquare_pullLog_log {C C' : SmoothLogChart R}
    (f : LocalChartMap C C') (q : Nat) (a : LocalM C q) :
    f.pullLog (q + 1) (bSquare_log C q a) =
      bSquare_log C' q (f.pullM q a) +
        bSquare_reg C' (q + 1)
          (HSMul.hSMul (Inv.inv f.transverseUnit).val
            (Projective.CommonResidue.logWedgeLeft R C'.P C'.y q
              (Projective.CommonResidue.LogCotangent.d R C'.P C'.y f.transverseUnit.val)
              (f.pullM q a))) := by
  apply Subtype.ext
  exact f.pullE_logWedge q a

private theorem bSquare_regToL_restrict {U V : G.X.Opens} (h : V <= U)
    (q : Nat) (a : (M G q).val.obj (op U)) :
    (L G q).val.map (homOfLE h).op ((regToLSheaf G q).app U a) =
      (regToLSheaf G q).app V ((M G q).val.map (homOfLE h).op a) :=
  (PresheafOfModules.naturality_apply (regToLSheaf G q).val
    (homOfLE h).op a).symm

private theorem bSquare_left_restrict {U V : G.X.Opens} (h : V <= U)
    (q : Nat) (a : (L G 1).val.obj (op U)) (b : (L G q).val.obj (op U)) :
    (L G (q + 1)).val.map (homOfLE h).op (leftWedgeL G U q a b) =
      leftWedgeL G V q ((L G 1).val.map (homOfLE h).op a)
        ((L G q).val.map (homOfLE h).op b) := by
  let cast := eqToHom (congrArg (L G) (Nat.add_comm 1 q))
  let wedge := omegaLogWedge G.toBase (pairAugmentedBoundary G) 1 q
  let t := sheafTensorSection (L G 1) (L G q) (op U) a b
  have hc := PresheafOfModules.naturality_apply cast.val (homOfLE h).op (wedge.val.app (op U) t)
  have hw := PresheafOfModules.naturality_apply wedge.val (homOfLE h).op t
  have ht := sheafTensorSection_restrict (L G 1) (L G q) (homOfLE h).op a b
  exact hc.symm.trans (congrArg (fun z => cast.val.app (op V) z)
    (hw.symm.trans (congrArg (fun z => wedge.val.app (op V) z) ht)))

private theorem bSquare_left_add (W : G.X.Opens) (q : Nat)
    (a b : (L G 1).val.obj (op W)) (x : (L G q).val.obj (op W)) :
    leftWedgeL G W q (a + b) x =
      leftWedgeL G W q a x + leftWedgeL G W q b x := by
  let cast := (eqToHom (congrArg (L G) (Nat.add_comm 1 q))).val.app (op W)
  let B := sheafExteriorWedgeBilinear (logCotangentSheaf G.toBase (pairAugmentedBoundary G))
    1 q (op W)
  simp only [leftWedgeL, L, omegaLog, omegaLogWedge, sheafExteriorWedge_tmul]
  exact (congrArg (fun z => cast z)
    (congrArg (fun f => f x) (B.map_add a b))).trans
      (cast.hom.map_add (B a x) (B b x))

private theorem bSquare_left_smul (W : G.X.Opens) (q : Nat)
    (c : G.X.presheaf.obj (op W)) (a : (L G 1).val.obj (op W))
    (x : (L G q).val.obj (op W)) :
    leftWedgeL G W q (HSMul.hSMul c a) x =
      HSMul.hSMul c (leftWedgeL G W q a x) := by
  let cast := (eqToHom (congrArg (L G) (Nat.add_comm 1 q))).val.app (op W)
  let B := sheafExteriorWedgeBilinear (logCotangentSheaf G.toBase (pairAugmentedBoundary G))
    1 q (op W)
  simp only [leftWedgeL, L, omegaLog, omegaLogWedge, sheafExteriorWedge_tmul]
  exact (congrArg (fun z => cast z)
    (congrArg (fun f => f x) (B.map_smul c a))).trans
      (cast.hom.map_smul c (B a x))

private theorem bSquare_transverse_value (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) : (adaptedTransverseFrame G U C).value = C.t := by
  change G.X.presheaf.map (CategoryStruct.id (op U.val)) C.t = C.t
  exact ConcreteCategory.congr_hom (G.X.presheaf.map_id (op U.val)) C.t

private theorem bSquare_transverse_restrict {U V : G.X.affineOpens}
    (h : V.val <= U.val) (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) :
    (L G 1).val.map (homOfLE h).op (transverseLogSection G U C) =
      transverseLogSection G V C' +
        HSMul.hSMul (Inv.inv (chartRestriction G h C C').transverseUnit).val
          ((omegaLogDerivation G.toBase (pairAugmentedBoundary G)).ordinary.d
            (chartRestriction G h C C').transverseUnit.val) := by
  change (omegaLog G.toBase (pairAugmentedBoundary G) 1).val.map
      (homOfLE h).op
      ((omegaLogDerivation G.toBase (pairAugmentedBoundary G)).logValue (op U.val)
        (adaptedTransverseFrame G U C)) = _
  rw [omegaLog_dlog_restrict]
  apply omegaLog_unitFrame G.toBase (pairAugmentedBoundary G) (op V.val)
    ((adaptedTransverseFrame G U C).restrict h) (adaptedTransverseFrame G V C')
    rfl (chartRestriction G h C C').transverseUnit
  rw [LogFrame.value_restrict, bSquare_transverse_value, bSquare_transverse_value]
  exact (chartRestriction_phi G h C C' C.t).symm.trans
    (chartRestriction G h C C').transverseEquation

private theorem bSquare_regular_left (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat) (a : AffineSections G.X U)
    (w : LocalM (localChart G U C) q) :
    (regToLSheaf G (q + 1)).app U.val
        (chartMMap G U C (q + 1)
          (Projective.CommonResidue.logWedgeLeft R (localChart G U C).P
            (localChart G U C).y q
            (Projective.CommonResidue.LogCotangent.d R (localChart G U C).P
              (localChart G U C).y a) w)) =
      leftWedgeL G U.val q
        ((omegaLogDerivation G.toBase (pairAugmentedBoundary G)).ordinary.d a)
        ((regToLSheaf G q).app U.val (chartMMap G U C q w)) := by
  let inc := logCotangentMapLabels G.toBase (pairLogBoundary G)
    (pairAugmentedBoundary G) Option.some (fun _ => rfl)
  let c := ((inc.val.app (op U.val)).hom).comp (bChartCotangent G U C)
  let e := fun k : Nat => ((regToLSheaf G k).val.app (op U.val)).hom.comp
    (bChartMLinear G U C k)
  have he : forall (k : Nat)
      (v : Fin k -> Projective.CommonResidue.LogCotangent R
        (localChart G U C).P (localChart G U C).y),
      e k (lPureWedge (AffineSections G.X U) k v) =
        sheafExteriorSection
          (logCotangentSheaf G.toBase (pairAugmentedBoundary G)) k
          (op U.val) (fun i => c (v i)) := by
    intro k v
    change (regToLSheaf G k).val.app (op U.val)
      (chartMMap G U C k (lPureWedge (AffineSections G.X U) k v)) = _
    have hw := bChartM_wedge G U C k v
    simp only [wedgeFin, exteriorPower.alternatingMapLinearEquiv_symm_apply,
      LinearMap.compAlternatingMap_apply, LinearMap.id_apply] at hw
    refine (congrArg ((regToLSheaf G k).val.app (op U.val)) hw).trans ?_
    exact sheafExteriorMap_section inc k (op U.val)
      (fun i => bChartCotangent G U C (v i))
  have hh := sheafExteriorComparison_left
    (logCotangentSheaf G.toBase (pairAugmentedBoundary G)) U.val
    (Projective.CommonResidue.LogCotangent R (localChart G U C).P
      (localChart G U C).y) c e he q
    (Projective.CommonResidue.LogCotangent.d R (localChart G U C).P
      (localChart G U C).y a) w
  have hd : c
      (Projective.CommonResidue.LogCotangent.d R (localChart G U C).P
        (localChart G U C).y a) =
      logCotangentD G.toBase (pairAugmentedBoundary G) (op U.val) a := by
    change inc.val.app (op U.val)
      (bChartCotangent G U C
        (Projective.CommonResidue.LogCotangent.d R (localChart G U C).P
          (localChart G U C).y a)) = _
    rw [bChartCotangent_d]
    exact logCotangentMapLabels_d G.toBase (pairLogBoundary G)
      (pairAugmentedBoundary G) Option.some (fun _ => rfl) (op U.val) a
  rw [hd] at hh
  exact hh

private theorem bSquare_regular_left_smul (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat) (c a : AffineSections G.X U)
    (w : LocalM (localChart G U C) q) :
    (regToLSheaf G (q + 1)).app U.val
        (chartMMap G U C (q + 1)
          (HSMul.hSMul c
            (Projective.CommonResidue.logWedgeLeft R (localChart G U C).P
              (localChart G U C).y q
              (Projective.CommonResidue.LogCotangent.d R (localChart G U C).P
                (localChart G U C).y a) w))) =
      HSMul.hSMul c
        (leftWedgeL G U.val q
          ((omegaLogDerivation G.toBase (pairAugmentedBoundary G)).ordinary.d a)
          ((regToLSheaf G q).app U.val (chartMMap G U C q w))) := by
  let z := Projective.CommonResidue.logWedgeLeft R (localChart G U C).P
    (localChart G U C).y q
    (Projective.CommonResidue.LogCotangent.d R (localChart G U C).P
      (localChart G U C).y a) w
  have h0 := congrArg ((regToLSheaf G (q + 1)).app U.val)
    (bChartM_hsmul G U C (q + 1) c z)
  have h1 := Scheme.Modules.Hom.app_smul (U := U.val)
    (regToLSheaf G (q + 1)) c (chartMMap G U C (q + 1) z)
  have h2 := congrArg (fun v : (L G (q + 1)).val.obj (op U.val) => HSMul.hSMul c v)
    (bSquare_regular_left G U C q a w)
  exact h0.trans (h1.trans h2)

private theorem bSquare_chartL_reg_restrict {U V : G.X.affineOpens}
    (h : V.val <= U.val) (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V)
    (q : Nat) (a : LocalM (localChart G U C) q) :
    (L G q).presheaf.map (homOfLE h).op
        (chartLMap G U C q (bSquare_reg (localChart G U C) q a)) =
      chartLMap G V C' q
        ((chartRestriction G h C C').pullLog q
          (bSquare_reg (localChart G U C) q a)) := by
  let f := chartRestriction G h C C'
  have h0 := congrArg ((L G q).presheaf.map (homOfLE h).op)
    (bSquare_chartL_reg G U C q a)
  have h1 := bSquare_regToL_restrict G h q (chartMMap G U C q a)
  have h2 := congrArg ((regToLSheaf G q).app V.val) (chartMMap_restrict G h C C' q a)
  have h3 := (bSquare_chartL_reg G V C' q (f.pullM q a)).symm
  have h4 := congrArg (chartLMap G V C' q) (bSquare_pullLog_reg f q a).symm
  exact h0.trans (h1.trans (h2.trans (h3.trans h4)))

private theorem bSquare_chartL_log_restrict {U V : G.X.affineOpens}
    (h : V.val <= U.val) (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V)
    (q : Nat) (a : LocalM (localChart G U C) q) :
    (L G (q + 1)).presheaf.map (homOfLE h).op
        (chartLMap G U C (q + 1) (bSquare_log (localChart G U C) q a)) =
      chartLMap G V C' (q + 1)
        ((chartRestriction G h C C').pullLog (q + 1)
          (bSquare_log (localChart G U C) q a)) := by
  let f := chartRestriction G h C C'
  let a' := f.pullM q a
  let c : AffineSections G.X V := (Inv.inv f.transverseUnit).val
  let b : (L G q).val.obj (op V.val) :=
    (regToLSheaf G q).app V.val (chartMMap G V C' q a')
  let d : (L G 1).val.obj (op V.val) :=
    (omegaLogDerivation G.toBase (pairAugmentedBoundary G)).ordinary.d
      f.transverseUnit.val
  let correction : LocalM (localChart G V C') (q + 1) :=
    HSMul.hSMul c
      (Projective.CommonResidue.logWedgeLeft R (localChart G V C').P
        (localChart G V C').y q
        (Projective.CommonResidue.LogCotangent.d R (localChart G V C').P
          (localChart G V C').y f.transverseUnit.val) a')
  have h0 := congrArg ((L G (q + 1)).presheaf.map (homOfLE h).op)
    (bSquare_chartL_log G U C q a)
  have h1 := bSquare_left_restrict G h q (transverseLogSection G U C)
    ((regToLSheaf G q).app U.val (chartMMap G U C q a))
  have hm := (bSquare_regToL_restrict G h q (chartMMap G U C q a)).trans
    (congrArg ((regToLSheaf G q).app V.val) (chartMMap_restrict G h C C' q a))
  have h2 := congrArg₂ (leftWedgeL G V.val q)
    (bSquare_transverse_restrict G h C C') hm
  have h3 := bSquare_left_add G V.val q (transverseLogSection G V C')
    (HSMul.hSMul c d) b
  have h4 := congrArg₂
    (fun x y : (L G (q + 1)).val.obj (op V.val) => x + y)
    (bSquare_chartL_log G V C' q a').symm
    ((bSquare_left_smul G V.val q c d b).trans
      ((bSquare_regular_left_smul G V C' q c f.transverseUnit.val a').symm.trans
        (bSquare_chartL_reg G V C' (q + 1) correction).symm))
  have h5 := (map_add (chartLMap G V C' (q + 1))
    (bSquare_log (localChart G V C') q a')
    (bSquare_reg (localChart G V C') (q + 1) correction)).symm
  have h6 := congrArg (chartLMap G V C' (q + 1))
    (bSquare_pullLog_log f q a).symm
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))))

theorem chartLMap_restrict {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (q : Nat)
    (x : LocalL (localChart G U C) q) :
    (L G q).presheaf.map (homOfLE h).op (chartLMap G U C q x) =
      chartLMap G V C' q ((chartRestriction G h C C').pullLog q x) := by
  cases q with
  | zero =>
      have hx := x.property
      change Membership.mem
        (LinearMap.range (Projective.CommonResidue.divide R
          (localChart G U C).P (Localization.Away (localChart G U C).t)
          (localChart G U C).y (localChart G U C).t 0 0)) x.val at hx
      obtain ⟨a, ha⟩ := hx
      have he : bSquare_reg (localChart G U C) 0 a = x := by
        apply Subtype.ext
        change Projective.CommonResidue.reg R (localChart G U C).P
          (Localization.Away (localChart G U C).t) (localChart G U C).y 0 a = x.val
        simpa only [Projective.CommonResidue.divide, LinearMap.coe_mk,
          AddHom.coe_mk, pow_zero, one_smul] using ha
      let F : LocalL (localChart G U C) 0 → (L G 0).val.obj (op V.val) :=
        fun z => (L G 0).presheaf.map (homOfLE h).op (chartLMap G U C 0 z)
      let H : LocalL (localChart G U C) 0 → (L G 0).val.obj (op V.val) :=
        fun z => chartLMap G V C' 0 ((chartRestriction G h C C').pullLog 0 z)
      exact (congrArg F he).symm.trans
        ((bSquare_chartL_reg_restrict G h C C' 0 a).trans (congrArg H he))
  | succ q =>
      choose a w ha using localL_decomposition (localChart G U C) q x
      let u := bSquare_reg (localChart G U C) (q + 1) a
      let v := bSquare_log (localChart G U C) q w
      have he : u + v = x := Subtype.ext ha
      let F : LocalL (localChart G U C) (q + 1) →
          (L G (q + 1)).val.obj (op V.val) :=
        fun z => (L G (q + 1)).presheaf.map (homOfLE h).op
          (chartLMap G U C (q + 1) z)
      let H : LocalL (localChart G U C) (q + 1) →
          (L G (q + 1)).val.obj (op V.val) :=
        fun z => chartLMap G V C' (q + 1)
          ((chartRestriction G h C C').pullLog (q + 1) z)
      have hF : F (u + v) = F u + F v :=
        (congrArg ((L G (q + 1)).presheaf.map (homOfLE h).op)
          (map_add (chartLMap G U C (q + 1)) u v)).trans
            (((L G (q + 1)).presheaf.map (homOfLE h).op).hom.map_add
              (chartLMap G U C (q + 1) u) (chartLMap G U C (q + 1) v))
      have hH : H (u + v) = H u + H v :=
        (congrArg (chartLMap G V C' (q + 1))
          (map_add ((chartRestriction G h C C').pullLog (q + 1)) u v)).trans
            (map_add (chartLMap G V C' (q + 1))
              ((chartRestriction G h C C').pullLog (q + 1) u)
              ((chartRestriction G h C C').pullLog (q + 1) v))
      have hmiddle : F u + F v = H u + H v :=
        congrArg₂ HAdd.hAdd
          (bSquare_chartL_reg_restrict G h C C' (q + 1) a)
          (bSquare_chartL_log_restrict G h C C' q w)
      exact (congrArg F he).symm.trans
        (hF.trans (hmiddle.trans (hH.symm.trans (congrArg H he))))

end PartBRestrictionSquares

end Projective.CommonResidue.GeometricSNC

noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

private theorem adapted_nbhd (W : G.X.Opens) (x : G.X)
    (hx : Membership.mem W x) :
    exists V : G.X.affineOpens, Membership.mem V.val x /\ V.val <= W /\
      Nonempty (AdaptedChartOn G V) := by
  choose U hxU hU using
    sncAt_exists_good_affine (beta G) G.boundary G.transverse x
      (relativeStrictSNC_SNCAt G x)
  choose V hV hxV hVU using
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp G.X.isBasis_affineOpens)
      (show Membership.mem (Min.min W U.val) x from And.intro hx hxU)
  refine Exists.intro (Subtype.mk V hV)
    (And.intro hxV (And.intro (le_trans hVU inf_le_left) ?_))
  exact good_restrict (beta G) G.boundary G.transverse
    (le_trans hVU inf_le_right) hU

private theorem adapted_sections_ext (F : G.X.Modules) (W : G.X.Opens)
    (x y : F.val.obj (op W))
    (hxy : forall (V : G.X.affineOpens) (C : AdaptedChartOn G V)
      (h : V.val <= W),
      F.val.map (homOfLE h).op x = F.val.map (homOfLE h).op y) : x = y := by
  apply (Scheme.Modules.isSheaf F).section_ext
  intro p hp
  choose V hpV hVW hV using adapted_nbhd G W p hp
  let C := Classical.choice hV
  exact Exists.intro V.val (Exists.intro hVW (And.intro hpV (hxy V C hVW)))

private def AdaptedBasis := Sigma (AdaptedChartOn G)

private def adaptedBasisOpen (i : AdaptedBasis G) : G.X.Opens := i.1.val

private theorem adaptedBasis_isBasis :
    TopologicalSpace.Opens.IsBasis (Set.range (adaptedBasisOpen G)) := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro W x hx
  choose V hxV hVW hV using adapted_nbhd G W x hx
  let C := Classical.choice hV
  exact Exists.intro V.val
    (And.intro (Exists.intro (Sigma.mk V C) rfl) (And.intro hxV hVW))

private def chartLogIntoE (U : G.X.affineOpens) (C : AdaptedChartOn G U) (q : Nat) :
    LinearMap (RingHom.id R) (LS G U.val q) (ES G U.val q) :=
  (chartEMap G U C q).comp
    (((LocalL (localChart G U C) q).subtype.restrictScalars R).comp
      (LinearEquiv.ofBijective (chartLMap G U C q)
        (chartLMap_bijective G U C q)).symm.toLinearMap)

private theorem chartLogIntoE_chart (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalL (localChart G U C) q) :
    chartLogIntoE G U C q (chartLMap G U C q a) = chartEMap G U C q a.val := by
  let e := LinearEquiv.ofBijective (chartLMap G U C q) (chartLMap_bijective G U C q)
  change chartEMap G U C q (e.symm (e a)).val = _
  exact congrArg (fun z : LocalL (localChart G U C) q =>
    chartEMap G U C q z.val) (e.symm_apply_apply a)

private theorem chartLogIntoE_smul (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : AffineSections G.X U) (x : LS G U.val q) :
    chartLogIntoE G U C q (functionSMul G (L G q) U a x) =
      functionSMul G (E G q) U a (chartLogIntoE G U C q x) := by
  obtain ⟨w, rfl⟩ := (chartLMap_bijective G U C q).surjective x
  have h0 := congrArg (chartLogIntoE G U C q) (chartLMap_smul G U C q a w).symm
  have h1 := chartLogIntoE_chart G U C q (SMul.smul a w)
  have h2 := chartEMap_smul G U C q a w.val
  have h3 := congrArg (functionSMul G (E G q) U a)
    (chartLogIntoE_chart G U C q w).symm
  exact h0.trans (h1.trans (h2.trans h3))

set_option maxRecDepth 4096 in
private theorem chartLogIntoE_restrict {U V : G.X.affineOpens}
    (h : V.val <= U.val) (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V)
    (q : Nat) (x : LS G U.val q) :
    (E G q).presheaf.map (homOfLE h).op (chartLogIntoE G U C q x) =
      chartLogIntoE G V C' q ((L G q).presheaf.map (homOfLE h).op x) := by
  obtain ⟨w, rfl⟩ := (chartLMap_bijective G U C q).surjective x
  let f := chartRestriction G h C C'
  have h0 := congrArg ((E G q).presheaf.map (homOfLE h).op)
    (chartLogIntoE_chart G U C q w)
  have h1 := chartEMap_restrict G h C C' q w.val
  have h2 := congrArg (chartEMap G V C' q) (f.pullLog_val q w).symm
  have h3 := (chartLogIntoE_chart G V C' q (f.pullLog q w)).symm
  have h4 := congrArg (chartLogIntoE G V C' q) (chartLMap_restrict G h C C' q w).symm
  exact h0.trans (h1.trans (h2.trans (h3.trans h4)))

private def basisLogIntoE (q : Nat) :
    Quiver.Hom
      (Functor.comp (inducedFunctor (adaptedBasisOpen G)).op
        ((baseLinear G.toBase).obj (L G q)).obj)
      (Functor.comp (inducedFunctor (adaptedBasisOpen G)).op
        ((baseLinear G.toBase).obj (E G q)).obj) where
  app i := by
    change Quiver.Hom (LS G i.unop.1.val q) (ES G i.unop.1.val q)
    exact { hom' := chartLogIntoE G i.unop.1 i.unop.2 q }
  naturality := by
    intro i j f
    ext x
    exact (chartLogIntoE_restrict G f.unop.hom.le i.unop.2 j.unop.2 q x).symm

private def extendedLogIntoE (q : Nat) :
    Quiver.Hom ((baseLinear G.toBase).obj (L G q)).obj
      ((baseLinear G.toBase).obj (E G q)).obj :=
  TopCat.Sheaf.restrictHomEquivHom
    ((baseLinear G.toBase).obj (L G q)).obj
    ((baseLinear G.toBase).obj (E G q))
    (adaptedBasis_isBasis G) (basisLogIntoE G q)

private theorem extendedLogIntoE_chart (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat) (x : LS G U.val q) :
    ((extendedLogIntoE G q).app (op U.val)).hom x = chartLogIntoE G U C q x := by
  have h := TopCat.Sheaf.extend_hom_app
    ((baseLinear G.toBase).obj (L G q)).obj
    ((baseLinear G.toBase).obj (E G q))
    (adaptedBasis_isBasis G) (basisLogIntoE G q) (Sigma.mk U C)
  exact congrArg (fun f : Quiver.Hom (LS G U.val q) (ES G U.val q) => f.hom x) h

private theorem extendedLogIntoE_natural {U V : G.X.Opens}
    (h : V <= U) (q : Nat) (x : LS G U q) :
    (E G q).presheaf.map (homOfLE h).op
        (((extendedLogIntoE G q).app (op U)).hom x) =
      ((extendedLogIntoE G q).app (op V)).hom
        ((L G q).presheaf.map (homOfLE h).op x) := by
  exact (CategoryTheory.congr_fun
    ((extendedLogIntoE G q).naturality (homOfLE h).op) x).symm

private theorem extendedLogIntoE_function_smul (W : G.X.Opens) (q : Nat)
    (a : G.X.presheaf.obj (op W)) (x : LS G W q) :
    ((extendedLogIntoE G q).app (op W)).hom (((L G q).smul a).hom x) =
      ((E G q).smul a).hom (((extendedLogIntoE G q).app (op W)).hom x) := by
  apply adapted_sections_ext G (E G q) W
  intro V C h
  change (E G q).presheaf.map (homOfLE h).op
      (((extendedLogIntoE G q).app (op W)).hom (((L G q).smul a).hom x)) =
    (E G q).presheaf.map (homOfLE h).op
      (((E G q).smul a).hom (((extendedLogIntoE G q).app (op W)).hom x))
  rw [extendedLogIntoE_natural, Scheme.Modules.smul_apply,
    Scheme.Modules.map_smul, Scheme.Modules.smul_apply, Scheme.Modules.map_smul,
    extendedLogIntoE_natural, extendedLogIntoE_chart G V C,
    extendedLogIntoE_chart G V C]
  exact chartLogIntoE_smul G V C q
    (G.X.presheaf.map (homOfLE h).op a)
    ((L G q).presheaf.map (homOfLE h).op x)

def logToESheaf (q : Nat) : Quiver.Hom (L G q) (E G q) where
  val :=
    { app := fun W =>
        { hom' :=
          { toFun := ((extendedLogIntoE G q).app W).hom
            map_add' := ((extendedLogIntoE G q).app W).hom.map_add
            map_smul' := by
              intro a x
              exact extendedLogIntoE_function_smul G W.unop q a x } }
      naturality := by
        intro U V f
        ext x
        exact CategoryTheory.congr_fun ((extendedLogIntoE G q).naturality f) x }

def logToE (U : G.X.Opens) (q : Nat) :
    LinearMap (RingHom.id R) (LS G U q) (ES G U q) :=
  (((baseLinear G.toBase).map (logToESheaf G q)).hom.app (op U)).hom

theorem logToE_apply (U : G.X.Opens) (q : Nat) (x : LS G U q) :
    logToE G U q x = (logToESheaf G q).app U x := rfl

theorem chart_logToE (U : G.X.affineOpens) (C : AdaptedChartOn G U) (q : Nat)
    (a : LocalL (localChart G U C) q) :
    logToE G U.val q (chartLMap G U C q a) = chartEMap G U C q a.val := by
  change ((extendedLogIntoE G q).app (op U.val)).hom (chartLMap G U C q a) = _
  exact (extendedLogIntoE_chart G U C q (chartLMap G U C q a)).trans
    (chartLogIntoE_chart G U C q a)

theorem logToE_natural {U V : G.X.Opens} (h : V <= U) (q : Nat) (a : LS G U q) :
    (E G q).presheaf.map (homOfLE h).op (logToE G U q a) =
      logToE G V q ((L G q).presheaf.map (homOfLE h).op a) := by
  exact (PresheafOfModules.naturality_apply (logToESheaf G q).val
    (homOfLE h).op a).symm

end Projective.CommonResidue.GeometricSNC

noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

/-- Projectivity is proved from the smooth boundary coordinates, including over the zero ring. -/
private theorem partB_localM_projective (C : SmoothLogChart R) (q : Nat) :
    Module.Projective C.P (LocalM C q) := by
  letI : Algebra.Smooth (MvPolynomial C.I R) C.P := C.ambientSmooth
  letI : Module.Projective C.P
      (LogCotangent R C.P
        (fun i : C.I => algebraMap (MvPolynomial C.I R) C.P (MvPolynomial.X i))) :=
    Projective.CommonResidue.logCotangent_projective_of_formallySmooth
  letI : Module.Projective C.P (LogCotangent R C.P C.y) :=
    Module.Projective.of_equiv
      (LogCotangent.boundaryEquiv R C.P
        (fun i : C.I => algebraMap (MvPolynomial C.I R) C.P (MvPolynomial.X i))
        (funext C.hy))
  -- This is the private helper already proved in part A, in this same namespace.
  exact exteriorPower_projective C.P (LogCotangent R C.P C.y) q

private theorem partB_reg_injective (C : SmoothLogChart R) (q : Nat) :
    Function.Injective
      (Projective.CommonResidue.reg R C.P (Localization.Away C.t) C.y q) := by
  letI : Module.Projective C.P (LocalM C q) := partB_localM_projective C q
  letI := Projective.CommonResidue.reg_isLocalizedModule
    R C.P (Localization.Away C.t) C.y C.t q
  have ht : IsRegular C.t :=
    { left := C.transverseRegular
      right := by
        intro a b h
        apply C.transverseRegular
        simpa only [mul_comm] using h }
  have hregular : IsSMulRegular (LocalM C q) C.t :=
    Module.Flat.isSMulRegular_of_isRegular ht
  intro a b hab
  have rflab :=
    (IsLocalizedModule.eq_iff_exists (Submonoid.powers C.t)
      (Projective.CommonResidue.reg R C.P (Localization.Away C.t) C.y q)).mp hab
  choose u hu using rflab
  choose m hm using u.property
  change C.t ^ m = u.val at hm
  change SMul.smul u.val a = SMul.smul u.val b at hu
  apply hregular.pow m
  rw [hm]
  exact hu

private theorem partB_divide_injective (C : SmoothLogChart R) (q s : Nat) :
    Function.Injective
      (Projective.CommonResidue.divide
        R C.P (Localization.Away C.t) C.y C.t q s) := by
  intro a b hab
  apply partB_reg_injective C q
  calc
    Projective.CommonResidue.reg R C.P (Localization.Away C.t) C.y q a =
        SMul.smul (C.t ^ s)
          (Projective.CommonResidue.divide
            R C.P (Localization.Away C.t) C.y C.t q s a) :=
      (Projective.CommonResidue.divide_denom
        R C.P (Localization.Away C.t) C.y C.t q s a).symm
    _ = SMul.smul (C.t ^ s)
          (Projective.CommonResidue.divide
            R C.P (Localization.Away C.t) C.y C.t q s b) :=
      congrArg (fun z : LocalE C q => SMul.smul (C.t ^ s) z) hab
    _ = Projective.CommonResidue.reg R C.P (Localization.Away C.t) C.y q b :=
      Projective.CommonResidue.divide_denom
        R C.P (Localization.Away C.t) C.y C.t q s b

private theorem partB_logToE_injective_on_chart
    (V : G.X.affineOpens) (C : AdaptedChartOn G V) (q : Nat) :
    Function.Injective (logToE G V.val q) := by
  refine Function.Injective.of_comp_right (g := chartLMap G V C q) ?_
    (chartLMap_bijective G V C q).2
  intro x y hxy
  apply Subtype.ext
  apply (chartEMap_bijective G V C q).1
  exact (chart_logToE G V C q x).symm.trans (hxy.trans (chart_logToE G V C q y))

private theorem partB_poleToE_injective_on_chart
    (V : G.X.affineOpens) (C : AdaptedChartOn G V) (q s : Nat) :
    Function.Injective (poleToE G V.val q s) := by
  intro a b hab
  choose x hx using (chartPoleMap_bijective G V C q s).2 a
  choose y hy using (chartPoleMap_bijective G V C q s).2 b
  rw [<- hx, <- hy, chart_poleToE, chart_poleToE] at hab
  have hxy : x = y :=
    partB_divide_injective (localChart G V C) q s
      ((chartEMap_bijective G V C q).1 hab)
  calc
    a = chartPoleMap G V C q s x := hx.symm
    _ = chartPoleMap G V C q s y := congrArg (chartPoleMap G V C q s) hxy
    _ = b := hy

theorem poleToE_range_succ (U : G.X.affineOpens) (q s : Nat) :
    LinearMap.range (poleToE G U.val q s) <=
      LinearMap.range (poleToE G U.val q (s + 1)) := by
  intro x hx
  choose a ha using hx
  refine Exists.intro ((poleTransition G q s).app U.val a) ?_
  exact (poleToE_succ G U.val q s a).trans ha

theorem logToE_injective (U : G.X.affineOpens) (q : Nat) :
    Function.Injective (logToE G U.val q) := by
  intro a b hab
  apply adapted_sections_ext G (L G q) U.val a b
  intro V C h
  apply partB_logToE_injective_on_chart G V C q
  change
    logToE G V.val q ((L G q).presheaf.map (homOfLE h).op a) =
      logToE G V.val q ((L G q).presheaf.map (homOfLE h).op b)
  rw [<- logToE_natural G h q a, <- logToE_natural G h q b, hab]

theorem poleToE_injective (U : G.X.affineOpens) (q s : Nat) :
    Function.Injective (poleToE G U.val q s) := by
  intro a b hab
  apply adapted_sections_ext G (PoleSheaf G q s) U.val a b
  intro V C h
  apply partB_poleToE_injective_on_chart G V C q s
  change
    poleToE G V.val q s ((PoleSheaf G q s).presheaf.map (homOfLE h).op a) =
      poleToE G V.val q s ((PoleSheaf G q s).presheaf.map (homOfLE h).op b)
  rw [<- poleToE_natural G h q s a, <- poleToE_natural G h q s b, hab]

variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

abbrev MK (q : Nat) := M (genericPair G K) q
abbrev LKSheaf (q : Nat) := L (genericPair G K) q
abbrev EKSheaf (q : Nat) := E (genericPair G K) q
abbrev NK (q : Nat) := N (genericPair G K) q
abbrev PoleSheafK (q s : Nat) := PoleSheaf (genericPair G K) q s
abbrev MSK (U : G.X.affineOpens) (q : Nat) :=
  MS (genericPair G K) (genericOpen G K U).val q
abbrev LSK (U : G.X.affineOpens) (q : Nat) :=
  LS (genericPair G K) (genericOpen G K U).val q
abbrev ESK (U : G.X.affineOpens) (q : Nat) :=
  ES (genericPair G K) (genericOpen G K U).val q
abbrev NSK (U : G.X.affineOpens) (q : Nat) :=
  NS (genericPair G K) (genericOpen G K U).val q
abbrev PSK (U : G.X.affineOpens) (q s : Nat) :=
  PS (genericPair G K) (genericOpen G K U).val q s

end Projective.CommonResidue.GeometricSNC


noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private local instance appendedComparisonSectionModule {X : Scheme} (F : X.Modules)
    (W : X.Opens) : Module (X.presheaf.obj (op W)) (F.val.obj (op W)) :=
  (F.val.obj (op W)).isModule

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

/-- Restriction of ordinary logarithmic forms to the actual transverse divisor. -/
def regularToDivisorSheaf (q : Nat) : Quiver.Hom (M G q) (N G q) :=
  CategoryStruct.comp
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (closedInclusion G.transverse)).unit.app (M G q))
    ((Scheme.Modules.pushforward (closedInclusion G.transverse)).map
      (omegaLog_restrictBoundary G.toBase (pairLogBoundary G)
        (closedInclusion G.transverse) (divisor_boundaryCartier G) q))

section ChartNormalizations

variable (U : G.X.affineOpens) (C : AdaptedChartOn G U)

/-- This is the same baseOn algebra used by part A inside its chart sections. -/
private local instance appendedAffineBaseAlgebra : Algebra R (AffineSections G.X U) :=
  (baseOn (beta G) U).toAlgebra

/-- The actual affine inverse image of a chart on the transverse divisor. -/
def adaptedDivisorAffineOpen : G.transverse.subscheme.affineOpens :=
  divisorAffineOpen G U

/-- The quotient boundary equation, regarded as an actual Cartier frame on D. -/
def adaptedDivisorLogFrame (i : Fin C.r) :
    LogFrame (pairDivisorBoundary G) (adaptedDivisorAffineOpen G U).val where
  label := Finite.equivFin G.J (C.labels i)
  domain := adaptedDivisorAffineOpen G U
  equation := divisorRingMap G U C (Ideal.Quotient.mk (Ideal.span {C.t}) (C.y i))
  ideal := by
    have h := divisorFullY_ideal G U C (divisorLabelIndex G U C i)
    rw [divisorFullY_image] at h
    exact h
  regular := divisorChartY_regular G U C i
  contains := le_rfl

@[simp] theorem adaptedDivisorLogFrame_label (i : Fin C.r) :
    (adaptedDivisorLogFrame G U C i).label = Finite.equivFin G.J (C.labels i) := rfl

@[simp] theorem adaptedDivisorLogFrame_value (i : Fin C.r) :
    (adaptedDivisorLogFrame G U C i).value =
      divisorRingMap G U C (Ideal.Quotient.mk (Ideal.span {C.t}) (C.y i)) := by
  change G.transverse.subscheme.presheaf.map
    (CategoryStruct.id (op (adaptedDivisorAffineOpen G U).val))
    (divisorRingMap G U C (Ideal.Quotient.mk (Ideal.span {C.t}) (C.y i))) = _
  exact ConcreteCategory.congr_hom
    (G.transverse.subscheme.presheaf.map_id (op (adaptedDivisorAffineOpen G U).val)) _

/-- Slots for actual divisor forms; coefficients are carried by the R-algebra map. -/
def adaptedDivisorLogSlot :
    Sum (LocalDivRing (localChart G U C)) (Fin C.r) ->
      (logCotangentSheaf
        (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
        (pairDivisorBoundary G)).val.obj (op (adaptedDivisorAffineOpen G U).val)
  | Sum.inl a => logCotangentD
      (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
      (pairDivisorBoundary G) (op (adaptedDivisorAffineOpen G U).val)
      (divisorRingMap G U C a)
  | Sum.inr i => logCotangentDlog
      (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
      (pairDivisorBoundary G) (op (adaptedDivisorAffineOpen G U).val)
      (adaptedDivisorLogFrame G U C i)

/-- The normalised weighted wedge in actual divisor sections. -/
def adaptedDivisorLogWedgeSection (q : Nat)
    (a : LocalDivRing (localChart G U C))
    (v : Fin q -> Sum (LocalDivRing (localChart G U C)) (Fin C.r)) : NS G U.val q := by
  let F := divisorLogSheaf G q
  letI : Module (AffineDivisorSections G U)
      (F.val.obj (op (adaptedDivisorAffineOpen G U).val)) :=
    (F.val.obj (op (adaptedDivisorAffineOpen G U).val)).isModule
  exact show F.val.obj (op (adaptedDivisorAffineOpen G U).val) from
    SMul.smul (divisorRingMap G U C a)
      (sheafExteriorSection
        (logCotangentSheaf
          (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
          (pairDivisorBoundary G)) q (op (adaptedDivisorAffineOpen G U).val)
        (fun j => adaptedDivisorLogSlot G U C (v j)))

private theorem divisorFormTransport_generator (q : Nat)
    (a : LocalDivRing (localChart G U C))
    (v : Fin q -> Sum (LocalDivRing (localChart G U C)) (Fin C.r)) :
    divisorFormTransport G U C q
      (weightedLogWedge R (LocalDivRing (localChart G U C))
        (fun i => algebraMap (localChart G U C).P
          (LocalDivRing (localChart G U C)) ((localChart G U C).y i)) q a v) =
      weightedLogWedge R (AffineDivisorSections G U) (divisorChartY G U C) q
        (divisorRingMap G U C a)
        (fun j => (v j).map (divisorRingMap G U C) id) := by
  let e := divisorAlgEquiv G U C
  letI : Algebra (LocalDivRing (localChart G U C)) (AffineDivisorSections G U) :=
    e.toRingHom.toAlgebra
  letI : IsScalarTower R (LocalDivRing (localChart G U C))
      (AffineDivisorSections G U) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext r
      exact (e.commutes r).symm)
  change logFormMap R (LocalDivRing (localChart G U C))
    (fun i => Ideal.Quotient.mk (Ideal.span {C.t}) (C.y i))
    (AffineDivisorSections G U) q _ = _
  exact logFormMap_weightedLogWedge R (LocalDivRing (localChart G U C))
    (fun i => Ideal.Quotient.mk (Ideal.span {C.t}) (C.y i))
    (AffineDivisorSections G U) q a v

/-- Generator formula for the actual divisor comparison, including arbitrary coefficients. -/
theorem chartNMap_generator (q : Nat)
    (a : LocalDivRing (localChart G U C))
    (v : Fin q -> Sum (LocalDivRing (localChart G U C)) (Fin C.r)) :
    chartNMap G U C q
      (weightedLogWedge R (LocalDivRing (localChart G U C))
        (fun i => algebraMap (localChart G U C).P
          (LocalDivRing (localChart G U C)) ((localChart G U C).y i)) q a v) =
      adaptedDivisorLogWedgeSection G U C q a v := by
  change logAffineSectionMap
    (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
    (pairDivisorBoundary G) (divisorAffineOpen G U) rfl (divisorFullY G U C)
    (divisorFullY_ideal G U C) (divisorFullY_regular G U C) q
    (divisorRelabelEquiv G U C q (divisorFormTransport G U C q _)) = _
  rw [divisorFormTransport_generator]
  change logAffineSectionMap
    (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
    (pairDivisorBoundary G) (divisorAffineOpen G U) (divisorAffineOpen_base G U)
    (divisorFullY G U C) (divisorFullY_ideal G U C)
    (divisorFullY_regular G U C) q
    (relabelFormsEquiv R (AffineDivisorSections G U) (divisorChartY G U C)
      (divisorFullY G U C) (divisorLabelIndex G U C)
      (divisorLabelIndex_injective G U C) (divisorFullY_image G U C)
      (divisorFullY_omitted G U C) q _) = _
  rw [relabelFormsEquiv_generator]
  refine (logAffineSectionMap_generator
    (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
    (pairDivisorBoundary G) (divisorAffineOpen G U) (divisorAffineOpen_base G U)
    (divisorFullY G U C) (divisorFullY_ideal G U C)
    (divisorFullY_regular G U C) q (divisorRingMap G U C a)
    (fun j => Sum.map id (divisorLabelIndex G U C)
      (Sum.map (divisorRingMap G U C) id (v j)))).trans ?_
  let F := logCotangentSheaf
    (CategoryStruct.comp (closedInclusion G.transverse) G.toBase) (pairDivisorBoundary G)
  change HSMul.hSMul (divisorRingMap G U C a)
      (sheafExteriorSection F q (op (divisorAffineOpen G U).val)
        (fun j => logAffineSlot
          (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
          (pairDivisorBoundary G) (divisorAffineOpen G U) (divisorFullY G U C)
          (divisorFullY_ideal G U C) (divisorFullY_regular G U C)
          (Sum.map id (divisorLabelIndex G U C)
            (Sum.map (divisorRingMap G U C) id (v j))))) =
    HSMul.hSMul (divisorRingMap G U C a)
      (sheafExteriorSection F q (op (divisorAffineOpen G U).val)
        (fun j => adaptedDivisorLogSlot G U C (v j)))
  apply congrArg (fun z : (sheafExterior F q).val.obj (op (divisorAffineOpen G U).val) =>
    HSMul.hSMul (divisorRingMap G U C a) z)
  apply congrArg (sheafExteriorSection F q (op (divisorAffineOpen G U).val))
  funext j
  cases v j with
  | inl b => rfl
  | inr i =>
      apply logCotangentDlog_congr
      next => rfl
      next =>
        exact (logAffineFrame_value (pairDivisorBoundary G) (divisorAffineOpen G U)
          (divisorFullY G U C) (divisorFullY_ideal G U C)
          (divisorFullY_regular G U C) (divisorLabelIndex G U C i)).trans
          ((divisorFullY_image G U C i).trans
            (adaptedDivisorLogFrame_value G U C i).symm)

private theorem regularToDivisorSheaf_slot
    (v : Sum (AffineSections G.X U) (Fin C.r)) :
    (logCotangentPushforward G.toBase (closedInclusion G.transverse)
      (pairLogBoundary G) (divisor_boundaryCartier G)).val.app (op U.val)
      (adaptedLogSlot G U C v) =
      adaptedDivisorLogSlot G U C
        (v.map (Ideal.Quotient.mk (Ideal.span {C.t})) id) := by
  cases v with
  | inl a =>
      change (logCotangentPushforward G.toBase (closedInclusion G.transverse)
        (pairLogBoundary G) (divisor_boundaryCartier G)).val.app (op U.val)
        (logCotangentD G.toBase (pairLogBoundary G) (op U.val) a) = _
      rw [logCotangentPushforward_d]
      change logCotangentD _ _ _ (restrictFunctionToD G U a) =
        logCotangentD _ _ _ (divisorRingMap G U C (Ideal.Quotient.mk _ a))
      rw [divisorRingMap_mk]
  | inr i =>
      have h := logCotangentPushforward_dlog_affine G.toBase
        (closedInclusion G.transverse) (pairLogBoundary G)
        (divisor_boundaryCartier G) (op U.val) (adaptedLogFrame G U C i)
        (adaptedDivisorAffineOpen G U) le_rfl
      let F := logCotangentSheaf
        (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
        (pairDivisorBoundary G)
      have hi : F.val.map
          (CategoryStruct.id (op (adaptedDivisorAffineOpen G U).val))
          ((logCotangentPushforward G.toBase (closedInclusion G.transverse)
            (pairLogBoundary G) (divisor_boundaryCartier G)).val.app (op U.val)
            (logCotangentDlog G.toBase (pairLogBoundary G) (op U.val)
              (adaptedLogFrame G U C i))) =
          (logCotangentPushforward G.toBase (closedInclusion G.transverse)
            (pairLogBoundary G) (divisor_boundaryCartier G)).val.app (op U.val)
            (logCotangentDlog G.toBase (pairLogBoundary G) (op U.val)
              (adaptedLogFrame G U C i)) :=
        ConcreteCategory.congr_hom
          (F.presheaf.map_id (op (adaptedDivisorAffineOpen G U).val)) _
      change (logCotangentPushforward G.toBase (closedInclusion G.transverse)
        (pairLogBoundary G) (divisor_boundaryCartier G)).val.app (op U.val)
        (logCotangentDlog G.toBase (pairLogBoundary G) (op U.val)
          (adaptedLogFrame G U C i)) = _
      refine hi.symm.trans (h.trans ?_)
      apply logCotangentDlog_congr
      next => rfl
      next =>
        refine Eq.trans ?_ ((adaptedDivisorLogFrame_value G U C i).trans
          (divisorRingMap_mk G U C (C.y i))).symm
        simp only [LogFrame.value, LogFrame.pullbackAffine, adaptedLogFrame,
          homOfLE_refl, op_id, CategoryTheory.Functor.map_id,
          CommRingCat.id_apply, restrictFunctionToD]
        exact ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_eq_app (closedInclusion G.transverse) (U := U.val)) (C.y i)

/-- The adjoint of actual boundary restriction has the expected chart generator formula. -/
theorem regularToDivisorSheaf_generator (q : Nat) (a : AffineSections G.X U)
    (v : Fin q -> Sum (AffineSections G.X U) (Fin C.r)) :
    (regularToDivisorSheaf G q).app U.val (adaptedLogWedgeSection G U C q a v) =
      adaptedDivisorLogWedgeSection G U C q
        (Ideal.Quotient.mk (Ideal.span {C.t}) a)
        (fun j => (v j).map (Ideal.Quotient.mk (Ideal.span {C.t})) id) := by
  change (regularToDivisorSheaf G q).val.app (op U.val)
    (HSMul.hSMul a (sheafExteriorSection
      (logCotangentSheaf G.toBase (pairLogBoundary G)) q (op U.val)
      (fun j => adaptedLogSlot G U C (v j)))) = _
  rw [map_smul]
  have he : (regularToDivisorSheaf G q).val.app (op U.val)
      (sheafExteriorSection (logCotangentSheaf G.toBase (pairLogBoundary G))
        q (op U.val) (fun j => adaptedLogSlot G U C (v j))) =
      sheafExteriorSection
        (logCotangentSheaf (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
          (pairDivisorBoundary G)) q (op (adaptedDivisorAffineOpen G U).val)
        (fun j => (logCotangentPushforward G.toBase (closedInclusion G.transverse)
          (pairLogBoundary G) (divisor_boundaryCartier G)).val.app (op U.val)
          (adaptedLogSlot G U C (v j))) :=
    omegaLog_restrictBoundary_section G.toBase (closedInclusion G.transverse)
      (pairLogBoundary G) (divisor_boundaryCartier G) q (op U.val)
      (fun j => adaptedLogSlot G U C (v j))
  refine (congrArg (fun z : (N G q).val.obj (op U.val) => HSMul.hSMul a z) he).trans ?_
  change HSMul.hSMul (restrictFunctionToD G U a)
      (sheafExteriorSection
        (logCotangentSheaf (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
          (pairDivisorBoundary G)) q (op (adaptedDivisorAffineOpen G U).val)
        (fun j => (logCotangentPushforward G.toBase (closedInclusion G.transverse)
          (pairLogBoundary G) (divisor_boundaryCartier G)).val.app (op U.val)
          (adaptedLogSlot G U C (v j)))) =
    HSMul.hSMul (divisorRingMap G U C (Ideal.Quotient.mk (Ideal.span {C.t}) a))
      (sheafExteriorSection
        (logCotangentSheaf (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
          (pairDivisorBoundary G)) q (op (adaptedDivisorAffineOpen G U).val)
        (fun j => adaptedDivisorLogSlot G U C
          ((v j).map (Ideal.Quotient.mk (Ideal.span {C.t})) id)))
  apply congrArg₂ (fun (c : AffineDivisorSections G U)
    (z : (divisorLogSheaf G q).val.obj (op (adaptedDivisorAffineOpen G U).val)) =>
      HSMul.hSMul c z)
  next => exact (divisorRingMap_mk G U C a).symm
  next =>
    apply congrArg (sheafExteriorSection
      (logCotangentSheaf (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
        (pairDivisorBoundary G)) q (op (adaptedDivisorAffineOpen G U).val))
    funext j
    exact regularToDivisorSheaf_slot G U C (v j)

/-- Quotient-normalisation square for every form, not only weighted generators. -/
theorem chartNMap_quotient (q : Nat) (w : LocalM (localChart G U C) q) :
    (regularToDivisorSheaf G q).app U.val (chartMMap G U C q w) =
      chartNMap G U C q
        (logFormMap R (localChart G U C).P (localChart G U C).y
          (LocalDivRing (localChart G U C)) q w) := by
  induction w using logForms_induction R (localChart G U C).P
      (localChart G U C).y q with
  | hz => simp only [map_zero]
  | ha x y hx hy => simp only [map_add, hx, hy]
  | hv a v =>
      have hm := chartMMap_generator G U C q a v
      have hr := regularToDivisorSheaf_generator G U C q a v
      have hn := chartNMap_generator G U C q
        (Ideal.Quotient.mk (Ideal.span {C.t}) a)
        (fun j => (v j).map (Ideal.Quotient.mk (Ideal.span {C.t})) id)
      have hq := logFormMap_weightedLogWedge R (localChart G U C).P
        (localChart G U C).y (LocalDivRing (localChart G U C)) q a v
      exact (congrArg ((regularToDivisorSheaf G q).app U.val) hm).trans
        (hr.trans (hn.symm.trans (congrArg (chartNMap G U C q) hq.symm)))

/-- Affine sheaf presentation used for quasi-coherent descent. -/
def chartMFromSpecIso (q : Nat) :
    Iso ((M G q).restrict U.property.fromSpec)
      (tilde (R := CommRingCat.of (AffineSections G.X U))
        (ModuleCat.of (AffineSections G.X U) (LocalM (localChart G U C) q))) :=
  adaptedMIso G U C q

/-- Each pole stage has the numerator module as its affine presentation. -/
def chartPoleFromSpecIso (q s : Nat) :
    Iso ((PoleSheaf G q s).restrict U.property.fromSpec)
      (tilde (R := CommRingCat.of (AffineSections G.X U))
        (ModuleCat.of (AffineSections G.X U) (LocalM (localChart G U C) q))) :=
  adaptedPoleIso G U C q s

/-- The affine presentation of the actual filtered colimit. -/
def chartEFromSpecIso (q : Nat) :
    Iso ((E G q).restrict U.property.fromSpec)
      (tilde (R := CommRingCat.of (AffineSections G.X U))
        (ModuleCat.of (AffineSections G.X U) (LocalE (localChart G U C) q))) :=
  adaptedEIso G U C q

/-- The affine presentation of augmented logarithmic forms by their intrinsic image. -/
def chartLFromSpecIso (q : Nat) :
    Iso ((L G q).restrict U.property.fromSpec)
      (tilde (R := CommRingCat.of (AffineSections G.X U))
        (ModuleCat.of (AffineSections G.X U) (LocalL (localChart G U C) q))) :=
  Iso.trans
    (logAffineIso G.toBase (pairAugmentedBoundary G) U rfl
      (adaptedAugmentedEquation G U C) (adaptedAugmentedEquation_ideal G U C)
      (adaptedAugmentedEquation_regular G U C) q)
    ((tilde.functor (CommRingCat.of (AffineSections G.X U))).mapIso
      (((adaptedAugmentedRelabel G U C q).symm.trans
        (adaptedLocalLEquiv G U C q)).toModuleIso))

/-- Actual-ring module furnishing the divisor sheaf presentation. -/
def divisorFromSpecModel (q : Nat) : ModuleCat (AffineDivisorSections G U) :=
  ModuleCat.of (AffineDivisorSections G U)
    (LogForms R (AffineDivisorSections G U) (divisorFullY G U C) q)

/-- Affine presentation on D; its coefficient ring is the actual ring of sections. -/
def divisorFromSpecIso (q : Nat) :
    Iso ((divisorLogSheaf G q).restrict (adaptedDivisorAffineOpen G U).property.fromSpec)
      (tilde (R := CommRingCat.of (AffineDivisorSections G U))
        (divisorFromSpecModel G U C q)) :=
  logAffineIso (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
    (pairDivisorBoundary G) (divisorAffineOpen G U) rfl (divisorFullY G U C)
    (divisorFullY_ideal G U C) (divisorFullY_regular G U C) q

/-- Retained boundary equations in the actual ring of sections on D. -/
def adaptedDivisorEquation (i : Fin C.r) : AffineDivisorSections G U :=
  divisorRingMap G U C (Ideal.Quotient.mk (Ideal.span {C.t}) (C.y i))

/-- The divisor chart comparison before restriction of scalars from its actual ring. -/
def divisorLogSectionEquiv (q : Nat) :
    LinearEquiv (RingHom.id (AffineDivisorSections G U))
      (LogForms R (AffineDivisorSections G U) (adaptedDivisorEquation G U C) q)
      ((divisorLogSheaf G q).val.obj (op (adaptedDivisorAffineOpen G U).val)) := by
  let F := logAffineSectionMap
    (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
    (pairDivisorBoundary G) (divisorAffineOpen G U) rfl (divisorFullY G U C)
    (divisorFullY_ideal G U C) (divisorFullY_regular G U C) q
  let g : LinearMap (RingHom.id (AffineDivisorSections G U))
      (LogForms R (AffineDivisorSections G U) (adaptedDivisorEquation G U C) q)
      ((divisorLogSheaf G q).val.obj (op (adaptedDivisorAffineOpen G U).val)) :=
    { toFun := fun x => F (divisorRelabelEquiv G U C q x)
      map_add' := by intro x y; rw [map_add, map_add]
      map_smul' := by
        intro a x
        rw [RingHom.id_apply, map_smul]
        exact logAffineSectionMap_smul
          (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
          (pairDivisorBoundary G) (divisorAffineOpen G U) rfl (divisorFullY G U C)
          (divisorFullY_ideal G U C) (divisorFullY_regular G U C) q a
          (divisorRelabelEquiv G U C q x) }
  exact LinearEquiv.ofBijective g
    ((logAffineSectionMap_bijective
      (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
      (pairDivisorBoundary G) (divisorAffineOpen G U) rfl (divisorFullY G U C)
      (divisorFullY_ideal G U C) (divisorFullY_regular G U C) q).comp
        (divisorRelabelEquiv G U C q).bijective)

/-- Cotangent normalisation on an adapted affine chart. -/
def logCotangentSection :
    LinearMap (RingHom.id (AffineSections G.X U))
      (LogCotangent R (AffineSections G.X U) C.y)
      ((logCotangentSheaf G.toBase (pairLogBoundary G)).val.obj (op U.val)) :=
  adaptedMCotangentRaw G U C

@[simp] theorem logCotangentSection_d (a : AffineSections G.X U) :
    logCotangentSection G U C (LogCotangent.d R (AffineSections G.X U) C.y a) =
      logCotangentD G.toBase (pairLogBoundary G) (op U.val) a :=
  adaptedMCotangentRaw_d G U C a

@[simp] theorem logCotangentSection_dlog (i : Fin C.r) :
    logCotangentSection G U C (LogCotangent.dlog R (AffineSections G.X U) C.y i) =
      logCotangentDlog G.toBase (pairLogBoundary G) (op U.val)
        (adaptedLogFrame G U C i) :=
  adaptedMCotangentRaw_dlog G U C i

/-- The exterior chart map preserves arbitrary cotangent wedges. -/
theorem chartMMap_wedge (q : Nat)
    (v : Fin q -> LogCotangent R (AffineSections G.X U) C.y) :
    chartMMap G U C q (wedgeFin q v) =
      sheafExteriorSection (logCotangentSheaf G.toBase (pairLogBoundary G)) q
        (op U.val) (fun i => logCotangentSection G U C (v i)) :=
  bChartM_wedge G U C q v

/-- The intrinsic augmented exterior presentation, used for the wedge law. -/
def augmentedLogFormsEquiv (q : Nat) :
    LinearEquiv (RingHom.id (AffineSections G.X U))
      (LogForms R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q)
      (LocalL (localChart G U C) q) :=
  adaptedLocalLEquiv G U C q

/-- The actual augmented cotangent section belonging to an intrinsic cotangent vector. -/
def augmentedLogCotangentSection :
    LinearMap (RingHom.id (AffineSections G.X U))
      (LogCotangent R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t))
      ((logCotangentSheaf G.toBase (pairAugmentedBoundary G)).val.obj (op U.val)) :=
  adaptedAugmentedCotangentRaw G U C

@[simp] theorem augmentedLogCotangentSection_d (a : AffineSections G.X U) :
    augmentedLogCotangentSection G U C
      (LogCotangent.d R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) a) =
      logCotangentD G.toBase (pairAugmentedBoundary G) (op U.val) a :=
  adaptedAugmentedCotangentRaw_d G U C a

@[simp] theorem augmentedLogCotangentSection_dlog_some (i : Fin C.r) :
    augmentedLogCotangentSection G U C
      (LogCotangent.dlog R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) (some i)) =
      (logCotangentMapLabels G.toBase (pairLogBoundary G) (pairAugmentedBoundary G)
        Option.some (fun _ => rfl)).val.app (op U.val)
          (logCotangentSection G U C (LogCotangent.dlog R (AffineSections G.X U) C.y i)) :=
  adaptedAugmentedCotangentRaw_some G U C i

@[simp] theorem augmentedLogCotangentSection_dlog_none :
    augmentedLogCotangentSection G U C
      (LogCotangent.dlog R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) none) =
      logCotangentDlog G.toBase (pairAugmentedBoundary G) (op U.val)
        (adaptedTransverseFrame G U C) :=
  adaptedAugmentedCotangentRaw_none G U C

/-- Normalisation of augmented exterior generators in the actual sheaf. -/
theorem chartLMap_augmented_wedge (q : Nat)
    (v : Fin q -> LogCotangent R (AffineSections G.X U)
      (LogResidueOne.boundary (AffineSections G.X U) C.y C.t)) :
    chartLMap G U C q (augmentedLogFormsEquiv G U C q
      (wedgeFin q v)) =
      sheafExteriorSection (logCotangentSheaf G.toBase (pairAugmentedBoundary G)) q
        (op U.val) (fun i => augmentedLogCotangentSection G U C (v i)) := by
  change chartLMap G U C q (adaptedLocalLEquiv G U C q _) = _
  rw [chartLMap_apply, LinearEquiv.symm_apply_apply]
  exact adaptedAugmentedFormsRaw_wedge G U C q v

private def adaptedTransverseLocalizationUnit : Units (Localization.Away C.t) where
  val := algebraMap (AffineSections G.X U) (Localization.Away C.t) C.t
  inv := IsLocalization.Away.invSelf C.t
  val_inv := IsLocalization.Away.mul_invSelf C.t
  inv_val := by rw [mul_comm, IsLocalization.Away.mul_invSelf]

private def augmentedLocalizationFrame :
    BoundaryFrameMap (LogResidueOne.boundary (AffineSections G.X U) C.y C.t)
      (fun i => algebraMap (AffineSections G.X U) (Localization.Away C.t) (C.y i))
      (IsScalarTower.toAlgHom R (AffineSections G.X U) (Localization.Away C.t)) where
  target := id
  unit := fun i => i.elim (adaptedTransverseLocalizationUnit G U C) 1
  equation := by
    intro i
    cases i with
    | none => exact (mul_one _).symm
    | some i => exact (one_mul _).symm

private theorem augmentedFormsMap_eq_pull (q : Nat)
    (a : LogForms R (AffineSections G.X U)
      (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q) :
    augmentedFormsMap R (AffineSections G.X U) (Localization.Away C.t) C.y C.t q a =
      pull (augmentedLocalizationFrame G U C) q a := by
  induction a using logForms_induction R (AffineSections G.X U)
      (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q with
  | hz => simp only [map_zero]
  | ha a b ha hb => simp only [map_add, ha, hb]
  | hv a v =>
      rw [pull_generator (augmentedLocalizationFrame G U C)
        (localChart G U C).localization_boundary_regular]
      simp only [weightedLogWedge, map_smul, augmentedFormsMap_pure]
      change SMul.smul (algebraMap (AffineSections G.X U) (Localization.Away C.t) a)
        (wedgeFin q (fun j => augmentedCotangentMap R (AffineSections G.X U)
          (Localization.Away C.t) C.y C.t
          (logDifferentialGenerator R (AffineSections G.X U)
            (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) (v j)))) = _
      congr 1
      congr 1
      funext j
      cases v j with
      | inl b =>
          exact augmentedCotangentMap_d R (AffineSections G.X U)
            (Localization.Away C.t) C.y C.t b
      | inr k =>
          cases k with
          | none =>
              rw [logDifferentialGenerator, augmentedCotangentMap_none]
              simp only [slot, augmentedLocalizationFrame, id_eq, Option.elim_none,
                zero_add, adaptedTransverseLocalizationUnit]
              rfl
          | some i =>
              rw [logDifferentialGenerator, augmentedCotangentMap_some]
              simp [slot, augmentedLocalizationFrame]

/-- The augmented presentation intertwines the constructed intrinsic differentials. -/
theorem augmentedLogFormsEquiv_d (q : Nat)
    (a : LogForms R (AffineSections G.X U)
      (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q) :
    localLogD (localChart G U C) q (augmentedLogFormsEquiv G U C q a) =
      augmentedLogFormsEquiv G U C (q + 1)
        (Intrinsic.dP R (AffineSections G.X U)
          (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q a) := by
  apply Subtype.ext
  change Intrinsic.dP R (Localization.Away C.t)
    (fun i => algebraMap (AffineSections G.X U) (Localization.Away C.t) (C.y i)) q
    (augmentedFormsMap R (AffineSections G.X U) (Localization.Away C.t) C.y C.t q a) =
    augmentedFormsMap R (AffineSections G.X U) (Localization.Away C.t) C.y C.t (q + 1)
      (Intrinsic.dP R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q a)
  exact (congrArg (Intrinsic.dP R (Localization.Away C.t)
    (fun i => algebraMap (AffineSections G.X U) (Localization.Away C.t) (C.y i)) q)
    (augmentedFormsMap_eq_pull G U C q a)).trans
      ((pull_d (augmentedLocalizationFrame G U C)
        (localChart G U C).localization_boundary_regular q a).symm.trans
        (augmentedFormsMap_eq_pull G U C (q + 1)
          (Intrinsic.dP R (AffineSections G.X U)
            (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q a)).symm)

end ChartNormalizations

section ArbitraryAffineRestriction

variable {X : Scheme.{0}} (V : X.affineOpens) (F : X.Modules)

/-- The image of the top open under the affine chart is its original open. -/
theorem affineFromSpec_image_eq : V.property.fromSpec.opensFunctor.obj Top.top = V.val :=
  affineFromSpec_image V

/-- Top sections after native restriction recover actual affine sections. -/
def affineRestrictionTopEquiv :
    LinearEquiv (RingHom.id (AffineSections X V))
      ((modulesSpecToSheaf.obj (F.restrict V.property.fromSpec)).obj.obj (op Top.top))
      (F.val.obj (op V.val)) :=
  LinearEquiv.ofBijective (affineRestrictionTopMap V F)
    (affineRestrictionTopMap_bijective V F)

@[simp] theorem affineRestrictionTopEquiv_apply
    (x : (modulesSpecToSheaf.obj (F.restrict V.property.fromSpec)).obj.obj (op Top.top)) :
    affineRestrictionTopEquiv V F x =
      F.presheaf.map (eqToHom (affineFromSpec_image_eq V).symm).op
        ((F.restrictAppIso V.property.fromSpec Top.top).hom x) := rfl

end ArbitraryAffineRestriction

section AffineBasicSections

variable {X : Scheme.{0}} (V : X.affineOpens) (F : X.Modules) (f : AffineSections X V)

/-- Sections on a distinguished open with the action of the larger affine ring. -/
def affineBasicSections : ModuleCat (AffineSections X V) :=
  (ModuleCat.restrictScalars
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom).obj
      (F.val.obj (op (X.basicOpen f)))

private theorem affineFromSpec_basic_scalar (a : AffineSections X V) :
    X.presheaf.map (eqToHom (V.property.fromSpec_image_basicOpen f).symm).op
      ((V.property.fromSpec.appIso (PrimeSpectrum.basicOpen f)).inv
        ((Spec (CommRingCat.of (AffineSections X V))).presheaf.map
          (homOfLE (show PrimeSpectrum.basicOpen f <= Top.top from le_top)).op
          ((chartSpecSectionsIso (AffineSections X V)).inv a))) =
      X.presheaf.map (homOfLE (X.basicOpen_le f)).op a := by
  have hn := congrArg (fun k => k ((chartSpecSectionsIso (AffineSections X V)).inv a))
    (V.property.fromSpec.appIso_inv_naturality
      (homOfLE (show PrimeSpectrum.basicOpen f <= Top.top from le_top)).op)
  change (V.property.fromSpec.appIso (PrimeSpectrum.basicOpen f)).inv
    ((Spec (CommRingCat.of (AffineSections X V))).presheaf.map
      (homOfLE (show PrimeSpectrum.basicOpen f <= Top.top from le_top)).op
      ((chartSpecSectionsIso (AffineSections X V)).inv a)) = _ at hn
  rw [hn]
  have hh := congrArg
    (fun k => X.presheaf.map (homOfLE (X.basicOpen_le f)).op k)
    (affineFromSpec_scalar V a)
  rw [<- hh]
  have hpath :
      (V.property.fromSpec.opensFunctor.map
        (homOfLE (show PrimeSpectrum.basicOpen f <= Top.top from le_top))).op ≫
          (eqToHom (V.property.fromSpec_image_basicOpen f).symm).op =
        (eqToHom (affineFromSpec_image V).symm).op ≫
          (homOfLE (X.basicOpen_le f)).op := Subsingleton.elim _ _
  have hmap := congrArg X.presheaf.map hpath
  simp only [X.presheaf.map_comp] at hmap
  exact ConcreteCategory.congr_hom hmap _

/-- Actual distinguished-open section comparison with the native affine restriction. -/
def affineRestrictionBasicOpenEquiv :
    LinearEquiv (RingHom.id (AffineSections X V))
      ((modulesSpecToSheaf.obj (F.restrict V.property.fromSpec)).obj.obj
        (op (PrimeSpectrum.basicOpen f)))
      (affineBasicSections V F f) := by
  let g : LinearMap (RingHom.id (AffineSections X V))
      ((modulesSpecToSheaf.obj (F.restrict V.property.fromSpec)).obj.obj
        (op (PrimeSpectrum.basicOpen f))) (affineBasicSections V F f) :=
    { toFun := fun x => F.presheaf.map
        (eqToHom (V.property.fromSpec_image_basicOpen f).symm).op
        ((F.restrictAppIso V.property.fromSpec (PrimeSpectrum.basicOpen f)).hom x)
      map_add' := by intro x y; simp only [map_add]
      map_smul' := by
        intro a x
        change F.presheaf.map _
          ((F.restrictAppIso V.property.fromSpec (PrimeSpectrum.basicOpen f)).hom
            (HSMul.hSMul
              ((Spec (CommRingCat.of (AffineSections X V))).presheaf.map
                (homOfLE (show PrimeSpectrum.basicOpen f <= Top.top from le_top)).op
                ((chartSpecSectionsIso (AffineSections X V)).inv a))
              (show (F.restrict V.property.fromSpec).val.obj
                (op (PrimeSpectrum.basicOpen f)) from x))) = _
        rw [Scheme.Modules.smul_restrictAppIso_hom_apply, Scheme.Modules.map_smul,
          affineFromSpec_basic_scalar]
        rfl }
  exact LinearEquiv.ofBijective g
    ((ConcreteCategory.bijective_of_isIso
      (F.presheaf.map (eqToHom (V.property.fromSpec_image_basicOpen f).symm).op)).comp
      (ConcreteCategory.bijective_of_isIso
        (F.restrictAppIso V.property.fromSpec (PrimeSpectrum.basicOpen f)).hom))

/-- Restriction with the source affine ring acting on both sides. -/
def affineBasicRestriction :
    LinearMap (RingHom.id (AffineSections X V))
      (F.val.obj (op V.val)) (affineBasicSections V F f) where
  toFun := F.presheaf.map (homOfLE (X.basicOpen_le f)).op
  map_add' := by intro a b; exact map_add _ a b
  map_smul' := by intro a x; exact Scheme.Modules.map_smul F _ a x

@[simp] theorem affineRestrictionTop_basic
    (x : (modulesSpecToSheaf.obj (F.restrict V.property.fromSpec)).obj.obj (op Top.top)) :
    affineRestrictionBasicOpenEquiv V F f
      (((modulesSpecToSheaf.obj (F.restrict V.property.fromSpec)).obj.map
        (homOfLE (show PrimeSpectrum.basicOpen f <= Top.top from le_top)).op).hom x) =
      affineBasicRestriction V F f (affineRestrictionTopEquiv V F x) := by
  change F.presheaf.map _
    ((F.restrictAppIso V.property.fromSpec (PrimeSpectrum.basicOpen f)).hom
      ((F.restrict V.property.fromSpec).presheaf.map _ x)) =
    F.presheaf.map _ (F.presheaf.map _
      ((F.restrictAppIso V.property.fromSpec Top.top).hom x))
  rw [Scheme.Modules.map_restrictAppIso_hom_apply]
  have hpath :
      (V.property.fromSpec.opensFunctor.map
        (homOfLE (show PrimeSpectrum.basicOpen f <= Top.top from le_top))).op ≫
          (eqToHom (V.property.fromSpec_image_basicOpen f).symm).op =
        (eqToHom (affineFromSpec_image V).symm).op ≫
          (homOfLE (X.basicOpen_le f)).op := Subsingleton.elim _ _
  have hmap := congrArg F.presheaf.map hpath
  simp only [F.presheaf.map_comp] at hmap
  exact ConcreteCategory.congr_hom hmap _

/-- Quasi-coherent sections on actual distinguished opens are module localizations. -/
theorem affineSections_isLocalizedModule [F.IsQuasicoherent] :
    IsLocalizedModule (Submonoid.powers f) (affineBasicRestriction V F f) := by
  let H := modulesSpecToSheaf.obj (F.restrict V.property.fromSpec)
  let g := (H.obj.map
    (homOfLE (show PrimeSpectrum.basicOpen f <= Top.top from le_top)).op).hom
  have hlocal : IsLocalizing H := by
    have he : (tilde.functor (CommRingCat.of (AffineSections X V))).essImage
        (F.restrict V.property.fromSpec) := by
      rw [essImage_tilde]
      infer_instance
    obtain ⟨T, ⟨e⟩⟩ := he
    exact isLocalizing_of_iso (modulesSpecToSheaf.mapIso e) (isLocalizing_tilde T)
  have hg : IsLocalizedModule (Submonoid.powers f) g := hlocal f
  have hcomp : (affineBasicRestriction V F f).comp
      (affineRestrictionTopEquiv V F).toLinearMap =
      (affineRestrictionBasicOpenEquiv V F f).toLinearMap.comp g := by
    ext x
    exact (affineRestrictionTop_basic V F f x).symm
  apply (IsLocalizedModule.comp_iff_of_bijective_right (Submonoid.powers f)
    (affineRestrictionTopEquiv V F).toLinearMap (affineRestrictionTopEquiv V F).bijective).mp
  rw [hcomp]
  exact (IsLocalizedModule.comp_iff_of_bijective_left (Submonoid.powers f)
    (affineRestrictionBasicOpenEquiv V F f).toLinearMap
    (affineRestrictionBasicOpenEquiv V F f).bijective).mpr hg

end AffineBasicSections

end Projective.CommonResidue.GeometricSNC
