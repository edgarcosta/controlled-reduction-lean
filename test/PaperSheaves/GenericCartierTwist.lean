import PoleReduction.DifferentialForms.SheafCartierTwist

/-! Public consumers for actual Cartier ideal frames and reciprocal twists. -/

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory AlgebraicGeometry
open Projective.GeometricCohomology

universe u

example {X : Scheme.{u}} (D : EffectiveCartierData X) (m : Nat) : X.Modules :=
  cartierTwist D m

example {X : Scheme.{u}} (D : EffectiveCartierData X) :
    CategoryTheory.Iso (cartierTwist D 0) (SheafOfModules.unit X.ringCatSheaf) :=
  cartierTwist_zero D

example {X : Scheme.{u}} (D : EffectiveCartierData X) (m : Nat) :
    Quiver.Hom (cartierTwist D m) (cartierTwist D (m + 1)) :=
  cartierTwistSucc D m

example {X : Scheme.{u}} (D : EffectiveCartierData X) (m : Nat) :
    Quiver.Hom (SheafOfModules.unit X.ringCatSheaf) (cartierTwist D m) :=
  cartierTwistSection D m

example {X : Scheme.{u}} (D : EffectiveCartierData X) :
    cartierTwistSection D 0 = (cartierTwist_zero D).inv :=
  cartierTwistSection_zero D

example {X : Scheme.{u}} (D : EffectiveCartierData X) (m : Nat) :
    cartierTwistSection D (m + 1) =
      CategoryStruct.comp (cartierTwistSection D m) (cartierTwistSucc D m) :=
  cartierTwistSection_succ D m

example (X : Scheme.{u}) (m : Nat) :
    CategoryTheory.Iso (cartierTwist (zeroCartierData X) m)
      (SheafOfModules.unit X.ringCatSheaf) :=
  cartierTwist_empty X m

example {X : Scheme.{u}} (D : EffectiveCartierData X) (U : X.affineOpens) :
    LinearEquiv (RingHom.id (X.presheaf.obj (Opposite.op U.1)))
      ((cartierIdealModule D).val.obj (Opposite.op U.1)) (D.val.ideal U) :=
  cartierIdealSections D U

example {X : Scheme.{u}} (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (Opposite.op U.1))
    (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (Opposite.op U.1) => t * a))
    (a : X.presheaf.obj (Opposite.op U.1)) :
    (cartierIdealSections D U (cartierIdealFrame D U t ht hreg a)).val = t * a :=
  cartierIdealFrame_coe D U t ht hreg a

example {X : Scheme.{u}} (D : EffectiveCartierData X) (U : X.affineOpens)
    (a : (cartierIdealModule D).val.obj (Opposite.op U.1)) :
    (cartierIdealSections D U a).val = cartierIdealInclusion D U.1 a :=
  cartierIdealSections_coe D U a

example {X : Scheme.{u}} (D : EffectiveCartierData X) (x : X) :
    Exists fun U : X.affineOpens => And (Membership.mem U.1 x)
      (Nonempty (CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U.1))
        ((cartierIdealModule D).over U.1))) :=
  cartierIdealLocallyTrivial D x

example {X : Scheme.{u}} (D : EffectiveCartierData X) (U V : X.affineOpens)
    (h : V.1 <= U.1) (a : (cartierIdealModule D).val.obj (Opposite.op U.1)) :
    (cartierIdealSections D V
      ((cartierIdealModule D).val.map (homOfLE h).op a)).val =
      X.presheaf.map (homOfLE h).op (cartierIdealSections D U a).val :=
  cartierIdealSections_restrict D U V h a

example {X : Scheme.{u}} (D : EffectiveCartierData X) (U V : X.affineOpens)
    (h : V.1 <= U.1) (t : X.presheaf.obj (Opposite.op U.1))
    (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (Opposite.op U.1) => t * a)) :
    And (D.val.ideal V = Ideal.span {X.presheaf.map (homOfLE h).op t})
      (Function.Injective (fun a : X.presheaf.obj (Opposite.op V.1) =>
        X.presheaf.map (homOfLE h).op t * a)) :=
  cartierIdealEquation_restrict D U V h t ht hreg

example {X : Scheme.{u}} (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (Opposite.op U.1))
    (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (Opposite.op U.1) => t * a))
    (m : Nat) (B : Over U.1) (f : cartierTwistLocalFunctional D m B.left) :
    (cartierTwist_affine D U t ht hreg m).hom.val.app (Opposite.op B)
        (cartierTwistOfFunctional D m B.left f) =
      f.val (Subtype.mk B.left le_rfl)
        ((cartierIdealPowerFrame D U t ht hreg m).hom.val.app (Opposite.op B)
          (1 : X.presheaf.obj (Opposite.op B.left))) :=
  cartierTwist_affine_evaluation D U t ht hreg m B f

example {X : Scheme.{u}} (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (Opposite.op U.1))
    (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (Opposite.op U.1) => t * a)) (m : Nat)
    (g : Quiver.Hom ((cartierTwist D m).over U.1)
      (SheafOfModules.unit (X.ringCatSheaf.over U.1)))
    (hg : forall (B : Over U.1) (f : cartierTwistLocalFunctional D m B.left),
      g.val.app (Opposite.op B) (cartierTwistOfFunctional D m B.left f) =
        f.val (Subtype.mk B.left le_rfl)
          ((cartierIdealPowerFrame D U t ht hreg m).hom.val.app (Opposite.op B)
            (1 : X.presheaf.obj (Opposite.op B.left)))) :
    g = (cartierTwist_affine D U t ht hreg m).hom :=
  cartierTwist_affine_unique D U t ht hreg m g hg

example {X : Scheme.{u}} (D : EffectiveCartierData X) (U V : X.affineOpens)
    (h : V.1 <= U.1) (t : X.presheaf.obj (Opposite.op U.1))
    (t' : X.presheaf.obj (Opposite.op V.1)) (v : Units (X.presheaf.obj (Opposite.op V.1)))
    (ht : D.val.ideal U = Ideal.span {t}) (ht' : D.val.ideal V = Ideal.span {t'})
    (hreg : Function.Injective (fun a : X.presheaf.obj (Opposite.op U.1) => t * a))
    (hreg' : Function.Injective (fun a : X.presheaf.obj (Opposite.op V.1) => t' * a))
    (hv : X.presheaf.map (homOfLE h).op t = v.val * t') (m : Nat)
    (a : X.presheaf.obj (Opposite.op U.1)) :
    (show X.presheaf.obj (Opposite.op V.1) from
      (cartierTwist_affine D V t' ht' hreg' m).hom.val.app
        (Opposite.op (Over.mk (CategoryStruct.id V.1)))
        ((cartierTwist D m).val.map (homOfLE h).op
          ((cartierTwist_affine D U t ht hreg m).inv.val.app
            (Opposite.op (Over.mk (CategoryStruct.id U.1))) a))) =
      v.inv ^ m * X.presheaf.map (homOfLE h).op a :=
  cartierTwist_affine_transition D U V h t t' v ht ht' hreg hreg' hv m a

example {X : Scheme.{u}} (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (Opposite.op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (Opposite.op U.1) => t * a))
    (m : Nat) (a : (cartierTwist D m).val.obj (Opposite.op U.1)) :
    (show X.presheaf.obj (Opposite.op U.1) from
      (cartierTwist_affine D U t ht hreg (m + 1)).hom.val.app
        (Opposite.op (Over.mk (CategoryStruct.id U.1))) ((cartierTwistSucc D m).val.app
          (Opposite.op U.1) a)) =
      t * (show X.presheaf.obj (Opposite.op U.1) from
        (cartierTwist_affine D U t ht hreg m).hom.val.app
          (Opposite.op (Over.mk (CategoryStruct.id U.1))) a) :=
  cartierTwistSucc_affine D U t ht hreg m a

example {X : Scheme.{u}} (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (Opposite.op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (Opposite.op U.1) => t * a))
    (m : Nat) (a : X.presheaf.obj (Opposite.op U.1)) :
    (show X.presheaf.obj (Opposite.op U.1) from
      (cartierTwist_affine D U t ht hreg m).hom.val.app
        (Opposite.op (Over.mk (CategoryStruct.id U.1)))
        ((cartierTwistSection D m).val.app (Opposite.op U.1) a)) = t ^ m * a :=
  cartierTwistSection_affine D U t ht hreg m a

example {X : Scheme.{u}} (D : EffectiveCartierData X) (m n : Nat) :
    CategoryTheory.Iso
      ((PresheafOfModules.sheafification (CategoryStruct.id X.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj
          (cartierTwist D m).val (cartierTwist D n).val))
      (cartierTwist D (m + n)) := cartierTwist_tensor D m n

example {X : Scheme} (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (Opposite.op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (Opposite.op U.1) => t * a))
    (m n : Nat) (a : (cartierTwist D m).val.obj (Opposite.op U.1))
    (b : (cartierTwist D n).val.obj (Opposite.op U.1)) :
    (show X.presheaf.obj (Opposite.op U.1) from
      (cartierTwist_affine D U t ht hreg (m + n)).hom.val.app
        (Opposite.op (Over.mk (CategoryStruct.id U.1)))
        ((cartierTwist_tensor D m n).hom.val.app (Opposite.op U.1)
          (sheafTensorSection (cartierTwist D m) (cartierTwist D n) (Opposite.op U.1) a b))) =
      (show X.presheaf.obj (Opposite.op U.1) from
        (cartierTwist_affine D U t ht hreg m).hom.val.app
          (Opposite.op (Over.mk (CategoryStruct.id U.1))) a) *
      (show X.presheaf.obj (Opposite.op U.1) from
        (cartierTwist_affine D U t ht hreg n).hom.val.app
          (Opposite.op (Over.mk (CategoryStruct.id U.1))) b) :=
  cartierTwist_tensor_affine D U t ht hreg m n a b

open Opposite

example {X Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (U : Y.affineOpens)
    (t : Y.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : Y.presheaf.obj (op U.1) => t * a))
    (m : Nat) (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U.1) :
    CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over V))
      (((Scheme.Modules.pullback f).obj (cartierTwist D m)).over V) :=
  cartierTwist_pullbackFrame f D U t ht hreg m V h

example {X Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (U : Y.affineOpens)
    (t : Y.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : Y.presheaf.obj (op U.1) => t * a))
    (m : Nat) (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U.1) :
    (cartierTwist_pullbackFrame f D U t ht hreg m V h).hom.val.app
        (op (Over.mk (CategoryStruct.id V))) (1 : X.presheaf.obj (op V)) =
      ((Scheme.Modules.pullback f).obj (cartierTwist D m)).val.map (homOfLE h).op
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (cartierTwist D m)).val.app
          (op U.1) ((cartierTwist_affine D U t ht hreg m).inv.val.app
            (op (Over.mk (CategoryStruct.id U.1))) (1 : Y.presheaf.obj (op U.1)))) :=
  cartierTwist_pullbackFrame_unit f D U t ht hreg m V h

example {X Y : Scheme.{u}} (f : Quiver.Hom X Y) (D : EffectiveCartierData Y)
    (h : IsEffectiveCartierIdeal X (D.val.comap f)) (m : Nat) :
    CategoryTheory.Iso ((Scheme.Modules.pullback f).obj (cartierTwist D m))
      (cartierTwist (Subtype.mk (D.val.comap f) h) m) :=
  cartierTwist_pullback f D h m

example {X Y : Scheme.{u}} (f : Quiver.Hom X Y) [Flat f]
    (D : EffectiveCartierData Y) (m : Nat) :
    CategoryTheory.Iso ((Scheme.Modules.pullback f).obj (cartierTwist D m))
      (cartierTwist (effectiveCartierData_flatPullback D f) m) :=
  cartierTwist_pullback f D (effectiveCartierData_flatPullback D f).property m

example {X Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (U : Y.affineOpens) (V : X.affineOpens)
    (h : V.1 <= (TopologicalSpace.Opens.map f.base).obj U.1)
    (t : Y.presheaf.obj (op U.1)) (s : X.presheaf.obj (op V.1))
    (v : Units (X.presheaf.obj (op V.1)))
    (ht : D.val.ideal U = Ideal.span {t})
    (hs : (D.val.comap f).ideal V = Ideal.span {s})
    (hreg : Function.Injective (fun a : Y.presheaf.obj (op U.1) => t * a))
    (hregs : Function.Injective (fun a : X.presheaf.obj (op V.1) => s * a))
    (hv : (f.appLE U V h).hom t = v.val * s) (m : Nat) (a : Y.presheaf.obj (op U.1)) :
    (show X.presheaf.obj (op V.1) from
      (cartierTwist_affine (Subtype.mk (D.val.comap f) hD) V s hs hregs m).hom.val.app
        (op (Over.mk (CategoryStruct.id V.1)))
        ((cartierTwist_pullback f D hD m).hom.val.app (op V.1)
          (((Scheme.Modules.pullback f).obj (cartierTwist D m)).val.map (homOfLE h).op
            (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (cartierTwist D m)).val.app
              (op U.1) ((cartierTwist_affine D U t ht hreg m).inv.val.app
                (op (Over.mk (CategoryStruct.id U.1))) a))))) =
      v.inv ^ m * (f.appLE U V h).hom a :=
  cartierTwist_pullback_affine f D hD U V h t s v ht hs hreg hregs hv m a

example {X Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f)) (m : Nat) :
    CategoryStruct.comp ((Scheme.Modules.pullback f).map (cartierTwistSucc D m))
      (cartierTwist_pullback f D hD (m + 1)).hom =
    CategoryStruct.comp (cartierTwist_pullback f D hD m).hom
      (cartierTwistSucc (Subtype.mk (D.val.comap f) hD) m) :=
  cartierTwistSucc_pullback f D hD m

example {X Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f)) (m : Nat) :
    CategoryStruct.comp ((Scheme.Modules.pullback f).map (cartierTwistSection D m))
      (cartierTwist_pullback f D hD m).hom =
    CategoryStruct.comp (cartierTwist_unitPullbackIso f).hom
      (cartierTwistSection (Subtype.mk (D.val.comap f) hD) m) :=
  cartierTwistSection_pullback f D hD m

example {X : Scheme.{u}} (D E : EffectiveCartierData X)
    (h : IsEffectiveCartierIdeal D.val.subscheme (E.val.comap D.val.subschemeι)) (m : Nat) :
    CategoryTheory.Iso ((Scheme.Modules.pullback D.val.subschemeι).obj (cartierTwist E m))
      (cartierTwist (Subtype.mk (E.val.comap D.val.subschemeι) h) m) :=
  cartierTwist_pullback D.val.subschemeι E h m

example {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (pX : Quiver.Hom X (Spec (CommRingCat.of R)))
    (D : EffectiveCartierData X) (m : Nat) :
    let f := CategoryTheory.Limits.pullback.fst pX
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))
    Exists fun h : IsEffectiveCartierIdeal _ (D.val.comap f) =>
      Nonempty (CategoryTheory.Iso ((Scheme.Modules.pullback f).obj (cartierTwist D m))
        (cartierTwist (Subtype.mk (D.val.comap f) h) m)) := by
  let phi := CommRingCat.ofHom (algebraMap R K)
  have hf : phi.hom.Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K (nonZeroDivisors R))
  letI : Flat (Spec.map phi) := Flat.SpecMap_iff.mpr hf
  let f := CategoryTheory.Limits.pullback.fst pX (Spec.map phi)
  exact Exists.intro (effectiveCartierData_flatPullback D f).property
    (Nonempty.intro (cartierTwist_pullback f D (effectiveCartierData_flatPullback D f).property m))

example {X Y : Scheme.{u}} (f : Quiver.Hom X Y) (D : EffectiveCartierData Y)
    (hD : IsEffectiveCartierIdeal X (D.val.comap f)) (m : Nat) (U : Y.Opens) (V : X.Opens)
    (h : V <= (TopologicalSpace.Opens.map f.base).obj U)
    (a : (cartierTwist D m).val.obj (op U)) :
    (cartierTwist (Subtype.mk (D.val.comap f) hD) m).val.obj (op V) :=
  cartierTwist_pullbackSection f D hD m U V h a

example {X Y : Scheme.{0}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (m n : Nat) (U : Y.Opens) (V : X.Opens)
    (h : V <= (TopologicalSpace.Opens.map f.base).obj U)
    (a : (cartierTwist D m).val.obj (op U)) (b : (cartierTwist D n).val.obj (op U)) :
    cartierTwist_pullbackSection f D hD (m + n) U V h
      ((cartierTwist_tensor D m n).hom.val.app (op U)
        (sheafTensorSection (cartierTwist D m) (cartierTwist D n) (op U) a b)) =
    (cartierTwist_tensor (Subtype.mk (D.val.comap f) hD) m n).hom.val.app (op V)
      (sheafTensorSection (cartierTwist (Subtype.mk (D.val.comap f) hD) m)
        (cartierTwist (Subtype.mk (D.val.comap f) hD) n) (op V)
        (cartierTwist_pullbackSection f D hD m U V h a)
        (cartierTwist_pullbackSection f D hD n U V h b)) :=
  cartierTwist_pullback_tensor f D hD m n U V h a b

example {X : Scheme.{u}} (D : EffectiveCartierData X) (m : Nat) :
    CategoryTheory.Iso.trans
      (cartierTwist_pullback (CategoryStruct.id X) D (cartierTwist_idRegular D) m)
      (cartierTwist_congr (cartierTwist_idData D) m) =
    (Scheme.Modules.pullbackId X).app (cartierTwist D m) :=
  cartierTwist_pullback_id D m

example {X Y Z : Scheme.{u}} (f : Quiver.Hom X Y) (g : Quiver.Hom Z X)
    (D : EffectiveCartierData Y) (hF : IsEffectiveCartierIdeal X (D.val.comap f))
    (hG : IsEffectiveCartierIdeal Z ((D.val.comap f).comap g)) (m : Nat) :
    CategoryStruct.comp ((Scheme.Modules.pullbackComp g f).hom.app (cartierTwist D m))
      (cartierTwist_pullback (CategoryStruct.comp g f) D
        (cartierTwist_comapComp_regular f g D hG) m).hom =
    CategoryStruct.comp ((Scheme.Modules.pullback g).map (cartierTwist_pullback f D hF m).hom)
      (CategoryStruct.comp (cartierTwist_pullback g (Subtype.mk (D.val.comap f) hF) hG m).hom
        (cartierTwist_congr (cartierTwist_comapComp_data f g D hF hG) m).hom) :=
  cartierTwist_pullback_comp f g D hF hG m

example {X Y Z : Scheme.{u}} (f : Quiver.Hom X Y) (g : Quiver.Hom Z X) [Flat f] [Flat g]
    (D : EffectiveCartierData Y) (m : Nat) :
    let hF := (effectiveCartierData_flatPullback D f).property
    let hG := (effectiveCartierData_flatPullback (effectiveCartierData_flatPullback D f) g).property
    CategoryStruct.comp ((Scheme.Modules.pullbackComp g f).hom.app (cartierTwist D m))
      (cartierTwist_pullback (CategoryStruct.comp g f) D
        (cartierTwist_comapComp_regular f g D hG) m).hom =
    CategoryStruct.comp ((Scheme.Modules.pullback g).map (cartierTwist_pullback f D hF m).hom)
      (CategoryStruct.comp (cartierTwist_pullback g (Subtype.mk (D.val.comap f) hF) hG m).hom
        (cartierTwist_congr (cartierTwist_comapComp_data f g D hF hG) m).hom) :=
  cartierTwist_pullback_comp f g D (effectiveCartierData_flatPullback D f).property
    (effectiveCartierData_flatPullback (effectiveCartierData_flatPullback D f) g).property m

example {X Y : Scheme.{u}} (f : Quiver.Hom X Y) (D : EffectiveCartierData Y)
    (hD : IsEffectiveCartierIdeal X (D.val.comap f)) (m n : Nat) :
    CategoryStruct.comp ((Scheme.Modules.pullback f).map (cartierTwist_tensor D m n).hom)
      (cartierTwist_pullback f D hD (m + n)).hom =
    CategoryStruct.comp (cartierTwist_tensorPullbackHom f D m n)
      (CategoryStruct.comp
        ((PresheafOfModules.sheafification (CategoryStruct.id X.ringCatSheaf.obj)).map
          (PresheafOfModulesOfCommRing.Monoidal.tensorHom
            (cartierTwist_pullback f D hD m).hom.val (cartierTwist_pullback f D hD n).hom.val))
        (cartierTwist_tensor (Subtype.mk (D.val.comap f) hD) m n).hom) :=
  cartierTwist_pullback_tensor_hom f D hD m n

example (X : Scheme.{u}) (m : Nat) :
    CategoryStruct.comp (cartierTwistSection (zeroCartierData X) m) (cartierTwist_empty X m).hom =
      CategoryStruct.id (SheafOfModules.unit X.ringCatSheaf) :=
  cartierTwistSection_empty X m

example {X Y : Scheme.{u}} (f : Quiver.Hom X Y) [Flat f] (D : EffectiveCartierData Y) (m : Nat) :
    CategoryStruct.comp ((Scheme.Modules.pullback f).map (cartierTwistSucc D m))
      (cartierTwist_pullback f D (effectiveCartierData_flatPullback D f).property (m + 1)).hom =
    CategoryStruct.comp
      (cartierTwist_pullback f D (effectiveCartierData_flatPullback D f).property m).hom
      (cartierTwistSucc (effectiveCartierData_flatPullback D f) m) :=
  cartierTwistSucc_flatPullback f D m

example {X Y : Scheme.{u}} (f : Quiver.Hom X Y) [IsOpenImmersion f]
    (D : EffectiveCartierData Y) (m : Nat) :
    CategoryStruct.comp ((Scheme.Modules.pullback f).map (cartierTwistSucc D m))
      (cartierTwist_pullback f D (effectiveCartierData_flatPullback D f).property (m + 1)).hom =
    CategoryStruct.comp
      (cartierTwist_pullback f D (effectiveCartierData_flatPullback D f).property m).hom
      (cartierTwistSucc (effectiveCartierData_flatPullback D f) m) :=
  cartierTwistSucc_openPullback f D m

example {X Y : Scheme.{u}} (f : Quiver.Hom X Y) [Flat f] (D : EffectiveCartierData Y) (m : Nat) :
    CategoryStruct.comp ((Scheme.Modules.pullback f).map (cartierTwistSection D m))
      (cartierTwist_pullback f D (effectiveCartierData_flatPullback D f).property m).hom =
    CategoryStruct.comp (cartierTwist_unitPullbackIso f).hom
      (cartierTwistSection (effectiveCartierData_flatPullback D f) m) :=
  cartierTwistSection_flatPullback f D m

example {X Y : Scheme.{u}} (f : Quiver.Hom X Y) [IsOpenImmersion f]
    (D : EffectiveCartierData Y) (m : Nat) :
    CategoryStruct.comp ((Scheme.Modules.pullback f).map (cartierTwistSection D m))
      (cartierTwist_pullback f D (effectiveCartierData_flatPullback D f).property m).hom =
    CategoryStruct.comp (cartierTwist_unitPullbackIso f).hom
      (cartierTwistSection (effectiveCartierData_flatPullback D f) m) :=
  cartierTwistSection_openPullback f D m

example {X Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (U : Y.affineOpens) (V : X.affineOpens)
    (h : V.1 <= (TopologicalSpace.Opens.map f.base).obj U.1)
    (t : Y.presheaf.obj (op U.1)) (s : X.presheaf.obj (op V.1))
    (v : Units (X.presheaf.obj (op V.1)))
    (ht : D.val.ideal U = Ideal.span {t})
    (hs : (D.val.comap f).ideal V = Ideal.span {s})
    (hreg : Function.Injective (fun a : Y.presheaf.obj (op U.1) => t * a))
    (hregs : Function.Injective (fun a : X.presheaf.obj (op V.1) => s * a))
    (hv : (f.appLE U V h).hom t = v.val * s) (m : Nat)
    (a : cartierTwistLocalFunctional D m U.1) :
    (show X.presheaf.obj (op V.1) from
      (cartierTwist_affine (Subtype.mk (D.val.comap f) hD) V s hs hregs m).hom.val.app
        (op (Over.mk (CategoryStruct.id V.1)))
        (cartierTwist_pullbackSection f D hD m U.1 V.1 h (cartierTwistOfFunctional D m U.1 a))) =
    v.inv ^ m * (f.appLE U V h).hom
      (a.val (Subtype.mk U.1 le_rfl)
        ((cartierIdealPowerFrame D U t ht hreg m).hom.val.app
          (op (Over.mk (CategoryStruct.id U.1))) (1 : Y.presheaf.obj (op U.1)))) :=
  cartierTwist_pullback_evaluation f D hD U V h t s v ht hs hreg hregs hv m a

example {X Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f)) (m : Nat)
    (U U' : Y.Opens) (V V' : X.Opens) (hU : U' <= U) (hV : V' <= V)
    (h : V <= (TopologicalSpace.Opens.map f.base).obj U)
    (h' : V' <= (TopologicalSpace.Opens.map f.base).obj U')
    (a : (cartierTwist D m).val.obj (op U)) :
    (cartierTwist (Subtype.mk (D.val.comap f) hD) m).val.map (homOfLE hV).op
      (cartierTwist_pullbackSection f D hD m U V h a) =
    cartierTwist_pullbackSection f D hD m U' V' h' ((cartierTwist D m).val.map (homOfLE hU).op a) :=
  cartierTwist_pullbackSection_restrict f D hD m U U' V V' hU hV h h' a

example {X Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (U : Y.affineOpens) (V : X.affineOpens)
    (h : V.1 <= (TopologicalSpace.Opens.map f.base).obj U.1)
    (t : Y.presheaf.obj (op U.1)) (s : X.presheaf.obj (op V.1))
    (v : Units (X.presheaf.obj (op V.1)))
    (ht : D.val.ideal U = Ideal.span {t})
    (hs : (D.val.comap f).ideal V = Ideal.span {s})
    (hreg : Function.Injective (fun a : Y.presheaf.obj (op U.1) => t * a))
    (hregs : Function.Injective (fun a : X.presheaf.obj (op V.1) => s * a))
    (hv : (f.appLE U V h).hom t = v.val * s) (m : Nat)
    (a : (cartierTwist D m).val.obj (op U.1)) :
    (show X.presheaf.obj (op V.1) from
      (cartierTwist_affine (Subtype.mk (D.val.comap f) hD) V s hs hregs m).hom.val.app
        (op (Over.mk (CategoryStruct.id V.1)))
        (cartierTwist_pullbackSection f D hD m U.1 V.1 h a)) =
    v.inv ^ m * (f.appLE U V h).hom
      ((cartierTwist_affine D U t ht hreg m).hom.val.app
        (op (Over.mk (CategoryStruct.id U.1))) a) :=
  cartierTwist_pullbackSection_affine f D hD U V h t s v ht hs hreg hregs hv m a

example {X Y : Scheme.{0}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (U : Y.affineOpens) (V : X.affineOpens)
    (h : V.1 <= (TopologicalSpace.Opens.map f.base).obj U.1)
    (t : Y.presheaf.obj (op U.1)) (s : X.presheaf.obj (op V.1))
    (v : Units (X.presheaf.obj (op V.1)))
    (ht : D.val.ideal U = Ideal.span {t})
    (hs : (D.val.comap f).ideal V = Ideal.span {s})
    (hreg : Function.Injective (fun a : Y.presheaf.obj (op U.1) => t * a))
    (hregs : Function.Injective (fun a : X.presheaf.obj (op V.1) => s * a))
    (hv : (f.appLE U V h).hom t = v.val * s) (m n : Nat)
    (a : (cartierTwist D m).val.obj (op U.1)) (b : (cartierTwist D n).val.obj (op U.1)) :
    cartierTwist_pullbackSection f D hD (m + n) U.1 V.1 h
      ((cartierTwist_tensor D m n).hom.val.app (op U.1)
        (sheafTensorSection (cartierTwist D m) (cartierTwist D n) (op U.1) a b)) =
    (cartierTwist_tensor (Subtype.mk (D.val.comap f) hD) m n).hom.val.app (op V.1)
      (sheafTensorSection (cartierTwist (Subtype.mk (D.val.comap f) hD) m)
        (cartierTwist (Subtype.mk (D.val.comap f) hD) n) (op V.1)
        (cartierTwist_pullbackSection f D hD m U.1 V.1 h a)
        (cartierTwist_pullbackSection f D hD n U.1 V.1 h b)) :=
  cartierTwist_pullback_tensor_affine f D hD U V h t s v ht hs hreg hregs hv m n a b
