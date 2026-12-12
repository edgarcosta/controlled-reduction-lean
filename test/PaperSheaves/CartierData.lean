import PoleReduction.DifferentialForms.SheafCartierData

open CategoryTheory AlgebraicGeometry

local notation3 "Gamma(" X ", " U ")" =>
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace X)))).obj
      (Opposite.op U)

universe u

example (X : Scheme.{u}) :
    EffectiveCartierData X = { I : X.IdealSheafData // IsEffectiveCartierIdeal X I } := rfl

example (X : Scheme.{u}) (I : X.IdealSheafData) :
    IsEffectiveCartierIdeal X I <->
      forall x : X, Exists fun U : X.affineOpens =>
        And (Membership.mem U.1 x) (Exists fun t : Gamma(X, U) =>
          And (I.ideal U = Ideal.span {t})
            (Function.Injective (fun a : Gamma(X, U) => t * a))) := Iff.rfl

example (X : Scheme.{u}) : (zeroCartierData X).val = Top.top := rfl

example {X Y : Scheme.{u}} (D : EffectiveCartierData X) (f : Quiver.Hom Y X) [Flat f] :
    (effectiveCartierData_flatPullback D f).val = D.val.comap f := rfl

example {X : Scheme.{u}} (D : EffectiveCartierData X) :
    effectiveCartierData_flatPullback D (CategoryStruct.id X) = D :=
  effectiveCartierData_flatPullback_id D

example {X Y Z : Scheme.{u}} (D : EffectiveCartierData X)
    (f : Quiver.Hom Y X) (g : Quiver.Hom Z Y) [Flat f] [Flat g] :
    effectiveCartierData_flatPullback D (CategoryStruct.comp g f) =
      effectiveCartierData_flatPullback (effectiveCartierData_flatPullback D f) g :=
  effectiveCartierData_flatPullback_comp D f g

example {X Y : Scheme.{u}} (f : Quiver.Hom Y X) [Flat f] :
    effectiveCartierData_flatPullback (zeroCartierData X) f = zeroCartierData Y :=
  effectiveCartierData_flatPullback_zero f

example (X : Scheme.{u}) (U : X.affineOpens) :
    (zeroCartierData X).val.ideal U = Ideal.span {1} := zeroCartierData_ideal X U

example {X Y : Scheme.{u}} (D : EffectiveCartierData X) (f : Quiver.Hom Y X)
    [IsOpenImmersion f] :
    (effectiveCartierData_flatPullback D f).val = D.val.comap f := rfl

example {X : Scheme.{u}} [IsEmpty X] (I : X.IdealSheafData) :
    IsEffectiveCartierIdeal X I := fun x => isEmptyElim x

example {R S : CommRingCat.{u}} (phi : Quiver.Hom R S) (hphi : phi.hom.Flat)
    {X : Scheme.{u}} (pX : Quiver.Hom X (Spec R)) (D : EffectiveCartierData X) :
    Exists fun E : EffectiveCartierData (CategoryTheory.Limits.pullback pX (Spec.map phi)) =>
      E.val = D.val.comap (CategoryTheory.Limits.pullback.fst pX (Spec.map phi)) := by
  let : Flat (Spec.map phi) := Flat.SpecMap_iff.mpr hphi
  exact Exists.intro (effectiveCartierData_flatPullback D _) rfl
