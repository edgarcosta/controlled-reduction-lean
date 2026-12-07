import PoleReduction.DifferentialForms.SheafCartierTwist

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
