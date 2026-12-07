import PoleReduction.DifferentialForms.CommonResidue.GeometricLogSections

/-! Actual function actions and sections of affine transverse divisor intersections. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Projective.CommonResidue Projective.CommonResidue.GeometricSNC
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

set_option backward.isDefEq.respectTransparency false in
example (F : G.X.Modules) (U : G.X.affineOpens) (a : AffineSections G.X U)
    (x : Sec G F U.val) :
    functionSMul G F U a x = (SMul.smul a (show F.val.obj (op U.val) from x)) := rfl

example (F : G.X.Modules) (U : G.X.affineOpens) (r : R) (x : Sec G F U.val) :
    functionSMul G F U (baseOn (beta G) U r) x = SMul.smul r x := rfl

example (U : G.X.affineOpens) :
    AffineDivisorSections G U =
      (G.transverse.subscheme.presheaf.obj
        (op ((TopologicalSpace.Opens.map (closedInclusion G.transverse).base).obj U.val)) :
          Type) := rfl

example (U : G.X.affineOpens) (r : R) :
    algebraMap R (AffineDivisorSections G U) r =
      G.transverse.subscheme.presheaf.map (homOfLE le_top).op
        (baseScalarMap (CategoryStruct.comp (closedInclusion G.transverse) G.toBase) r) := rfl

example (U : G.X.affineOpens) (C : AdaptedChartOn G U) :
    AlgHom R (LocalDivRing (localChart G U C)) (AffineDivisorSections G U) :=
  divisorRingMap G U C

example (U : G.X.affineOpens) (C : AdaptedChartOn G U) (a : AffineSections G.X U) :
    divisorRingMap G U C (Ideal.Quotient.mk _ a) =
      (closedInclusion G.transverse).app U.val a := divisorRingMap_mk G U C a

example (U : G.X.affineOpens) (C : AdaptedChartOn G U) :
    Function.Bijective (divisorRingMap G U C) := divisorRingMap_bijective G U C

example (U : G.X.affineOpens) (C : AdaptedChartOn G U) (r : R) :
    divisorRingMap G U C (algebraMap R _ r) =
      algebraMap R (AffineDivisorSections G U) r := (divisorRingMap G U C).commutes r

example (U : G.X.affineOpens) (C : AdaptedChartOn G U) (h : IsUnit C.t) :
    Subsingleton (AffineDivisorSections G U) := by
  have ht : Ideal.span ({C.t} : Set (AffineSections G.X U)) = Top.top :=
    Ideal.span_singleton_eq_top.mpr h
  have : Subsingleton (LocalDivRing (localChart G U C)) :=
    Ideal.Quotient.subsingleton_iff.mpr ht
  exact (divisorRingMap_bijective G U C).surjective.subsingleton

example (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (h : (TopologicalSpace.Opens.map (closedInclusion G.transverse).base).obj U.val = Bot.bot) :
    Subsingleton (LocalDivRing (localChart G U C)) := by
  have : Subsingleton (AffineDivisorSections G U) := by
    change Subsingleton (G.transverse.subscheme.presheaf.obj (op _))
    rw [h]
    infer_instance
  exact (divisorRingMap_bijective G U C).injective.subsingleton

#print axioms functionSMul
#print axioms divisorRingMap
#print axioms divisorRingMap_mk
#print axioms divisorRingMap_bijective
