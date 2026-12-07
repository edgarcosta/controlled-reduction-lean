import PoleReduction.Projective.ProjectiveSheafComparison

/-! Projective chart sections commute with geometric restriction. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped ZeroObject
open Projective Projective.Hypersurface Projective.DifferentialForms
open Projective.GeometricCohomology
attribute [local instance]
  MvPolynomial.gradedAlgebra projectiveSectionModule
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction

variable (R : Type) [CommRing R] (n : Nat)

set_option backward.isDefEq.respectTransparency false in
example {I J : StandardIntersectionIndex n} (h : I.val ⊆ J.val) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    (((baseLinear (toBase R n)).obj (omega (toBase R n) q)).obj.map
      (homOfLE (omegaChartRange_le (projectiveAffineInclusion R n I)
        (projectiveAffineInclusion R n J) _
        (projectiveAffineInclusion_restrict R n h))).op)
      ((projectiveChartSections R n I q).symm w) =
    (projectiveChartSections R n J q).symm
      (ambientStandardCechRestriction R n q h w) :=
  by
    simpa only [projectiveChartSections, ambientStandardCechRestriction] using
      projectiveChartSections_inv_restrict R n h q w

example (q : Nat) :
    SecR (toBase R 0) (omega (toBase R 0) q)
      (projectiveAffineInclusion R 0 (FiniteOrderedCech.Index.singleton (0 : Fin 1)).val).opensRange
      ≃ₗ[R] Forms R
        (StandardIntersectionRing R 0 (FiniteOrderedCech.Index.singleton (0 : Fin 1)).val.val) q :=
  projectiveChartSections R 0 _ q

example (I : StandardIntersectionIndex n) (q : Nat) (hq : n < q)
    (s : SecR (toBase R n) (omega (toBase R n) q)
      (projectiveAffineInclusion R n I).opensRange) : s = 0 :=
  projectiveChartSections_zero_above_dimension R n I q hq s


example (I : StandardIntersectionIndex n) (q r : Nat) (hr : 0 < r) :
    Subsingleton (Sheaf.H.{0}
      ((moduleSheafToAbelian (projectiveIntersection R n I).toScheme).obj
        ((omega (toBase R n) q).restrict (projectiveIntersection R n I).ι)) r) :=
  projectiveIntersection_ext_acyclic R n I q r hr


example (I : StandardIntersectionIndex n) (q r : Nat) (hr : 0 < r) :
    Subsingleton (SheafH (R := R) (T := TopCat.of (projectiveIntersection R n I))
      (((projectiveIntersection R n I).sheafRestrict (C := ModuleCat R)).obj
        ((baseLinear (toBase R n)).obj (omega (toBase R n) q))) r) :=
  projectiveIntersection_acyclic R n I q r hr

example (q : Nat) :
    ambientStandardCechComplex R n q ≅
      cech (projectiveOrderedCover R n)
        (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q))) :=
  projectiveRowCechIso R n q

example (q a : Nat) (x : AmbientStandardCechForms R n a q) :
    OrderedSections.delta (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) a
        (projectiveRowComponents R n q a x) =
      projectiveRowComponents R n q (a + 1) (ambientStandardCechDelta R n a q x) :=
  projectiveRowComponents_delta R n q a x

example {X : Scheme} (pX : X ⟶ Spec (CommRingCat.of R)) :
    SectionDGA (deRham pX) := deRhamSectionDGA pX

example {X Y : Scheme} (pX : X ⟶ Spec (CommRingCat.of R))
    (pY : Y ⟶ Spec (CommRingCat.of R)) (g : X ⟶ Y) (h : g ≫ pY = pX) (m : Nat) :
    HdR pY m →ₗ[R] HdR pX m := deRhamPullback g h m

example (b a : Nat) : HodgeH (toBase R n) b a ≃ₗ[R]
    ((if a = b ∧ b ≤ n then ModuleCat.of R R else 0 : ModuleCat R) : Type) :=
  projectiveHodgeEquiv R n b a

example : HodgeH (toBase R 0) 0 0 ≃ₗ[R] R := by
  simpa using projectiveHodgeEquiv R 0 0 0

example : HodgeH (toBase R 0) 1 0 ≃ₗ[R] (0 : ModuleCat R) := by
  simpa using projectiveHodgeEquiv R 0 1 0
