import PoleReduction.Projective.ProjectiveSheafComparison
import PoleReduction.Projective.ProjectiveTotalCohomology

/-! Projective chart sections commute with geometric restriction. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped ZeroObject
open Projective Projective.Hypersurface Projective.DifferentialForms
open Projective.GeometricCohomology
attribute [local instance]
  MvPolynomial.gradedAlgebra projectiveSectionModule deRhamSectionModule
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

example (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    (omegaDifferential (toBase R n) q).hom.app
        (op (projectiveAffineInclusion R n I).opensRange)
        ((projectiveChartSections R n I q).symm w) =
      (projectiveChartSections R n I (q + 1)).symm
        (exteriorDerivative R (StandardIntersectionRing R n I.val)
          (standardIntersectionPolynomial R n I) q w) :=
  projectiveChartSections_inv_differential R n I q w

set_option backward.isDefEq.respectTransparency false in
example (I : StandardIntersectionIndex n) (q t : Nat)
    (x : Forms R (StandardIntersectionRing R n I.val) q)
    (y : Forms R (StandardIntersectionRing R n I.val) t) :
    (omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
        (projectiveAffineInclusion_toBase R n I) (q + t)).symm
        (GradedMonoid.GMul.mul (A := fun k => Forms R (StandardIntersectionRing R n I.val) k)
          x y) =
      sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
        (op (projectiveAffineInclusion R n I).opensRange)
        ((omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
          (projectiveAffineInclusion_toBase R n I) q).symm x)
        ((omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
          (projectiveAffineInclusion_toBase R n I) t).symm y) :=
  projectiveChartSections_inv_wedge R n I q t x y

example (a b : Nat)
    (x : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).homology a)
    (y : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).homology b) :
    (projectiveCechDeRhamComparison R n (a + b)).hom
        (cechCup (projectiveOrderedCover R n) (deRhamSectionDGA (toBase R n)).toSectionPairing
          a b x y) =
      hyperHCup (deRhamSectionDGA (toBase R n)).toSectionPairing a b
        ((projectiveCechDeRhamComparison R n a).hom x)
        ((projectiveCechDeRhamComparison R n b).hom y) :=
  projectiveCechDeRhamComparison_cup R n a b x y

example : (projectiveCechDeRhamComparison R n 0).hom
      (cechHUnit (projectiveOrderedCover R n) (deRhamSectionDGA (toBase R n))) =
    hyperHUnit (deRhamSectionDGA (toBase R n)) :=
  projectiveCechDeRhamComparison_unit R n


example : ambientStandardCechTotalComplex R n 0 ≅
    cech (projectiveOrderedCover R n) (deRham (toBase R n)) :=
  projectiveDeRhamCechIso R n

example (m : Nat) : HdR (toBase R n) m ≃ₗ[R]
    ((if Even m ∧ m ≤ 2 * n then ModuleCat.of R R else 0 : ModuleCat R) : Type) :=
  projectiveDeRhamEquiv R n m


example : HdR (toBase R 0) 0 ≃ₗ[R] R := by
  let e : HdR (toBase R 0) 0 ≅
      (if Even 0 ∧ 0 ≤ 2 * 0 then ModuleCat.of R R else 0 : ModuleCat R) :=
    (projectiveDeRhamEquiv R 0 0).toModuleIso
  have h : (if Even 0 ∧ 0 ≤ 2 * 0 then ModuleCat.of R R else 0 : ModuleCat R) =
      ModuleCat.of R R := by simp
  exact (e ≪≫ eqToIso h).toLinearEquiv

example : HdR (toBase R 0) 1 ≃ₗ[R] (0 : ModuleCat R) := by
  let e : HdR (toBase R 0) 1 ≅
      (if Even 1 ∧ 1 ≤ 2 * 0 then ModuleCat.of R R else 0 : ModuleCat R) :=
    (projectiveDeRhamEquiv R 0 1).toModuleIso
  have h : (if Even 1 ∧ 1 ≤ 2 * 0 then ModuleCat.of R R else 0 : ModuleCat R) =
      0 := by simp
  exact (e ≪≫ eqToIso h).toLinearEquiv

example : HdR (toBase R 0) 2 ≃ₗ[R] (0 : ModuleCat R) := by
  let e : HdR (toBase R 0) 2 ≅
      (if Even 2 ∧ 2 ≤ 2 * 0 then ModuleCat.of R R else 0 : ModuleCat R) :=
    (projectiveDeRhamEquiv R 0 2).toModuleIso
  have h : (if Even 2 ∧ 2 ≤ 2 * 0 then ModuleCat.of R R else 0 : ModuleCat R) =
      0 := by simp
  exact (e ≪≫ eqToIso h).toLinearEquiv

example {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (I : StandardIntersectionIndex n) (q : Nat) :
    SecR ((complementOpen R n f).ι ≫ toBase R n)
      (omega ((complementOpen R n f).ι ≫ toBase R n) q)
      (complementAffineInclusion R n f hf hd I).opensRange ≃ₗ[R]
        Forms R (StandardComplementIntersectionRing R n f hf I) q :=
  complementChartSections R n f hf hd I q

example (a b : Nat)
    (x : (ambientStandardCechTotalComplex R n 0).homology a)
    (y : (ambientStandardCechTotalComplex R n 0).homology b) :
    (projectiveDeRhamComparison R n (a + b)).hom (projectiveTotalCup R n a b x y) =
      hyperHCup (deRhamSectionDGA (toBase R n)).toSectionPairing a b
        ((projectiveDeRhamComparison R n a).hom x)
        ((projectiveDeRhamComparison R n b).hom y) :=
  projectiveDeRhamComparison_cup R n a b x y

example : (projectiveDeRhamComparison R n 0).hom (projectiveTotalUnit R n) =
    hyperHUnit (deRhamSectionDGA (toBase R n)) :=
  projectiveDeRhamComparison_unit R n

example {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hd : 0 < d) :
    AcyclicOn (complementOrderedCover R n f)
      (deRham ((complementOpen R n f).ι ≫ toBase R n)) :=
  complementDeRham_acyclic R n f hf hd

example {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hd : 0 < d) :
    integralStandardCechTotalComplex R n f hf 0 ≅
      cech (complementOrderedCover R n f)
        (deRham ((complementOpen R n f).ι ≫ toBase R n)) :=
  complementDeRhamCechIso R n f hf hd

example {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hd : 0 < d) (m : Nat) :
    (integralStandardCechTotalComplex R n f hf 0).homology m ≅
      HdR ((complementOpen R n f).ι ≫ toBase R n) m :=
  complementDeRhamComparison R n f hf hd m

example (d : Nat) (hd : 0 < d) :
    integralStandardCechTotalComplex R 0 0 (MvPolynomial.isHomogeneous_zero (σ := Fin 1) (R := R) d) 0 ≅
      cech (complementOrderedCover R 0 0)
        (deRham ((complementOpen R 0 0).ι ≫ toBase R 0)) :=
  complementDeRhamCechIso R 0 0 (MvPolynomial.isHomogeneous_zero (σ := Fin 1) (R := R) d) hd

example : ambientStandardCechTotalComplex (ZMod 2) 1 0 ≅
    cech (projectiveOrderedCover (ZMod 2) 1) (deRham (toBase (ZMod 2) 1)) :=
  projectiveDeRhamCechIso (ZMod 2) 1

namespace Projective.GeometricCohomology
open CategoryTheory AlgebraicGeometry
variable {R : Type} [CommRing R] (n m : Nat)
  {d : Nat} (f : Hypersurface.Coordinates R n) (hf : f.IsHomogeneous d) (hd : 0 < d)
example : restrictComplex (Hypersurface.complementOpen R n f)
    (deRham (Hypersurface.toBase R n)) ≅ deRham (Hypersurface.complementToBase R n f) :=
  openDeRhamIso (Hypersurface.toBase R n) (Hypersurface.complementOpen R n f)
example :
    HomologicalComplex.homologyMap
        (openCechDeRhamMap (Hypersurface.toBase R n) (Hypersurface.complementOpen R n f)
          (projectiveOrderedCover R n)) m ≫
      (complementCechDeRhamComparison R n f hf hd m).hom =
    (projectiveCechDeRhamComparison R n m).hom ≫
      ModuleCat.ofHom (deRhamPullback (Hypersurface.complementOpen R n f).ι rfl m) :=
  openCechDeRhamComparison (Hypersurface.toBase R n) (Hypersurface.complementOpen R n f)
    (projectiveOrderedCover R n) (projectiveDeRham_acyclic R n)
    (complementDeRham_acyclic R n f hf hd) m
end Projective.GeometricCohomology

open scoped TensorProduct
example (S : Type) [CommRing S] [Algebra R S] (I : StandardIntersectionIndex n) :
    S ⊗[R] StandardIntersectionRing R n I.val ≃ₐ[S] StandardIntersectionRing S n I.val :=
  projectiveIntersectionTensorIso R S n I
example (S : Type) [CommRing S] [Algebra R S] (I : StandardIntersectionIndex n)
    (a : StandardIntersectionRing R n I.val) :
    projectiveIntersectionTensorIso R S n I ((1 : S) ⊗ₜ[R] a) =
      projectiveIntersectionCoefficientMap R n (algebraMap R S) I a :=
  projectiveIntersectionTensorIso_right R S n I a
example {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d) (m : Nat) :
    (ambientComplementMap R n f hf).f m =
      ModuleCat.ofHom (ambientStandardCechTotalToComplement R n f hf 0 m) :=
  ambientComplementMap_f R n f hf m
example (d m : Nat) :
    (ambientComplementMap R 0 0 (MvPolynomial.isHomogeneous_zero (σ := Fin 1) (R := R) d)).f m =
      ModuleCat.ofHom (ambientStandardCechTotalToComplement R 0 0
        (MvPolynomial.isHomogeneous_zero (σ := Fin 1) (R := R) d) 0 m) :=
  ambientComplementMap_f R 0 0 _ m
example (d m : Nat) :
    (ambientComplementMap (ZMod 2) 1 0
      (MvPolynomial.isHomogeneous_zero (σ := Fin 2) (R := ZMod 2) d)).f m =
      ModuleCat.ofHom (ambientStandardCechTotalToComplement (ZMod 2) 1 0
        (MvPolynomial.isHomogeneous_zero (σ := Fin 2) (R := ZMod 2) d) 0 m) :=
  ambientComplementMap_f (ZMod 2) 1 0 _ m
