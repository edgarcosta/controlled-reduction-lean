import PoleReduction.Projective.ProjectiveSheafComparison
import PoleReduction.Projective.ProjectiveTotalCohomology
import PoleReduction.Projective.AmbientCechScalarEquivalence
import PoleReduction.Projective.ProjectiveSheafComparisonProofArguments
import PoleReduction.Projective.ProjectiveSheafComparisonComplementCongruence

/-! Projective chart sections commute with geometric restriction. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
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
    integralStandardCechTotalComplex R 0 0
      (MvPolynomial.isHomogeneous_zero (σ := Fin 1) (R := R) d) 0 ≅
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



/- Integral restriction, with the original maps and no nonvanishing hypothesis. -/
section IntegralRestrictionEndpoints

variable (R : Type) [CommRing R] (n : Nat) {d : Nat}
  (f : Coordinates R n) (hf : f.IsHomogeneous d) (hd : 0 < d)

example :
    ambientComplementMap R n f hf ≫ (complementDeRhamCechIso R n f hf hd).hom =
      (projectiveDeRhamCechIso R n).hom ≫
        openCechDeRhamMap (toBase R n) (complementOpen R n f)
          (projectiveOrderedCover R n) :=
  ambientComplementMap_cech R n f hf hd

example (m : Nat) :
    HomologicalComplex.homologyMap (ambientComplementMap R n f hf) m ≫
      (complementDeRhamComparison R n f hf hd m).hom =
    (projectiveDeRhamComparison R n m).hom ≫
      ModuleCat.ofHom (deRhamPullback (complementOpen R n f).ι rfl m) :=
  ambientComplementMap_homology R n f hf hd m

example (m : Nat) (x : (ambientStandardCechTotalComplex R n 0).homology m) :
    (complementDeRhamComparison R n f hf hd m).hom
      (HomologicalComplex.homologyMap (ambientComplementMap R n f hf) m x) =
    deRhamPullback (complementOpen R n f).ι rfl m
      ((projectiveDeRhamComparison R n m).hom x) :=
  ambientComplementMap_homology_apply R n f hf hd m x

example (d m : Nat) (hd : 0 < d) :
    HomologicalComplex.homologyMap
      (ambientComplementMap R 0 0 (MvPolynomial.isHomogeneous_zero (σ := Fin 1) (R := R) d)) m ≫
      (complementDeRhamComparison R 0 0
        (MvPolynomial.isHomogeneous_zero (σ := Fin 1) (R := R) d) hd m).hom =
    (projectiveDeRhamComparison R 0 m).hom ≫
      ModuleCat.ofHom (deRhamPullback (complementOpen R 0 0).ι rfl m) :=
  ambientComplementMap_homology R 0 0
    (MvPolynomial.isHomogeneous_zero (σ := Fin 1) (R := R) d) hd m

example (m : Nat) :
    HomologicalComplex.homologyMap
      (ambientComplementMap (ZMod 1) 0 0
        (MvPolynomial.isHomogeneous_zero (σ := Fin 1) (R := ZMod 1) 1)) m ≫
      (complementDeRhamComparison (ZMod 1) 0 0
        (MvPolynomial.isHomogeneous_zero (σ := Fin 1) (R := ZMod 1) 1)
        Nat.zero_lt_one m).hom =
    (projectiveDeRhamComparison (ZMod 1) 0 m).hom ≫
      ModuleCat.ofHom (deRhamPullback (complementOpen (ZMod 1) 0 0).ι rfl m) :=
  ambientComplementMap_homology (ZMod 1) 0 0
    (MvPolynomial.isHomogeneous_zero (σ := Fin 1) (R := ZMod 1) 1) Nat.zero_lt_one m

example (m : Nat) :
    HomologicalComplex.homologyMap
      (ambientComplementMap (ZMod 2) 1 0
        (MvPolynomial.isHomogeneous_zero (σ := Fin 2) (R := ZMod 2) 1)) m ≫
      (complementDeRhamComparison (ZMod 2) 1 0
        (MvPolynomial.isHomogeneous_zero (σ := Fin 2) (R := ZMod 2) 1)
        Nat.zero_lt_one m).hom =
    (projectiveDeRhamComparison (ZMod 2) 1 m).hom ≫
      ModuleCat.ofHom (deRhamPullback (complementOpen (ZMod 2) 1 0).ι rfl m) :=
  ambientComplementMap_homology (ZMod 2) 1 0
    (MvPolynomial.isHomogeneous_zero (σ := Fin 2) (R := ZMod 2) 1) Nat.zero_lt_one m

end IntegralRestrictionEndpoints



section LegacyTensorEndpoints

variable (K : Type) [Field K] [Algebra R K]
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hd : 0 < d)

example : tensorAmbientStandardCechTotalComplex R K n 0 ≅
    ambientStandardCechTotalComplex K n 0 :=
  legacyTensorAmbientTotalIso R K n 0

example : standardCechTotalComplex R K n f hf 0 ≅
    integralStandardCechTotalComplex K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) 0 :=
  legacyTensorComplementTotalIso R K n f hf 0

example (m : Nat) : (tensorAmbientStandardCechTotalComplex R K n 0).homology m ≅
    HdR (toBase K n) m :=
  PsiP R K n m

example (m : Nat) : (standardCechTotalComplex R K n f hf 0).homology m ≅
    HdR (complementToBase K n (MvPolynomial.map (algebraMap R K) f)) m :=
  PsiU R K n f hf hd m

example (m : Nat) :
    HomologicalComplex.homologyMap (tensorAmbientComplementMap R K n f hf 0) m ≫
      (PsiU R K n f hf hd m).hom =
    (PsiP R K n m).hom ≫
      ModuleCat.ofHom (deRhamPullback
        (complementOpen K n (MvPolynomial.map (algebraMap R K) f)).ι rfl m) :=
  legacyTensorComparison_square R K n f hf hd m

example (m : Nat) (x : TensorAmbientStandardCechTotalForms R K n 0 m)
    (hx : tensorAmbientStandardCechTotalDifferential R K n 0 m x = 0) :
    (PsiU R K n f hf hd m).hom
      (legacyComplementCechClass R K n f hf 0 m
        (tensorAmbientStandardCechTotalToComplement R K n f hf 0 m x)
        (tensorAmbientComplementMap_closed R K n f hf 0 m x hx)) =
    deRhamPullback (complementOpen K n (MvPolynomial.map (algebraMap R K) f)).ι rfl m
      ((PsiP R K n m).hom (tensorAmbientCechClass R K n 0 m x hx)) :=
  legacyTensorComparison_square_class R K n f hf hd m x hx

example (m : Nat)
    (z : (tensorAmbientStandardCechTotalComplex R K n 0).cycles m) :
    (PsiP R K n m).hom
      ((tensorAmbientStandardCechTotalComplex R K n 0).homologyπ m z) =
    (projectiveDeRhamComparison K n m).hom
      ((ambientStandardCechTotalComplex K n 0).homologyπ m
        (HomologicalComplex.cyclesMap (legacyTensorAmbientTotalIso R K n 0).hom m z)) :=
  PsiP_homologyπ R K n m z

example (m : Nat)
    (z : (standardCechTotalComplex R K n f hf 0).cycles m) :
    (PsiU R K n f hf hd m).hom
      ((standardCechTotalComplex R K n f hf 0).homologyπ m z) =
    (complementDeRhamComparison K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) hd m).hom
      ((integralStandardCechTotalComplex K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) 0).homologyπ m
        (HomologicalComplex.cyclesMap
          (legacyTensorComplementTotalIso R K n f hf 0).hom m z)) :=
  PsiU_homologyπ R K n f hf hd m z

example (q : Nat) {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (x : Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q) :
    legacyTensorComplementChartFormsEquiv R K n f hf J q
      (standardCechRestriction R K n f hf q hIJ x) =
    integralStandardCechRestriction K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) q hIJ
      (legacyTensorComplementChartFormsEquiv R K n f hf I q x) :=
  legacyTensorComplementChartFormsEquiv_restrict R K n f hf hIJ q x

example (a : Nat) : TensorAmbientStandardCechForms R K n a 0 ≃ₗ[K]
    AmbientStandardCechForms K n a 0 :=
  legacyTensorAmbientRowEquiv R K n a 0

example (a : Nat) : TensorAmbientStandardCechForms R K n a 1 ≃ₗ[K]
    AmbientStandardCechForms K n a 1 :=
  legacyTensorAmbientRowEquiv R K n a 1

example (a : Nat) : TensorAmbientStandardCechForms R K n a (n + 1) ≃ₗ[K]
    AmbientStandardCechForms K n a (n + 1) :=
  legacyTensorAmbientRowEquiv R K n a (n + 1)

example (q : Nat) : TensorAmbientStandardCechForms R K n (n + 1) q ≃ₗ[K]
    AmbientStandardCechForms K n (n + 1) q :=
  legacyTensorAmbientRowEquiv R K n (n + 1) q

example (d m : Nat) (hd : 0 < d) :
    (standardCechTotalComplex R K 0 0
      (MvPolynomial.isHomogeneous_zero (σ := Fin 1) (R := R) d) 0).homology m ≅
    HdR (complementToBase K 0 0) m := by
  simpa only [map_zero] using
    PsiU R K 0 0 (MvPolynomial.isHomogeneous_zero (σ := Fin 1) (R := R) d) hd m

end LegacyTensorEndpoints

section LegacyCharacteristicTwoEndpoint

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

example (d m : Nat) (hd : 0 < d) :
    HomologicalComplex.homologyMap
      (tensorAmbientComplementMap (ZMod 2) (ZMod 2) 1 0
        (MvPolynomial.isHomogeneous_zero (σ := Fin 2) (R := ZMod 2) d) 0) m ≫
      (PsiU (ZMod 2) (ZMod 2) 1 0
        (MvPolynomial.isHomogeneous_zero (σ := Fin 2) (R := ZMod 2) d) hd m).hom =
    (PsiP (ZMod 2) (ZMod 2) 1 m).hom ≫
      ModuleCat.ofHom (deRhamPullback
        (complementOpen (ZMod 2) 1
          (MvPolynomial.map (algebraMap (ZMod 2) (ZMod 2))
            (0 : Coordinates (ZMod 2) 1))).ι rfl m) :=
  legacyTensorComparison_square (ZMod 2) (ZMod 2) 1 0
    (MvPolynomial.isHomogeneous_zero (σ := Fin 2) (R := ZMod 2) d) hd m

end LegacyCharacteristicTwoEndpoint



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct ChangeOfRings
open Projective Projective.Hypersurface Projective.DifferentialForms
open Projective.GeometricCohomology

namespace ProjectiveComparisonCoefficientEndpoints

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance] Algebra.TensorProduct.rightAlgebra MvPolynomial.gradedAlgebra

section ArbitraryRings

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

example (I : StandardIntersectionIndex n) (q : Nat) :
    S ⊗[R] Forms R (StandardIntersectionRing R n I.val) q ≃ₗ[S]
      SecR (toBase S n) (omega (toBase S n) q)
        (projectiveAffineInclusion S n I).opensRange :=
  projectiveChartCoefficientSectionsEquiv R S n I q

example (q : Nat) :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj (ambientStandardCechComplex R n q) ≅
        ambientStandardCechComplex S n q :=
  projectiveCechCoefficientIso R S n q

example :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj (ambientStandardCechTotalComplex R n 0) ≅
        ambientStandardCechTotalComplex S n 0 :=
  projectiveTotalCoefficientIso R S n

example :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj (ambientStandardCechComplex R 0 0) ≅
        ambientStandardCechComplex S 0 0 :=
  projectiveCechCoefficientIso R S 0 0

example (q : Nat) :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj (ambientStandardCechComplex R 0 (q + 1)) ≅
        ambientStandardCechComplex S 0 (q + 1) :=
  projectiveCechCoefficientIso R S 0 (q + 1)

example (a : Nat) (x : AmbientStandardCechForms R n (n + a + 1) 0) :
    projectiveCechCoefficientForm R S n (n + a + 1) 0 x = 0 := by
  rw [ambientStandardCechForms_eq_zero_of_dimension_lt R n (n + a + 1) 0 (by omega) x,
    map_zero]

end ArbitraryRings

section FieldAgreement

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] (n : Nat)

private theorem rowFieldAgreement_form (a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    projectiveCechCoefficientForm R K n a q x =
      legacyTensorAmbientRowEquiv R K n a q (ambientStandardCechToGeneric R K n a q x) := by
  funext I
  have hleft := (projectiveCechCoefficientForm_apply R K n a q x I).trans
    (projectiveChartCoefficientForm_apply R K n I.val q (x I))
  have hright :=
    (legacyTensorAmbientRowEquiv_apply R K n a q
      (ambientStandardCechToGeneric R K n a q x) I).trans
        (congrArg (fun w : Forms K (TensorStandardIntersectionRing R K n I.val) q =>
          projectiveTensorChartFormsEquiv R K n I.val q w)
          (ambientStandardCechToGeneric_apply R K n a q x I))
  exact hleft.trans hright.symm

theorem rowFieldAgreement (a q : Nat) :
    projectiveCechCoefficientEquiv R K n a q =
      (ambientStandardCechFormsBaseChangeEquiv R K n a q).trans
        (legacyTensorAmbientRowEquiv R K n a q) := by
  apply LinearEquiv.ext
  intro z
  simp only [LinearEquiv.trans_apply]
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
      have hleft := (projectiveCechCoefficientEquiv_tmul R K n a q s x).trans
        (congrArg (fun w : AmbientStandardCechForms K n a q => s • w)
          (rowFieldAgreement_form R K n a q x))
      have hright :=
        (congrArg (fun w : TensorAmbientStandardCechForms R K n a q =>
          legacyTensorAmbientRowEquiv R K n a q w)
          (ambientStandardCechFormsBaseChangeEquiv_tmul_cochain R K n a q s x)).trans
            ((legacyTensorAmbientRowEquiv R K n a q).map_smul s
              (ambientStandardCechToGeneric R K n a q x))
      exact hleft.trans hright.symm
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem totalFieldAgreement_form (a q : Nat)
    (x : AmbientStandardCechTotalForms R n a q) :
    projectiveTotalCoefficientForm R K n a q x =
      legacyTensorAmbientTotalEquiv R K n a q
        (ambientStandardCechTotalToGeneric R K n a q x) := by
  exact Nat.rec
    (motive := fun q => ∀ a (x : AmbientStandardCechTotalForms R n a q),
      projectiveTotalCoefficientForm R K n a q x =
        legacyTensorAmbientTotalEquiv R K n a q
          (ambientStandardCechTotalToGeneric R K n a q x))
    (fun a x => by
      have hright :=
        (congrArg (fun w : TensorAmbientStandardCechTotalForms R K n a 0 =>
          legacyTensorAmbientTotalEquiv R K n a 0 w)
          (ambientStandardCechTotalToGeneric_zero R K n a x)).trans
            (legacyTensorAmbientTotalEquiv_zero R K n a
              (ambientStandardCechToGeneric R K n a 0 x))
      exact (projectiveTotalCoefficientForm_zero R K n a x).trans
        ((rowFieldAgreement_form R K n a 0 x).trans hright.symm))
    (fun q ih a x => by
      have hright :=
        (congrArg (fun w : TensorAmbientStandardCechTotalForms R K n a (q + 1) =>
          legacyTensorAmbientTotalEquiv R K n a (q + 1) w)
          (ambientStandardCechTotalToGeneric_succ R K n a q x)).trans
            (legacyTensorAmbientTotalEquiv_succ R K n a q
              (ambientStandardCechToGeneric R K n a (q + 1) x.1,
                ambientStandardCechTotalToGeneric R K n (a + 1) q x.2))
      exact (projectiveTotalCoefficientForm_succ R K n a q x).trans
        ((Prod.ext (rowFieldAgreement_form R K n a (q + 1) x.1)
          (ih (a + 1) x.2)).trans hright.symm)) q a x

theorem totalFieldAgreement (a q : Nat) :
    projectiveTotalCoefficientEquiv R K n a q =
      (ambientStandardCechTotalBaseChangeEquiv R K n a q).trans
        (legacyTensorAmbientTotalEquiv R K n a q) := by
  apply LinearEquiv.ext
  intro z
  simp only [LinearEquiv.trans_apply]
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
      have hleft := (projectiveTotalCoefficientEquiv_tmul R K n a q s x).trans
        (congrArg (fun w : AmbientStandardCechTotalForms K n a q => s • w)
          (totalFieldAgreement_form R K n a q x))
      have hright :=
        (congrArg (fun w : TensorAmbientStandardCechTotalForms R K n a q =>
          legacyTensorAmbientTotalEquiv R K n a q w)
          (ambientStandardCechTotalBaseChangeEquiv_tmul R K n a q s x)).trans
            ((legacyTensorAmbientTotalEquiv R K n a q).map_smul s
              (ambientStandardCechTotalToGeneric R K n a q x))
      exact hleft.trans hright.symm
  | add x y hx hy => simp only [map_add, hx, hy]


end FieldAgreement

section FlatSquares

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S] (n : Nat)

example (m : Nat) :
    betaDR_alg R S n m ≫ (projectiveDeRhamComparison S n m).hom =
      (ModuleCat.extendScalars (algebraMap R S)).map
        (projectiveDeRhamComparison R n m).hom ≫ betaDR_geom R S n m :=
  projectiveDeRhamCoefficient_square R S n m

example (q a : Nat) :
    betaH_alg R S n q a ≫ (projectiveHodgeComparison S n q a).hom =
      (ModuleCat.extendScalars (algebraMap R S)).map
        (projectiveHodgeComparison R n q a).hom ≫ betaH_geom R S n q a :=
  projectiveHodgeCoefficient_square R S n q a

example (m : Nat) : IsIso (betaDR_geom R S n m) := inferInstance
example (q a : Nat) : IsIso (betaH_geom R S n q a) := inferInstance

example (m : Nat) (x : HdR (toBase R n) m) :
    betaDR_geom R R n m ((1 : R) ⊗ₜ[R, algebraMap R R] x) = x :=
  betaDR_geom_identity R n m x

example (q a : Nat) (x : HodgeH (toBase R n) q a) :
    betaH_geom R R n q a ((1 : R) ⊗ₜ[R, algebraMap R R] x) = x :=
  betaH_geom_identity R n q a x

end FlatSquares

section CompositeCoefficients

variable (R S T : Type) [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  [Module.Flat R S] [Module.Flat S T] (n : Nat)

example (m : Nat) (s : S) (t : T) (x : HdR (toBase R n) m) :
    letI : Module.Flat R T := Module.Flat.trans R S T
    betaDR_geom S T n m
        (t ⊗ₜ[S, algebraMap S T] (betaDR_geom R S n m (s ⊗ₜ[R, algebraMap R S] x))) =
      betaDR_geom R T n m ((t * algebraMap S T s) ⊗ₜ[R, algebraMap R T] x) := by
  letI : Module.Flat R T := Module.Flat.trans R S T
  exact betaDR_geom_composition R S T n m s t x

example (q a : Nat) (s : S) (t : T) (x : HodgeH (toBase R n) q a) :
    letI : Module.Flat R T := Module.Flat.trans R S T
    betaH_geom S T n q a
        (t ⊗ₜ[S, algebraMap S T] (betaH_geom R S n q a (s ⊗ₜ[R, algebraMap R S] x))) =
      betaH_geom R T n q a ((t * algebraMap S T s) ⊗ₜ[R, algebraMap R T] x) := by
  letI : Module.Flat R T := Module.Flat.trans R S T
  exact betaH_geom_composition R S T n q a s t x

end CompositeCoefficients

section DegenerateCoefficients

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

example [Subsingleton R] (q : Nat) :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj (ambientStandardCechComplex R n q) ≅
        ambientStandardCechComplex S n q :=
  projectiveCechCoefficientIso R S n q

example [CharP R 2] [CharP S 2] :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj (ambientStandardCechTotalComplex R n 0) ≅
        ambientStandardCechTotalComplex S n 0 :=
  projectiveTotalCoefficientIso R S n

end DegenerateCoefficients

end ProjectiveComparisonCoefficientEndpoints




namespace Projective.GeometricCohomology

section CoefficientGeometryEndpoints

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Projective Projective.Hypersurface

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

example (n : Nat) :
    IsPullback (projectiveCoefficientMap R n (algebraMap R S)) (toBase S n)
      (toBase R n) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  projectiveCoefficientMap_isPullback R S n

example (n : Nat) :
    space S n ≅ pullback (toBase R n)
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  projectiveBaseChangeIso R S n

example (n : Nat) :
    (projectiveBaseChangeIso R S n).hom ≫
        pullback.fst (toBase R n)
          (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
      projectiveCoefficientMap R n (algebraMap R S) :=
  projectiveBaseChangeIso_fst R S n

variable [Module.Flat R S]

example (n m : Nat) :
    betaDR_alg R S n m ≫ (projectiveDeRhamComparison S n m).hom =
      (ModuleCat.extendScalars (algebraMap R S)).map
        (projectiveDeRhamComparison R n m).hom ≫ betaDR_geom R S n m :=
  projectiveDeRhamCoefficient_square R S n m

example (n q a : Nat) :
    betaH_alg R S n q a ≫ (projectiveHodgeComparison S n q a).hom =
      (ModuleCat.extendScalars (algebraMap R S)).map
        (projectiveHodgeComparison R n q a).hom ≫ betaH_geom R S n q a :=
  projectiveHodgeCoefficient_square R S n q a

example (n m : Nat) : IsIso (betaDR_geom R S n m) := inferInstance

example (n q a : Nat) : IsIso (betaH_geom R S n q a) := inferInstance

example (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (HdR (toBase R 0) m) ≅
      HdR (toBase S 0) m :=
  projectiveDeRhamFlatCoefficientIso R S 0 m

example (n a : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (HodgeH (toBase R n) 0 a) ≅
      HodgeH (toBase S n) 0 a :=
  projectiveHodgeFlatCoefficientIso R S n 0 a

example (n a : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (HodgeH (toBase R n) 1 a) ≅
      HodgeH (toBase S n) 1 a :=
  projectiveHodgeFlatCoefficientIso R S n 1 a

example (n q a : Nat) (_hq : n < q) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (HodgeH (toBase R n) q a) ≅
      HodgeH (toBase S n) q a :=
  projectiveHodgeFlatCoefficientIso R S n q a

example (n m : Nat) :
    projectiveTotalCoefficientMap R S n ≫
        (CechCoefficients.resComplex (algebraMap R S)).map (projectiveDeRhamCechIso S n).hom =
      (projectiveDeRhamCechIso R n).hom ≫ projectiveGeometricCoefficientCechComplex R S n :=
  projectiveCoefficientTotal_cech R S n

end CoefficientGeometryEndpoints

#print axioms projectiveCoefficientMap_isPullback
#print axioms geometricDeRhamCoefficientComplex
#print axioms projectiveDeRhamCoefficient_square
#print axioms projectiveHodgeCoefficient_square
#print axioms betaDR_geom_isIso
#print axioms betaH_geom_isIso

end Projective.GeometricCohomology



namespace ProjectiveComparisonProductEndpoints

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct ChangeOfRings
open Projective Projective.Hypersurface Projective.DifferentialForms
open Projective.GeometricCohomology

section Restriction

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

example {I J : StandardIntersectionIndex n} (h : I.val ⊆ J.val) (q : Nat)
    (x : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientForm R S n J q
      (ambientStandardCechRestriction R n q h x) =
    ambientStandardCechRestriction S n q h
      (projectiveChartCoefficientForm R S n I q x) :=
  projectiveChartCoefficientForm_restrict R S n h q x

end Restriction

section DeRhamProducts

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S] (n : Nat)

example (a b : Nat) (s t : S)
    (x : HdR (toBase R n) a) (y : HdR (toBase R n) b) :
    betaDR_geom R S n (a + b)
      ((s * t) ⊗ₜ[R, algebraMap R S]
        hyperHCup (deRhamSectionDGA (toBase R n)).toSectionPairing a b x y) =
    hyperHCup (deRhamSectionDGA (toBase S n)).toSectionPairing a b
      (betaDR_geom R S n a (s ⊗ₜ[R, algebraMap R S] x))
      (betaDR_geom R S n b (t ⊗ₜ[R, algebraMap R S] y)) :=
  betaDR_geom_cup R S n a b s t x y

example :
    betaDR_geom R S n 0
      ((1 : S) ⊗ₜ[R, algebraMap R S] hyperHUnit (deRhamSectionDGA (toBase R n))) =
      hyperHUnit (deRhamSectionDGA (toBase S n)) :=
  betaDR_geom_unit R S n


example (a b : Nat) (s t : S)
    (x : (ambientStandardCechTotalComplex R n 0).homology a)
    (y : (ambientStandardCechTotalComplex R n 0).homology b) :
    betaDR_alg R S n (a + b)
      ((s * t) ⊗ₜ[R, algebraMap R S] projectiveTotalCup R n a b x y) =
    projectiveTotalCup S n a b
      (betaDR_alg R S n a (s ⊗ₜ[R, algebraMap R S] x))
      (betaDR_alg R S n b (t ⊗ₜ[R, algebraMap R S] y)) :=
  betaDR_alg_cup R S n a b s t x y

example :
    betaDR_alg R S n 0 ((1 : S) ⊗ₜ[R, algebraMap R S] projectiveTotalUnit R n) =
      projectiveTotalUnit S n :=
  betaDR_alg_unit R S n

end DeRhamProducts

#print axioms ambientComplementMap_homology
#print axioms legacyTensorComparison_square
#print axioms betaDR_geom_cup
#print axioms betaDR_geom_identity
#print axioms betaDR_geom_composition
#print axioms betaH_geom_identity
#print axioms betaH_geom_composition

end ProjectiveComparisonProductEndpoints


namespace Projective.GeometricCohomology

open CategoryTheory AlgebraicGeometry
open Projective Projective.Hypersurface
open scoped TensorProduct ChangeOfRings

section HodgeProductEndpoints
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S] (n : Nat)

example (q t a b : Nat) (s u : S)
    (x : HodgeH (toBase R n) q a) (y : HodgeH (toBase R n) t b) :
    betaH_geom R S n (q + t) (a + b)
      ((s * u) ⊗ₜ[R, algebraMap R S] hodgeCup (toBase R n) q t a b x y) =
      hodgeCup (toBase S n) q t a b
        (betaH_geom R S n q a (s ⊗ₜ[R, algebraMap R S] x))
        (betaH_geom R S n t b (u ⊗ₜ[R, algebraMap R S] y)) :=
  betaH_geom_cup R S n q t a b s u x y

example :
    betaH_geom R S n 0 0 ((1 : S) ⊗ₜ[R, algebraMap R S] hodgeUnit (toBase R n)) =
      hodgeUnit (toBase S n) :=
  betaH_geom_unit R S n

example (q t a b : Nat) (s u : S)
    (x : (ambientStandardCechComplex R n q).homology a)
    (y : (ambientStandardCechComplex R n t).homology b) :
    betaH_alg R S n (q + t) (a + b)
      ((s * u) ⊗ₜ[R, algebraMap R S] projectiveHodgeRowCup R n q t a b x y) =
      projectiveHodgeRowCup S n q t a b
        (betaH_alg R S n q a (s ⊗ₜ[R, algebraMap R S] x))
        (betaH_alg R S n t b (u ⊗ₜ[R, algebraMap R S] y)) :=
  betaH_alg_cup R S n q t a b s u x y

example :
    betaH_alg R S n 0 0 ((1 : S) ⊗ₜ[R, algebraMap R S] projectiveHodgeRowUnit R n) =
      projectiveHodgeRowUnit S n :=
  betaH_alg_unit R S n

example (a b : Nat)
    (x : HodgeH (toBase R 0) 0 a) (y : HodgeH (toBase R 0) 1 b) :
    projectiveHodgeCoefficientHom R S 0 1 (a + b)
      (hodgeCup (toBase R 0) 0 1 a b x y) =
      hodgeCup (toBase S 0) 0 1 a b
        (projectiveHodgeCoefficientHom R S 0 0 a x)
        (projectiveHodgeCoefficientHom R S 0 1 b y) :=
  projectiveHodgeCoefficientHom_cup R S 0 0 1 a b x y

end HodgeProductEndpoints

#print axioms projectiveHodgeCoefficientHom_cup
#print axioms projectiveHodgeCoefficientHom_unit
#print axioms betaH_geom_cup
#print axioms betaH_geom_unit
#print axioms betaH_alg_cup
#print axioms betaH_alg_unit

end Projective.GeometricCohomology


namespace ProjectiveComparisonKernelEndpoints

open CategoryTheory AlgebraicGeometry Opposite
open Projective Projective.Hypersurface Projective.DifferentialForms
open Projective.GeometricCohomology

attribute [local instance]
  projectiveSectionModule deRhamSectionModule MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S] (n : Nat)

example (I : StandardIntersectionIndex n) (q t : Nat)
    (x : Forms R (StandardIntersectionRing R n I.val) q)
    (y : Forms R (StandardIntersectionRing R n I.val) t) :
    (projectiveOrderedSections R n I (q + t)).symm
      (GradedMonoid.GMul.mul (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) x y) =
    sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
      (op (I.val.inf (projectiveOrderedCover R n).opens))
      ((projectiveOrderedSections R n I q).symm x)
      ((projectiveOrderedSections R n I t).symm y) :=
  projectiveOrderedSections_symm_wedge R n I q t x y

example (I : StandardIntersectionIndex 0) :
    projectiveOrderedSections R 0 I 0
      (sheafExteriorUnit (cotangentSheaf (toBase R 0))
        (op (I.val.inf (projectiveOrderedCover R 0).opens))) =
      exteriorPower.ιMulti (StandardIntersectionRing R 0 I.val) 0 Fin.elim0 :=
  projectiveOrderedSections_unit R 0 I

example (a b : Nat)
    (x : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X a)
    (y : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X b) :
    (projectiveGeometricCoefficientCechComplex R S n).f (a + b)
      (cechPairing (projectiveOrderedCover R n)
        (deRhamSectionDGA (toBase R n)).toSectionPairing a b x y) =
    cechPairing (projectiveOrderedCover S n)
      (deRhamSectionDGA (toBase S n)).toSectionPairing a b
        ((projectiveGeometricCoefficientCechComplex R S n).f a x)
        ((projectiveGeometricCoefficientCechComplex R S n).f b y) :=
  projectiveGeometricCoefficientCechComplex_pairing R S n a b x y

projective_proof_arguments in
example (q a : Nat)
    (x : OrderedSections.cochains (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) a) :
    (projectiveGeometricCoefficientHodgeCechComplex R S n q).f a
      (cechInject (projectiveOrderedCover R n)
        (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))
        a 0 a (Nat.add_zero a) x) =
    cechInject (projectiveOrderedCover S n)
      (degreeZero ((baseLinear (toBase S n)).obj (omega (toBase S n) q)))
      a 0 a (Nat.add_zero a) (projectiveGeometricCoefficientRow R S n q a x) :=
  projectiveGeometricCoefficientHodgeCechComplex_inject R S n q a x

#print axioms projectiveOrderedSections_symm_wedge
#print axioms projectiveOrderedSections_unit
#print axioms projectiveGeometricCoefficientCechComplex_pairing
#print axioms projectiveGeometricCoefficientHodgeCechComplex_inject

end ProjectiveComparisonKernelEndpoints


namespace ProjectiveComparisonRoundZeroEndpointAudit

open CategoryTheory AlgebraicGeometry
open Projective Projective.Hypersurface
open Projective.GeometricCohomology

section LegacyChain

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

example :
    tensorAmbientComplementMap R K n f hf 0 ≫
      (legacyTensorComplementTotalIso R K n f hf 0).hom =
    (legacyTensorAmbientTotalIso R K n 0).hom ≫
      ambientComplementMap K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) :=
  legacyTensorComparison_chain_square R K n f hf

end LegacyChain

section FlatCoefficientMaps

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S] (n : Nat)

example (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj
        ((ambientStandardCechTotalComplex R n 0).homology m) ⟶
      (ambientStandardCechTotalComplex S n 0).homology m :=
  betaDR_alg R S n m

example (q a : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj
        ((ambientStandardCechComplex R n q).homology a) ⟶
      (ambientStandardCechComplex S n q).homology a :=
  betaH_alg R S n q a

example (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (HdR (toBase R n) m) ⟶
      HdR (toBase S n) m :=
  betaDR_geom R S n m

example (q a : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (HodgeH (toBase R n) q a) ⟶
      HodgeH (toBase S n) q a :=
  betaH_geom R S n q a

end FlatCoefficientMaps

#print axioms ambientComplementMap_cech
#print axioms legacyTensorComparison_chain_square
#print axioms PsiP
#print axioms PsiU
#print axioms projectiveBaseChangeIso
#print axioms betaDR_alg
#print axioms betaH_alg
#print axioms betaDR_geom
#print axioms betaH_geom
#print axioms projectiveRowCechIso
#print axioms projectiveDeRhamCechIso
#print axioms projectiveHodgeComparison
#print axioms projectiveDeRhamComparison
#print axioms complementDeRhamCechIso
#print axioms complementDeRhamComparison
#print axioms projectiveCechCoefficientIso
#print axioms projectiveTotalCoefficientIso
#print axioms projectiveDeRhamFlatCoefficientIso
#print axioms projectiveHodgeFlatCoefficientIso
#print axioms HdR
#print axioms HodgeH
#print axioms deRhamSectionDGA

end ProjectiveComparisonRoundZeroEndpointAudit


namespace ProjectiveComparisonEquivalenceLawEndpoints

open Projective.GeometricCohomology.ComparisonEvaluation

variable {R : Type*} [Semiring R]
  {M N : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

example (e : M ≃ₗ[R] N) (x : M) : e.symm (e x) = x :=
  leftInverse e x

example (e : M ≃ₗ[R] N) (y : N) : e (e.symm y) = y :=
  rightInverse e y

#print axioms leftInverse
#print axioms rightInverse

end ProjectiveComparisonEquivalenceLawEndpoints


namespace ProjectiveComparisonScalarLawEndpoints

open CategoryTheory
open Projective.GeometricCohomology
open Projective.GeometricCohomology.ComparisonEvaluation

variable {R S : Type} [CommRing R] [CommRing S] (rho : R →+* S)

example {M : ModuleCat R} (C : CochainComplex (ModuleCat S) Nat) (m : Nat)
    (f : M ⟶ ((CechCoefficients.resComplex rho).obj C).X m)
    (g : M →+ C.X m)
    (hg : g = (show M →+ C.X m from f.hom.toAddMonoidHom))
    (x : M) (y : C.X m) (h : f x = y) : g x = y :=
  restrictedComplexApply_to_native rho C m f g hg x y h

example {M : ModuleCat R} (C : CochainComplex (ModuleCat S) Nat) (m : Nat)
    (f : M ⟶ ((CechCoefficients.resComplex rho).obj C).X m)
    (g : M →+ C.X m)
    (hg : g = (show M →+ C.X m from f.hom.toAddMonoidHom))
    (x : M) (y : C.X m) (h : g x = y) : f x = y :=
  native_to_restrictedComplexApply rho C m f g hg x y h

#print axioms restrictedComplexApply_to_native
#print axioms native_to_restrictedComplexApply

end ProjectiveComparisonScalarLawEndpoints


namespace ProjectiveComparisonComplementCongruenceEndpoint

open Projective Projective.Hypersurface Projective.GeometricCohomology

example (R : Type) [CommRing R] (n m : Nat)
    {f g : Coordinates R n} (h : f = g) :
    HdR (complementToBase R n f) m = HdR (complementToBase R n g) m :=
  projectiveComplementHdR_congr R n m h

#print axioms projectiveComplementHdR_congr

end ProjectiveComparisonComplementCongruenceEndpoint


/-! Round-three target-header regression checks.  These examples deliberately
quantify over arbitrary coefficient algebras, as the supplied targets do. -/
namespace ProjectiveComparisonArbitraryCoefficientEndpoints

open CategoryTheory AlgebraicGeometry
open Projective Projective.Hypersurface Projective.GeometricCohomology

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

example (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj
        ((ambientStandardCechTotalComplex R n 0).homology m) ⟶
      (ambientStandardCechTotalComplex S n 0).homology m :=
  betaDR_alg R S n m

example (q a : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj
        ((ambientStandardCechComplex R n q).homology a) ⟶
      (ambientStandardCechComplex S n q).homology a :=
  betaH_alg R S n q a

example (m : Nat) :
    betaDR_alg R S n m ≫ (projectiveDeRhamComparison S n m).hom =
      (ModuleCat.extendScalars (algebraMap R S)).map
        (projectiveDeRhamComparison R n m).hom ≫ betaDR_geom R S n m :=
  projectiveDeRhamCoefficient_square R S n m

example (q a : Nat) :
    betaH_alg R S n q a ≫ (projectiveHodgeComparison S n q a).hom =
      (ModuleCat.extendScalars (algebraMap R S)).map
        (projectiveHodgeComparison R n q a).hom ≫ betaH_geom R S n q a :=
  projectiveHodgeCoefficient_square R S n q a

example (m : Nat) : IsIso (betaDR_geom R S n m) :=
  betaDR_geom_isIso R S n m

example (q a : Nat) : IsIso (betaH_geom R S n q a) :=
  betaH_geom_isIso R S n q a

#print axioms betaDR_alg
#print axioms betaH_alg
#print axioms projectiveDeRhamCoefficient_square
#print axioms projectiveHodgeCoefficient_square
#print axioms betaDR_geom_isIso
#print axioms betaH_geom_isIso

end ProjectiveComparisonArbitraryCoefficientEndpoints


namespace ProjectiveComparisonUniversalHomologyEndpoints

open CategoryTheory
open Projective.GeometricCohomology

variable {R S : Type} [CommRing R] [CommRing S] (rho : R →+* S)
  (C : CochainComplex (ModuleCat R) Nat)
  (D : CochainComplex (ModuleCat S) Nat)
  (f : C ⟶ ((ModuleCat.restrictScalars rho).mapHomologicalComplex
    (ComplexShape.up Nat)).obj D) (m : Nat)

example : (ModuleCat.extendScalars rho).obj (C.homology m) ⟶ D.homology m :=
  ProjectiveUniversalCoefficientHomology.map rho C D f m

example :
    (ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _
        (ProjectiveUniversalCoefficientHomology.map rho C D f m) =
      HomologicalComplex.homologyMap f m ≫
        (CechCoefficients.homologyRestrictionIso rho D m).hom :=
  ProjectiveUniversalCoefficientHomology.homEquiv_map rho C D f m

example :
    (ModuleCat.extendRestrictScalarsAdj rho).unit.app (C.homology m) ≫
        (ModuleCat.restrictScalars rho).map
          (ProjectiveUniversalCoefficientHomology.map rho C D f m) =
      HomologicalComplex.homologyMap f m ≫
        (CechCoefficients.homologyRestrictionIso rho D m).hom :=
  ProjectiveUniversalCoefficientHomology.adjunction rho C D f m

example (k : (ModuleCat.extendScalars rho).obj (C.homology m) ⟶ D.homology m)
    (hk : (ModuleCat.extendRestrictScalarsAdj rho).unit.app (C.homology m) ≫
        (ModuleCat.restrictScalars rho).map k =
      HomologicalComplex.homologyMap f m ≫
        (CechCoefficients.homologyRestrictionIso rho D m).hom) :
    ProjectiveUniversalCoefficientHomology.map rho C D f m = k :=
  ProjectiveUniversalCoefficientHomology.map_eq_of_adjunction rho C D f m k hk

example {C' : CochainComplex (ModuleCat R) Nat}
    {D' : CochainComplex (ModuleCat S) Nat}
    (f' : C' ⟶ ((ModuleCat.restrictScalars rho).mapHomologicalComplex
      (ComplexShape.up Nat)).obj D') (a : C ⟶ C') (b : D ⟶ D')
    (h : f ≫ ((ModuleCat.restrictScalars rho).mapHomologicalComplex
      (ComplexShape.up Nat)).map b = a ≫ f') :
    ProjectiveUniversalCoefficientHomology.map rho C D f m ≫
        HomologicalComplex.homologyMap b m =
      (ModuleCat.extendScalars rho).map (HomologicalComplex.homologyMap a m) ≫
        ProjectiveUniversalCoefficientHomology.map rho C' D' f' m :=
  ProjectiveUniversalCoefficientHomology.naturality rho f f' a b h m

example
    (e : ((ModuleCat.extendScalars rho).mapHomologicalComplex
      (ComplexShape.up Nat)).obj C ≅ D)
    [(ModuleCat.extendScalars rho).PreservesLeftHomologyOf (C.sc m)] :
    IsIso (ProjectiveUniversalCoefficientHomology.map rho C D
      ((NatTrans.mapHomologicalComplex
          (ModuleCat.extendRestrictScalarsAdj rho).unit
          (ComplexShape.up Nat)).app C ≫
        ((ModuleCat.restrictScalars rho).mapHomologicalComplex
          (ComplexShape.up Nat)).map e.hom) m) :=
  ProjectiveUniversalCoefficientHomology.map_isIso_of_preservesLeftHomology rho C D e m

#print axioms ProjectiveUniversalCoefficientHomology.map
#print axioms ProjectiveUniversalCoefficientHomology.homEquiv_map
#print axioms ProjectiveUniversalCoefficientHomology.adjunction
#print axioms ProjectiveUniversalCoefficientHomology.map_eq_of_adjunction
#print axioms ProjectiveUniversalCoefficientHomology.naturality
#print axioms ProjectiveUniversalCoefficientHomology.map_isIso_of_preservesLeftHomology

end ProjectiveComparisonUniversalHomologyEndpoints


namespace ProjectiveComparisonFlatMapAgreementEndpoints

open Projective.GeometricCohomology

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S] (n : Nat)

example (m : Nat) :
    betaDR_alg R S n m = (betaDR_algIso R S n m).hom :=
  betaDR_alg_eq_flatIso R S n m

example (q a : Nat) :
    betaH_alg R S n q a = (betaH_algIso R S n q a).hom :=
  betaH_alg_eq_flatIso R S n q a

#print axioms betaDR_alg_eq_flatIso
#print axioms betaH_alg_eq_flatIso

end ProjectiveComparisonFlatMapAgreementEndpoints


namespace ProjectiveComparisonIntegralTorsionFreeEndpoints

open Projective.Hypersurface Projective.GeometricCohomology

example (n q a : Nat) :
    Module.IsTorsionFree ℤ ((ambientStandardCechComplex ℤ n q).X a) :=
  projectiveIntegralCech_term_torsionFree n q a

example (n a m : Nat) :
    Module.IsTorsionFree ℤ ((ambientStandardCechTotalComplex ℤ n a).X m) :=
  projectiveIntegralCechTotal_term_torsionFree n a m

example (n q a : Nat) :
    Module.IsTorsionFree ℤ ((ambientStandardCechComplex ℤ n q).homology a) :=
  projectiveIntegralCech_homology_torsionFree n q a

example (n m : Nat) :
    Module.IsTorsionFree ℤ ((ambientStandardCechTotalComplex ℤ n 0).homology m) :=
  projectiveIntegralCechTotal_homology_torsionFree n m

#print axioms projectiveIntegralCech_term_torsionFree
#print axioms projectiveIntegralCechTotal_term_torsionFree
#print axioms projectiveIntegralCech_homology_torsionFree
#print axioms projectiveIntegralCechTotal_homology_torsionFree

end ProjectiveComparisonIntegralTorsionFreeEndpoints


namespace ProjectiveComparisonIntegralHomologyBaseChangeEndpoint

open CategoryTheory
open Projective.GeometricCohomology

example (S : Type) [CommRing S] (C : CochainComplex (ModuleCat ℤ) Nat)
    (hX : ∀ i, Module.IsTorsionFree ℤ (C.X i))
    (hH : ∀ i, Module.IsTorsionFree ℤ (C.homology i)) (m : Nat) :
    (ModuleCat.extendScalars (algebraMap ℤ S)).PreservesLeftHomologyOf (C.sc m) :=
  ProjectiveIntegralHomologyBaseChange.preservesLeftHomology S C hX hH m

#print axioms ProjectiveIntegralHomologyBaseChange.preservesLeftHomology

end ProjectiveComparisonIntegralHomologyBaseChangeEndpoint


namespace ProjectiveComparisonCoefficientTransitivityEndpoint

open CategoryTheory
open scoped TensorProduct ChangeOfRings
open Projective.GeometricCohomology

example {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
    (a : A →+* R) (b : R →+* S) (c : A →+* S) (h : b.comp a = c)
    (M : ModuleCat A) (N : ModuleCat R) (P : ModuleCat S)
    (f : (ModuleCat.extendScalars a).obj M ⟶ N)
    (g : (ModuleCat.extendScalars b).obj N ⟶ P)
    (k : (ModuleCat.extendScalars c).obj M ⟶ P)
    [IsIso f] [IsIso k]
    (hk : ∀ x : M,
      g ((1 : S) ⊗ₜ[R, b] (f ((1 : R) ⊗ₜ[A, a] x))) =
        k ((1 : S) ⊗ₜ[A, c] x)) : IsIso g :=
  ProjectiveCoefficientTransitivity.isIso_of_composite a b c h M N P f g k hk

#print axioms ProjectiveCoefficientTransitivity.isIso_of_composite

end ProjectiveComparisonCoefficientTransitivityEndpoint


namespace ProjectiveComparisonArbitraryAlgebraicIsoEndpoints

open CategoryTheory
open Projective Projective.Hypersurface Projective.GeometricCohomology

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

example (m : Nat) : IsIso (betaDR_alg R S n m) :=
  betaDR_alg_isIso R S n m

example (q a : Nat) : IsIso (betaH_alg R S n q a) :=
  betaH_alg_isIso R S n q a

#print axioms betaDR_alg_isIso
#print axioms betaH_alg_isIso

end ProjectiveComparisonArbitraryAlgebraicIsoEndpoints
