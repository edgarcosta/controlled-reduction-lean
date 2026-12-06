import PoleReduction.DifferentialForms.SheafCechComparison
import Mathlib.Data.ZMod.Basic

/-! Public products on the accepted ordered Cech complexes. -/

open CategoryTheory Opposite TopologicalSpace
open Projective.GeometricCohomology

noncomputable section

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]

example (U : FinOpenCover T I) {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b : Nat) :
    (cech U K).X a →ₗ[R] (cech U L).X b →ₗ[R] (cech U P).X (a + b) :=
  cechPairing U mu a b

example (U : FinOpenCover T I) {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b : Nat) :
    (cechGodement U K).X a →ₗ[R] (cechGodement U L).X b →ₗ[R]
      (cechGodement U P).X (a + b) := cechGodementPairing U mu a b

example (U : FinOpenCover T I) {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (n m : Nat)
    (x : (cech U K).X n) (y : (cech U L).X m) :
    (cechUnit U P).f (n + m) (cechPairing U mu n m x y) =
      cechGodementPairing U mu n m ((cechUnit U K).f n x) ((cechUnit U L).f m y) :=
  cechUnit_pairing U mu n m x y

example (U : FinOpenCover T I) {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (n m : Nat)
    (x : (RGamma K).X n) (y : (RGamma L).X m) :
    (godementRestriction U P).f (n + m) (godementPairing mu n m x y) =
      cechGodementPairing U mu n m
        ((godementRestriction U K).f n x) ((godementRestriction U L).f m y) :=
  godementRestriction_pairing U mu n m x y

example (U : FinOpenCover T I) {K : RSheafComplex R T} (A : SectionDGA K) :
    (cechUnit U K).f 0 (cechUnitCochain U A) = cechGodementUnitCochain U A :=
  cechUnit_unit U A

example (U : FinOpenCover T I) {K : RSheafComplex R T} (A : SectionDGA K) :
    (godementRestriction U K).f 0 (godementUnitCochain A) = cechGodementUnitCochain U A :=
  godementRestriction_unit U A

example (U : FinOpenCover T I) {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (n m : Nat)
    (x : (cech U K).X n) (y : (cech U L).X m) :
    (cech U P).d (n + m) (n + m + 1) (cechPairing U mu n m x y) =
      eqToHom (congrArg (cech U P).X (by omega : n + 1 + m = n + m + 1))
        (cechPairing U mu (n + 1) m ((cech U K).d n (n + 1) x) y) +
      (-1 : R) ^ n • eqToHom (congrArg (cech U P).X (by omega : n + (m + 1) = n + m + 1))
        (cechPairing U mu n (m + 1) x ((cech U L).d m (m + 1) y)) :=
  cechPairing_leibniz U mu n m x y

example (U : FinOpenCover T I) {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (n m : Nat)
    (x : (cechGodement U K).X n) (y : (cechGodement U L).X m) :
    (cechGodement U P).d (n + m) (n + m + 1) (cechGodementPairing U mu n m x y) =
      eqToHom (congrArg (cechGodement U P).X (by omega : n + 1 + m = n + m + 1))
        (cechGodementPairing U mu (n + 1) m ((cechGodement U K).d n (n + 1) x) y) +
      (-1 : R) ^ n • eqToHom
        (congrArg (cechGodement U P).X (by omega : n + (m + 1) = n + m + 1))
        (cechGodementPairing U mu n (m + 1) x ((cechGodement U L).d m (m + 1) y)) :=
  cechGodementPairing_leibniz U mu n m x y

example (U : FinOpenCover T I) {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b : Nat) :
    (cech U K).homology a →ₗ[R] (cech U L).homology b →ₗ[R] (cech U P).homology (a + b) :=
  cechCup U mu a b

example (U : FinOpenCover T I) {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (hK : AcyclicOn U K) (hL : AcyclicOn U L)
    (hP : AcyclicOn U P) (a b : Nat) (x : (cech U K).homology a) (y : (cech U L).homology b) :
    (cechComparison U P hP (a + b)).hom (cechCup U mu a b x y) =
      hyperHCup mu a b ((cechComparison U K hK a).hom x) ((cechComparison U L hL b).hom y) :=
  cechComparison_cup U mu hK hL hP a b x y

example (U : FinOpenCover T I) {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (n m a q b t : Nat) (ha : a + q = n) (hb : b + t = m)
    (x : doubleTerm U K a q) (y : doubleTerm U L b t) :
    cechPairing U mu n m (cechInject U K a q n ha x) (cechInject U L b t m hb y) =
      cechInject U P (a + b) (q + t) (n + m) (by omega) (fun J =>
        (-1 : R) ^ (q * b) • mu.app q t (inter U J)
          ((K.X q).obj.map (homOfLE (OrderedSections.inter_le U
            (CechProducts.subinterval_subset J 0 a (by omega)))).op
              (x (CechProducts.front a b J)))
          ((L.X t).obj.map (homOfLE (OrderedSections.inter_le U
            (CechProducts.subinterval_subset J a b (le_refl _)))).op
              (y (CechProducts.back a b J)))) := by
  rw [cechPairing_inject]
  rfl

example (U : FinOpenCover T I) {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b : Nat)
    (x : LinearMap.ker ((cech U K).d a (a + 1)).hom)
    (y : LinearMap.ker ((cech U L).d b (b + 1)).hom) :
    cechCup U mu a b (cochainClass (cech U K) a x) (cochainClass (cech U L) b y) =
      cochainClass (cech U P) (a + b)
        ⟨cechPairing U mu a b x.val y.val, by
          change (cech U P).d (a + b) (a + b + 1) (cechPairing U mu a b x.val y.val) = 0
          rw [cechPairing_leibniz, x.property, y.property]
          simp⟩ := cechCup_cochainClass U mu a b x y

example (U : FinOpenCover T I) {K : RSheafComplex R T} (A : SectionDGA K) (hK : AcyclicOn U K) :
    (cechComparison U K hK 0).hom (cechHUnit U A) = hyperHUnit A :=
  cechComparison_unit U A hK

example (U : FinOpenCover T I) {K : RSheafComplex R T} (A : SectionDGA K) (a b c : Nat)
    (x : (cech U K).X a) (y : (cech U K).X b) (z : (cech U K).X c) :
    eqToHom (congrArg (cech U K).X (Nat.add_assoc a b c))
      (cechPairing U A.toSectionPairing (a + b) c (cechPairing U A.toSectionPairing a b x y) z) =
        cechPairing U A.toSectionPairing a (b + c) x (cechPairing U A.toSectionPairing b c y z) :=
  cechPairing_assoc U A a b c x y z

example (U : FinOpenCover T I) {K : RSheafComplex R T} (A : SectionDGA K)
    (hK : AcyclicOn U K) (d : Nat) (x : (cech U K).homology d) (j : Nat) :
    (cechComparison U K hK (j * d)).hom (cechCupPower U A d x j) =
      cupPower A d ((cechComparison U K hK d).hom x) j :=
  cechComparison_cupPower U A hK d x j

example (U : FinOpenCover T I) {K : RSheafComplex R T} (A : SectionDGA K)
    (hK : AcyclicOn U K) (x : (cech U K).homology 2) (j : Nat) :
    (cechComparison U K hK (2 * j)).hom (cechCupPowerTwo U A x j) =
      cupPowerTwo A ((cechComparison U K hK 2).hom x) j :=
  cechComparison_cupPowerTwo U A hK x j

example (U : FinOpenCover T I) {K : RSheafComplex R T} (A : SectionDGA K)
    (n : Nat) (x : (cech U K).X n) :
    eqToHom (congrArg (cech U K).X (Nat.zero_add n))
      (cechPairing U A.toSectionPairing 0 n (cechUnitCochain U A) x) = x :=
  cechPairing_unit_left U A n x

example (U : FinOpenCover T I) {K : RSheafComplex R T} (A : SectionDGA K)
    (n : Nat) (x : (cech U K).X n) :
    eqToHom (congrArg (cech U K).X (Nat.add_zero n))
      (cechPairing U A.toSectionPairing n 0 x (cechUnitCochain U A)) = x :=
  cechPairing_unit_right U A n x

example (U : FinOpenCover T I) {K : RSheafComplex R T} (A : SectionDGA K)
    (a : Nat) (x : (cech U K).homology a) :
    cechHDegreeTransport U K (Nat.zero_add a)
      (cechCup U A.toSectionPairing 0 a (cechHUnit U A) x) = x :=
  cechCup_unit_left U A a x

example (U : FinOpenCover T I) {K : RSheafComplex R T} (A : SectionDGA K)
    (a b c : Nat) (x : (cech U K).homology a) (y : (cech U K).homology b)
    (z : (cech U K).homology c) :
    cechHDegreeTransport U K (Nat.add_assoc a b c)
      (cechCup U A.toSectionPairing (a + b) c (cechCup U A.toSectionPairing a b x y) z) =
      cechCup U A.toSectionPairing a (b + c) x (cechCup U A.toSectionPairing b c y z) :=
  cechCup_assoc U A a b c x y z

example (U : FinOpenCover T I) {K : RSheafComplex R T} (A : SectionDGA K) (a b c : Nat)
    (x : (cechGodement U K).X a) (y : (cechGodement U K).X b) (z : (cechGodement U K).X c) :
    eqToHom (congrArg (cechGodement U K).X (Nat.add_assoc a b c))
      (cechGodementPairing U A.toSectionPairing (a + b) c
        (cechGodementPairing U A.toSectionPairing a b x y) z) =
      cechGodementPairing U A.toSectionPairing a (b + c) x
        (cechGodementPairing U A.toSectionPairing b c y z) :=
  cechGodementPairing_assoc U A a b c x y z

example (U : FinOpenCover T I) {K : RSheafComplex R T} (A : SectionDGA K)
    (n : Nat) (x : (cechGodement U K).X n) :
    eqToHom (congrArg (cechGodement U K).X (Nat.zero_add n))
      (cechGodementPairing U A.toSectionPairing 0 n (cechGodementUnitCochain U A) x) = x :=
  cechGodementPairing_unit_left U A n x

example (U : FinOpenCover T I) {K : RSheafComplex R T} (A : SectionDGA K)
    (n : Nat) (x : (cechGodement U K).X n) :
    eqToHom (congrArg (cechGodement U K).X (Nat.add_zero n))
      (cechGodementPairing U A.toSectionPairing n 0 x (cechGodementUnitCochain U A)) = x :=
  cechGodementPairing_unit_right U A n x

example (U : FinOpenCover T I) {K L P K' L' P' : RSheafComplex R T}
    (mu : SectionPairing K L P) (nu : SectionPairing K' L' P')
    (alpha : K ⟶ K') (beta : L ⟶ L') (gamma : P ⟶ P')
    (hc : ∀ (q t : Nat) (V : Opens T) (x : (K.X q).obj.obj (op V))
      (y : (L.X t).obj.obj (op V)),
      (gamma.f (q + t)).hom.app (op V) (mu.app q t V x y) =
        nu.app q t V ((alpha.f q).hom.app (op V) x) ((beta.f t).hom.app (op V) y))
    (a b : Nat) (x : (cech U K).X a) (y : (cech U L).X b) :
    (cechMap U gamma).f (a + b) (cechPairing U mu a b x y) =
      cechPairing U nu a b ((cechMap U alpha).f a x) ((cechMap U beta).f b y) :=
  cechPairing_naturality U mu nu alpha beta gamma hc a b x y

example (U : FinOpenCover T I) {K L P K' L' P' : RSheafComplex R T}
    (mu : SectionPairing K L P) (nu : SectionPairing K' L' P')
    (alpha : K ⟶ K') (beta : L ⟶ L') (gamma : P ⟶ P')
    (hc : ∀ (q t : Nat) (V : Opens T) (x : (K.X q).obj.obj (op V))
      (y : (L.X t).obj.obj (op V)),
      (gamma.f (q + t)).hom.app (op V) (mu.app q t V x y) =
        nu.app q t V ((alpha.f q).hom.app (op V) x) ((beta.f t).hom.app (op V) y))
    (a b : Nat) (x : (cechGodement U K).X a) (y : (cechGodement U L).X b) :
    (cechGodementMap U gamma).f (a + b) (cechGodementPairing U mu a b x y) =
      cechGodementPairing U nu a b
        ((cechGodementMap U alpha).f a x) ((cechGodementMap U beta).f b y) :=
  cechGodementPairing_naturality U mu nu alpha beta gamma hc a b x y

example (U : FinOpenCover T I) {K : RSheafComplex R T} (A : SectionDGA K)
    (x : (cech U K).homology 2) (j : Nat) :
    cechCupPowerTwo U A x (j + 1) =
      cechHDegreeTransport U K (by omega : 2 * j + 2 = 2 * (j + 1))
        (cechCup U A.toSectionPairing (2 * j) 2 (cechCupPowerTwo U A x j) x) :=
  cechCupPowerTwo_succ U A x j

example (U : FinOpenCover T I) (V : Opens T) {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P)
    (hK : AcyclicOn U K) (hL : AcyclicOn U L) (hP : AcyclicOn U P)
    (hKV : AcyclicOn (U.restrict V) (restrictComplex V K))
    (hLV : AcyclicOn (U.restrict V) (restrictComplex V L))
    (hPV : AcyclicOn (U.restrict V) (restrictComplex V P))
    (a b : Nat) (x : (cech U K).homology a) (y : (cech U L).homology b) :
    HomologicalComplex.homologyMap (cechRestrict U V P) (a + b) (cechCup U mu a b x y) =
      cechCup (U.restrict V) (mu.restrict V) a b
        (HomologicalComplex.homologyMap (cechRestrict U V K) a x)
        (HomologicalComplex.homologyMap (cechRestrict U V L) b y) :=
  cechCup_restrict U V mu hK hL hP hKV hLV hPV a b x y

example (U : FinOpenCover T I) {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (n m a r q b s t : Nat)
    (ha : a + (r + q) = n) (hb : b + (s + t) = m)
    (x : tripleTerm U K a r q) (y : tripleTerm U L b s t) :
    cechGodementPairing U mu n m
      (tripleInject U K a r q n ha x) (tripleInject U L b s t m hb y) =
      tripleInject U P (a + b) (r + s) (q + t) (n + m) (by omega) (fun J =>
        (-1 : R) ^ ((r + q) * b + q * s) •
          (CechProducts.resolvedPairing (mu.pairing q t) r s).app (inter U J)
            (OrderedSections.restrict U ((Godement.resolution (K.X q)).X r)
              (CechProducts.subinterval_subset J 0 a (by omega))
              (x (CechProducts.front a b J)))
            (OrderedSections.restrict U ((Godement.resolution (L.X t)).X s)
              (CechProducts.subinterval_subset J a b (le_refl _))
              (y (CechProducts.back a b J)))) := by
  rw [cechGodementPairing_inject]
  rfl

example (U : FinOpenCover T I) {K : RSheafComplex R T} (A : SectionDGA K)
    (V : Opens T) (hK : AcyclicOn U K)
    (hV : AcyclicOn (U.restrict V) (restrictComplex V K)) :
    HomologicalComplex.homologyMap (cechRestrict U V K) 0 (cechHUnit U A) =
      cechHUnit (U.restrict V) (A.restrict V) :=
  cechHUnit_restrict U V A hK hV

example {J : Type} [Fintype J] [LinearOrder J] (U : FinOpenCover T I) (e : I ≃o J)
    {K L P : RSheafComplex R T} (mu : SectionPairing K L P)
    (hK : AcyclicOn U K) (hL : AcyclicOn U L) (hP : AcyclicOn U P)
    (a b : Nat) (x : (cech U K).homology a) (y : (cech U L).homology b) :
    HomologicalComplex.homologyMap (cechReindexIso U e P).hom (a + b) (cechCup U mu a b x y) =
      cechCup (U.reindex e) mu a b
        (HomologicalComplex.homologyMap (cechReindexIso U e K).hom a x)
        (HomologicalComplex.homologyMap (cechReindexIso U e L).hom b y) :=
  cechCup_reindex U e mu hK hL hP a b x y

example (U : FinOpenCover T I) (V : Opens T) {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b : Nat)
    (x : (cech U K).X a) (y : (cech U L).X b) :
    (cechRestrict U V P).f (a + b) (cechPairing U mu a b x y) =
      cechPairing (U.restrict V) (mu.restrict V) a b
        ((cechRestrict U V K).f a x) ((cechRestrict U V L).f b y) :=
  cechPairing_restrict U V mu a b x y
example {J : Type} [Fintype J] [LinearOrder J] (U : FinOpenCover T I) (e : I ≃o J)
    {K L P : RSheafComplex R T} (mu : SectionPairing K L P) (a b : Nat)
    (x : (cech U K).X a) (y : (cech U L).X b) :
    (cechReindexIso U e P).hom.f (a + b) (cechPairing U mu a b x y) =
      cechPairing (U.reindex e) mu a b
        ((cechReindexIso U e K).hom.f a x) ((cechReindexIso U e L).hom.f b y) :=
  cechPairing_reindex U e mu a b x y

example (U : FinOpenCover T I) (V : Opens T) {K : RSheafComplex R T} (A : SectionDGA K) :
    (cechRestrict U V K).f 0 (cechUnitCochain U A) =
      cechUnitCochain (U.restrict V) (A.restrict V) :=
  cechRestrict_unitCochain U V A

example {J : Type} [Fintype J] [LinearOrder J] (U : FinOpenCover T I) (e : I ≃o J)
    {K : RSheafComplex R T} (A : SectionDGA K) :
    (cechReindexIso U e K).hom.f 0 (cechUnitCochain U A) = cechUnitCochain (U.reindex e) A :=
  cechReindex_unitCochain U e A

example (U : FinOpenCover T I) (V : Opens T) {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b : Nat)
    (x : (cech U K).homology a) (y : (cech U L).homology b) :
    HomologicalComplex.homologyMap (cechRestrict U V P) (a + b) (cechCup U mu a b x y) =
      cechCup (U.restrict V) (mu.restrict V) a b
        (HomologicalComplex.homologyMap (cechRestrict U V K) a x)
        (HomologicalComplex.homologyMap (cechRestrict U V L) b y) :=
  cechRestrict_cup U V mu a b x y
example (U : FinOpenCover T I) (V : Opens T) {K : RSheafComplex R T}
    (A : SectionDGA K) (x : (cech U K).homology 2) (j : Nat) :
    HomologicalComplex.homologyMap (cechRestrict U V K) (2 * j) (cechCupPowerTwo U A x j) =
      cechCupPowerTwo (U.restrict V) (A.restrict V)
        (HomologicalComplex.homologyMap (cechRestrict U V K) 2 x) j :=
  cechRestrict_cupPowerTwo U V A x j


section

/-! Public consumers exercise the native coefficient square over arbitrary and quotient rings. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped ZeroObject
open Projective.GeometricCohomology
open Projective.GeometricCohomology.CechCoefficients

namespace CechNativeCoefficientConsumer

variable {R B : Type} [CommRing R] [CommRing B] (rho : R →+* B) (T : TopCat.{0})
variable {I : Type} [Fintype I] [LinearOrder I] (U : FinOpenCover T I)

def nativeHyperH (K : RSheafComplex B T) (n : Nat) :
    HyperH ((forgetComplex rho T).obj K) n ≅ (res rho).obj (HyperH K n) :=
  hyperHRestrictionIso rho T K n

theorem coefficientSquare (K : RSheafComplex R T) (n : Nat) :
    coefficientCech rho T U K n ≫ (res rho).map
      (comparisonMap U ((extendComplex rho T).obj K) n) =
    comparisonMap U K n ≫ coefficientHyperH rho T K n :=
  coefficient_comparison rho T U K n

theorem tensorUnit (K : RSheafComplex R T) (q : Nat) (V : Opens T)
    (x : (K.X q).obj.obj (Opposite.op V)) :
    ((coefficientUnit rho T K).f q).hom.app (Opposite.op V) x =
      (toSheafify (Opens.grothendieckTopology T)
        ((K.X q).obj ⋙ ModuleCat.extendScalars rho)).app (Opposite.op V)
          (@TensorProduct.tmul R _ _ _ _ _ (Module.compHom B rho) _ (1 : B) x) :=
  coefficientUnit_apply rho T K q V x

theorem flatSquare [Algebra R B] [Module.Flat R B] (K : RSheafComplex R T) (n : Nat) :
    coefficientCech (algebraMap R B) T U K n ≫ (res (algebraMap R B)).map
      (comparisonMap U ((extendComplex (algebraMap R B) T).obj K) n) =
    comparisonMap U K n ≫ coefficientHyperH (algebraMap R B) T K n :=
  coefficient_comparison_flatBaseChange T U K n

def quotientRing (K : RSheafComplex (ZMod 4) T) (n : Nat) :
    HyperH ((forgetComplex (Int.castRingHom (ZMod 4)) T).obj K) n ≅
      (res (Int.castRingHom (ZMod 4))).obj (HyperH K n) :=
  hyperHRestrictionIso _ _ _ _

def characteristicTwo (K : RSheafComplex (ZMod 2) T) (n : Nat) :
    HyperH ((forgetComplex (Int.castRingHom (ZMod 2)) T).obj K) n ≅
      (res (Int.castRingHom (ZMod 2))).obj (HyperH K n) :=
  hyperHRestrictionIso _ _ _ _

def zeroRingZeroComplex (n : Nat) :
    HyperH ((forgetComplex (Int.castRingHom (ZMod 1)) T).obj
      (0 : RSheafComplex (ZMod 1) T)) n ≅
      (res (Int.castRingHom (ZMod 1))).obj (HyperH (0 : RSheafComplex (ZMod 1) T) n) :=
  hyperHRestrictionIso _ _ _ _

end CechNativeCoefficientConsumer

end
section

/-! Typed consumers use the B-linear coefficient maps with their actual tensor sources. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped ChangeOfRings
open Projective.GeometricCohomology Projective.GeometricCohomology.CechCoefficients
namespace CechTensorCoefficientConsumer
variable {R B : Type} [CommRing R] [CommRing B] (rho : R →+* B) (T : TopCat.{0})
variable {I : Type} [Fintype I] [LinearOrder I] (U : FinOpenCover T I)

def nativeTensorHyperH (K : RSheafComplex R T) (n : Nat) :
    (ModuleCat.extendScalars rho).obj (HyperH K n) ⟶ HyperH ((extendComplex rho T).obj K) n :=
  coefficientHyperHB rho T K n

theorem nativeTensorSquare (K : RSheafComplex R T) (n : Nat) :
    coefficientCechB rho T U K n ≫ comparisonMap U ((extendComplex rho T).obj K) n =
      (ModuleCat.extendScalars rho).map (comparisonMap U K n) ≫ coefficientHyperHB rho T K n :=
  coefficient_tensor_comparison rho T U K n

theorem nativeTensorUnit (K : RSheafComplex R T) (n : Nat) (x : HyperH K n) :
    coefficientHyperHB rho T K n ((1 : B) ⊗ₜ[R,rho] x) = coefficientHyperH rho T K n x :=
  coefficientHyperHB_unit rho T K n x

theorem nativeTensorFlatSquare [Algebra R B] [Module.Flat R B]
    (K : RSheafComplex R T) (n : Nat) :
    coefficientCechB (algebraMap R B) T U K n ≫
        comparisonMap U ((extendComplex (algebraMap R B) T).obj K) n =
      (ModuleCat.extendScalars (algebraMap R B)).map (comparisonMap U K n) ≫
        coefficientHyperHB (algebraMap R B) T K n :=
  coefficient_tensor_flatBaseChange T U K n
end CechTensorCoefficientConsumer

end

section
open Projective.GeometricCohomology.CechCoefficients
variable {B : Type} [CommRing B] [Algebra R B] [Module.Flat R B]

example (U : FinOpenCover T I) (K : RSheafComplex R T)
    (hK : AcyclicOn U K)
    (hB : AcyclicOn U ((extendComplex (algebraMap R B) T).obj K)) (n : Nat) :
    coefficientCechB (algebraMap R B) T U K n ≫
        (cechComparison U ((extendComplex (algebraMap R B) T).obj K) hB n).hom =
      (ModuleCat.extendScalars (algebraMap R B)).map (cechComparison U K hK n).hom ≫
        coefficientHyperHB (algebraMap R B) T K n :=
  coefficient_tensor_comparison_isos (algebraMap R B) T U K hK hB n

example (rho : R →+* B) (U : FinOpenCover T I) (K : RSheafComplex B T) :
    (cechIso rho U K).hom ≫ (resComplex rho).map (cechUnit U K) =
      cechUnit U ((forgetComplex rho T).obj K) ≫ (tripleIso rho U K).hom :=
  cechUnit_square rho U K

example (rho : R →+* B) (U : FinOpenCover T I) (K : RSheafComplex B T) :
    (rGammaIso rho T K).hom ≫ (resComplex rho).map (godementRestriction U K) =
      godementRestriction U ((forgetComplex rho T).obj K) ≫ (tripleIso rho U K).hom :=
  godementRestriction_square rho U K

end
