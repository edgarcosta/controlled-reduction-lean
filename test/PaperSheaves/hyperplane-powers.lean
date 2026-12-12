import PoleReduction.Projective.ProjectiveHyperplaneClass
import Mathlib.Data.ZMod.Basic

/-! Checks for the O(1) transition maps, the dlog class, the signed cup powers, and the de Rham generator. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open Projective.GeometricCohomology
open Projective.Hypersurface Projective.DifferentialForms

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (R : Type) [CommRing R] (n : Nat)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

local instance endpointLineSectionModule {X : Scheme} (M : X.Modules)
    (V : X.Opensᵒᵖ) : Module (X.presheaf.obj V) (M.val.obj V) :=
  (M.val.obj V).isModule

example : (space R n).Modules := projectiveO1 R n

example (i : Fin (n + 1)) :
    (projectiveO1 R n).restrict (projectiveCover R n i).ι ≅
      SheafOfModules.unit (projectiveCover R n i).toScheme.ringCatSheaf :=
  projectiveO1ChartIso R n i

example (V : (space R n).Opens) (i : Fin (n + 1))
    (hi : V ≤ projectiveCover R n i) (a : (space R n).presheaf.obj (op V)) :
    projectiveO1FrameEquiv R n V i hi a = a • projectiveO1Frame R n V i hi :=
  projectiveO1FrameEquiv_apply R n V i hi a

example (J : StandardIntersectionIndex n) (i k : Fin (n + 1))
    (hi : i ∈ J.val) (hk : k ∈ J.val) :
    projectiveO1Frame R n (projectiveIntersection R n J) k
        (projectiveIntersection_le_chart R n J k hk) =
      (Units.map (projectiveIntersectionRingMap R n J).toMonoidHom
        (standardIntersectionCoordinateUnit R n J i k hi hk) :
          (space R n).presheaf.obj (op (projectiveIntersection R n J))) •
        projectiveO1Frame R n (projectiveIntersection R n J) i
          (projectiveIntersection_le_chart R n J i hi) :=
  projectiveO1Frame_intersection_transition R n J i k hi hk

example : HdR (toBase R n) 2 :=
  c1DR (pX := toBase R n) (U := projectiveOrderedCover R n)
    (projectiveO1 R n) (projectiveDeRham_acyclic R n)

example :
    c1DR (pX := toBase R n) (U := projectiveOrderedCover R n)
      (projectiveO1 R n) (projectiveDeRham_acyclic R n) =
        rawHyperplaneClass R n 1 :=
  c1DR_projectiveO1 R n

example :
    (cech (projectiveOrderedCover R n) (deRham (toBase R n))).d 2 3
      (cechInject (projectiveOrderedCover R n) (deRham (toBase R n)) 1 1 2 rfl
        (projectiveDlogCochain R n)) = 0 :=
  lineDlogCochain_total_closed (toBase R n) (projectiveOrderedCover R n)
    (projectiveO1Transitions R n)

example (q : Nat) :
    (hyperplaneRawTotalCycle R n q).val =
      hyperplaneTotalInject R n 0 (2 * (q + 1)) (q + 1) (q + 1)
        (by omega) (by omega) (HyperplaneCech.logarithmicWedge R n q) := rfl

example (q : Nat) :
    rawHyperplaneClass R n (q + 1) =
      (projectiveDeRhamComparison R n (2 * (q + 1))).hom
        (cochainClass (ambientStandardCechTotalComplex R n 0) (2 * (q + 1))
          (hyperplaneRawTotalCycle R n q)) := rfl

example (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    cechBidegreePairing (projectiveOrderedCover R n)
      (deRhamSectionDGA (toBase R n)).toSectionPairing a a b b
      (rawHyperplaneCechRow R n a) (rawHyperplaneCechRow R n b) =
        (-1 : R) ^ (a * b) • rawHyperplaneCechRow R n (a + b) :=
  rawHyperplaneCechRow_cup R n a b ha hb

example (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    hyperHDegreeTransport (deRham (toBase R n))
      (by omega : 2 * a + 2 * b = 2 * (a + b))
      (hyperHCup (deRhamSectionDGA (toBase R n)).toSectionPairing (2 * a) (2 * b)
        (rawHyperplaneClass R n a) (rawHyperplaneClass R n b)) =
      (-1 : R) ^ (a * b) • rawHyperplaneClass R n (a + b) :=
  rawHyperplaneClass_cup R n a b ha hb

example (j : Nat) (hj : j ≤ n) :
    cupPowerTwo (deRhamSectionDGA (toBase R n)) (projectiveHyperplane R n) j =
      ((-1 : R) ^ (j * (j - 1) / 2)) • rawHyperplaneClass R n j :=
  projective_hyperplane_cupPower R n j hj

example : rawHyperplaneClass R n 0 =
    hyperHUnit (deRhamSectionDGA (toBase R n)) := rfl

example :
    cupPowerTwo (deRhamSectionDGA (toBase R n)) (projectiveHyperplane R n) 0 =
      hyperHUnit (deRhamSectionDGA (toBase R n)) :=
  projective_hyperplane_cupPower_zero R n

example (j : Nat) :
    cupPowerTwo (deRhamSectionDGA (toBase R n)) (projectiveHyperplane R n) j =
      hyperHDegreeTransport (deRham (toBase R n)) (Nat.mul_comm j 2)
        (cupPower (deRhamSectionDGA (toBase R n)) 2 (projectiveHyperplane R n) j) := rfl

example (j : Nat) :
    hyperHDegreeTransport (deRham (toBase R n)) (Nat.succ_mul j 2)
      (cupPower (deRhamSectionDGA (toBase R n)) 2 (projectiveHyperplane R n) (j + 1)) =
      hyperHCup (deRhamSectionDGA (toBase R n)).toSectionPairing (j * 2) 2
        (cupPower (deRhamSectionDGA (toBase R n)) 2 (projectiveHyperplane R n) j)
        (projectiveHyperplane R n) :=
  cupPower_degree_succ _ 2 j _

example (j : Nat) :
    cupPowerTwo (deRhamSectionDGA (toBase R n)) (projectiveHyperplane R n) (j + 1) =
      hyperHDegreeTransport (deRham (toBase R n))
        (by omega : 2 * j + 2 = 2 * (j + 1))
        (hyperHCup (deRhamSectionDGA (toBase R n)).toSectionPairing (2 * j) 2
          (cupPowerTwo (deRhamSectionDGA (toBase R n)) (projectiveHyperplane R n) j)
          (projectiveHyperplane R n)) :=
  projective_hyperplane_cupPower_succ R n j

example (j : Nat) (hj : j ≤ n) (r : R) :
    projectiveEven R n j hj r =
      r • cupPowerTwo (deRhamSectionDGA (toBase R n))
        (c1DR (pX := toBase R n) (U := projectiveOrderedCover R n)
          (projectiveO1 R n) (projectiveDeRham_acyclic R n)) j := rfl

example (j : Nat) (hj : j ≤ n) :
    Function.Bijective (projectiveEvenMap R n j) :=
  projectiveEvenMap_bijective R n j hj

example : R ≃ₗ[R] HdR (toBase R 0) 0 := projectiveEven R 0 0 (by omega)

example : (space R 0).Modules := projectiveO1 R 0

example :
    cupPowerTwo (deRhamSectionDGA (toBase (ZMod 2) 2))
      (projectiveHyperplane (ZMod 2) 2) 2 = rawHyperplaneClass (ZMod 2) 2 2 := by
  rw [projective_hyperplane_cupPower (ZMod 2) 2 2 (by omega)]
  have hm : ((-1 : ZMod 2) ^ (2 * (2 - 1) / 2)) = 1 := by decide
  rw [hm, one_smul]

example : (ZMod 1) ≃ₗ[ZMod 1] HdR (toBase (ZMod 1) 0) 0 :=
  projectiveEven (ZMod 1) 0 0 (by omega)

example (j : Nat) (hj : j ≤ n) :
    (ZMod 1) ≃ₗ[ZMod 1] HdR (toBase (ZMod 1) n) (2 * j) :=
  projectiveEven (ZMod 1) n j hj

namespace HyperplanePowersControls

/-- Missing-sign control. It is over the integers, so characteristic two cannot
hide the failure. A theorem asserting `h^2 = raw_2` contradicts this statement. -/
theorem missingSign :
    cupPowerTwo (deRhamSectionDGA (toBase ℤ 2))
      (projectiveHyperplane ℤ 2) 2 ≠ rawHyperplaneClass ℤ 2 2 := by
  intro hwrong
  have hsign :
      cupPowerTwo (deRhamSectionDGA (toBase ℤ 2))
        (projectiveHyperplane ℤ 2) 2 = -rawHyperplaneClass ℤ 2 2 := by
    simpa using projective_hyperplane_cupPower ℤ 2 2 (by omega)
  let e := rawHyperplaneEquiv ℤ 2 2 (by omega)
  have he : e (-1) = e 1 := by
    simp only [e, rawHyperplaneEquiv_apply, neg_one_smul, one_smul]
    exact hsign.symm.trans hwrong
  have hbad : (-1 : ℤ) = 1 := e.injective he
  norm_num at hbad

/-- The degree-one normalization rejects the negative of the raw generator as
a replacement for the actual dlog class of O(1). -/
theorem arbitraryGenerator :
    c1DR (pX := toBase ℤ 1) (U := projectiveOrderedCover ℤ 1)
      (projectiveO1 ℤ 1) (projectiveDeRham_acyclic ℤ 1) ≠
        -rawHyperplaneClass ℤ 1 1 := by
  rw [c1DR_projectiveO1]
  intro hwrong
  let e := rawHyperplaneEquiv ℤ 1 1 (by omega)
  have he : e 1 = e (-1) := by
    simpa only [e, rawHyperplaneEquiv_apply, one_smul, neg_one_smul] using hwrong
  have hbad : (1 : ℤ) = -1 := e.injective he
  norm_num at hbad

/-- This control quantifies over the whole preceding total degree. Its domain
includes the exterior-differential contribution, which a row-only statement
does not accept. -/
theorem totalBoundaryCoefficient (q r : Nat)
    (h : (q + 1) + (q + 1) = r + 1)
    (I : StandardCechIndex (n + 1) (q + 1))
    (y : AmbientStandardCechTotalForms R (n + 1) 0 r) :
    hyperplaneTotalCoefficientAt R n q (r + 1) h I
      (ambientStandardCechTotalDifferential R (n + 1) 0 r y) = 0 :=
  hyperplaneTotalCoefficientAt_boundary R n q r h I y


/-- Primitivity control with an arbitrary TOTAL primitive, not merely a primitive
in the horizontal row. Every other bidegree is allowed in `y`. -/
theorem totalBoundaryScalar (q : Nat) (hq : q + 1 ≤ n + 1)
    (c : R)
    (y : (ambientStandardCechTotalComplex R (n + 1) 0).X
      (2 * (q + 1) - 1))
    (hy : (ambientStandardCechTotalComplex R (n + 1) 0).d
      (2 * (q + 1) - 1) (2 * (q + 1)) y =
        c • (hyperplaneRawTotalCycle R (n + 1) q).val) : c = 0 :=
  hyperplaneRawTotal_boundary_scalar R n q hq c y hy

end HyperplanePowersControls
