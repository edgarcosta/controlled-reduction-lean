import PoleReduction.Toric.ToricCartierTwist
import PoleReduction.Toric.ToricLineSheafSections
import PoleReduction.Toric.ToricGeometricRowsBasis
import PoleReduction.Toric.ToricGeometricRowsTorus
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Geometric toric pole sections

`toric_pole_sections` identifies the global sections of the reciprocal Cartier
twist with the Laurent numerators supported on the dilated Newton polytope.
It is the composite of the Cartier/Newton comparison, the global-section
equivalence for the Newton line sheaf, and the equality of the two
supported-numerator submodules; the canonical section `1` goes to `f^m`.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology
open scoped Pointwise

namespace Projective.ToricChart.SmoothFan

attribute [local instance] Abelian.hasFiniteBiproducts

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> Int)} (F : SmoothFan f)

local instance (X : Scheme) (U : X.Opens) :
    CommRing ((SheafOfModules.unit X.ringCatSheaf).val.obj (op U)) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op U)))

/-- Laurent numerators supported on the dilated Newton polytope. -/
def poleNumerators (_F : SmoothFan f) (m : Nat) :
    Submodule R (AddMonoidAlgebra R (s -> Int)) :=
  AddMonoidAlgebra.supported R R
    {u | Membership.mem (HSMul.hSMul (m : Real) (Toric.newtonPolytope f))
      (Toric.exponentPoint u)}

omit [IsDomain R] [DecidableEq s] in
theorem mem_poleNumerators_iff (m : Nat) (g : AddMonoidAlgebra R (s -> Int)) :
    Membership.mem (F.poleNumerators m) g <->
      Toric.SupportedIn (Toric.newtonPolytope f) m g := by
  rfl

omit [IsDomain R] [DecidableEq s] in
/-- This includes the zero dilation, using the accepted dilation theorem. -/
private theorem newtonPolytopeNumerators_eq (m : Nat) :
    F.polytopeNumerators (F.newtonSupportData m) = F.poleNumerators m := by
  classical
  unfold polytopeNumerators poleNumerators
  rw [ToricVanishing.convexHull_dilateWeights]
  rfl

/-- Global sections of the actual reciprocal Cartier twist, in numerator
coordinates. The last equivalence changes only the support proof. -/
def toric_pole_sections (m : Nat) :
    LinearEquiv (RingHom.id R)
      (SecR F.schemeBase (cartierTwist F.toricTwistData m) Top.top)
      (AddMonoidAlgebra.supported R R
        {u : s -> Int | Membership.mem
          (HSMul.hSMul (m : Real) (Toric.newtonPolytope f)) (Toric.exponentPoint u)}) :=
  (((TopCat.Sheaf.forget (ModuleCat R) F.schemeGlueData.glued ⋙
      (evaluation _ _).obj (op Top.top)).mapIso
        ((baseLinear F.schemeBase).mapIso
          (F.poleTwistToNewtonLine m))).toLinearEquiv.trans
    (F.toric_line_sections (F.newtonSupportData m))).trans
      (LinearEquiv.ofEq _ _ (F.newtonPolytopeNumerators_eq m))

theorem toric_pole_sections_eq (m : Nat)
    (z : SecR F.schemeBase (cartierTwist F.toricTwistData m) Top.top) :
    (F.toric_pole_sections m z).val =
      (F.toric_line_sections (F.newtonSupportData m)
        ((F.poleTwistToNewtonLine m).hom.app Top.top z)).val := by
  rfl

omit [IsDomain R] in
set_option backward.isDefEq.respectTransparency false in
/-- Normalization of the actual chart-to-intersection section map on polynomials. -/
private theorem geometricRows_lineCoefficientRing_polynomial
    (I : FiniteOrderedCech.NonemptySet F.Cone) (c : F.Cone)
    (p : MvPolynomial s R) :
    (F.lineCoefficientRingIso I c).hom.hom
      ((F.schemeGlueData.U c).presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv p)) =
      algebraMap (MvPolynomial s R)
        (Localization.Away (F.maximalInterElement I c)) p := by
  let A := CommRingCat.of (MvPolynomial s R)
  let B := CommRingCat.of (Localization.Away (F.maximalInterElement I c))
  let φ : A ⟶ B := CommRingCat.ofHom (algebraMap (MvPolynomial s R)
    (Localization.Away (F.maximalInterElement I c)))
  let k := F.toricIntersectionChartMap I c
  let V := F.schemeGlueData.ι c ⁻¹ᵁ F.toricIntersectionOpen I
  have hm : (F.schemeGlueData.U c).presheaf.map
      (homOfLE (show V ≤ ⊤ from le_top)).op ≫
        (F.lineCoefficientRingIso I c).hom =
      (Scheme.ΓSpecIso A).hom ≫ φ := by
    rw [F.lineCoefficientRingIso_hom, Scheme.Hom.map_appLE_assoc]
    have ht : k.appLE ⊤ ⊤ (by simp) = k.appTop := by
      exact (Scheme.Hom.app_eq_appLE (f := k) (U := ⊤)).symm
    rw [ht]
    exact Scheme.ΓSpecIso_naturality φ
  have h := ConcreteCategory.congr_hom hm ((Scheme.ΓSpecIso A).inv p)
  have hi := ConcreteCategory.congr_hom (Scheme.ΓSpecIso A).inv_hom_id p
  change (Scheme.ΓSpecIso A).hom ((Scheme.ΓSpecIso A).inv p) = p at hi
  change (F.lineCoefficientRingIso I c).hom.hom
      ((F.schemeGlueData.U c).presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso A).inv p)) =
    algebraMap (MvPolynomial s R) (Localization.Away (F.maximalInterElement I c))
      ((Scheme.ΓSpecIso A).hom ((Scheme.ΓSpecIso A).inv p)) at h
  rw [hi] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The image of section `1`, restricted to any finite chart intersection,
    has coefficient equal to the image of the polynomial `s_c^m`. -/
private theorem geometricRows_sectionOne_coefficient (m : Nat)
    (I : FiniteOrderedCech.NonemptySet F.Cone) (c : F.Cone) (hc : c ∈ I.val) :
    F.lineSectionCoefficient (F.newtonSupportData m) I c hc
      (F.toricGlobalRestriction (F.newtonSupportData m) I
        ((F.poleTwistToNewtonLine m).hom.app Top.top
          ((cartierTwistSection F.toricTwistData m).val.app (op Top.top)
            (1 : F.schemeGlueData.glued.presheaf.obj (op Top.top))))) =
      algebraMap (MvPolynomial s R)
        (Localization.Away (F.maximalInterElement I c)) (F.equation c ^ m) := by
  let z : SecR F.schemeBase (F.lineSheaf (F.newtonSupportData m)) Top.top :=
    (F.poleTwistToNewtonLine m).hom.app Top.top
      ((cartierTwistSection F.toricTwistData m).val.app (op Top.top)
        (1 : F.schemeGlueData.glued.presheaf.obj (op Top.top)))
  let W := F.toricIntersectionOpen I
  let j := F.schemeGlueData.ι c
  let i : W ⟶ (⊤ : F.schemeGlueData.glued.Opens) := homOfLE le_top
  let V := j ⁻¹ᵁ W
  let Vtop := j ⁻¹ᵁ (⊤ : F.schemeGlueData.glued.Opens)
  let t : V ⟶ Vtop := (TopologicalSpace.Opens.map j.base).map i
  let q : Vtop ⟶ (⊤ : (F.schemeGlueData.U c).Opens) := homOfLE le_top
  let v : V ⟶ (⊤ : (F.schemeGlueData.U c).Opens) := homOfLE le_top
  have hn := PresheafOfModules.naturality_apply
    (F.lineCoefficientProjection (F.newtonSupportData m) c).val i.op z
  -- Elaboration-sensitive normalization: the target is the pushed-forward
  -- unit sheaf. This `change` uses its actual restriction map on the chart.
  change (F.lineCoefficientProjection (F.newtonSupportData m) c).app W
      ((F.lineSheaf (F.newtonSupportData m)).val.map i.op z) =
    (F.schemeGlueData.U c).presheaf.map t.op
      ((F.lineCoefficientProjection (F.newtonSupportData m) c).app Top.top z) at hn
  have hs := F.poleTwistToNewtonLine_section_one m c
  change (F.lineCoefficientProjection (F.newtonSupportData m) c).app Top.top z =
    (F.schemeGlueData.U c).presheaf.map q.op
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv
        (F.equation c ^ m)) at hs
  have hm : (F.schemeGlueData.U c).presheaf.map q.op ≫
      (F.schemeGlueData.U c).presheaf.map t.op =
    (F.schemeGlueData.U c).presheaf.map v.op := by
    rw [← CategoryTheory.Functor.map_comp]
    rfl
  have hr := ConcreteCategory.congr_hom hm
    ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv
      (F.equation c ^ m))
  change (F.lineCoefficientRingIso I c).hom.hom
      ((F.lineCoefficientProjection (F.newtonSupportData m) c).app W
        ((F.lineSheaf (F.newtonSupportData m)).val.map i.op z)) = _
  rw [hn, hs]
  exact (congrArg (F.lineCoefficientRingIso I c).hom.hom hr).trans
    (F.geometricRows_lineCoefficientRing_polynomial I c (F.equation c ^ m))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical section `1` of the reciprocal twist has numerator `f^m`. -/
theorem toric_pole_sections_one (m : Nat) :
    ((F.toric_pole_sections m)
        ((cartierTwistSection F.toricTwistData m).val.app (Opposite.op Top.top) 1) :
      AddMonoidAlgebra R (s -> Int)) = f ^ m := by
  classical
  obtain ⟨c, _⟩ := F.complete (0 : s → Int)
  let I : FiniteOrderedCech.NonemptySet F.Cone :=
    ⟨{c}, Finset.singleton_nonempty c⟩
  have hc : c ∈ I.val := Finset.mem_singleton_self c
  refine (F.toric_pole_sections_eq m _).trans ?_
  refine (F.toric_line_sections_coefficient (F.newtonSupportData m) I c hc _).trans ?_
  rw [F.geometricRows_sectionOne_coefficient]
  have hl : F.lineIntersectionToLaurent I c
      (algebraMap (MvPolynomial s R)
        (Localization.Away (F.maximalInterElement I c)) (F.equation c ^ m)) =
      F.chartToLaurent c (F.equation c ^ m) := by
    rw [F.lineIntersectionToLaurent_eq_existing,
      F.maximalInterToLaurent_algebraMap]
  rw [hl]
  change AddMonoidAlgebra.single ((m : Int) • F.vertex c) 1 *
    F.chartToLaurent c (F.equation c ^ m) = f ^ m
  rw [mul_comm]
  exact F.chartToLaurent_equation_pow_mul m c

set_option backward.isDefEq.respectTransparency false in
/-- On the torus minus `V(f)`, a global pole section with numerator `g`
is the regular function `g / f^m`. -/
theorem toric_pole_sections_torusComplement (m : Nat)
    (sigma : SecR F.schemeBase (cartierTwist F.toricTwistData m) Top.top) :
    algebraMap (AddMonoidAlgebra R (s -> Int)) (Localization.Away f)
        ((F.toric_pole_sections m sigma : AddMonoidAlgebra R (s -> Int))) =
      algebraMap (AddMonoidAlgebra R (s -> Int)) (Localization.Away f) (f ^ m) *
        (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
          ((F.torusComplement.appIso Top.top).hom
            ((F.poleTwistTorusFrame m).hom.val.app
              (Opposite.op (Over.mk (CategoryStruct.id F.torusComplementOpen.val)))
              ((cartierTwist F.toricTwistData m).val.map
                (homOfLE le_top).op sigma))) := by
  classical
  obtain ⟨c, _⟩ := F.complete (0 : s -> Int)
  rw [F.toric_pole_sections_eq,
    F.geometricRows_line_sections_torusComplement (F.newtonSupportData m) c,
    ← F.poleTwistToNewtonLine_restrict]
  exact F.poleTwistToNewtonLine_torusComplement m c _

#print axioms toric_pole_sections
#print axioms toric_pole_sections_one
#print axioms toric_pole_sections_torusComplement

end Projective.ToricChart.SmoothFan
