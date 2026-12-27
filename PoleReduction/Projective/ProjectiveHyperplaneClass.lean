import PoleReduction.Projective.ProjectiveSheafComparison
import PoleReduction.Projective.HyperplaneGenerator
import PoleReduction.Projective.StandardIntersectionLogarithmicRatioWedge
import PoleReduction.Projective.AmbientStandardCechTotalZeroProjection
import Mathlib.Algebra.Category.ModuleCat.Presheaf.OfCommRing
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Data.Nat.Choose.Basic

/-!
# The actual hyperplane class and its projective de Rham powers

The line sheaf O(1) glues local frames by the ratios `X_j/X_i`.
The Cech comparison sends the dlog of the transition cocycle to the hyperplane class.
Its cup powers are signed logarithmic wedge classes.
The Laurent coefficient sends the raw class to one and vanishes on total boundaries.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Projective Projective.Hypersurface Projective.DifferentialForms
open scoped BigOperators TensorProduct

namespace Projective.GeometricCohomology

section TransitionSheaves

open TopologicalSpace

variable {X : Scheme} {I : Type} [Fintype I] [LinearOrder I]

/-- Restriction in the actual structure sheaf. -/
def lineRestrict {V W : X.Opens} (h : V ≤ W) :
    X.presheaf.obj (op W) →+* X.presheaf.obj (op V) :=
  (X.presheaf.map (homOfLE h).op).hom

@[simp] theorem lineRestrict_refl (V : X.Opens) (a : X.presheaf.obj (op V)) :
    lineRestrict (le_refl V) a = a := by
  change X.presheaf.map (𝟙 (op V)) a = a
  rw [X.presheaf.map_id]
  rfl

@[simp] theorem lineRestrict_comp {V W Z : X.Opens} (h : V ≤ W) (k : W ≤ Z)
    (a : X.presheaf.obj (op Z)) :
    lineRestrict h (lineRestrict k a) = lineRestrict (h.trans k) a := by
  change (X.presheaf.map (homOfLE k).op ≫ X.presheaf.map (homOfLE h).op) a = _
  rw [← X.presheaf.map_comp]
  rfl

/-- Units on every subopen of a pairwise intersection. The equations are the
ordinary restriction and multiplicative cocycle equations for line frames. -/
structure LineTransitionDatum (U : FinOpenCover (TopCat.of X) I) where
  unit (V : X.Opens) (i k : I) (hi : V ≤ U.opens i) (hk : V ≤ U.opens k) :
    (X.presheaf.obj (op V))ˣ
  restrict {V W : X.Opens} (h : V ≤ W) (i k : I)
      (hi : W ≤ U.opens i) (hk : W ≤ U.opens k) :
    Units.map (lineRestrict h).toMonoidHom (unit W i k hi hk) =
      unit V i k (h.trans hi) (h.trans hk)
  cocycle (V : X.Opens) (i k l : I) (hi : V ≤ U.opens i)
      (hk : V ≤ U.opens k) (hl : V ≤ U.opens l) :
    unit V i k hi hk * unit V k l hk hl = unit V i l hi hl

variable {U : FinOpenCover (TopCat.of X) I} (D : LineTransitionDatum U)

@[simp] theorem LineTransitionDatum.unit_self (V : X.Opens) (i : I)
    (hi : V ≤ U.opens i) : D.unit V i i hi hi = 1 := by
  have h := D.cocycle V i i i hi hi hi
  exact mul_left_cancel (h.trans (mul_one _).symm)

@[simp] theorem LineTransitionDatum.unit_reverse (V : X.Opens) (i k : I)
    (hi : V ≤ U.opens i) (hk : V ≤ U.opens k) :
    D.unit V k i hk hi = (D.unit V i k hi hk)⁻¹ := by
  apply mul_left_cancel (a := D.unit V i k hi hk)
  rw [D.cocycle, D.unit_self, mul_inv_cancel]

@[simp] theorem LineTransitionDatum.restrict_coe {V W : X.Opens} (h : V ≤ W)
    (i k : I) (hi : W ≤ U.opens i) (hk : W ≤ U.opens k) :
    lineRestrict h (D.unit W i k hi hk : X.presheaf.obj (op W)) =
      (D.unit V i k (h.trans hi) (h.trans hk) : X.presheaf.obj (op V)) :=
  congrArg Units.val (D.restrict h i k hi hk)

abbrev LineLocalCoefficient (U : FinOpenCover (TopCat.of X) I) (V : X.Opens) (i : I) :=
  X.presheaf.obj (op (V ⊓ U.opens i))

local instance lineLocalCoefficientModule (U : FinOpenCover (TopCat.of X) I)
    (V : X.Opens) (i : I) :
    Module (X.presheaf.obj (op V)) (LineLocalCoefficient U V i) :=
  Module.compHom (X.presheaf.obj (op (V ⊓ U.opens i)))
    (lineRestrict (inf_le_left : V ⊓ U.opens i ≤ V))

abbrev LineCoefficientFamily (U : FinOpenCover (TopCat.of X) I) (V : X.Opens) :=
  ∀ i : I, LineLocalCoefficient U V i

/-- Compatible local coefficients, with the convention `e_k = g_ik e_i`. -/
def lineCoefficientSubmodule (V : X.Opens) :
    Submodule (X.presheaf.obj (op V)) (LineCoefficientFamily U V) where
  carrier := { b | ∀ i k,
    lineRestrict inf_le_left (b i) =
      (D.unit ((V ⊓ U.opens i) ⊓ U.opens k) i k
        (inf_le_left.trans inf_le_right) inf_le_right :
          X.presheaf.obj (op ((V ⊓ U.opens i) ⊓ U.opens k))) *
      lineRestrict (inf_le_inf inf_le_left le_rfl) (b k) }
  zero_mem' := by intro i k; simp only [Pi.zero_apply, map_zero, mul_zero]
  add_mem' := by
    intro a b ha hb i k
    rw [Pi.add_apply, map_add, ha i k, hb i k, Pi.add_apply, map_add, mul_add]
  smul_mem' := by
    intro a b hb i k
    change lineRestrict inf_le_left
        (lineRestrict inf_le_left a * b i) =
      _ * lineRestrict (inf_le_inf inf_le_left le_rfl)
        (lineRestrict inf_le_left a * b k)
    rw [map_mul, map_mul, lineRestrict_comp, lineRestrict_comp, hb i k]
    ring

abbrev LineCoefficients (V : X.Opens) := lineCoefficientSubmodule D V

/-- Restriction of compatible coefficient families. -/
def lineCoefficientsRestrict {V W : X.Opens} (h : V ≤ W)
    (b : LineCoefficients D W) : LineCoefficients D V := by
  refine ⟨fun i => lineRestrict (inf_le_inf h le_rfl) (b.1 i), ?_⟩
  intro i k
  have hb := congrArg
    (lineRestrict (inf_le_inf (inf_le_inf h le_rfl) le_rfl)) (b.2 i k)
  simpa only [map_mul, lineRestrict_comp, D.restrict_coe] using hb

@[simp] theorem lineCoefficientsRestrict_apply {V W : X.Opens} (h : V ≤ W)
    (b : LineCoefficients D W) (i : I) :
    (lineCoefficientsRestrict D h b).1 i =
      lineRestrict (inf_le_inf h le_rfl) (b.1 i) := rfl

/-- The actual coefficient presheaf, including its structure-sheaf action. -/
def transitionLinePresheaf : X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.mk (R := X.presheaf)
    (fun V => ModuleCat.of (X.presheaf.obj V) (LineCoefficients D V.unop))
    (fun {V W} f => ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars (X.presheaf.map f).hom).obj
        (ModuleCat.of (X.presheaf.obj W) (LineCoefficients D W.unop)))
      { toFun := lineCoefficientsRestrict D (leOfHom f.unop)
        map_add' := by
          intro a b; apply Subtype.ext; funext i
          exact map_add _ _ _
        map_smul' := by
          intro a b
          apply Subtype.ext
          funext i
          change lineRestrict (inf_le_inf (leOfHom f.unop) le_rfl)
              (lineRestrict inf_le_left a * b.1 i) =
            lineRestrict inf_le_left (lineRestrict (leOfHom f.unop) a) *
              lineRestrict (inf_le_inf (leOfHom f.unop) le_rfl) (b.1 i)
          simp only [map_mul, lineRestrict_comp] })
    (by
      intro V; ext b; apply Subtype.ext; funext i
      change lineRestrict _ (b.1 i) = b.1 i
      exact lineRestrict_refl _ _)
    (by
      intro V W Z f g; ext b; apply Subtype.ext; funext i
      change lineRestrict _ (b.1 i) = lineRestrict _ (lineRestrict _ (b.1 i))
      exact (lineRestrict_comp _ _ _).symm)

/-- The gluing presheaf is already a sheaf: glue its coefficients in the actual
structure sheaf and verify the transition equations locally. -/
theorem transitionLinePresheaf_isSheaf :
    Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (transitionLinePresheaf D).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2
  intro A V s hs
  let W : X.Opens := ⨆ a, V a
  have hc (i : I) :
      ∃! b : X.presheaf.obj (op (W ⊓ U.opens i)),
        ∀ a, lineRestrict (inf_le_inf (le_iSup V a) le_rfl) b = (s a).1 i := by
    apply X.sheaf.existsUnique_gluing' (fun a => V a ⊓ U.opens i)
      (W ⊓ U.opens i)
      (fun a => homOfLE (inf_le_inf (le_iSup V a) le_rfl))
    · simp only [W, iSup_inf_eq, le_refl]
    · intro a b
      have h := congrArg (fun t => t.1 i) (hs a b)
      change lineRestrict (inf_le_inf inf_le_left le_rfl) ((s a).1 i) =
        lineRestrict (inf_le_inf inf_le_right le_rfl) ((s b).1 i) at h
      have hsub : (V a ⊓ U.opens i) ⊓ (V b ⊓ U.opens i) ≤
          (V a ⊓ V b) ⊓ U.opens i :=
        le_inf (le_inf (inf_le_left.trans inf_le_left)
          (inf_le_right.trans inf_le_left)) (inf_le_left.trans inf_le_right)
      have hh := congrArg (lineRestrict hsub) h
      change lineRestrict inf_le_left ((s a).1 i) =
        lineRestrict inf_le_right ((s b).1 i)
      simpa only [lineRestrict_comp] using hh
  let b : LineCoefficientFamily U W := fun i => Classical.choose (hc i)
  have hb (i : I) (a : A) :
      lineRestrict (inf_le_inf (le_iSup V a) le_rfl) (b i) = (s a).1 i :=
    (Classical.choose_spec (hc i)).1 a
  have hbcompat : b ∈ lineCoefficientSubmodule D W := by
    intro i k
    apply X.sheaf.eq_of_locally_eq'
      (fun a => (V a ⊓ U.opens i) ⊓ U.opens k)
      ((W ⊓ U.opens i) ⊓ U.opens k)
      (fun a => homOfLE (inf_le_inf (inf_le_inf (le_iSup V a) le_rfl) le_rfl))
    · simp only [W, iSup_inf_eq, le_refl]
    · intro a
      change lineRestrict _ (lineRestrict _ (b i)) =
        lineRestrict _ (_ * lineRestrict _ (b k))
      rw [map_mul, D.restrict_coe]
      have hbi := congrArg (lineRestrict
        (inf_le_left : (V a ⊓ U.opens i) ⊓ U.opens k ≤ V a ⊓ U.opens i)) (hb i a)
      have hbk := congrArg (lineRestrict
        (inf_le_inf inf_le_left le_rfl :
          (V a ⊓ U.opens i) ⊓ U.opens k ≤ V a ⊓ U.opens k)) (hb k a)
      simp only [lineRestrict_comp] at hbi hbk ⊢
      rw [hbi, hbk]
      exact (s a).2 i k
  refine ⟨⟨b, hbcompat⟩, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    funext i
    exact hb i a
  · intro t ht
    apply Subtype.ext
    funext i
    apply (Classical.choose_spec (hc i)).2 (t.1 i)
    intro a
    exact congrArg (fun z => z.1 i) (ht a)

/-- The actual line sheaf obtained by the displayed transition units. -/
def transitionLineSheaf : X.Modules where
  val := transitionLinePresheaf D
  isSheaf := transitionLinePresheaf_isSheaf D

/-- A coefficient on `V ⊆ U_i` defines the section with coefficients `g_ci b`. -/
def transitionLineFrameMap (V : X.Opens) (i : I) (hi : V ≤ U.opens i)
    (a : X.presheaf.obj (op V)) : LineCoefficients D V := by
  refine ⟨fun c => (D.unit (V ⊓ U.opens c) c i inf_le_right
    (inf_le_left.trans hi) : X.presheaf.obj (op (V ⊓ U.opens c))) *
      lineRestrict inf_le_left a, ?_⟩
  intro c d
  simp only [map_mul, D.restrict_coe, lineRestrict_comp]
  rw [← mul_assoc]
  exact congrArg (fun u : (X.presheaf.obj (op ((V ⊓ U.opens c) ⊓ U.opens d)))ˣ =>
    (u : X.presheaf.obj (op ((V ⊓ U.opens c) ⊓ U.opens d))) * lineRestrict
      (inf_le_left.trans inf_le_left) a)
    (D.cocycle _ c d i _ _ _).symm

/-- The frame `X_i` on a subopen of chart `i`. -/
def transitionLineFrame (V : X.Opens) (i : I) (hi : V ≤ U.opens i) :
    (transitionLineSheaf D).val.obj (op V) := transitionLineFrameMap D V i hi 1

/-- Coefficient in the `i`th local frame. -/
def transitionLineCoefficient (V : X.Opens) (i : I) (hi : V ≤ U.opens i)
    (b : LineCoefficients D V) : X.presheaf.obj (op V) :=
  lineRestrict (le_inf le_rfl hi) (b.1 i)

@[simp] theorem transitionLineCoefficient_frameMap (V : X.Opens) (i : I)
    (hi : V ≤ U.opens i) (a : X.presheaf.obj (op V)) :
    transitionLineCoefficient D V i hi (transitionLineFrameMap D V i hi a) = a := by
  simp only [transitionLineCoefficient, transitionLineFrameMap,
    D.unit_self, Units.val_one, one_mul, lineRestrict_comp, lineRestrict_refl]

@[simp] theorem transitionLineFrameMap_coefficient (V : X.Opens) (i : I)
    (hi : V ≤ U.opens i) (b : LineCoefficients D V) :
    transitionLineFrameMap D V i hi (transitionLineCoefficient D V i hi b) = b := by
  apply Subtype.ext
  funext c
  have hb := congrArg (lineRestrict
    (le_inf le_rfl (inf_le_left.trans hi) : V ⊓ U.opens c ≤ (V ⊓ U.opens c) ⊓ U.opens i))
      (b.2 c i)
  simpa only [transitionLineFrameMap, transitionLineCoefficient, map_mul,
    lineRestrict_comp, D.restrict_coe, lineRestrict_refl] using hb.symm

/-- Local triviality as a linear equivalence on every subopen of a chart. -/
def transitionLineFrameEquiv (V : X.Opens) (i : I) (hi : V ≤ U.opens i) :
    X.presheaf.obj (op V) ≃ₗ[X.presheaf.obj (op V)]
      (transitionLineSheaf D).val.obj (op V) where
  toFun := transitionLineFrameMap D V i hi
  invFun := transitionLineCoefficient D V i hi
  left_inv := transitionLineCoefficient_frameMap D V i hi
  right_inv := transitionLineFrameMap_coefficient D V i hi
  map_add' := by
    intro a b; apply Subtype.ext; funext c
    change _ * lineRestrict inf_le_left (a + b) =
      _ * lineRestrict inf_le_left a + _ * lineRestrict inf_le_left b
    rw [map_add, mul_add]
  map_smul' := by
    intro a b
    apply Subtype.ext
    funext c
    change _ * lineRestrict inf_le_left (a * b) =
      lineRestrict inf_le_left a * (_ * lineRestrict inf_le_left b)
    rw [map_mul]
    ring

@[simp] theorem transitionLineFrameEquiv_one (V : X.Opens) (i : I)
    (hi : V ≤ U.opens i) :
    transitionLineFrameEquiv D V i hi 1 = transitionLineFrame D V i hi := rfl

theorem transitionLineFrameEquiv_apply (V : X.Opens) (i : I)
    (hi : V ≤ U.opens i) (a : X.presheaf.obj (op V)) :
    transitionLineFrameEquiv D V i hi a = a • transitionLineFrame D V i hi := by
  simpa only [smul_eq_mul, mul_one, transitionLineFrameEquiv_one] using
    (transitionLineFrameEquiv D V i hi).map_smul a (1 : X.presheaf.obj (op V))

/-- Naturality of the frame trivializations. -/
theorem transitionLineFrameMap_restrict {V W : X.Opens} (h : V ≤ W)
    (i : I) (hi : W ≤ U.opens i) (a : X.presheaf.obj (op W)) :
    (transitionLineSheaf D).val.map (homOfLE h).op
        (transitionLineFrameMap D W i hi a) =
      transitionLineFrameMap D V i (h.trans hi) (lineRestrict h a) := by
  apply Subtype.ext
  funext c
  change lineRestrict (inf_le_inf h le_rfl)
      ((D.unit (W ⊓ U.opens c) c i inf_le_right (inf_le_left.trans hi) :
        X.presheaf.obj (op (W ⊓ U.opens c))) * lineRestrict inf_le_left a) =
    (D.unit (V ⊓ U.opens c) c i inf_le_right (inf_le_left.trans (h.trans hi)) :
        X.presheaf.obj (op (V ⊓ U.opens c))) *
      lineRestrict inf_le_left (lineRestrict h a)
  simp only [map_mul, D.restrict_coe, lineRestrict_comp]

/-- The frames have exactly the specified transition, with no inverse error. -/
theorem transitionLineFrame_transition (V : X.Opens) (i k : I)
    (hi : V ≤ U.opens i) (hk : V ≤ U.opens k) :
    transitionLineFrame D V k hk =
      (D.unit V i k hi hk : X.presheaf.obj (op V)) •
        transitionLineFrame D V i hi := by
  apply Subtype.ext
  funext c
  change (D.unit (V ⊓ U.opens c) c k _ _ : X.presheaf.obj (op (V ⊓ U.opens c))) *
      lineRestrict inf_le_left 1 =
    lineRestrict inf_le_left (D.unit V i k hi hk : X.presheaf.obj (op V)) *
      ((D.unit (V ⊓ U.opens c) c i _ _ : X.presheaf.obj (op (V ⊓ U.opens c))) *
        lineRestrict inf_le_left 1)
  simp only [map_one, mul_one, D.restrict_coe]
  rw [mul_comm]
  exact congrArg Units.val (D.cocycle _ c i k _ _ _).symm

/-- The sectionwise frame equivalences assemble to a genuine trivialization
of the restricted module sheaf on chart `i`. -/
def transitionLineChartIso (i : I) :
    (transitionLineSheaf D).restrict (show X.Opens from U.opens i).ι ≅
      SheafOfModules.unit (show X.Opens from U.opens i).toScheme.ringCatSheaf := by
  let f := (show X.Opens from U.opens i).ι
  have hi (V : (show X.Opens from U.opens i).toScheme.Opens) : f ''ᵁ V ≤ U.opens i := by
    simpa [f] using f.image_le_opensRange V
  let e : (transitionLineSheaf D).restrict f ≅
      Scheme.Modules.restrict (SheafOfModules.unit X.ringCatSheaf) f := by
    refine (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk (fun V => ?_) ?_)
    · let E := transitionLineFrameEquiv D (f ''ᵁ V.unop) i (hi V.unop)
      let E' : ((transitionLineSheaf D).restrict f).val.obj V ≃ₗ[
          (show X.Opens from U.opens i).toScheme.presheaf.obj V]
          (Scheme.Modules.restrict (SheafOfModules.unit X.ringCatSheaf) f).val.obj V :=
        { toFun := E.symm
          invFun := E
          left_inv := E.apply_symm_apply
          right_inv := E.symm_apply_apply
          map_add' := E.symm.map_add
          map_smul' := fun r x => E.symm.map_smul ((f.appIso V.unop).inv r) x }
      exact E'.toModuleIso
    · intro V W h
      ext b
      change lineRestrict (le_inf le_rfl (hi W.unop))
          (lineRestrict (inf_le_inf (Scheme.Hom.image_mono f (leOfHom h.unop)) le_rfl)
            (b.1 i)) =
        lineRestrict (Scheme.Hom.image_mono f (leOfHom h.unop))
          (lineRestrict (le_inf le_rfl (hi V.unop)) (b.1 i))
      simp only [lineRestrict_comp]
  exact e ≪≫ Scheme.Modules.restrictUnitIso f

/-- A presentation connects transition data to an actual module sheaf. It has no
cohomological class, comparison map, or generator as a field. -/
class LineBundlePresentation (U : FinOpenCover (TopCat.of X) I) (L : X.Modules) where
  transitions : LineTransitionDatum U
  realize : L ≅ transitionLineSheaf transitions

end TransitionSheaves

section ProjectiveTransitions

variable (R : Type) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction

/-- Transport of sections along equality of the actual opens. -/
def lineRingTransport {X : Scheme} {V W : X.Opens} (h : V = W) :
    X.presheaf.obj (op V) →+* X.presheaf.obj (op W) :=
  (X.presheaf.map (eqToHom h.symm).op).hom

@[simp] theorem lineRingTransport_refl {X : Scheme} (V : X.Opens)
    (a : X.presheaf.obj (op V)) : lineRingTransport (rfl : V = V) a = a := by
  change X.presheaf.map (𝟙 (op V)) a = a
  rw [X.presheaf.map_id]
  rfl

theorem lineRingTransport_restrict {X : Scheme} {V W V' W' : X.Opens}
    (eV : V = V') (eW : W = W') (h : W ≤ V) (h' : W' ≤ V')
    (a : X.presheaf.obj (op V)) :
    lineRestrict h' (lineRingTransport eV a) =
      lineRingTransport eW (lineRestrict h a) := by
  subst V'; subst W'
  simp

/-- Actual affine-coordinate ring map to sections on a projective intersection. -/
def projectiveIntersectionRingMap (J : StandardIntersectionIndex n) :
    StandardIntersectionRing R n J.val →+*
      (space R n).presheaf.obj (op (projectiveIntersection R n J)) :=
  (lineRingTransport (projectiveAffineInclusion_range R n J)).comp
    ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n J)).hom.hom.comp
      (Scheme.ΓSpecIso (.of (StandardIntersectionRing R n J.val))).inv.hom)

private theorem lineChartRingIsoInv {X Y : Scheme} (i : Y ⟶ X) [IsOpenImmersion i] :
    (IsOpenImmersion.ΓIsoTop i).inv =
      i.appLE i.opensRange ⊤ (by rw [i.preimage_opensRange]) := by
  simp only [IsOpenImmersion.ΓIsoTop, Iso.trans_inv, Functor.mapIso_inv,
    Iso.op_inv, eqToIso.inv, eqToHom_op, Iso.symm_inv, Scheme.Hom.appIso_hom',
    Scheme.Hom.map_appLE]

private theorem lineChartRingIsoNatural {X Y Z : Scheme}
    (i : Y ⟶ X) [IsOpenImmersion i] (j : Z ⟶ X) [IsOpenImmersion j]
    (k : Z ⟶ Y) (h : k ≫ i = j) (a : Y.presheaf.obj (op ⊤)) :
    lineRestrict (omegaChartRange_le i j k h) ((IsOpenImmersion.ΓIsoTop i).hom a) =
      (IsOpenImmersion.ΓIsoTop j).hom (k.appTop a) := by
  have hs : X.presheaf.map (homOfLE (omegaChartRange_le i j k h)).op ≫
      (IsOpenImmersion.ΓIsoTop j).inv = (IsOpenImmersion.ΓIsoTop i).inv ≫ k.appTop := by
    rw [lineChartRingIsoInv, lineChartRingIsoInv, Scheme.Hom.map_appLE]
    change j.appLE i.opensRange ⊤ _ = i.appLE i.opensRange ⊤ _ ≫ k.app ⊤
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    subst j
    rfl
  apply (ConcreteCategory.bijective_of_isIso (IsOpenImmersion.ΓIsoTop j).inv).injective
  change (IsOpenImmersion.ΓIsoTop j).inv _ = (IsOpenImmersion.ΓIsoTop j).inv _
  refine (ConcreteCategory.congr_hom hs ((IsOpenImmersion.ΓIsoTop i).hom a)).trans ?_
  change k.appTop ((IsOpenImmersion.ΓIsoTop i).inv ((IsOpenImmersion.ΓIsoTop i).hom a)) = _
  rw [show (IsOpenImmersion.ΓIsoTop i).inv ((IsOpenImmersion.ΓIsoTop i).hom a) = a from
    ConcreteCategory.congr_hom (IsOpenImmersion.ΓIsoTop i).hom_inv_id a]
  exact (ConcreteCategory.congr_hom (IsOpenImmersion.ΓIsoTop j).hom_inv_id _).symm

theorem projectiveIntersectionRingMap_restrict {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) (a : StandardIntersectionRing R n I.val) :
    lineRestrict (projectiveIntersection_antitone R n h)
      (projectiveIntersectionRingMap R n I a) =
    projectiveIntersectionRingMap R n J (standardIntersectionMap R n h a) := by
  unfold projectiveIntersectionRingMap
  dsimp only [RingHom.comp_apply]
  rw [lineRingTransport_restrict _ _
    (omegaChartRange_le (projectiveAffineInclusion R n I)
      (projectiveAffineInclusion R n J) _ (projectiveAffineInclusion_restrict R n h))]
  rw [lineChartRingIsoNatural _ _ _ (projectiveAffineInclusion_restrict R n h)]
  congr 2
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (standardIntersectionMap R n h).toRingHom)).symm a
  exact projectiveAffineInclusion_range R n J

/-- `X_k/X_i` as an actual unit of the projective structure sheaf. -/
def projectiveIntersectionRatioUnit (J : StandardIntersectionIndex n)
    (i k : Fin (n + 1)) (hi : i ∈ J.val) (hk : k ∈ J.val) :
    ((space R n).presheaf.obj (op (projectiveIntersection R n J)))ˣ :=
  Units.map (projectiveIntersectionRingMap R n J).toMonoidHom
    (standardIntersectionCoordinateUnit R n J i k hi hk)

theorem projectiveIntersectionRatioUnit_cocycle (J : StandardIntersectionIndex n)
    (i k l : Fin (n + 1)) (hi : i ∈ J.val) (hk : k ∈ J.val) (hl : l ∈ J.val) :
    projectiveIntersectionRatioUnit R n J i k hi hk *
      projectiveIntersectionRatioUnit R n J k l hk hl =
    projectiveIntersectionRatioUnit R n J i l hi hl := by
  unfold projectiveIntersectionRatioUnit
  rw [← map_mul, standardIntersectionCoordinateUnit_cocycle]

theorem projectiveIntersectionRatioUnit_restrict {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) (i k : Fin (n + 1)) (hi : i ∈ I.val) (hk : k ∈ I.val) :
    Units.map (lineRestrict (projectiveIntersection_antitone R n h)).toMonoidHom
      (projectiveIntersectionRatioUnit R n I i k hi hk) =
    projectiveIntersectionRatioUnit R n J i k (h hi) (h hk) := by
  apply Units.ext
  change lineRestrict _ (projectiveIntersectionRingMap R n I
      (intersectionRatio R n I.val i hi k)) =
    projectiveIntersectionRingMap R n J (intersectionRatio R n J.val i (h hi) k)
  rw [projectiveIntersectionRingMap_restrict, standardIntersectionMap_ratio]

def projectivePairIndex (i k : Fin (n + 1)) : StandardIntersectionIndex n :=
  ⟨{i,k}, by simp⟩

@[simp] theorem projectivePairIntersection (i k : Fin (n + 1)) :
    projectiveIntersection R n (projectivePairIndex n i k) =
      projectiveCover R n i ⊓ projectiveCover R n k := by
  apply le_antisymm
  · exact le_inf
      (projectiveIntersection_le_chart R n (projectivePairIndex n i k) i
        (by simp [projectivePairIndex]))
      (projectiveIntersection_le_chart R n (projectivePairIndex n i k) k
        (by simp [projectivePairIndex]))
  · refine le_iInf fun l => le_iInf fun hl => ?_
    simp only [projectivePairIndex, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact inf_le_left
    · exact inf_le_right

/-- The frame transition on every actual subopen of a pair of charts. -/
def projectiveRatioUnit (V : (space R n).Opens) (i k : Fin (n + 1))
    (hi : V ≤ projectiveCover R n i) (hk : V ≤ projectiveCover R n k) :
    ((space R n).presheaf.obj (op V))ˣ :=
  Units.map (lineRestrict (by rw [projectivePairIntersection]; exact le_inf hi hk)).toMonoidHom
    (projectiveIntersectionRatioUnit R n (projectivePairIndex n i k) i k
      (by simp [projectivePairIndex]) (by simp [projectivePairIndex]))

/-- Restriction from any finite intersection gives the same ratio unit. -/
theorem projectiveRatioUnit_from_intersection (J : StandardIntersectionIndex n)
    (V : (space R n).Opens) (hV : V ≤ projectiveIntersection R n J)
    (i k : Fin (n + 1)) (hi : i ∈ J.val) (hk : k ∈ J.val) :
    projectiveRatioUnit R n V i k
      (hV.trans (projectiveIntersection_le_chart R n J i hi))
      (hV.trans (projectiveIntersection_le_chart R n J k hk)) =
    Units.map (lineRestrict hV).toMonoidHom
      (projectiveIntersectionRatioUnit R n J i k hi hk) := by
  let hpair : (projectivePairIndex n i k).val ⊆ J.val := by
    intro l hl
    simp only [projectivePairIndex, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> assumption
  have hu := projectiveIntersectionRatioUnit_restrict R n hpair i k
    (by simp [projectivePairIndex]) (by simp [projectivePairIndex])
  apply Units.ext
  have h := congrArg
    (fun u : ((space R n).presheaf.obj (op (projectiveIntersection R n J)))ˣ =>
      lineRestrict hV (u : (space R n).presheaf.obj
        (op (projectiveIntersection R n J)))) hu
  change lineRestrict hV
      (lineRestrict (projectiveIntersection_antitone R n hpair)
        (projectiveIntersectionRatioUnit R n (projectivePairIndex n i k) i k
          (by simp [projectivePairIndex]) (by simp [projectivePairIndex]) :
          (space R n).presheaf.obj (op (projectiveIntersection R n
            (projectivePairIndex n i k))))) =
    lineRestrict hV (projectiveIntersectionRatioUnit R n J i k hi hk :
      (space R n).presheaf.obj (op (projectiveIntersection R n J))) at h
  change lineRestrict _
      (projectiveIntersectionRatioUnit R n (projectivePairIndex n i k) i k
        (by simp [projectivePairIndex]) (by simp [projectivePairIndex]) :
        (space R n).presheaf.obj (op (projectiveIntersection R n
          (projectivePairIndex n i k)))) =
    lineRestrict hV (projectiveIntersectionRatioUnit R n J i k hi hk :
      (space R n).presheaf.obj (op (projectiveIntersection R n J)))
  exact (lineRestrict_comp hV (projectiveIntersection_antitone R n hpair) _).symm.trans h

/-- Actual projective coordinate transitions, on all relevant subopens. -/
def projectiveO1Transitions : LineTransitionDatum (projectiveOrderedCover R n) where
  unit := projectiveRatioUnit R n
  restrict := by
    intro V W h i k hi hk
    apply Units.ext
    change lineRestrict h (lineRestrict _
        (projectiveIntersectionRatioUnit R n (projectivePairIndex n i k) i k
          (by simp [projectivePairIndex]) (by simp [projectivePairIndex]) :
          (space R n).presheaf.obj (op (projectiveIntersection R n
            (projectivePairIndex n i k))))) =
      lineRestrict _
        (projectiveIntersectionRatioUnit R n (projectivePairIndex n i k) i k
          (by simp [projectivePairIndex]) (by simp [projectivePairIndex]) :
          (space R n).presheaf.obj (op (projectiveIntersection R n
            (projectivePairIndex n i k))))
    exact lineRestrict_comp h _ _
  cocycle := by
    intro V i k l hi hk hl
    let J : StandardIntersectionIndex n := ⟨{i,k,l}, by simp⟩
    have hV : V ≤ projectiveIntersection R n J := by
      refine le_iInf fun t => le_iInf fun ht => ?_
      simp only [J, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact hi
      · exact hk
      · exact hl
    rw [projectiveRatioUnit_from_intersection R n J V hV i k (by simp [J]) (by simp [J]),
      projectiveRatioUnit_from_intersection R n J V hV k l (by simp [J]) (by simp [J]),
      projectiveRatioUnit_from_intersection R n J V hV i l (by simp [J]) (by simp [J])]
    rw [← map_mul, projectiveIntersectionRatioUnit_cocycle]

/-- The actual `O(1)` on `Hypersurface.space R n`. A section is a compatible
family of coefficients relative to the frames `X_i`; no class is stored. -/
def projectiveO1 : (space R n).Modules :=
  transitionLineSheaf (projectiveO1Transitions R n)

instance projectiveO1_presentation :
    LineBundlePresentation (projectiveOrderedCover R n) (projectiveO1 R n) where
  transitions := projectiveO1Transitions R n
  realize := Iso.refl _

/-- The literal frame `X_i`, expressed in every chart using `X_i/X_c`. -/
def projectiveO1Frame (V : (space R n).Opens) (i : Fin (n + 1))
    (hi : V ≤ projectiveCover R n i) : (projectiveO1 R n).val.obj (op V) :=
  transitionLineFrame (projectiveO1Transitions R n) V i hi

def projectiveO1FrameEquiv (V : (space R n).Opens) (i : Fin (n + 1))
    (hi : V ≤ projectiveCover R n i) :
    (space R n).presheaf.obj (op V) ≃ₗ[(space R n).presheaf.obj (op V)]
      (projectiveO1 R n).val.obj (op V) :=
  transitionLineFrameEquiv (projectiveO1Transitions R n) V i hi

/-- A sheaf isomorphism `O(1)|U_i ≅ O_{U_i}` supplied by the actual frame. -/
def projectiveO1ChartIso (i : Fin (n + 1)) :
    (projectiveO1 R n).restrict (projectiveCover R n i).ι ≅
      SheafOfModules.unit (projectiveCover R n i).toScheme.ringCatSheaf :=
  transitionLineChartIso (projectiveO1Transitions R n) i

@[simp] theorem projectiveO1FrameEquiv_one (V : (space R n).Opens) (i : Fin (n + 1))
    (hi : V ≤ projectiveCover R n i) :
    projectiveO1FrameEquiv R n V i hi 1 = projectiveO1Frame R n V i hi := rfl

theorem projectiveO1FrameEquiv_apply (V : (space R n).Opens) (i : Fin (n + 1))
    (hi : V ≤ projectiveCover R n i) (a : (space R n).presheaf.obj (op V)) :
    projectiveO1FrameEquiv R n V i hi a = a • projectiveO1Frame R n V i hi :=
  transitionLineFrameEquiv_apply (projectiveO1Transitions R n) V i hi a

theorem projectiveO1Frame_transition (V : (space R n).Opens) (i k : Fin (n + 1))
    (hi : V ≤ projectiveCover R n i) (hk : V ≤ projectiveCover R n k) :
    projectiveO1Frame R n V k hk =
      (projectiveRatioUnit R n V i k hi hk : (space R n).presheaf.obj (op V)) •
        projectiveO1Frame R n V i hi :=
  transitionLineFrame_transition (projectiveO1Transitions R n) V i k hi hk

/-- On an actual standard intersection the frame equation is normalized by the
literal unit `standardIntersectionCoordinateUnit`, transported by the affine chart map. -/
theorem projectiveO1Frame_intersection_transition (J : StandardIntersectionIndex n)
    (i k : Fin (n + 1)) (hi : i ∈ J.val) (hk : k ∈ J.val) :
    projectiveO1Frame R n (projectiveIntersection R n J) k
        (projectiveIntersection_le_chart R n J k hk) =
      (projectiveIntersectionRatioUnit R n J i k hi hk :
          (space R n).presheaf.obj (op (projectiveIntersection R n J))) •
        projectiveO1Frame R n (projectiveIntersection R n J) i
          (projectiveIntersection_le_chart R n J i hi) := by
  have hu := projectiveRatioUnit_from_intersection R n J
    (projectiveIntersection R n J) le_rfl i k hi hk
  have huv := congrArg Units.val hu
  change (projectiveRatioUnit R n (projectiveIntersection R n J) i k
      (projectiveIntersection_le_chart R n J i hi)
      (projectiveIntersection_le_chart R n J k hk) :
        (space R n).presheaf.obj (op (projectiveIntersection R n J))) =
    lineRestrict (le_refl (projectiveIntersection R n J))
      (projectiveIntersectionRatioUnit R n J i k hi hk :
        (space R n).presheaf.obj (op (projectiveIntersection R n J))) at huv
  exact (projectiveO1Frame_transition R n (projectiveIntersection R n J) i k
    (projectiveIntersection_le_chart R n J i hi)
    (projectiveIntersection_le_chart R n J k hk)).trans
      (congrArg (fun c : (space R n).presheaf.obj
          (op (projectiveIntersection R n J)) =>
        c • projectiveO1Frame R n (projectiveIntersection R n J) i
          (projectiveIntersection_le_chart R n J i hi))
        (huv.trans (lineRestrict_refl _ _)))

theorem projectiveO1Frame_restrict {V W : (space R n).Opens} (h : V ≤ W)
    (i : Fin (n + 1)) (hi : W ≤ projectiveCover R n i) :
    (projectiveO1 R n).val.map (homOfLE h).op (projectiveO1Frame R n W i hi) =
      projectiveO1Frame R n V i (h.trans hi) := by
  change (transitionLineSheaf (projectiveO1Transitions R n)).val.map (homOfLE h).op
      (transitionLineFrameMap (projectiveO1Transitions R n) W i hi 1) =
    transitionLineFrameMap (projectiveO1Transitions R n) V i (h.trans hi) 1
  exact (transitionLineFrameMap_restrict (projectiveO1Transitions R n) h i hi 1).trans
    (congrArg (transitionLineFrameMap (projectiveO1Transitions R n) V i (h.trans hi))
      (map_one (lineRestrict h)))

end ProjectiveTransitions

section Dlog

variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R))

local instance lineSectionModule (M : X.Modules) (V : X.Opensᵒᵖ) :
    Module (X.presheaf.obj V) (M.val.obj V) := (M.val.obj V).isModule

/-- Logarithmic derivative, with values in the actual cotangent sheaf. -/
def lineCotangentDlog (V : X.Opens) (u : (X.presheaf.obj (op V))ˣ) :
    (cotangentSheaf pX).val.obj (op V) :=
  (↑(u⁻¹) : X.presheaf.obj (op V)) • (cotangentDerivation pX).d (u : X.presheaf.obj (op V))

@[simp] theorem lineCotangentDlog_one (V : X.Opens) :
    lineCotangentDlog pX V 1 = 0 := by
  simp [lineCotangentDlog, (cotangentDerivation pX).d_one]

theorem lineCotangentDlog_mul (V : X.Opens) (u v : (X.presheaf.obj (op V))ˣ) :
    lineCotangentDlog pX V (u*v) =
      lineCotangentDlog pX V u + lineCotangentDlog pX V v := by
  simp only [lineCotangentDlog, mul_inv_rev, Units.val_mul,
    (cotangentDerivation pX).d_mul, smul_add, smul_smul]
  rw [show ((↑v⁻¹ : X.presheaf.obj (op V)) * ↑u⁻¹) * ↑u = ↑v⁻¹ by
        rw [mul_assoc, Units.inv_mul, mul_one],
      show ((↑v⁻¹ : X.presheaf.obj (op V)) * ↑u⁻¹) * ↑v = ↑u⁻¹ by
        rw [mul_right_comm, Units.inv_mul, one_mul]]
  exact add_comm _ _

theorem lineCotangentDlog_restrict {V W : X.Opens} (h : V ≤ W)
    (u : (X.presheaf.obj (op W))ˣ) :
    (cotangentSheaf pX).val.map (homOfLE h).op (lineCotangentDlog pX W u) =
      lineCotangentDlog pX V (Units.map (lineRestrict h).toMonoidHom u) := by
  unfold lineCotangentDlog
  erw [((cotangentSheaf pX).val.map (homOfLE h).op).hom.map_smul]
  congr 1
  exact ((cotangentDerivation pX).d_map (homOfLE h).op (u : X.presheaf.obj (op W))).symm

theorem lineCotangentDerivation_inverse (V : X.Opens)
    (u : (X.presheaf.obj (op V))ˣ) :
    (cotangentDerivation pX).d (↑u⁻¹ : X.presheaf.obj (op V)) =
      -((↑u⁻¹ : X.presheaf.obj (op V)) * ↑u⁻¹) •
        (cotangentDerivation pX).d (u : X.presheaf.obj (op V)) := by
  have h : (u : X.presheaf.obj (op V)) • (cotangentDerivation pX).d ↑u⁻¹ +
      (↑u⁻¹ : X.presheaf.obj (op V)) •
      (cotangentDerivation pX).d (u : X.presheaf.obj (op V)) = 0 := by
    rw [← (cotangentDerivation pX).d_mul, Units.mul_inv]
    exact (cotangentDerivation pX).d_one _
  have h' := congrArg (fun x => (↑u⁻¹ : X.presheaf.obj (op V)) • x) h
  simp only [smul_add, smul_smul, Units.inv_mul, one_smul, smul_zero] at h'
  rw [neg_smul]
  exact eq_neg_iff_add_eq_zero.mpr h'

/-- The singleton exterior expression of the universal degree-one derivation. -/
theorem lineOmegaDerivation_section (V : X.Opens) (a : X.presheaf.obj (op V)) :
    (omegaDerivation pX).d a =
      sheafExteriorSection (cotangentSheaf pX) 1 (op V)
        (fun _ => (cotangentDerivation pX).d a) := by
  exact omegaDerivation_eq_wedge pX (op V) a

/-- Actual de Rham one-form associated to a transition unit. -/
def lineDlog (V : X.Opens) (u : (X.presheaf.obj (op V))ˣ) :
    SecR pX (omega pX 1) V :=
  (↑u⁻¹ : X.presheaf.obj (op V)) • (omegaDerivation pX).d (u : X.presheaf.obj (op V))

theorem lineDlog_eq_section (V : X.Opens) (u : (X.presheaf.obj (op V))ˣ) :
    lineDlog pX V u =
      sheafExteriorSection (cotangentSheaf pX) 1 (op V)
        (fun _ => lineCotangentDlog pX V u) := by
  have key : ∀ x : (cotangentSheaf pX).val.obj (op V),
      (sheafExteriorOneIso (cotangentSheaf pX)).inv.val.app (op V) x =
        sheafExteriorSection (cotangentSheaf pX) 1 (op V) (fun _ => x) := by
    intro x
    have h := sheafExteriorOneIso_section (cotangentSheaf pX) (op V) (fun _ => x)
    have h2 := congrArg ((sheafExteriorOneIso (cotangentSheaf pX)).inv.val.app (op V)) h
    rw [← h2]
    change ((sheafExteriorOneIso (cotangentSheaf pX)).hom ≫
      (sheafExteriorOneIso (cotangentSheaf pX)).inv).val.app (op V) _ = _
    rw [Iso.hom_inv_id]
    rfl
  rw [← key]
  unfold lineDlog lineCotangentDlog
  rw [omegaDerivation_eq_wedge, ← key]
  exact (((sheafExteriorOneIso (cotangentSheaf pX)).inv.val.app (op V)).hom.map_smul _ _).symm

@[simp] theorem lineDlog_one (V : X.Opens) : lineDlog pX V 1 = 0 := by
  simp [lineDlog, (omegaDerivation pX).d_one]

theorem lineDlog_mul (V : X.Opens) (u v : (X.presheaf.obj (op V))ˣ) :
    lineDlog pX V (u*v) = lineDlog pX V u + lineDlog pX V v := by
  simp only [lineDlog, mul_inv_rev, Units.val_mul,
    (omegaDerivation pX).d_mul, smul_add, smul_smul]
  rw [show ((↑v⁻¹ : X.presheaf.obj (op V)) * ↑u⁻¹) * ↑u = ↑v⁻¹ by
        rw [mul_assoc, Units.inv_mul, mul_one],
      show ((↑v⁻¹ : X.presheaf.obj (op V)) * ↑u⁻¹) * ↑v = ↑u⁻¹ by
        rw [mul_right_comm, Units.inv_mul, one_mul]]
  exact add_comm _ _

theorem lineDlog_restrict {V W : X.Opens} (h : V ≤ W)
    (u : (X.presheaf.obj (op W))ˣ) :
    (((baseLinear pX).obj (omega pX 1)).obj.map (homOfLE h).op) (lineDlog pX W u) =
      lineDlog pX V (Units.map (lineRestrict h).toMonoidHom u) := by
  unfold lineDlog
  erw [((omega pX 1).val.map (homOfLE h).op).hom.map_smul]
  congr 1
  exact (omegaDerivation_restrict pX (homOfLE h).op (u : X.presheaf.obj (op W))).symm

/-- Closedness uses alternation; no division by 2 is involved. -/
theorem lineDlog_closed (V : X.Opens) (u : (X.presheaf.obj (op V))ˣ) :
    ((omegaDifferential pX 1).hom.app (op V)) (lineDlog pX V u) = 0 := by
  rw [lineDlog, lineOmegaDerivation_section]
  rw [omegaDifferential_generator]
  let E := ((sheafExteriorAlternatingEquiv (cotangentSheaf pX)
    (sheafExterior (cotangentSheaf pX) 2) 2 (𝟙 _)).1 (op V))
  let d := (cotangentDerivation pX).d (u : X.presheaf.obj (op V))
  have hv : (fun k : Fin 2 => (cotangentDerivation pX).d
      ((Fin.cons (↑u⁻¹ : X.presheaf.obj (op V))
        (fun _ : Fin 1 => (u : X.presheaf.obj (op V))) :
          Fin 2 → X.presheaf.obj (op V)) k)) =
      Function.update (fun _ : Fin 2 => d) 0
        (-((↑u⁻¹ : X.presheaf.obj (op V))*↑u⁻¹) • d) := by
    funext k
    fin_cases k
    · simpa [d] using lineCotangentDerivation_inverse pX V u
    · simp [d]
  change E _ = 0
  rw [hv, E.map_update_smul]
  have hz : E (Function.update (fun _ : Fin 2 => d) 0 d) = 0 :=
    E.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by decide)
  rw [hz, smul_zero]

end Dlog

section FirstChernClass

variable {R : Type} [CommRing R] {X : Scheme}
variable {I : Type} [Fintype I] [LinearOrder I]
variable (pX : X ⟶ Spec (CommRingCat.of R))
variable (U : FinOpenCover (TopCat.of X) I) (D : LineTransitionDatum U)

/-- The dlog of the actual transition from the first to the second ordered chart. -/
def lineDlogCochain : doubleTerm U (deRham pX) 1 1 := fun J =>
  let e := J.val.val.orderIsoOfFin J.property
  lineDlog pX (inter U J)
    (D.unit (inter U J) (e 0).val (e 1).val
      (Finset.inf_le (e 0).property) (Finset.inf_le (e 1).property))

private theorem lineCechFaceOrder (a : Nat) (J : FiniteOrderedCech.Index I (a + 1))
    (k : Fin (a + 2)) :
    ((J.face (J.val.val.orderIsoOfFin J.property k)).val.val.orderEmbOfFin
      (J.face (J.val.val.orderIsoOfFin J.property k)).property : Fin (a+1) → I) =
    fun l => J.val.val.orderEmbOfFin J.property (k.succAbove l) := by
  symm
  apply Finset.orderEmbOfFin_unique
  · intro l
    exact Finset.mem_erase.mpr
      ⟨fun h => Fin.succAbove_ne k l ((J.val.val.orderEmbOfFin J.property).injective h),
        Finset.orderEmbOfFin_mem _ _ _⟩
  · exact (J.val.val.orderEmbOfFin J.property).strictMono.comp (Fin.strictMono_succAbove k)

private theorem lineCechSignOrder (a : Nat) (J : FiniteOrderedCech.Index I a)
    (k : Fin (a + 1)) :
    FiniteOrderedCech.sign R J.val.val (J.val.val.orderEmbOfFin J.property k) =
      (-1 : R)^k.val := by
  classical
  unfold FiniteOrderedCech.sign
  congr 1
  have hf : J.val.val.filter (fun i => i < J.val.val.orderEmbOfFin J.property k) =
      (Finset.Iio k).image (J.val.val.orderEmbOfFin J.property) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro ⟨hi, hik⟩
      obtain ⟨l, hl⟩ := (J.val.val.orderIsoOfFin J.property).surjective ⟨i,hi⟩
      have hl' : J.val.val.orderEmbOfFin J.property l = i := congrArg Subtype.val hl
      exact ⟨l, (J.val.val.orderEmbOfFin J.property).lt_iff_lt.mp
        (by rw [hl']; exact hik), hl'⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, (J.val.val.orderEmbOfFin J.property).strictMono hl⟩
  rw [hf, Finset.card_image_of_injective _ (J.val.val.orderEmbOfFin J.property).injective,
    Fin.card_Iio]

private theorem lineDlogCochain_face (J : FiniteOrderedCech.Index I 2) (k : Fin 3) :
    OrderedSections.restrict U ((baseLinear pX).obj (omega pX 1))
      (J.face_subset (J.val.val.orderIsoOfFin J.property k))
      (lineDlogCochain pX U D (J.face (J.val.val.orderIsoOfFin J.property k))) =
    lineDlog pX (inter U J)
      (D.unit (inter U J)
        (J.val.val.orderEmbOfFin J.property (k.succAbove 0))
        (J.val.val.orderEmbOfFin J.property (k.succAbove 1))
        (Finset.inf_le (Finset.orderEmbOfFin_mem _ _ _))
        (Finset.inf_le (Finset.orderEmbOfFin_mem _ _ _))) := by
  let F : FiniteOrderedCech.Index I 1 :=
    J.face (J.val.val.orderIsoOfFin J.property k)
  let v : Fin 2 → I := F.val.val.orderEmbOfFin F.property
  have hv (l : Fin 2) : inter U F ≤ U.opens (v l) :=
    Finset.inf_le (Finset.orderEmbOfFin_mem _ _ _)
  let h : inter U J ≤ inter U F :=
    OrderedSections.inter_le U (J.face_subset (J.val.val.orderIsoOfFin J.property k))
  change (((baseLinear pX).obj (omega pX 1)).obj.map (homOfLE h).op)
      (lineDlog pX (inter U F) (D.unit (inter U F) (v 0) (v 1) (hv 0) (hv 1))) = _
  refine (lineDlog_restrict pX h
    (D.unit (inter U F) (v 0) (v 1) (hv 0) (hv 1))).trans ?_
  refine (congrArg (lineDlog pX (inter U J))
    (D.restrict h (v 0) (v 1) (hv 0) (hv 1))).trans ?_
  have he : v = fun l => J.val.val.orderEmbOfFin J.property (k.succAbove l) :=
    lineCechFaceOrder 1 J k
  congr 2 <;> exact congrFun he _

/-- The multiplicative cocycle gives the alternating Cech cocycle. -/
theorem lineDlogCochain_cocycle :
    OrderedSections.delta U ((baseLinear pX).obj (omega pX 1)) 1
      (lineDlogCochain pX U D) = 0 := by
  classical
  funext J
  change (∑ i : J.val.val, FiniteOrderedCech.sign R J.val.val i.val •
    OrderedSections.restrict U ((baseLinear pX).obj (omega pX 1)) (J.face_subset i)
      (lineDlogCochain pX U D (J.face i))) = 0
  rw [← (J.val.val.orderIsoOfFin J.property).toEquiv.sum_comp]
  let v := J.val.val.orderEmbOfFin J.property
  have hv (k : Fin 3) : inter U J ≤ U.opens (v k) :=
    Finset.inf_le (Finset.orderEmbOfFin_mem _ _ _)
  have hc := congrArg (lineDlog pX (inter U J))
    (D.cocycle (inter U J) (v 0) (v 1) (v 2) (hv 0) (hv 1) (hv 2))
  rw [lineDlog_mul] at hc
  calc
    _ = ∑ k : Fin 3, (-1 : R) ^ k.val •
        lineDlog pX (inter U J)
          (D.unit (inter U J) (v (k.succAbove 0)) (v (k.succAbove 1))
            (hv (k.succAbove 0)) (hv (k.succAbove 1))) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact congrArg₂ (fun (r : R) (z : SecR pX (omega pX 1) (inter U J)) => r • z)
        (lineCechSignOrder 2 J k) (lineDlogCochain_face pX U D J k)
    _ = 0 := by
      have e00 : (0 : Fin 3).succAbove 0 = 1 := rfl
      have e01 : (0 : Fin 3).succAbove 1 = 2 := rfl
      have e10 : (1 : Fin 3).succAbove 0 = 0 := rfl
      have e11 : (1 : Fin 3).succAbove 1 = 2 := rfl
      have e20 : (2 : Fin 3).succAbove 0 = 0 := rfl
      have e21 : (2 : Fin 3).succAbove 1 = 1 := rfl
      rw [Fin.sum_univ_three]
      simp only [e00, e01, e10, e11, e20, e21, Fin.val_zero, Fin.val_one, Fin.val_two,
        pow_zero, pow_one, neg_one_sq, one_smul, neg_smul]
      rw [← hc]
      abel

/-- Every component of the dlog cocycle is closed for the relative differential. -/
theorem lineDlogCochain_closed :
    OrderedSections.map U ((deRham pX).d 1 2) 1 (lineDlogCochain pX U D) = 0 := by
  funext J
  change ((omegaDifferential pX 1).hom.app (op (inter U J))) _ = 0
  exact lineDlog_closed pX _ _

/-- Closedness in the actual signed total Cech complex. -/
theorem lineDlogCochain_total_closed :
    (cech U (deRham pX)).d 2 3
      (cechInject U (deRham pX) 1 1 2 rfl (lineDlogCochain pX U D)) = 0 := by
  have hδ : cechCechPart U (deRham pX) 1 1 2 rfl
      (lineDlogCochain pX U D) = 0 := by
    change cechInject U (deRham pX) 2 1 3 rfl
      (OrderedSections.delta U ((baseLinear pX).obj (omega pX 1)) 1
        (lineDlogCochain pX U D)) = 0
    exact (congrArg (cechInject U (deRham pX) 2 1 3 rfl)
      (lineDlogCochain_cocycle pX U D)).trans (map_zero _)
  have hd : cechKPart U (deRham pX) 1 1 2 rfl
      (lineDlogCochain pX U D) = 0 := by
    change cechInject U (deRham pX) 1 2 3 rfl
      (OrderedSections.map U ((deRham pX).d 1 2) 1
        (lineDlogCochain pX U D)) = 0
    exact (congrArg (cechInject U (deRham pX) 1 2 3 rfl)
      (lineDlogCochain_closed pX U D)).trans (map_zero _)
  have hsum : cechCechPart U (deRham pX) 1 1 2 rfl (lineDlogCochain pX U D) +
      (-1 : Int) ^ 1 • cechKPart U (deRham pX) 1 1 2 rfl
        (lineDlogCochain pX U D) = 0 := by
    rw [hδ, hd, smul_zero, add_zero]
  have h := congrArg
    (fun f : ModuleCat.of R (doubleTerm U (deRham pX) 1 1) ⟶
        (cech U (deRham pX)).X 3 => f.hom (lineDlogCochain pX U D))
    (cechInject_d U (deRham pX) 1 1 2 rfl)
  simp only [ModuleCat.hom_add, ModuleCat.hom_zsmul, ModuleCat.hom_comp,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply] at h
  exact h.trans hsum

variable {pX U}

/-- The first de Rham Chern class is the comparison image of the dlog of the
transitions of the input line sheaf. -/
def c1DR (L : X.Modules) [P : LineBundlePresentation U L]
    (hK : AcyclicOn U (deRham pX)) : HdR pX 2 :=
  (cechComparison U (deRham pX) hK 2).hom
    (cochainClass (cech U (deRham pX)) 2
      ⟨cechInject U (deRham pX) 1 1 2 rfl
          (lineDlogCochain pX U P.transitions),
        lineDlogCochain_total_closed pX U P.transitions⟩)

/-- Definitional normalization of the constructed Chern class. -/
theorem c1DR_eq_dlogClass (L : X.Modules) [P : LineBundlePresentation U L]
    (hK : AcyclicOn U (deRham pX)) :
    c1DR (pX := pX) (U := U) L hK =
      (cechComparison U (deRham pX) hK 2).hom
        (cochainClass (cech U (deRham pX)) 2
          ⟨cechInject U (deRham pX) 1 1 2 rfl (lineDlogCochain pX U P.transitions),
            lineDlogCochain_total_closed pX U P.transitions⟩) := rfl

end FirstChernClass

section ProjectiveFirstChernClass

variable (R : Type) [CommRing R] (n : Nat)

/-- The actual dlog cocycle of `O(1)`, before the comparison. -/
abbrev projectiveDlogCochain :=
  lineDlogCochain (toBase R n) (projectiveOrderedCover R n) (projectiveO1Transitions R n)

/-- The hyperplane class is obtained from the constructed actual `O(1)`. -/
def projectiveHyperplane : HdR (toBase R n) 2 :=
  c1DR (pX := toBase R n) (U := projectiveOrderedCover R n) (projectiveO1 R n)
    (projectiveDeRham_acyclic R n)

@[simp] theorem projectiveHyperplane_eq_c1DR :
    projectiveHyperplane R n =
      c1DR (pX := toBase R n) (U := projectiveOrderedCover R n) (projectiveO1 R n)
        (projectiveDeRham_acyclic R n) := rfl

end ProjectiveFirstChernClass


section LogarithmicWedgeProducts

variable {R : Type} [CommRing R]
variable {X : Scheme} {I : Type} [Fintype I] [LinearOrder I]

local instance lineWedgeSectionModule (M : X.Modules) (V : X.Opensᵒᵖ) :
    Module (X.presheaf.obj V) (M.val.obj V) := (M.val.obj V).isModule

/-- Subtracting an entry already present in an alternating tuple does not change its value. -/
theorem alternating_sub_repeated {A M N ι : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [DecidableEq ι] (F : M [⋀^ι]→ₗ[A] N) (v : ι → M) (p : ι)
    (S : Finset ι) (hp : p ∉ S) :
    F (fun k => if k ∈ S then v k - v p else v k) = F v := by
  revert hp
  induction S using Finset.induction_on with
  | empty => intro hp; simp
  | @insert k S hk ih =>
      intro hp
      have hkp : k ≠ p := by
        intro h
        subst k
        exact hp (Finset.mem_insert_self p S)
      have hpS : p ∉ S := fun h => hp (Finset.mem_insert_of_mem h)
      let w : ι → M := fun l => if l ∈ S then v l - v p else v l
      have he : (fun l => if l ∈ insert k S then v l - v p else v l) =
          Function.update w k (v k - v p) := by
        funext l
        by_cases h : l = k
        · subst l; simp [w]
        · simp [w, h]
      rw [he, F.map_update_sub]
      have hw : Function.update w k (v k) = w := by
        rw [← show w k = v k by simp [w, hk], Function.update_eq_self]
      have hz : F (Function.update w k (v p)) = 0 := by
        apply F.map_eq_zero_of_eq _ (i := k) (j := p)
        · simp [w, hpS, hkp.symm]
        · exact hkp
      rw [hw, hz, sub_zero]
      exact ih hpS

/-- The repeated entry can occur anywhere in the front block, in all characteristics. -/
theorem alternating_append_sub {A M N : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (a b : Nat) (F : M [⋀^Fin (a + b)]→ₗ[A] N)
    (v : Fin a → M) (w : Fin b → M) (p : Fin a) :
    F (Fin.append v (fun k => w k - v p)) = F (Fin.append v w) := by
  classical
  let S : Finset (Fin (a + b)) := Finset.univ.filter (fun k => a ≤ k.val)
  have hp : Fin.castAdd b p ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castAdd]
    omega
  have h := alternating_sub_repeated F (Fin.append v w) (Fin.castAdd b p) S hp
  have he : (fun k => if k ∈ S then Fin.append v w k -
      Fin.append v w (Fin.castAdd b p) else Fin.append v w k) =
        Fin.append v (fun k => w k - v p) := by
    funext k
    refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · simp [S, Fin.append_left, show ¬a ≤ l.val by omega]
    · simp [S, Fin.append_right]
  rw [he] at h
  exact h

/-- The ordered vertex of an actual finite intersection. -/
def lineIntersectionVertex {a : Nat} (J : FiniteOrderedCech.Index I a)
    (k : Fin (a + 1)) : I :=
  J.val.val.orderEmbOfFin J.property k

theorem lineIntersection_le_vertex (U : FinOpenCover (TopCat.of X) I)
    {a : Nat} (J : FiniteOrderedCech.Index I a) (k : Fin (a + 1)) :
    inter U J ≤ U.opens (lineIntersectionVertex J k) :=
  Finset.inf_le (Finset.orderEmbOfFin_mem J.val.val J.property k)

/-- The literal wedge of the dlogs of transition units from the first ordered vertex. -/
def lineLogarithmicWedge (pX : X ⟶ Spec (CommRingCat.of R))
    (U : FinOpenCover (TopCat.of X) I) (D : LineTransitionDatum U) (j : Nat) :
    doubleTerm U (deRham pX) j j := fun J =>
  sheafExteriorSection (cotangentSheaf pX) j (op (inter U J))
    (fun k => lineCotangentDlog pX (inter U J)
      (D.unit (inter U J) (lineIntersectionVertex J 0) (lineIntersectionVertex J k.succ)
        (lineIntersection_le_vertex U J 0) (lineIntersection_le_vertex U J k.succ)))

/-- Restrictions of the geometric wedge use the same actual transition units. -/
theorem lineLogarithmicWedge_restrict (pX : X ⟶ Spec (CommRingCat.of R))
    (U : FinOpenCover (TopCat.of X) I) (D : LineTransitionDatum U)
    {j : Nat} (J : FiniteOrderedCech.Index I j)
    (V : X.Opens) (h : V ≤ inter U J) :
    (((baseLinear pX).obj (omega pX j)).obj.map (homOfLE h).op)
        (lineLogarithmicWedge pX U D j J) =
      sheafExteriorSection (cotangentSheaf pX) j (op V)
        (fun k => lineCotangentDlog pX V
          (D.unit V (lineIntersectionVertex J 0) (lineIntersectionVertex J k.succ)
            (h.trans (lineIntersection_le_vertex U J 0))
            (h.trans (lineIntersection_le_vertex U J k.succ)))) := by
  change (sheafExterior (cotangentSheaf pX) j).val.map (homOfLE h).op
    (sheafExteriorSection _ j _ _) = _
  rw [sheafExteriorSection_restrict]
  congr 1
  funext k
  rw [lineCotangentDlog_restrict, D.restrict]

/-- On a triple intersection, the dlog from the middle vertex is a difference. -/
theorem lineCotangentDlog_transition_sub (pX : X ⟶ Spec (CommRingCat.of R))
    (U : FinOpenCover (TopCat.of X) I) (D : LineTransitionDatum U)
    (V : X.Opens) (i k l : I)
    (hi : V ≤ U.opens i) (hk : V ≤ U.opens k) (hl : V ≤ U.opens l) :
    lineCotangentDlog pX V (D.unit V k l hk hl) =
      lineCotangentDlog pX V (D.unit V i l hi hl) -
        lineCotangentDlog pX V (D.unit V i k hi hk) := by
  have h := congrArg (lineCotangentDlog pX V) (D.cocycle V i k l hi hk hl)
  rw [lineCotangentDlog_mul] at h
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)

/-- The unsigned Alexander--Whitney wedge, computed on the actual intersection. -/
theorem lineLogarithmicWedge_orderedPairing
    (pX : X ⟶ Spec (CommRingCat.of R))
    (U : FinOpenCover (TopCat.of X) I) (D : LineTransitionDatum U)
    (a b : Nat) (ha : 0 < a) :
    CechProducts.orderedPairing U ((deRhamSectionDGA pX).pairing a b) a b
      (lineLogarithmicWedge pX U D a) (lineLogarithmicWedge pX U D b) =
        lineLogarithmicWedge pX U D (a + b) := by
  funext J
  let V := inter U J
  let v (k : Fin (a + b + 1)) := lineIntersectionVertex J k
  let hv (k : Fin (a + b + 1)) := lineIntersection_le_vertex U J k
  let η (k : Fin (a + b)) :=
    lineCotangentDlog pX V (D.unit V (v 0) (v k.succ) (hv 0) (hv k.succ))
  let p : Fin a := ⟨a - 1, by omega⟩
  let left (k : Fin a) := η (Fin.castAdd b k)
  let right (k : Fin b) := η (Fin.natAdd a k)
  -- Use the instantiated restriction equalities directly: rewriting these
  -- through the base-linear sheaf abbreviations uses insufficient transparency.
  have hfront :
      (((baseLinear pX).obj (omega pX a)).obj.map
        (homOfLE (OrderedSections.inter_le U
          (CechProducts.subinterval_subset J 0 a (by omega)))).op)
          (lineLogarithmicWedge pX U D a (CechProducts.front a b J)) =
      sheafExteriorSection (cotangentSheaf pX) a (op V) left := by
    refine (lineLogarithmicWedge_restrict pX U D (CechProducts.front a b J) V
      (OrderedSections.inter_le U
        (CechProducts.subinterval_subset J 0 a (by omega)))).trans ?_
    congr 1
    funext k
    simp only [CechProducts.front, lineIntersectionVertex,
      CechProducts.subinterval_vertex, zero_add]
    rfl
  have hback :
      (((baseLinear pX).obj (omega pX b)).obj.map
        (homOfLE (OrderedSections.inter_le U
          (CechProducts.subinterval_subset J a b (le_refl _)))).op)
          (lineLogarithmicWedge pX U D b (CechProducts.back a b J)) =
      sheafExteriorSection (cotangentSheaf pX) b (op V)
        (fun k => right k - left p) := by
    refine (lineLogarithmicWedge_restrict pX U D (CechProducts.back a b J) V
      (OrderedSections.inter_le U
        (CechProducts.subinterval_subset J a b (le_refl _)))).trans ?_
    congr 1
    funext k
    simp only [CechProducts.back, lineIntersectionVertex, CechProducts.subinterval_vertex]
    have hp : (Fin.castAdd b p).succ = (⟨a, by omega⟩ : Fin (a + b + 1)) := by
      apply Fin.ext
      dsimp [p]
      omega
    change lineCotangentDlog pX V
        (D.unit V (v ⟨a + 0, by omega⟩) (v ⟨a + k.succ.val, by omega⟩) _ _) =
      lineCotangentDlog pX V (D.unit V (v 0) (v (Fin.natAdd a k).succ) _ _) -
        lineCotangentDlog pX V (D.unit V (v 0) (v (Fin.castAdd b p).succ) _ _)
    have hcongr : ∀ (i i' l l' : Fin (a + b + 1)), i = i' → l = l' →
        ∀ (h1 : V ≤ U.opens (v i)) (h2 : V ≤ U.opens (v l))
          (h3 : V ≤ U.opens (v i')) (h4 : V ≤ U.opens (v l')),
        lineCotangentDlog pX V (D.unit V (v i) (v l) h1 h2) =
          lineCotangentDlog pX V (D.unit V (v i') (v l') h3 h4) := by
      rintro i _ l _ rfl rfl _ _ _ _
      rfl
    refine (hcongr _ ⟨a, by omega⟩ _ (Fin.natAdd a k).succ
      (Fin.ext (by simp)) (Fin.ext (by simp [Nat.add_assoc])) _ _ (hv _) (hv _)).trans ?_
    refine (lineCotangentDlog_transition_sub pX U D V (v 0) (v ⟨a, by omega⟩)
      (v (Fin.natAdd a k).succ) (hv 0) (hv _) (hv _)).trans ?_
    exact congrArg₂ (· - ·) rfl (hcongr _ _ _ _ rfl hp.symm _ _ _ _)
  rw [CechProducts.orderedPairing_apply]
  refine (congrArg₂
    (fun x y => sheafExteriorWedgeBilinear (cotangentSheaf pX) a b (op V) x y)
    hfront hback).trans ?_
  change sheafExteriorWedgeBilinear (cotangentSheaf pX) a b (op V)
    (sheafExteriorSection (cotangentSheaf pX) a (op V) left)
    (sheafExteriorSection (cotangentSheaf pX) b (op V) (fun k => right k - left p)) = _
  rw [← sheafExteriorWedge_tmul, sheafExteriorWedge_section]
  have halt := alternating_append_sub a b
    ((sheafExteriorAlternatingEquiv (cotangentSheaf pX)
      (sheafExterior (cotangentSheaf pX) (a + b)) (a + b) (𝟙 _)).1 (op V))
    left right p
  change sheafExteriorSection (cotangentSheaf pX) (a + b) (op V)
    (Fin.append left (fun k => right k - left p)) = _
  rw [show sheafExteriorSection (cotangentSheaf pX) (a + b) (op V)
      (Fin.append left (fun k => right k - left p)) =
        sheafExteriorSection (cotangentSheaf pX) (a + b) (op V) (Fin.append left right)
      from halt]
  change sheafExteriorSection (cotangentSheaf pX) (a + b) (op V)
    (Fin.append left right) = sheafExteriorSection (cotangentSheaf pX) (a + b) (op V) η
  congr 1
  funext k
  exact Fin.addCases (fun l => Fin.append_left left right l)
    (fun l => Fin.append_right left right l) k

/-- The actual ordered Cech product carries the required Koszul sign. -/
theorem lineLogarithmicWedge_cup
    (pX : X ⟶ Spec (CommRingCat.of R))
    (U : FinOpenCover (TopCat.of X) I) (D : LineTransitionDatum U)
    (a b : Nat) (ha : 0 < a) :
    cechBidegreePairing U (deRhamSectionDGA pX).toSectionPairing a a b b
      (lineLogarithmicWedge pX U D a) (lineLogarithmicWedge pX U D b) =
        (-1 : R) ^ (a * b) • lineLogarithmicWedge pX U D (a + b) := by
  simpa only [cechBidegreePairing, LinearMap.smul_apply] using
    congrArg (fun z => (-1 : R) ^ (a * b) • z)
      (lineLogarithmicWedge_orderedPairing pX U D a b ha)

end LogarithmicWedgeProducts

end Projective.GeometricCohomology


open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Projective Projective.Hypersurface Projective.DifferentialForms
open scoped BigOperators TensorProduct

namespace Projective.GeometricCohomology

variable (R : Type) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

/-- Insert one actual intersection-form bidegree in a recursive ambient total. -/
def hyperplaneTotalInject (s t a q : Nat)
    (h : a + q = s + t) (ha : s ≤ a) :
    AmbientStandardCechForms R n a q →ₗ[R] AmbientStandardCechTotalForms R n s t :=
  (Nat.rec
    (motive := fun t => (s a q : Nat) → a + q = s + t → s ≤ a →
      AmbientStandardCechForms R n a q →ₗ[R] AmbientStandardCechTotalForms R n s t)
    (fun (s a q : Nat) (h : a + q = s + 0) (ha : s ≤ a) => by
      have h₁ : a = s := by omega
      have h₂ : q = 0 := by omega
      subst a q
      exact LinearMap.id)
    (fun t ih (s a q : Nat) (h : a + q = s + (t + 1)) (ha : s ≤ a) => by
      by_cases hs : a = s
      · subst a
        have hq : q = t + 1 := by omega
        subst q
        exact ambientStandardCechTotalHead R n s (t + 1)
      · exact LinearMap.prod 0 (ih (s + 1) a q (by omega) (by omega)))
    t) s a q h ha

@[simp] theorem hyperplaneTotalInject_head (s t : Nat)
    (x : AmbientStandardCechForms R n s t) :
    hyperplaneTotalInject R n s t s t rfl le_rfl x =
      ambientStandardCechTotalHead R n s t x := by
  cases t <;> simp [hyperplaneTotalInject, ambientStandardCechTotalHead]

theorem hyperplaneTotalInject_tail (s t a q : Nat)
    (h : a + q = s + (t + 1)) (ha : s ≤ a) (hs : s < a)
    (x : AmbientStandardCechForms R n a q) :
    hyperplaneTotalInject R n s (t + 1) a q h ha x =
      (0, hyperplaneTotalInject R n (s + 1) t a q (by omega) (by omega) x) := by
  simp [hyperplaneTotalInject, show a ≠ s by omega] <;> rfl

/-- A form closed in both directions remains closed after its actual total insertion. -/
theorem hyperplaneTotalInject_closed (s t a q : Nat)
    (h : a + q = s + t) (ha : s ≤ a)
    (x : AmbientStandardCechForms R n a q)
    (hδ : ambientStandardCechDelta R n a q x = 0)
    (hd : ambientStandardCechExteriorDerivative R n a q x = 0) :
    ambientStandardCechTotalDifferential R n s t
      (hyperplaneTotalInject R n s t a q h ha x) = 0 := by
  induction t generalizing s a q with
  | zero =>
      have h₁ : a = s := by omega
      have h₂ : q = 0 := by omega
      subst a q
      rw [hyperplaneTotalInject_head, ambientStandardCechTotalDifferential_head, hδ, hd]
      simp only [smul_zero, map_zero] <;> rfl
  | succ t ih =>
      by_cases hs : a = s
      · subst a
        have hq : q = t + 1 := by omega
        subst q
        rw [hyperplaneTotalInject_head, ambientStandardCechTotalDifferential_head, hδ, hd]
        simp only [smul_zero, map_zero] <;> rfl
      · have hsa : s < a := by omega
        rw [hyperplaneTotalInject_tail R n s t a q h ha hsa,
          ambientStandardCechTotalDifferential_succ]
        simp only [map_zero, smul_zero, zero_add]
        rw [ih (s + 1) a q (by omega) (by omega) x hδ hd]
        rfl

/-- Closedness of the literal positive raw wedge, including the one-chart case. -/
theorem hyperplaneRawRow_closed (q : Nat) :
    ambientStandardCechDelta R n (q + 1) (q + 1)
      (HyperplaneCech.logarithmicWedge R n q) = 0 := by
  cases n with
  | zero =>
      funext I
      have hc := Finset.card_le_card (Finset.subset_univ I.val.val)
      have hi := I.property
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      omega
  | succ n => exact HyperplaneCech.logarithmicWedge_closed R n q

/-- The ambient cycle is the unchanged logarithmic wedge in bidegree `(q+1,q+1)`. -/
def hyperplaneRawTotalCycle (q : Nat) :
    LinearMap.ker
      ((ambientStandardCechTotalComplex R n 0).d (2 * (q + 1))
        (2 * (q + 1) + 1)).hom :=
  ⟨hyperplaneTotalInject R n 0 (2 * (q + 1)) (q + 1) (q + 1)
      (by omega) (by omega) (HyperplaneCech.logarithmicWedge R n q), by
    rw [LinearMap.mem_ker, ambientStandardCechTotalComplex_d]
    exact hyperplaneTotalInject_closed R n 0 (2 * (q + 1)) (q + 1) (q + 1)
      (by omega) (by omega) _ (hyperplaneRawRow_closed R n q)
      (HyperplaneCech.logarithmicWedge_derivative R n q)⟩

def hyperplaneRawTotalClass (q : Nat) :
    (ambientStandardCechTotalComplex R n 0).homology (2 * (q + 1)) :=
  cochainClass (ambientStandardCechTotalComplex R n 0) (2 * (q + 1))
    (hyperplaneRawTotalCycle R n q)

/-- A public expression for the bidegreewise forward map.  This definition uses only
public data; it is definitionally equal to the forward map inside the comparison. -/
def hyperplaneTotalForward (a q m : Nat) (h : a + q = m) :
    AmbientStandardCechTotalForms R n a q →ₗ[R]
      (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m :=
  (Nat.rec
    (motive := fun q => (a m : Nat) → a + q = m →
      AmbientStandardCechTotalForms R n a q →ₗ[R]
        (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m)
    (fun (a m : Nat) (h : a + 0 = m) =>
      (cechInject (projectiveOrderedCover R n) (deRham (toBase R n)) a 0 m h).hom.comp
        (projectiveRowComponents R n 0 a).toLinearMap)
    (fun q ih (a m : Nat) (h : a + (q + 1) = m) =>
      ((cechInject (projectiveOrderedCover R n) (deRham (toBase R n))
        a (q + 1) m h).hom.comp (projectiveRowComponents R n (q + 1) a).toLinearMap).comp
          (LinearMap.fst R _ _) +
        (ih (a + 1) m (by omega)).comp (LinearMap.snd R _ _))
    q) a m h

theorem hyperplaneTotalForward_head (a q m : Nat) (h : a + q = m)
    (x : AmbientStandardCechForms R n a q) :
    hyperplaneTotalForward R n a q m h (ambientStandardCechTotalHead R n a q x) =
      cechInject (projectiveOrderedCover R n) (deRham (toBase R n)) a q m h
        (projectiveRowComponents R n q a x) := by
  cases q with
  | zero => rfl
  | succ q =>
      rw [ambientStandardCechTotalHead_succ]
      change ((cechInject (projectiveOrderedCover R n) (deRham (toBase R n))
        a (q + 1) m h).hom.comp (projectiveRowComponents R n (q + 1) a).toLinearMap) x +
          hyperplaneTotalForward R n (a + 1) q m (by omega) 0 = _
      rw [map_zero]
      exact add_zero _

theorem hyperplaneTotalForward_tail (a q m : Nat) (h : a + (q + 1) = m)
    (x : AmbientStandardCechTotalForms R n (a + 1) q) :
    hyperplaneTotalForward R n a (q + 1) m h (0, x) =
      hyperplaneTotalForward R n (a + 1) q m (by omega) x := by
  change ((cechInject (projectiveOrderedCover R n) (deRham (toBase R n))
    a (q + 1) m h).hom.comp (projectiveRowComponents R n (q + 1) a).toLinearMap) 0 +
      hyperplaneTotalForward R n (a + 1) q m (by omega) x = _
  rw [map_zero, zero_add]

theorem hyperplaneTotalForward_inject (s t a q m : Nat)
    (h : a + q = s + t) (ha : s ≤ a) (hm : s + t = m)
    (x : AmbientStandardCechForms R n a q) :
    hyperplaneTotalForward R n s t m hm
      (hyperplaneTotalInject R n s t a q h ha x) =
      cechInject (projectiveOrderedCover R n) (deRham (toBase R n)) a q m (by omega)
        (projectiveRowComponents R n q a x) := by
  induction t generalizing s a q with
  | zero =>
      have h₁ : a = s := by omega
      have h₂ : q = 0 := by omega
      subst a q
      rfl
  | succ t ih =>
      by_cases hs : a = s
      · subst a
        have hq : q = t + 1 := by omega
        subst q
        rw [hyperplaneTotalInject_head, hyperplaneTotalForward_head]
      · have hsa : s < a := by omega
        rw [hyperplaneTotalInject_tail R n s t a q h ha hsa,
          hyperplaneTotalForward_tail]
        exact ih (s + 1) a q (by omega) (by omega) (by omega) x

/-- Reduction of `projectiveDeRhamCechIso` identifies its action on a single bidegree. -/
theorem projectiveDeRhamCechIso_hyperplaneInject (a q m : Nat) (h : a + q = m)
    (x : AmbientStandardCechForms R n a q) :
    (projectiveDeRhamCechIso R n).hom.f m
      (hyperplaneTotalInject R n 0 m a q (by omega) (by omega) x) =
      cechInject (projectiveOrderedCover R n) (deRham (toBase R n)) a q m h
        (projectiveRowComponents R n q a x) := by
  change hyperplaneTotalForward R n 0 m m (by omega)
      (hyperplaneTotalInject R n 0 m a q (by omega) (by omega) x) = _
  exact hyperplaneTotalForward_inject R n 0 m a q m (by omega) (by omega) (by omega) x

/-- Positive raw classes use the literal algebraic raw wedge; degree zero is the unit. -/
def rawHyperplaneClass (j : Nat) : HdR (toBase R n) (2 * j) :=
  match j with
  | 0 => hyperHUnit (deRhamSectionDGA (toBase R n))
  | q + 1 => (projectiveDeRhamComparison R n (2 * (q + 1))).hom
      (hyperplaneRawTotalClass R n q)

@[simp] theorem rawHyperplaneClass_zero :
    rawHyperplaneClass R n 0 = hyperHUnit (deRhamSectionDGA (toBase R n)) := rfl

@[simp] theorem rawHyperplaneClass_succ (q : Nat) :
    rawHyperplaneClass R n (q + 1) =
      (projectiveDeRhamComparison R n (2 * (q + 1))).hom
        (cochainClass (ambientStandardCechTotalComplex R n 0) (2 * (q + 1))
          (hyperplaneRawTotalCycle R n q)) := rfl

/-- The actual section row corresponding to the literal raw wedge. -/
def hyperplaneGeometricRow (q : Nat) :
    doubleTerm (projectiveOrderedCover R n) (deRham (toBase R n)) (q + 1) (q + 1) :=
  projectiveRowComponents R n (q + 1) (q + 1)
    (HyperplaneCech.logarithmicWedge R n q)

/-- Geometric raw cycles are obtained with the fixed bidegree injection. -/
def hyperplaneGeometricCycle (q : Nat) :
    LinearMap.ker
      ((cech (projectiveOrderedCover R n) (deRham (toBase R n))).d
        (2 * (q + 1)) (2 * (q + 1) + 1)).hom :=
  cochainCycleMap (projectiveDeRhamCechIso R n).hom (2 * (q + 1))
    (hyperplaneRawTotalCycle R n q)

theorem hyperplaneGeometricCycle_val (q : Nat) :
    (hyperplaneGeometricCycle R n q).val =
      cechInject (projectiveOrderedCover R n) (deRham (toBase R n))
        (q + 1) (q + 1) (2 * (q + 1)) (by omega)
          (hyperplaneGeometricRow R n q) := by
  exact projectiveDeRhamCechIso_hyperplaneInject R n (q + 1) (q + 1) (2 * (q + 1))
    (by omega) (HyperplaneCech.logarithmicWedge R n q)

def hyperplaneGeometricClass (q : Nat) :
    (cech (projectiveOrderedCover R n) (deRham (toBase R n))).homology (2 * (q + 1)) :=
  cochainClass (cech (projectiveOrderedCover R n) (deRham (toBase R n)))
    (2 * (q + 1)) (hyperplaneGeometricCycle R n q)

theorem rawHyperplaneClass_eq_comparison (q : Nat) :
    rawHyperplaneClass R n (q + 1) =
      (projectiveCechDeRhamComparison R n (2 * (q + 1))).hom
        (hyperplaneGeometricClass R n q) := by
  change (projectiveCechDeRhamComparison R n (2 * (q + 1))).hom
    (HomologicalComplex.homologyMap (projectiveDeRhamCechIso R n).hom (2 * (q + 1))
      (cochainClass _ _ (hyperplaneRawTotalCycle R n q))) = _
  rw [cochainClass_naturality]
  rfl

end Projective.GeometricCohomology


namespace Projective.GeometricCohomology

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open Projective.Hypersurface Projective.DifferentialForms
open scoped BigOperators

variable (R : Type) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul
attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction

local instance hyperplaneBridgeSectionModule {X : Scheme} (M : X.Modules)
    (V : X.Opensᵒᵖ) : Module (X.presheaf.obj V) (M.val.obj V) :=
  (M.val.obj V).isModule

theorem hyperplaneLineRestrict_eq_transport {X : Scheme} {V W : X.Opens}
    (e : V = W) (a : X.presheaf.obj (op W)) :
    lineRestrict e.le a = lineRingTransport e.symm a := by
  subst W
  rfl

theorem hyperplaneLineRingTransport_trans {X : Scheme} {U V W : X.Opens}
    (e : U = V) (f : V = W) (a : X.presheaf.obj (op U)) :
    lineRingTransport f (lineRingTransport e a) =
      lineRingTransport (e.trans f) a := by
  subst V
  subst W
  simp only [lineRingTransport_refl]

theorem hyperplaneAffineTopAlgebraMap (A : Type) [CommRing A] (a : A) :
    algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) a =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv a := by
  change (Spec (CommRingCat.of A)).presheaf.map (𝟙 (op ⊤))
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The actual ring map to the ordered intersection used by the Cech complex. -/
def projectiveOrderedRingMap {a : Nat} (J : StandardCechIndex n a) :
    StandardIntersectionRing R n J.val.val →+*
      (space R n).presheaf.obj (op (inter (projectiveOrderedCover R n) J)) :=
  (lineRestrict (projectiveOrderedCover_inter R n a J).le).comp
    (projectiveIntersectionRingMap R n J.val)

theorem projectiveOrderedRingMap_apply {a : Nat} (J : StandardCechIndex n a)
    (x : StandardIntersectionRing R n J.val.val) :
    projectiveOrderedRingMap R n J x =
      lineRingTransport
        ((projectiveAffineInclusion_range R n J.val).trans
          (projectiveOrderedCover_inter R n a J).symm)
        ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n J.val)).hom
          (algebraMap (StandardIntersectionRing R n J.val.val)
            ((Spec (CommRingCat.of (StandardIntersectionRing R n J.val.val))).presheaf.obj
              (op ⊤)) x)) := by
  unfold projectiveOrderedRingMap projectiveIntersectionRingMap
  simp only [RingHom.comp_apply]
  rw [hyperplaneAffineTopAlgebraMap,
    hyperplaneLineRestrict_eq_transport (projectiveOrderedCover_inter R n a J),
    hyperplaneLineRingTransport_trans]

/-- Equality transport of actual differential generators, using naturality of
the cotangent derivation. -/
theorem hyperplaneGenerator_transport {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) {V W : X.Opens}
    (e : V = W) (a : X.presheaf.obj (op V))
    (t : Fin q → X.presheaf.obj (op V)) :
    (((baseLinear pX).obj (omega pX q)).obj.map (eqToHom e.symm).op)
      (a • sheafExteriorSection (cotangentSheaf pX) q (op V)
        (fun k => (cotangentDerivation pX).d (t k))) =
    lineRingTransport e a •
      sheafExteriorSection (cotangentSheaf pX) q (op W)
        (fun k => (cotangentDerivation pX).d (lineRingTransport e (t k))) := by
  subst W
  simp only [lineRingTransport_refl]
  let F := ((baseLinear pX).obj (omega pX q)).obj
  let s : F.obj (op V) := a • sheafExteriorSection (cotangentSheaf pX) q (op V)
    (fun k => (cotangentDerivation pX).d (t k))
  change F.map (𝟙 (op V)) s = s
  exact ConcreteCategory.congr_hom (F.map_id (op V)) s

/-- The scalar-tuple form of the sheaf exterior operation. -/
theorem hyperplaneSheafExteriorSection_smul {X : Scheme} (M : X.Modules)
    (q : Nat) (V : X.Opensᵒᵖ) (a : Fin q → X.presheaf.obj V)
    (t : Fin q → M.val.obj V) :
    sheafExteriorSection M q V (fun k => a k • t k) =
      (∏ k, a k) • sheafExteriorSection M q V t := by
  exact ((sheafExteriorAlternatingEquiv M (sheafExterior M q) q (𝟙 _)).1 V).map_smul_univ a t

/-- The inverse ordered section transport is the structure-sheaf section map
along the equality of the actual opens. -/
theorem projectiveOrderedTransport_symm_apply {a : Nat}
    (J : StandardCechIndex n a) (q : Nat)
    (s : SecR (toBase R n) (omega (toBase R n) q)
      (projectiveAffineInclusion R n J.val).opensRange) :
    (projectiveOrderedTransport R n J.val q).symm s =
      (((baseLinear (toBase R n)).obj (omega (toBase R n) q)).obj.map
        (eqToHom (((projectiveAffineInclusion_range R n J.val).trans
          (projectiveOrderedCover_inter R n a J).symm).symm)).op) s := rfl

/-- The public affine generator formula transported to the actual ordered open. -/
theorem projectiveOrderedSections_symm_generator {a : Nat}
    (J : StandardCechIndex n a) (q : Nat)
    (c : StandardIntersectionRing R n J.val.val)
    (t : Fin q → StandardIntersectionRing R n J.val.val) :
    (projectiveOrderedSections R n J.val q).symm
      (c • exteriorPower.ιMulti (StandardIntersectionRing R n J.val.val) q
        (fun k => KaehlerDifferential.D R _ (t k))) =
    projectiveOrderedRingMap R n J c •
      sheafExteriorSection (cotangentSheaf (toBase R n)) q
        (op (inter (projectiveOrderedCover R n) J))
        (fun k => (cotangentDerivation (toBase R n)).d
          (projectiveOrderedRingMap R n J (t k))) := by
  change (projectiveOrderedTransport R n J.val q).symm
    ((projectiveChartSections R n J.val q).symm _) = _
  rw [omegaChartSections_symm_generator, projectiveOrderedTransport_symm_apply]
  let e := (projectiveAffineInclusion_range R n J.val).trans
    (projectiveOrderedCover_inter R n a J).symm
  simpa only [projectiveOrderedRingMap_apply] using
    hyperplaneGenerator_transport R (toBase R n) q e
      ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n J.val)).hom
        (algebraMap (StandardIntersectionRing R n J.val.val)
          ((Spec (CommRingCat.of (StandardIntersectionRing R n J.val.val))).presheaf.obj
            (op ⊤)) c))
      (fun k => (IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n J.val)).hom
        (algebraMap (StandardIntersectionRing R n J.val.val)
          ((Spec (CommRingCat.of (StandardIntersectionRing R n J.val.val))).presheaf.obj
            (op ⊤)) (t k)))

/-- Separate coefficients on all differentials are preserved. -/
theorem projectiveOrderedSections_symm_scaled_generator {a : Nat}
    (J : StandardCechIndex n a) (q : Nat)
    (c t : Fin q → StandardIntersectionRing R n J.val.val) :
    (projectiveOrderedSections R n J.val q).symm
      (exteriorPower.ιMulti (StandardIntersectionRing R n J.val.val) q
        (fun k => c k • KaehlerDifferential.D R _ (t k))) =
      sheafExteriorSection (cotangentSheaf (toBase R n)) q
        (op (inter (projectiveOrderedCover R n) J))
        (fun k => projectiveOrderedRingMap R n J (c k) •
          (cotangentDerivation (toBase R n)).d (projectiveOrderedRingMap R n J (t k))) := by
  rw [AlternatingMap.map_smul_univ,
    projectiveOrderedSections_symm_generator,
    hyperplaneSheafExteriorSection_smul, map_prod]

/-- The ordered ring comparison sends the literal ratio unit to the transition
of the actual constructed O(1). -/
theorem projectiveOrderedRatioUnit {a : Nat} (J : StandardCechIndex n a)
    (i k : Fin (n + 1)) (hi : i ∈ J.val.val) (hk : k ∈ J.val.val) :
    Units.map (projectiveOrderedRingMap R n J).toMonoidHom
      (standardIntersectionCoordinateUnit R n J.val i k hi hk) =
    (projectiveO1Transitions R n).unit (inter (projectiveOrderedCover R n) J) i k
      ((projectiveOrderedCover_inter R n a J).le.trans
        (projectiveIntersection_le_chart R n J.val i hi))
      ((projectiveOrderedCover_inter R n a J).le.trans
        (projectiveIntersection_le_chart R n J.val k hk)) := by
  refine Eq.trans ?_
    (projectiveRatioUnit_from_intersection R n J.val
      (inter (projectiveOrderedCover R n) J)
      (projectiveOrderedCover_inter R n a J).le i k hi hk).symm
  apply Units.ext
  rfl

/-- The literal raw row is the actual wedge of the dlogs of the O(1) transitions. -/
theorem projectiveRawRow_eq_lineLogarithmicWedge (q : Nat) :
    hyperplaneGeometricRow R n q =
      lineLogarithmicWedge (toBase R n) (projectiveOrderedCover R n)
        (projectiveO1Transitions R n) (q + 1) := by
  funext J
  change (projectiveOrderedSections R n J.val (q + 1)).symm
      (HyperplaneCech.logarithmicWedge R n q J) = _
  rw [HyperplaneCech.logarithmicWedge, standardIntersectionLogarithmicRatioWedge,
    projectiveOrderedSections_symm_scaled_generator]
  change sheafExteriorSection (cotangentSheaf (toBase R n)) (q + 1)
      (op (inter (projectiveOrderedCover R n) J)) _ =
    sheafExteriorSection (cotangentSheaf (toBase R n)) (q + 1)
      (op (inter (projectiveOrderedCover R n) J)) _
  congr 1
  funext k
  change lineCotangentDlog (toBase R n) (inter (projectiveOrderedCover R n) J)
      (Units.map (projectiveOrderedRingMap R n J).toMonoidHom
        (standardIntersectionCoordinateUnit R n J.val
          (lineIntersectionVertex J 0) (lineIntersectionVertex J k.succ) _ _)) =
    lineCotangentDlog (toBase R n) (inter (projectiveOrderedCover R n) J)
      ((projectiveO1Transitions R n).unit (inter (projectiveOrderedCover R n) J)
        (lineIntersectionVertex J 0) (lineIntersectionVertex J k.succ) _ _)
  rw [projectiveOrderedRatioUnit]

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology


section RawCupClasses
variable (R : Type) [CommRing R] (n : Nat)

/-- The geometric row is exactly the signed ordered-product raw row. -/
theorem hyperplaneGeometricRow_cup (a b : Nat) :
    cechBidegreePairing (projectiveOrderedCover R n)
      (deRhamSectionDGA (toBase R n)).toSectionPairing
      (a + 1) (a + 1) (b + 1) (b + 1)
      (hyperplaneGeometricRow R n a) (hyperplaneGeometricRow R n b) =
        (-1 : R) ^ ((a + 1) * (b + 1)) •
          lineLogarithmicWedge (toBase R n) (projectiveOrderedCover R n)
            (projectiveO1Transitions R n) (a + 1 + (b + 1)) := by
  rw [projectiveRawRow_eq_lineLogarithmicWedge,
    projectiveRawRow_eq_lineLogarithmicWedge]
  exact lineLogarithmicWedge_cup (toBase R n) (projectiveOrderedCover R n)
    (projectiveO1Transitions R n) (a + 1) (b + 1) (by omega)

/-- Closedness of the actual geometric logarithmic wedge in its total degree. -/
theorem projectiveLineWedge_closed (j : Nat) (hj : 0 < j) :
    (cech (projectiveOrderedCover R n) (deRham (toBase R n))).d (2 * j) (2 * j + 1)
      (cechInject (projectiveOrderedCover R n) (deRham (toBase R n))
        j j (2 * j) (by omega)
          (lineLogarithmicWedge (toBase R n) (projectiveOrderedCover R n)
            (projectiveO1Transitions R n) j)) = 0 := by
  cases j with
  | zero => omega
  | succ q =>
      have h := (hyperplaneGeometricCycle R n q).property
      change (cech (projectiveOrderedCover R n) (deRham (toBase R n))).d
        (2 * (q + 1)) (2 * (q + 1) + 1) (hyperplaneGeometricCycle R n q).val = 0 at h
      rw [hyperplaneGeometricCycle_val, projectiveRawRow_eq_lineLogarithmicWedge] at h
      exact h

def projectiveLineWedgeCycle (j : Nat) (hj : 0 < j) :
    LinearMap.ker ((cech (projectiveOrderedCover R n) (deRham (toBase R n))).d
      (2 * j) (2 * j + 1)).hom :=
  ⟨cechInject (projectiveOrderedCover R n) (deRham (toBase R n))
      j j (2 * j) (by omega)
        (lineLogarithmicWedge (toBase R n) (projectiveOrderedCover R n)
          (projectiveO1Transitions R n) j), projectiveLineWedge_closed R n j hj⟩

/-- An alternative formula for the raw class, proved from the literal ambient representative. -/
theorem rawHyperplaneClass_of_lineWedge (j : Nat) (hj : 0 < j) :
    rawHyperplaneClass R n j =
      (projectiveCechDeRhamComparison R n (2 * j)).hom
        (cochainClass (cech (projectiveOrderedCover R n) (deRham (toBase R n)))
          (2 * j) (projectiveLineWedgeCycle R n j hj)) := by
  cases j with
  | zero => omega
  | succ q =>
      rw [rawHyperplaneClass_eq_comparison]
      apply congrArg (projectiveCechDeRhamComparison R n (2 * (q + 1))).hom
      apply congrArg (cochainClass _ _)
      apply Subtype.ext
      exact (hyperplaneGeometricCycle_val R n q).trans
        (congrArg (cechInject (projectiveOrderedCover R n) (deRham (toBase R n))
          (q + 1) (q + 1) (2 * (q + 1)) (by omega))
            (projectiveRawRow_eq_lineLogarithmicWedge R n q))

lemma hyperplaneCochainClass_smul (C : CochainComplex (ModuleCat R) Nat) (m : Nat)
    (r : R) (x : LinearMap.ker (C.d m (m + 1)).hom) :
    cochainClass C m (r • x) = r • cochainClass C m x := by
  unfold cochainClass
  rw [Submodule.Quotient.mk_smul, map_smul]

lemma hyperplaneCechClass_transport {T : TopCat.{0}} {I : Type}
    [Fintype I] [LinearOrder I] (U : FinOpenCover T I) (K : RSheafComplex R T)
    {a b : Nat} (e : a = b) (x : LinearMap.ker ((cech U K).d a (a + 1)).hom) :
    cechHDegreeTransport U K e (cochainClass (cech U K) a x) =
      cochainClass (cech U K) b (cochainCycleDegreeTransport (cech U K) e x) := by
  subst b
  rfl

lemma hyperplaneCechInject_transport {T : TopCat.{0}} {I : Type}
    [Fintype I] [LinearOrder I] (U : FinOpenCover T I) (K : RSheafComplex R T)
    (a q : Nat) {m l : Nat} (e : m = l) (h : a + q = m)
    (x : doubleTerm U K a q) :
    eqToHom (congrArg (cech U K).X e) (cechInject U K a q m h x) =
      cechInject U K a q l (h.trans e) x := by
  subst l
  rfl

/-- The local raw-wedge identity on cohomology, with the total-degree transport explicit. -/
theorem rawHyperplaneClass_cup (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    hyperHDegreeTransport (deRham (toBase R n))
      (by omega : 2 * a + 2 * b = 2 * (a + b))
        (hyperHCup (deRhamSectionDGA (toBase R n)).toSectionPairing (2 * a) (2 * b)
          (rawHyperplaneClass R n a) (rawHyperplaneClass R n b)) =
      (-1 : R) ^ (a * b) • rawHyperplaneClass R n (a + b) := by
  let U := projectiveOrderedCover R n
  let K := deRham (toBase R n)
  let A := deRhamSectionDGA (toBase R n)
  let C := cech U K
  let x := projectiveLineWedgeCycle R n a ha
  let y := projectiveLineWedgeCycle R n b hb
  let z := projectiveLineWedgeCycle R n (a + b) (by omega)
  let e : 2 * a + 2 * b = 2 * (a + b) := by omega
  have hc : cechHDegreeTransport U K e
      (cechCup U A.toSectionPairing (2 * a) (2 * b)
        (cochainClass C (2 * a) x) (cochainClass C (2 * b) y)) =
      (-1 : R) ^ (a * b) • cochainClass C (2 * (a + b)) z := by
    rw [cechCup_cochainClass, hyperplaneCechClass_transport,
      ← hyperplaneCochainClass_smul]
    apply congrArg (cochainClass C (2 * (a + b)))
    apply Subtype.ext
    rw [cochainCycleDegreeTransport_val C e]
    change eqToHom (congrArg C.X e)
      (cechPairing U A.toSectionPairing (2 * a) (2 * b)
        (cechInject U K a a (2 * a) (by omega)
          (lineLogarithmicWedge (toBase R n) U (projectiveO1Transitions R n) a))
        (cechInject U K b b (2 * b) (by omega)
          (lineLogarithmicWedge (toBase R n) U (projectiveO1Transitions R n) b))) =
      (-1 : R) ^ (a * b) •
        cechInject U K (a + b) (a + b) (2 * (a + b)) (by omega)
          (lineLogarithmicWedge (toBase R n) U (projectiveO1Transitions R n) (a + b))
    rw [cechPairing_inject, lineLogarithmicWedge_cup _ _ _ a b ha,
      map_smul, map_smul,
      hyperplaneCechInject_transport (R := R) U K (a + b) (a + b) e (by omega)]
  rw [rawHyperplaneClass_of_lineWedge R n a ha,
    rawHyperplaneClass_of_lineWedge R n b hb,
    rawHyperplaneClass_of_lineWedge R n (a + b) (by omega)]
  rw [← projectiveCechDeRhamComparison_cup]
  change hyperHDegreeTransport K e
    ((cechComparison U K (projectiveDeRham_acyclic R n) (2 * a + 2 * b)).hom
      (cechCup U A.toSectionPairing (2 * a) (2 * b)
        (cochainClass C (2 * a) x) (cochainClass C (2 * b) y))) = _
  rw [← cechComparison_degreeTransport U K (projectiveDeRham_acyclic R n) e,
    hc, map_smul] <;> rfl

end RawCupClasses

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open Projective.Hypersurface

section C1RawNormalization

variable {R : Type} [CommRing R] {X : Scheme} {I : Type}
  [Fintype I] [LinearOrder I]

theorem lineDlogCochain_eq_lineLogarithmicWedge
    (pX : X ⟶ Spec (CommRingCat.of R)) (U : FinOpenCover (TopCat.of X) I)
    (D : LineTransitionDatum U) :
    lineDlogCochain pX U D = lineLogarithmicWedge pX U D 1 := by
  funext J
  rw [lineDlogCochain, lineDlog_eq_section]
  change sheafExteriorSection _ 1 _ _ = sheafExteriorSection _ 1 _ _
  congr 1
  funext k
  have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
  subst k
  rfl

variable (R) (n : Nat)

/-- This equality identifies the constructed dlog class, not a selected generator. -/
theorem c1DR_projectiveO1 :
    c1DR (pX := toBase R n) (U := projectiveOrderedCover R n)
      (projectiveO1 R n) (projectiveDeRham_acyclic R n) =
        rawHyperplaneClass R n 1 := by
  rw [rawHyperplaneClass_of_lineWedge R n 1 (by omega)]
  unfold c1DR
  apply congrArg (projectiveCechDeRhamComparison R n 2).hom
  apply congrArg (cochainClass _ 2)
  apply Subtype.ext
  change cechInject (projectiveOrderedCover R n) (deRham (toBase R n)) 1 1 2 rfl
      (lineDlogCochain (toBase R n) (projectiveOrderedCover R n)
        (projectiveO1Transitions R n)) =
    cechInject (projectiveOrderedCover R n) (deRham (toBase R n)) 1 1 2 (by omega)
      (lineLogarithmicWedge (toBase R n) (projectiveOrderedCover R n)
        (projectiveO1Transitions R n) 1)
  rw [lineDlogCochain_eq_lineLogarithmicWedge]

end C1RawNormalization

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open Projective.Hypersurface

variable (R : Type) [CommRing R] (n : Nat)

/-- The actual geometric Cech row of the literal raw wedge, with the unit in
degree zero. Positive degrees are the supplied `logarithmicWedge` under the
actual public section comparison. -/
def rawHyperplaneCechRow (j : Nat) :
    doubleTerm (projectiveOrderedCover R n) (deRham (toBase R n)) j j :=
  match j with
  | 0 => fun J => (deRhamSectionDGA (toBase R n)).unit
      (inter (projectiveOrderedCover R n) J)
  | q + 1 => projectiveRowComponents R n (q + 1) (q + 1)
      (HyperplaneCech.logarithmicWedge R n q)

@[simp] theorem rawHyperplaneCechRow_succ (q : Nat) :
    rawHyperplaneCechRow R n (q + 1) =
      projectiveRowComponents R n (q + 1) (q + 1)
        (HyperplaneCech.logarithmicWedge R n q) := by
  -- The successor clause is written literally, so this only reduces the match.
  unfold rawHyperplaneCechRow
  rfl

theorem rawHyperplaneCechRow_eq_lineWedge (j : Nat) :
    rawHyperplaneCechRow R n j =
      lineLogarithmicWedge (toBase R n) (projectiveOrderedCover R n)
        (projectiveO1Transitions R n) j := by
  cases j with
  | zero =>
      funext J
      change sheafExteriorUnit (cotangentSheaf (toBase R n)) _ =
        sheafExteriorSection (cotangentSheaf (toBase R n)) 0 _ _
      rw [sheafExteriorUnit_section]
      congr 1
      funext k
      exact Fin.elim0 k
  | succ q => exact projectiveRawRow_eq_lineLogarithmicWedge R n q

/-- The local identity stated entirely using the actual raw-wedge rows and the
accepted ordered Cech product, including its Koszul sign. -/
theorem rawHyperplaneCechRow_cup (a b : Nat) (ha : 0 < a) (_hb : 0 < b) :
    cechBidegreePairing (projectiveOrderedCover R n)
      (deRhamSectionDGA (toBase R n)).toSectionPairing a a b b
      (rawHyperplaneCechRow R n a) (rawHyperplaneCechRow R n b) =
        (-1 : R) ^ (a * b) • rawHyperplaneCechRow R n (a + b) := by
  rw [rawHyperplaneCechRow_eq_lineWedge, rawHyperplaneCechRow_eq_lineWedge,
    rawHyperplaneCechRow_eq_lineWedge]
  exact lineLogarithmicWedge_cup (toBase R n) (projectiveOrderedCover R n)
    (projectiveO1Transitions R n) a b ha

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

open CategoryTheory CategoryTheory.Limits
open Projective.Hypersurface Projective.DifferentialForms
open Projective.Hypersurface.AmbientCechHodge
open Projective.Hypersurface.AmbientCechTotal
open Projective.Hypersurface.HyperplaneCech
open scoped BigOperators

variable (R : Type) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

/-- Descent of an actual linear cochain functional which kills boundaries.
The quotient here is the quotient used by `cochainClass`, not a replacement
cohomology theory. -/
def hyperplaneHomologyDesc
    (C : CochainComplex (ModuleCat R) Nat) (m : Nat)
    (f : C.X m →ₗ[R] R)
    (hf : ∀ y : C.X (m - 1), f (C.d (m - 1) m y) = 0) :
    C.homology m →ₗ[R] R := by
  let S := C.sc' (m - 1) m (m + 1)
  let f' : LinearMap.ker (C.d m (m + 1)).hom →ₗ[R] R :=
    f.comp (LinearMap.ker (C.d m (m + 1)).hom).subtype
  have hker : LinearMap.range S.moduleCatToCycles ≤ LinearMap.ker f' := by
    rintro z ⟨y, rfl⟩
    exact hf y
  exact ((LinearMap.range S.moduleCatToCycles).liftQ f' hker).comp
    (cochainHomologyQuotientIso C m).hom.hom

@[simp] theorem hyperplaneHomologyDesc_cochainClass
    (C : CochainComplex (ModuleCat R) Nat) (m : Nat)
    (f : C.X m →ₗ[R] R)
    (hf : ∀ y : C.X (m - 1), f (C.d (m - 1) m y) = 0)
    (z : LinearMap.ker (C.d m (m + 1)).hom) :
    hyperplaneHomologyDesc R C m f hf (cochainClass C m z) = f z.val := by
  let S := C.sc' (m - 1) m (m + 1)
  let f' : LinearMap.ker (C.d m (m + 1)).hom →ₗ[R] R :=
    f.comp (LinearMap.ker (C.d m (m + 1)).hom).subtype
  have hker : LinearMap.range S.moduleCatToCycles ≤ LinearMap.ker f' := by
    rintro w ⟨y, rfl⟩
    exact hf y
  change ((LinearMap.range S.moduleCatToCycles).liftQ f' hker)
    ((cochainHomologyQuotientIso C m).hom
      ((cochainHomologyQuotientIso C m).inv (Submodule.Quotient.mk z))) = f z.val
  rw [ModuleCat.hom_inv_apply] <;> rfl

/-- Project one row out of a finite horizontal diagonal. This is a morphism of
short complexes, so the assertion about boundaries is part of the constructed
map rather than an extra premise. -/
def hyperplaneDiagonalRowProjection (s t a q : Nat)
    (h : a + q = s + t) (ha : s ≤ a) :
    horizontalDiagonalShortComplex R n s t ⟶ horizontalRowShortComplex R n a q :=
  (Nat.rec
    (motive := fun t => (s a q : Nat) → a + q = s + t → s ≤ a →
      (horizontalDiagonalShortComplex R n s t ⟶ horizontalRowShortComplex R n a q))
    (fun (s a q : Nat) (h : a + q = s + 0) (ha : s ≤ a) => by
      have h₁ : a = s := by omega
      have h₂ : q = 0 := by omega
      subst a q
      exact 𝟙 (horizontalRowShortComplex R n s 0))
    (fun t ih (s a q : Nat) (h : a + q = s + (t + 1)) (ha : s ≤ a) => by
      by_cases hs : a = s
      · subst a
        have hq : q = t + 1 := by omega
        subst q
        exact shortComplexProductFirst
          (horizontalRowShortComplex R n s (t + 1))
          (horizontalDiagonalShortComplex R n (s + 1) t)
      · have hnext : a + q = (s + 1) + t := by omega
        have hnext_le : s + 1 ≤ a := by omega
        exact shortComplexProductSecond
          (horizontalRowShortComplex R n s (t + 1))
          (horizontalDiagonalShortComplex R n (s + 1) t) ≫
            ih (s + 1) a q hnext hnext_le)
    t) s a q h ha

/-- The initial row projection is the identity, without unfolding the
recursive ambient and horizontal module instances. -/
theorem hyperplaneDiagonalRowProjection_zero (s : Nat) :
    hyperplaneDiagonalRowProjection R n s 0 s 0 rfl le_rfl =
      𝟙 (horizontalRowShortComplex R n s 0) := by
  rfl

/-- Reading the head of a nonempty diagonal is the first product projection. -/
theorem hyperplaneDiagonalRowProjection_head (s t : Nat) :
    hyperplaneDiagonalRowProjection R n s (t + 1) s (t + 1) rfl le_rfl =
      shortComplexProductFirst
        (horizontalRowShortComplex R n s (t + 1))
        (horizontalDiagonalShortComplex R n (s + 1) t) := by
  simp only [hyperplaneDiagonalRowProjection, dite_true]

theorem hyperplaneDiagonalRowProjection_tail (s t a q : Nat)
    (h : a + q = s + (t + 1)) (ha : s ≤ a) (hs : s < a) :
    hyperplaneDiagonalRowProjection R n s (t + 1) a q h ha =
      shortComplexProductSecond _ _ ≫
        hyperplaneDiagonalRowProjection R n (s + 1) t a q
          (by omega) (by omega) := by
  simp [hyperplaneDiagonalRowProjection, show a ≠ s by omega] <;> rfl

/-- Pointwise form of the tail equation on a diagonal with zero head. -/
theorem hyperplaneDiagonalRowProjection_tail_apply (s t a q : Nat)
    (h : a + q = s + (t + 1)) (ha : s ≤ a) (hsa : s < a)
    (y : AmbientStandardCechTotalForms R (n + 1) (s + 1) t) :
    (hyperplaneDiagonalRowProjection R n s (t + 1) a q h ha).τ₂
      (totalDiagonalProjection R n s (t + 1) (0, y)) =
    (hyperplaneDiagonalRowProjection R n (s + 1) t a q (by omega) (by omega)).τ₂
      (totalDiagonalProjection R n (s + 1) t y) := by
  rw [hyperplaneDiagonalRowProjection_tail R n s t a q h ha hsa]
  rfl

/-- The row projection reads the literal inserted bidegree after weight-zero
projection. No chosen basis enters this formula. -/
theorem hyperplaneDiagonalRowProjection_inject (s t a q : Nat)
    (h : a + q = s + t) (ha : s ≤ a)
    (x : AmbientStandardCechForms R (n + 1) a q) :
    (hyperplaneDiagonalRowProjection R n s t a q h ha).τ₂
      (totalDiagonalProjection R n s t
        (hyperplaneTotalInject R (n + 1) s t a q h ha x)) =
      ambientZeroWeightProjection R n a q x := by
  induction t generalizing s a q with
  | zero =>
      have h₁ : a = s := by omega
      have h₂ : q = 0 := by omega
      subst a q
      rw [hyperplaneDiagonalRowProjection_zero, hyperplaneTotalInject_head] <;> rfl
  | succ t ih =>
      by_cases hs : a = s
      · subst a
        have hq : q = t + 1 := by omega
        subst q
        rw [hyperplaneTotalInject_head, hyperplaneDiagonalRowProjection_head] <;> rfl
      · have hsa : s < a := by omega
        rw [hyperplaneTotalInject_tail R (n + 1) s t a q h ha hsa]
        exact (hyperplaneDiagonalRowProjection_tail_apply R n s t a q h ha hsa _).trans
          (ih (s + 1) a q (by omega) (by omega) x)

/-- Include a horizontal-diagonal boundary after adjoining its zero head.
This pointwise formula avoids reducing the bundled total short complex. -/
theorem hyperplaneDiagonalMiddleInclusion_boundary (r : Nat)
    (z : (horizontalDiagonalShortComplex R n 1 r).X₁) :
    diagonalMiddleInclusion R n 0 (r + 1)
      ((horizontalDiagonalShortComplex R n 0 (r + 1)).f (0, z)) =
    ambientStandardCechTotalDifferential R (n + 1) 0 r
      (diagonalPreviousInclusion R n 0 r z) := by
  rw [ambientStandardCechTotalDifferential_of_weight_zero R n 0 r _
    (diagonalPreviousInclusion_weight R n 0 r z)]
  apply Prod.ext
  · change (horizontalToAmbientComplex R n (r + 1)).f 0
      ((horizontalZeroWeightComplex R (n + 1) (r + 1)).d 0 0 0) = 0
    rw [map_zero, map_zero]
  · change diagonalMiddleInclusion R n 1 r
      ((horizontalDiagonalShortComplex R n 1 r).f z) =
        ambientStandardCechTotalHorizontalDelta R n 0 r
          (diagonalPreviousInclusion R n 0 r z)
    exact diagonalMiddleInclusion_f R n 0 r z

/-- Projection of every actual total boundary is a horizontal-diagonal boundary.
This is where the TOTAL differential, including its signed vertical part, is
used. The commutation theorem for the actual zero-weight projection kills that
vertical part. -/
theorem hyperplaneTotalProjection_boundary (r : Nat)
    (y : AmbientStandardCechTotalForms R (n + 1) 0 r) :
    totalDiagonalProjection R n 0 (r + 1)
      (ambientStandardCechTotalDifferential R (n + 1) 0 r y) =
      (horizontalDiagonalShortComplex R n 0 (r + 1)).f
        (0, totalPreviousDiagonalProjection R n 0 r y) := by
  apply diagonalMiddleInclusion_injective R n 0 (r + 1)
  calc
    diagonalMiddleInclusion R n 0 (r + 1)
        (totalDiagonalProjection R n 0 (r + 1)
          (ambientStandardCechTotalDifferential R (n + 1) 0 r y)) =
        ambientStandardCechTotalZeroProjection R n 0 (r + 1)
          (ambientStandardCechTotalDifferential R (n + 1) 0 r y) :=
      diagonalMiddleInclusion_projection R n 0 (r + 1) _
    _ = ambientStandardCechTotalDifferential R (n + 1) 0 r
          (ambientStandardCechTotalZeroProjection R n 0 r y) :=
      ambientStandardCechTotalZeroProjection_differential R n 0 r y
    _ = ambientStandardCechTotalDifferential R (n + 1) 0 r
          (diagonalPreviousInclusion R n 0 r
            (totalPreviousDiagonalProjection R n 0 r y)) :=
      congrArg (fun w => ambientStandardCechTotalDifferential R (n + 1) 0 r w)
        (diagonalPreviousInclusion_projection R n 0 r y).symm
    _ = diagonalMiddleInclusion R n 0 (r + 1)
          ((horizontalDiagonalShortComplex R n 0 (r + 1)).f
            (0, totalPreviousDiagonalProjection R n 0 r y)) :=
      (hyperplaneDiagonalMiddleInclusion_boundary R n r _).symm

/-- The term immediately before a diagonal horizontal row is zero over every
commutative ring. -/
theorem hyperplaneDiagonalRow_f_zero (q : Nat) :
    (horizontalRowShortComplex R n (q + 1) (q + 1)).f = 0 := by
  letI hs : Subsingleton (horizontalRowShortComplex R n (q + 1) (q + 1)).X₁ :=
    ⟨fun x y => (horizontal_below_diagonal R (n + 1) q x).trans
      (horizontal_below_diagonal R (n + 1) q y).symm⟩
  exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _

/-- The unchanged Laurent coefficient functional before its restriction to
cycles. This is exactly the functional underlying `diagonalCoefficient`. -/
def hyperplaneHorizontalCoefficient (q : Nat)
    (I : StandardCechIndex (n + 1) (q + 1)) :
    submoduleCechRow R (n + 1)
      (horizontalZeroWeightForms R (n + 1) (q + 1)) (q + 1) →ₗ[R] R :=
  (standardLaurentConstantCoefficient R (n + 1)).comp
    ((((standardLaurentExteriorBasis R (n + 1) (q + 1)).coord
        (tailSubset (n + 1) q I)).restrictScalars R).comp
      ((horizontalZeroWeightForms R (n + 1) (q + 1) I.val).subtype.comp
        (LinearMap.proj I)))

@[simp] theorem hyperplaneHorizontalCoefficient_wedge (q : Nat)
    (I : StandardCechIndex (n + 1) (q + 1)) :
    hyperplaneHorizontalCoefficient R n q I
      (horizontalWedge R (n + 1) q) = 1 := by
  change ((standardLaurentExteriorBasis R (n + 1) (q + 1)).repr
    (horizontalWedge R (n + 1) q I).val
      (tailSubset (n + 1) q I)).coeff 0 = 1
  rw [horizontalWedge_coefficient]
  simp

/-- A coefficient on an actual total diagonal, selected by its bidegree. -/
def hyperplaneTotalCoefficientAt (q t : Nat)
    (h : (q + 1) + (q + 1) = t)
    (I : StandardCechIndex (n + 1) (q + 1)) :
    AmbientStandardCechTotalForms R (n + 1) 0 t →ₗ[R] R :=
  (hyperplaneHorizontalCoefficient R n q I).comp
    ((hyperplaneDiagonalRowProjection R n 0 t (q + 1) (q + 1)
      (by omega) (by omega)).τ₂.hom.comp (totalDiagonalProjection R n 0 t))

/-- The coefficient vanishes on every boundary of the signed actual total
complex; this assertion is stronger than row primitivity. -/
theorem hyperplaneTotalCoefficientAt_boundary (q r : Nat)
    (h : (q + 1) + (q + 1) = r + 1)
    (I : StandardCechIndex (n + 1) (q + 1))
    (y : AmbientStandardCechTotalForms R (n + 1) 0 r) :
    hyperplaneTotalCoefficientAt R n q (r + 1) h I
      (ambientStandardCechTotalDifferential R (n + 1) 0 r y) = 0 := by
  let f := hyperplaneDiagonalRowProjection R n 0 (r + 1) (q + 1) (q + 1)
    (by omega) (by omega)
  change hyperplaneHorizontalCoefficient R n q I
    (f.τ₂ (totalDiagonalProjection R n 0 (r + 1)
      (ambientStandardCechTotalDifferential R (n + 1) 0 r y))) = 0
  rw [hyperplaneTotalProjection_boundary]
  have hf := ConcreteCategory.congr_hom f.comm₁₂
    (0, totalPreviousDiagonalProjection R n 0 r y)
  change (horizontalRowShortComplex R n (q + 1) (q + 1)).f
      (f.τ₁ (0, totalPreviousDiagonalProjection R n 0 r y)) =
    f.τ₂ ((horizontalDiagonalShortComplex R n 0 (r + 1)).f
      (0, totalPreviousDiagonalProjection R n 0 r y)) at hf
  rw [hyperplaneDiagonalRow_f_zero] at hf
  have hf' : f.τ₂ ((horizontalDiagonalShortComplex R n 0 (r + 1)).f
      (0, totalPreviousDiagonalProjection R n 0 r y)) = 0 := hf.symm
  rw [hf', map_zero]

@[simp] theorem hyperplaneTotalCoefficientAt_raw (q : Nat)
    (I : StandardCechIndex (n + 1) (q + 1)) :
    hyperplaneTotalCoefficientAt R n q (2 * (q + 1)) (by omega) I
      (hyperplaneRawTotalCycle R (n + 1) q).val = 1 := by
  change hyperplaneHorizontalCoefficient R n q I
    ((hyperplaneDiagonalRowProjection R n 0 (2 * (q + 1)) (q + 1) (q + 1)
      (by omega) (by omega)).τ₂
        (totalDiagonalProjection R n 0 (2 * (q + 1))
          (hyperplaneTotalInject R (n + 1) 0 (2 * (q + 1)) (q + 1) (q + 1)
            (by omega) (by omega) (logarithmicWedge R (n + 1) q)))) = 1
  rw [hyperplaneDiagonalRowProjection_inject, ← horizontalWedge_lift,
    ambientProjection_inclusion, hyperplaneHorizontalCoefficient_wedge]

theorem hyperplaneTotalCoefficientAt_d (q : Nat)
    (I : StandardCechIndex (n + 1) (q + 1))
    (y : (ambientStandardCechTotalComplex R (n + 1) 0).X
      (2 * (q + 1) - 1)) :
    hyperplaneTotalCoefficientAt R n q (2 * (q + 1)) (by omega) I
      ((ambientStandardCechTotalComplex R (n + 1) 0).d
        (2 * (q + 1) - 1) (2 * (q + 1)) y) = 0 := by
  have hnext (r t : Nat) (ht : (q + 1) + (q + 1) = t)
      (e : t = r + 1)
      (z : (ambientStandardCechTotalComplex R (n + 1) 0).X r) :
      hyperplaneTotalCoefficientAt R n q t ht I
        ((ambientStandardCechTotalComplex R (n + 1) 0).d r t z) = 0 := by
    cases e
    rw [ambientStandardCechTotalComplex_d]
    exact hyperplaneTotalCoefficientAt_boundary R n q r ht I z
  exact hnext (2 * (q + 1) - 1) (2 * (q + 1)) (by omega) (by omega) y

/-- A total boundary which is a scalar multiple of the literal raw cycle has
zero scalar. The primitive may have arbitrary components in every bidegree. -/
theorem hyperplaneRawTotal_boundary_scalar (q : Nat) (hq : q + 1 ≤ n + 1)
    (c : R)
    (y : (ambientStandardCechTotalComplex R (n + 1) 0).X
      (2 * (q + 1) - 1))
    (hy : (ambientStandardCechTotalComplex R (n + 1) 0).d
      (2 * (q + 1) - 1) (2 * (q + 1)) y =
        c • (hyperplaneRawTotalCycle R (n + 1) q).val) : c = 0 := by
  obtain ⟨I⟩ := diagonal_index_exists (n + 1) q hq
  have hh := congrArg
    (hyperplaneTotalCoefficientAt R n q (2 * (q + 1)) (by omega) I) hy
  rw [hyperplaneTotalCoefficientAt_d, map_smul,
    hyperplaneTotalCoefficientAt_raw, smul_eq_mul, mul_one] at hh
  exact hh.symm

/-- The preceding cochain functional descends along the actual total boundary
quotient. -/
def hyperplaneTotalCoefficient (q : Nat)
    (I : StandardCechIndex (n + 1) (q + 1)) :
    (ambientStandardCechTotalComplex R (n + 1) 0).homology (2 * (q + 1)) →ₗ[R] R :=
  hyperplaneHomologyDesc R (ambientStandardCechTotalComplex R (n + 1) 0)
    (2 * (q + 1))
    (hyperplaneTotalCoefficientAt R n q (2 * (q + 1)) (by omega) I)
    (hyperplaneTotalCoefficientAt_d R n q I)

@[simp] theorem hyperplaneTotalCoefficient_raw (q : Nat)
    (I : StandardCechIndex (n + 1) (q + 1)) :
    hyperplaneTotalCoefficient R n q I
      (hyperplaneRawTotalClass R (n + 1) q) = 1 := by
  unfold hyperplaneRawTotalClass hyperplaneTotalCoefficient
  exact (hyperplaneHomologyDesc_cochainClass R
    (ambientStandardCechTotalComplex R (n + 1) 0) (2 * (q + 1))
    (hyperplaneTotalCoefficientAt R n q (2 * (q + 1)) (by omega) I)
    (hyperplaneTotalCoefficientAt_d R n q I)
    (hyperplaneRawTotalCycle R (n + 1) q)).trans
      (hyperplaneTotalCoefficientAt_raw R n q I)

/-- The literal raw class generates actual total cohomology. Its coefficient
one is proved on total boundaries, and not inferred from a row computation. -/
theorem hyperplaneRawTotalClass_bijective (q : Nat) (hq : q + 1 ≤ n + 1) :
    Function.Bijective
      (LinearMap.toSpanSingleton R
        ((ambientStandardCechTotalComplex R (n + 1) 0).homology (2 * (q + 1)))
          (hyperplaneRawTotalClass R (n + 1) q)) := by
  obtain ⟨I⟩ := diagonal_index_exists (n + 1) q hq
  let f := hyperplaneTotalCoefficient R n q I
  have hv : f (hyperplaneRawTotalClass R (n + 1) q) = 1 :=
    hyperplaneTotalCoefficient_raw R n q I
  obtain ⟨B⟩ := exists_basis_ambientStandardCechTotal_homology R (n + 1)
    (2 * (q + 1))
  have heven : Even (2 * (q + 1)) := ⟨q + 1, by omega⟩
  have hbound : 2 * (q + 1) ≤ 2 * (n + 1) := by omega
  have B' : Module.Basis (Fin 1) R
      ((ambientStandardCechTotalComplex R (n + 1) 0).homology (2 * (q + 1))) := by
    simpa only [heven, hbound, and_self, ite_true] using B
  constructor
  · intro c d hcd
    have hh := congrArg f hcd
    change f (c • hyperplaneRawTotalClass R (n + 1) q) =
      f (d • hyperplaneRawTotalClass R (n + 1) q) at hh
    simpa only [map_smul, hv, smul_eq_mul, mul_one] using hh
  · intro x
    refine ⟨f x, ?_⟩
    exact (rankOne_generator R B' (hyperplaneRawTotalClass R (n + 1) q)
      f hv x).symm

/-- The raw-generator equivalence in positive degree, on the actual total
complex. Its forward map is literally scalar multiplication by the unchanged
raw total class. -/
def hyperplaneRawTotalEquiv (q : Nat) (hq : q + 1 ≤ n + 1) :
    R ≃ₗ[R] (ambientStandardCechTotalComplex R (n + 1) 0).homology
      (2 * (q + 1)) :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton R _ (hyperplaneRawTotalClass R (n + 1) q))
    (hyperplaneRawTotalClass_bijective R n q hq)

@[simp] theorem hyperplaneRawTotalEquiv_apply (q : Nat) (hq : q + 1 ≤ n + 1)
    (r : R) :
    hyperplaneRawTotalEquiv R n q hq r =
      r • hyperplaneRawTotalClass R (n + 1) q := rfl

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

open CategoryTheory CategoryTheory.Limits
open Projective.Hypersurface Projective.DifferentialForms
open Projective.Hypersurface.AmbientCechHodge
open Projective.Hypersurface.HyperplaneCech
open scoped BigOperators

variable (R : Type) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

/-- The literal empty exterior wedge on an actual standard intersection. -/
def hyperplaneAmbientUnitForm (I : StandardIntersectionIndex n) :
    Forms R (StandardIntersectionRing R n I.val) 0 :=
  exteriorPower.ιMulti (StandardIntersectionRing R n I.val) 0
    (fun k : Fin 0 => KaehlerDifferential.D R (StandardIntersectionRing R n I.val)
      (Fin.elim0 k))

@[simp] theorem hyperplaneAmbientUnitForm_restrict
    {I J : StandardIntersectionIndex n} (h : I.val ⊆ J.val) :
    ambientStandardCechRestriction R n 0 h (hyperplaneAmbientUnitForm R n I) =
      hyperplaneAmbientUnitForm R n J := by
  unfold ambientStandardCechRestriction hyperplaneAmbientUnitForm
  rw [formMapOfHom_exact_wedge]
  congr 1
  funext k
  exact Fin.elim0 k

/-- Empty wedges are closed, proved by the actual unit-logarithmic-wedge
closedness theorem in degree zero. This works also for the zero ring. -/
theorem hyperplaneAmbientUnitForm_closed (I : StandardIntersectionIndex n) :
    exteriorDerivative R (StandardIntersectionRing R n I.val)
      (standardIntersectionPolynomial R n I) 0
      (hyperplaneAmbientUnitForm R n I) = 0 := by
  have he : hyperplaneAmbientUnitForm R n I =
      standardIntersectionLogarithmicRatioWedge R n I
        (StandardIntersectionIndex.anchor I) (StandardIntersectionIndex.anchor_mem I)
          0 (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) := by
    unfold hyperplaneAmbientUnitForm standardIntersectionLogarithmicRatioWedge
    congr 1
    funext k
    exact Fin.elim0 k
  rw [he]
  exact standardIntersectionLogarithmicRatioWedge_closed R n I _ _ _ _ _

/-- The chartwise literal unit in bidegree `(0,0)`. -/
def hyperplaneAmbientUnitRow : AmbientStandardCechForms R n 0 0 :=
  fun I => hyperplaneAmbientUnitForm R n I.val

@[simp] theorem hyperplaneAmbientUnitRow_delta :
    ambientStandardCechDelta R n 0 0 (hyperplaneAmbientUnitRow R n) = 0 := by
  classical
  funext I
  change ambientStandardCechDelta R n 0 0 (hyperplaneAmbientUnitRow R n) I =
    (0 : Forms R (StandardIntersectionRing R n I.val.val) 0)
  obtain ⟨i, j, hij, hI⟩ := Finset.card_eq_two.mp I.property
  have hp (i j : Fin (n + 1)) (hij : i < j) :
      ambientStandardCechDelta R n 0 0 (hyperplaneAmbientUnitRow R n)
        (FiniteOrderedCech.Index.pair i j hij) = 0 := by
    letI : ∀ J : StandardIntersectionIndex n,
        Module R (Forms R (StandardIntersectionRing R n J.val) 0) :=
      fun J => coefficientModule R (StandardIntersectionRing R n J.val) 0
    have hpair := FiniteOrderedCech.delta_zero_pair R
      (fun J : StandardIntersectionIndex n =>
        Forms R (StandardIntersectionRing R n J.val) 0)
      (fun hIJ => ambientStandardCechRestriction R n 0 hIJ)
      (hyperplaneAmbientUnitRow R n) i j hij
    refine hpair.trans ?_
    change ambientStandardCechRestriction R n 0 _ (hyperplaneAmbientUnitForm R n _) -
      ambientStandardCechRestriction R n 0 _ (hyperplaneAmbientUnitForm R n _) = 0
    exact (congrArg₂ (fun x y => x - y)
      (hyperplaneAmbientUnitForm_restrict R n
        (FiniteOrderedCech.Index.singleton_subset_pair_right i j hij))
      (hyperplaneAmbientUnitForm_restrict R n
        (FiniteOrderedCech.Index.singleton_subset_pair_left i j hij))).trans
          (sub_self _)
  rcases lt_or_gt_of_ne hij with h | h
  · have he : I = FiniteOrderedCech.Index.pair i j h := Subtype.ext (Subtype.ext hI)
    subst I
    exact hp i j h
  · have he : I = FiniteOrderedCech.Index.pair j i h := by
      apply Subtype.ext
      apply Subtype.ext
      change I.val.val = {j, i}
      rw [hI, Finset.pair_comm]
    subst I
    exact hp j i h

@[simp] theorem hyperplaneAmbientUnitRow_derivative :
    ambientStandardCechExteriorDerivative R n 0 0 (hyperplaneAmbientUnitRow R n) = 0 := by
  funext I
  exact hyperplaneAmbientUnitForm_closed R n I.val

/-- The literal unit as a cycle of the actual ambient total complex. -/
def hyperplaneUnitTotalCycle :
    LinearMap.ker ((ambientStandardCechTotalComplex R n 0).d 0 1).hom :=
  ⟨hyperplaneAmbientUnitRow R n, by
    rw [LinearMap.mem_ker, ambientStandardCechTotalComplex_d]
    change ambientStandardCechTotalDifferential R n 0 0
      (hyperplaneAmbientUnitRow R n) = 0
    rw [ambientStandardCechTotalDifferential_zero,
      hyperplaneAmbientUnitRow_delta, hyperplaneAmbientUnitRow_derivative]
    simp only [smul_zero] <;> rfl⟩

def hyperplaneUnitTotalClass :
    (ambientStandardCechTotalComplex R n 0).homology 0 :=
  cochainClass (ambientStandardCechTotalComplex R n 0) 0 (hyperplaneUnitTotalCycle R n)

/-- Evaluation at chart zero followed by the original Laurent constant
coefficient. It is defined for every projective dimension, including zero. -/
def hyperplaneUnitCochainCoefficient :
    AmbientStandardCechTotalForms R n 0 0 →ₗ[R] R := by
  let I : StandardCechIndex n 0 := FiniteOrderedCech.Index.singleton 0
  exact (standardLaurentConstantCoefficient R n).comp
    ((standardIntersectionToLaurent R n I.val.val).toLinearMap.comp
      (((exteriorPower.zeroEquiv (StandardIntersectionRing R n I.val.val)
        (KaehlerDifferential R
          (StandardIntersectionRing R n I.val.val))).toLinearMap.restrictScalars R).comp
          (LinearMap.proj I)))

@[simp] theorem hyperplaneUnitCochainCoefficient_unit :
    hyperplaneUnitCochainCoefficient R n (hyperplaneUnitTotalCycle R n).val = 1 := by
  change (standardIntersectionToLaurent R n
    (FiniteOrderedCech.Index.singleton (0 : Fin (n + 1))).val.val
      (exteriorPower.zeroEquiv _ _ (exteriorPower.ιMulti _ 0 _))).coeff 0 = 1
  rw [exteriorPower.zeroEquiv_ιMulti, map_one] <;> simp

/-- The degree-zero total coefficient descends because the degree-zero incoming
map of a natural-number-indexed cochain complex is zero. -/
def hyperplaneUnitTotalCoefficient :
    (ambientStandardCechTotalComplex R n 0).homology 0 →ₗ[R] R :=
  hyperplaneHomologyDesc R (ambientStandardCechTotalComplex R n 0) 0
    (hyperplaneUnitCochainCoefficient R n) (by
      intro y
      rw [(ambientStandardCechTotalComplex R n 0).shape 0 0 (by simp)] <;> simp)

@[simp] theorem hyperplaneUnitTotalCoefficient_unit :
    hyperplaneUnitTotalCoefficient R n (hyperplaneUnitTotalClass R n) = 1 := by
  unfold hyperplaneUnitTotalCoefficient hyperplaneUnitTotalClass
  exact (hyperplaneHomologyDesc_cochainClass R
    (ambientStandardCechTotalComplex R n 0) 0
    (hyperplaneUnitCochainCoefficient R n) _
    (hyperplaneUnitTotalCycle R n)).trans
      (hyperplaneUnitCochainCoefficient_unit R n)

/-- The actual degree-zero total unit is a primitive generator for every n,
including n = 0 and every commutative coefficient ring. -/
theorem hyperplaneUnitTotalClass_bijective :
    Function.Bijective
      (LinearMap.toSpanSingleton R
        ((ambientStandardCechTotalComplex R n 0).homology 0)
          (hyperplaneUnitTotalClass R n)) := by
  let f := hyperplaneUnitTotalCoefficient R n
  have hv : f (hyperplaneUnitTotalClass R n) = 1 :=
    hyperplaneUnitTotalCoefficient_unit R n
  obtain ⟨B⟩ := exists_basis_ambientStandardCechTotal_homology R n 0
  have B' : Module.Basis (Fin 1) R
      ((ambientStandardCechTotalComplex R n 0).homology 0) := by
    simpa using B
  constructor
  · intro c d hcd
    have hh := congrArg f hcd
    change f (c • hyperplaneUnitTotalClass R n) =
      f (d • hyperplaneUnitTotalClass R n) at hh
    simpa only [map_smul, hv, smul_eq_mul, mul_one] using hh
  · intro x
    refine ⟨f x, ?_⟩
    exact (rankOne_generator R B' (hyperplaneUnitTotalClass R n) f hv x).symm

def hyperplaneUnitTotalEquiv :
    R ≃ₗ[R] (ambientStandardCechTotalComplex R n 0).homology 0 :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton R _ (hyperplaneUnitTotalClass R n))
    (hyperplaneUnitTotalClass_bijective R n)

@[simp] theorem hyperplaneUnitTotalEquiv_apply (r : R) :
    hyperplaneUnitTotalEquiv R n r = r • hyperplaneUnitTotalClass R n := rfl

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry
open Projective.Hypersurface Projective.DifferentialForms

variable (R : Type) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

/-- The affine comparison sends the literal empty wedge to the sheaf unit. -/
theorem projectiveChartSections_hyperplaneUnit (I : StandardIntersectionIndex n) :
    (projectiveChartSections R n I 0).symm (hyperplaneAmbientUnitForm R n I) =
      sheafExteriorUnit (cotangentSheaf (toBase R n))
        (op (projectiveAffineInclusion R n I).opensRange) := by
  have hh := omegaChartSections_symm_generator (toBase R n)
    (projectiveAffineInclusion R n I) (projectiveAffineInclusion_toBase R n I)
    0 (1 : StandardIntersectionRing R n I.val) (fun k => Fin.elim0 k)
  simp only [map_one, one_smul] at hh
  rw [sheafExteriorUnit_section]
  refine hh.trans ?_
  congr 1
  funext k
  exact Fin.elim0 k

/-- The ordered section comparison sends the chartwise empty wedge to the
actual degree-zero section-DGA unit on each intersection. -/
theorem projectiveRowComponents_hyperplaneUnit :
    projectiveRowComponents R n 0 0 (hyperplaneAmbientUnitRow R n) =
      (fun J => (deRhamSectionDGA (toBase R n)).unit
        (inter (projectiveOrderedCover R n) J)) := by
  funext J
  change (projectiveOrderedTransport R n J.val 0).symm
    ((projectiveChartSections R n J.val 0).symm
      (hyperplaneAmbientUnitForm R n J.val)) = _
  rw [projectiveChartSections_hyperplaneUnit]
  change (omega (toBase R n) 0).val.map
    (eqToHom (((projectiveAffineInclusion_range R n J.val).trans
      (Finset.inf_eq_iInf J.val.val (projectiveCover R n)).symm).symm)).op
    (sheafExteriorUnit (cotangentSheaf (toBase R n))
      (op (projectiveAffineInclusion R n J.val).opensRange)) = _
  exact sheafExteriorUnit_restrict (cotangentSheaf (toBase R n)) _

/-- Literal comparison of the degree-zero cycle with the accepted Cech unit. -/
theorem projectiveDeRhamCechIso_hyperplaneUnit :
    (projectiveDeRhamCechIso R n).hom.f 0 (hyperplaneUnitTotalCycle R n).val =
      cechUnitCochain (projectiveOrderedCover R n) (deRhamSectionDGA (toBase R n)) := by
  have hh := projectiveDeRhamCechIso_hyperplaneInject R n 0 0 0 rfl
    (hyperplaneAmbientUnitRow R n)
  rw [hyperplaneTotalInject_head, ambientStandardCechTotalHead_zero,
    projectiveRowComponents_hyperplaneUnit] at hh
  exact hh

theorem hyperplaneUnitTotalClass_eq_projectiveTotalUnit :
    hyperplaneUnitTotalClass R n = projectiveTotalUnit R n := by
  apply (HomologicalComplex.homologyMapIso (projectiveDeRhamCechIso R n) 0).toLinearEquiv.injective
  change HomologicalComplex.homologyMap (projectiveDeRhamCechIso R n).hom 0
      (cochainClass (ambientStandardCechTotalComplex R n 0) 0
        (hyperplaneUnitTotalCycle R n)) =
    (HomologicalComplex.homologyMapIso (projectiveDeRhamCechIso R n) 0).hom
      ((HomologicalComplex.homologyMapIso (projectiveDeRhamCechIso R n) 0).inv
        (cechHUnit (projectiveOrderedCover R n) (deRhamSectionDGA (toBase R n))))
  rw [ModuleCat.hom_inv_apply, cochainClass_naturality]
  unfold cechHUnit
  apply congrArg (cochainClass (cech (projectiveOrderedCover R n) (deRham (toBase R n))) 0)
  apply Subtype.ext
  exact projectiveDeRhamCechIso_hyperplaneUnit R n

theorem projectiveDeRhamComparison_hyperplaneUnit :
    (projectiveDeRhamComparison R n 0).hom (hyperplaneUnitTotalClass R n) =
      hyperHUnit (deRhamSectionDGA (toBase R n)) := by
  rw [hyperplaneUnitTotalClass_eq_projectiveTotalUnit,
    projectiveDeRhamComparison_unit]

/-- An equivalence with the literal raw geometric class as its specified
forward generator. Degree zero uses the actual unit; positive degrees use the
unchanged ordered ratio wedge and total primitivity. -/
def rawHyperplaneEquiv (j : Nat) (hj : j ≤ n) :
    R ≃ₗ[R] HdR (toBase R n) (2 * j) := by
  cases j with
  | zero =>
      exact (hyperplaneUnitTotalEquiv R n).trans
        (projectiveDeRhamComparison R n 0).toLinearEquiv
  | succ q =>
      cases n with
      | zero => omega
      | succ n =>
          exact (hyperplaneRawTotalEquiv R n q hj).trans
            (projectiveDeRhamComparison R (n + 1) (2 * (q + 1))).toLinearEquiv

@[simp] theorem rawHyperplaneEquiv_apply (j : Nat) (hj : j ≤ n) (r : R) :
    rawHyperplaneEquiv R n j hj r = r • rawHyperplaneClass R n j := by
  cases j with
  | zero =>
      change (projectiveDeRhamComparison R n 0).hom
        (r • hyperplaneUnitTotalClass R n) =
          r • hyperHUnit (deRhamSectionDGA (toBase R n))
      rw [map_smul, projectiveDeRhamComparison_hyperplaneUnit]
  | succ q =>
      cases n with
      | zero => omega
      | succ n =>
          change (projectiveDeRhamComparison R (n + 1) (2 * (q + 1))).hom
            (r • hyperplaneRawTotalClass R (n + 1) q) =
            r • (projectiveDeRhamComparison R (n + 1) (2 * (q + 1))).hom
              (hyperplaneRawTotalClass R (n + 1) q)
          exact map_smul _ _ _

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

open CategoryTheory Projective.Hypersurface

variable (R : Type) [CommRing R] (n : Nat)

/-- The sign is a scalar in `R`; the division is solely in `Nat`. -/
def hyperplanePowerSign (j : Nat) : R :=
  (-1 : R) ^ (j * (j - 1) / 2)

@[simp] theorem hyperplanePowerSign_zero : hyperplanePowerSign R 0 = 1 := by
  simp [hyperplanePowerSign]

@[simp] theorem hyperplanePowerSign_one : hyperplanePowerSign R 1 = 1 := by
  simp [hyperplanePowerSign]

theorem hyperplanePowerSign_succ (j : Nat) :
    hyperplanePowerSign R (j + 1) = hyperplanePowerSign R j * (-1 : R) ^ j := by
  unfold hyperplanePowerSign
  rw [Nat.triangle_succ, pow_add]

theorem hyperplanePowerSign_mul_self (j : Nat) :
    hyperplanePowerSign R j * hyperplanePowerSign R j = 1 := by
  unfold hyperplanePowerSign
  rw [← mul_pow]
  simp

/-- This unit exists in characteristic two and in the zero ring as well. -/
def hyperplanePowerSignUnit (j : Nat) : Rˣ where
  val := hyperplanePowerSign R j
  inv := hyperplanePowerSign R j
  val_inv := hyperplanePowerSign_mul_self R j
  inv_val := hyperplanePowerSign_mul_self R j

@[simp] theorem hyperplanePowerSignUnit_val (j : Nat) :
    (hyperplanePowerSignUnit R j : R) = hyperplanePowerSign R j := rfl

section Powers

variable {R} {T : TopCat.{0}} {K : RSheafComplex R T}

/-- The first degree-two power is the input class, with the constructed transports. -/
theorem hyperplane_cupPowerTwo_one (A : SectionDGA K) (x : HyperH K 2) :
    cupPowerTwo A x 1 = x := by
  have hs := cupPowerTwo_succ A x 0
  rw [cupPowerTwo_zero] at hs
  exact hs.trans (hyperHCup_unit_left A 2 x)

end Powers

/-- The degree-one normalization comes from the dlog transition cocycle. -/
theorem projectiveHyperplane_eq_raw :
    projectiveHyperplane R n = rawHyperplaneClass R n 1 := by
  exact c1DR_projectiveO1 R n

/-- The cup powers have the signed normalization of the unchanged ordered raw wedge. -/
theorem projective_hyperplane_cupPower (j : Nat) (hj : j ≤ n) :
    cupPowerTwo (deRhamSectionDGA (toBase R n)) (projectiveHyperplane R n) j =
      ((-1 : R) ^ (j * (j - 1) / 2)) • rawHyperplaneClass R n j := by
  clear hj
  induction j with
  | zero => simp only [cupPowerTwo_zero, rawHyperplaneClass_zero,
      Nat.zero_mul, Nat.zero_div, pow_zero, one_smul]
  | succ j ih =>
      by_cases hj0 : j = 0
      · subst j
        simp only [Nat.zero_add, Nat.sub_self, Nat.mul_zero, Nat.zero_div,
          pow_zero, one_smul]
        exact (hyperplane_cupPowerTwo_one _ _).trans
          (projectiveHyperplane_eq_raw R n)
      · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
        have hprev := ih
        rw [cupPowerTwo_succ, hprev, projectiveHyperplane_eq_raw R n]
        simp only [map_smul, LinearMap.smul_apply]
        rw [rawHyperplaneClass_cup R n j 1 hjpos (by omega)]
        rw [smul_smul]
        congr 1
        simpa only [hyperplanePowerSign, Nat.mul_one] using
          (hyperplanePowerSign_succ R j).symm

/-- The zero case, including projective dimension zero. -/
theorem projective_hyperplane_cupPower_zero :
    cupPowerTwo (deRhamSectionDGA (toBase R n)) (projectiveHyperplane R n) 0 =
      hyperHUnit (deRhamSectionDGA (toBase R n)) :=
  cupPowerTwo_zero _ _

/-- The successor formula exposes the same degree transport as `cupPowerTwo`. -/
theorem projective_hyperplane_cupPower_succ (j : Nat) :
    cupPowerTwo (deRhamSectionDGA (toBase R n)) (projectiveHyperplane R n) (j + 1) =
      hyperHDegreeTransport (deRham (toBase R n))
        (by omega : 2 * j + 2 = 2 * (j + 1))
        (hyperHCup (deRhamSectionDGA (toBase R n)).toSectionPairing (2 * j) 2
          (cupPowerTwo (deRhamSectionDGA (toBase R n)) (projectiveHyperplane R n) j)
          (projectiveHyperplane R n)) :=
  cupPowerTwo_succ _ _ _

/-- The linear map whose bijectivity the geometric generator theorem asserts. -/
def projectiveEvenMap (j : Nat) : R →ₗ[R] HdR (toBase R n) (2 * j) :=
  LinearMap.toSpanSingleton R _
    (cupPowerTwo (deRhamSectionDGA (toBase R n)) (projectiveHyperplane R n) j)

@[simp] theorem projectiveEvenMap_apply (j : Nat) (r : R) :
    projectiveEvenMap R n j r =
      r • cupPowerTwo (deRhamSectionDGA (toBase R n)) (projectiveHyperplane R n) j := rfl

/-- Bijectivity uses the normalized TOTAL-cohomology equivalence for the raw class. -/
theorem projectiveEvenMap_bijective (j : Nat) (hj : j ≤ n) :
    Function.Bijective (projectiveEvenMap R n j) := by
  let e := rawHyperplaneEquiv R n j hj
  let s := hyperplanePowerSign R j
  have hs : s * s = 1 := hyperplanePowerSign_mul_self R j
  have hmap (r : R) : projectiveEvenMap R n j r = e (r * s) := by
    rw [projectiveEvenMap_apply, projective_hyperplane_cupPower R n j hj,
      rawHyperplaneEquiv_apply]
    exact smul_smul r s (rawHyperplaneClass R n j)
  constructor
  · intro r t h
    have hrt : r * s = t * s := e.injective (by simpa only [hmap] using h)
    calc
      r = (r * s) * s := by rw [mul_assoc, hs, mul_one]
      _ = (t * s) * s := congrArg (fun z => z * s) hrt
      _ = t := by rw [mul_assoc, hs, mul_one]
  · intro x
    refine ⟨e.symm x * s, ?_⟩
    rw [hmap, mul_assoc, hs, mul_one, LinearEquiv.apply_symm_apply]

/-- The forward map is definitionally `r ↦ r • h^j`, with `h = c1DR O(1)`. -/
def projectiveEven (j : Nat) (hj : j ≤ n) : R ≃ₗ[R] HdR (toBase R n) (2 * j) :=
  LinearEquiv.ofBijective (projectiveEvenMap R n j)
    (projectiveEvenMap_bijective R n j hj)

@[simp] theorem projectiveEven_apply (j : Nat) (hj : j ≤ n) (r : R) :
    projectiveEven R n j hj r =
      r • cupPowerTwo (deRhamSectionDGA (toBase R n))
        (c1DR (pX := toBase R n) (U := projectiveOrderedCover R n)
          (projectiveO1 R n) (projectiveDeRham_acyclic R n)) j := rfl

@[simp] theorem projectiveEven_one (j : Nat) (hj : j ≤ n) :
    projectiveEven R n j hj 1 =
      cupPowerTwo (deRhamSectionDGA (toBase R n)) (projectiveHyperplane R n) j := by
  rw [projectiveEven_apply, one_smul]
  rfl

end Projective.GeometricCohomology
