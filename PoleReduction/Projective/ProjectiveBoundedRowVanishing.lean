import PoleReduction.Projective.ProjectiveCartierData
import PoleReduction.Projective.IntegralStandardCechBoundedRows
import PoleReduction.DifferentialForms.SheafCartierTwist

/-! # Higher cohomology of the bounded Cartier-twisted rows on projective space -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Projective.Hypersurface Projective.DifferentialForms

namespace Projective.GeometricCohomology

set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Submodule.module

local instance (priority := 100) poleSectionModule {Y : Scheme}
    (M : Y.Modules) (V : Y.Opens) :
    Module (Y.presheaf.obj (op V)) (M.val.obj (op V)) := (M.val.obj (op V)).isModule

set_option maxHeartbeats 800000 in
-- The frame is linear over the affine section ring before restriction of scalars.
private def overFrameSections {Y : Scheme} {A : Type} [CommRing A]
    (pY : Y ⟶ Spec (.of A)) {M N : Y.Modules} (V : Y.Opens)
    (e : M.over V ≅ N.over V) : SecR pY M V ≃ₗ[A] SecR pY N V := by
  let B := op (Over.mk (𝟙 V))
  refine
    { toFun := fun x => e.hom.val.app B x
      invFun := fun x => e.inv.val.app B x
      left_inv := fun x => congrArg (fun g => g.val.app B x) e.hom_inv_id
      right_inv := fun x => congrArg (fun g => g.val.app B x) e.inv_hom_id
      map_add' := (e.hom.val.app B).hom.map_add
      map_smul' := ?_ }
  intro r x
  rw [baseLinear_smul, baseLinear_smul]
  exact (e.hom.val.app B).hom.map_smul _ _

variable (R : Type) [CommRing R] [IsDomain R] (n : Nat)
variable {d : Nat} (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)

local notation "X" => space R (n + 1)
local notation "pX" => toBase R (n + 1)
local notation "D" => projectiveCartierData R (n + 1) f hf hf0
local notation "U" I => projectiveCartierOpen R (n + 1) I

/-- The sheaf of relative forms of degree `q` with pole order at most `m` along `f = 0`. -/
def projectivePoleSheaf (q m : Nat) : (X).Modules :=
  sheafTensor (cartierTwist D m) (omega pX q)

local notation "P[" q "," m "]" => projectivePoleSheaf R n f hf hf0 q m
local notation "cover" => projectiveOrderedCover R (n + 1)
local notation "C[" q "," m "]" => Functor.obj (baseLinear pX) (P[q, m])

private def poleFrame (q m : Nat) (I : StandardIntersectionIndex (n + 1)) :
    (P[q, m]).over (U I).val ≅ (omega pX q).over (U I).val :=
  cartierTensorFrame D (omega pX q) (U I)
    (projectiveCartierRingEquiv R (n + 1) I (standardIntersectionEquation R _ f hf I))
    (equationIdeal_on_intersection R (n + 1) f hf I)
    (projectiveCartierEquation_regular R (n + 1) f hf hf0 I) m

private def poleFrameSections (q m : Nat) (I : StandardIntersectionIndex (n + 1)) :
    SecR pX (omega pX q) (U I).val ≃ₗ[R] SecR pX (P[q, m]) (U I).val :=
  overFrameSections pX (U I).val (poleFrame R n f hf hf0 q m I).symm

private def poleChartSections (q m : Nat) (I : StandardIntersectionIndex (n + 1)) :
    Forms R (StandardIntersectionRing R (n + 1) I.val) q ≃ₗ[R]
      SecR pX (P[q, m]) (U I).val :=
  (projectiveCartierForms R (n + 1) I q).trans (poleFrameSections R n f hf hf0 q m I)

set_option maxHeartbeats 1600000 in
-- The two frame evaluations use different section rings on the overlapping opens.
private theorem poleChartSections_restrict (q m : Nat)
    {I J : StandardIntersectionIndex (n + 1)} (h : I.val ⊆ J.val)
    (w : Forms R (StandardIntersectionRing R (n + 1) I.val) q) :
    (P[q, m]).val.map (homOfLE (projectiveCartierOpen_le R (n + 1) h)).op
      (poleChartSections R n f hf hf0 q m I w) =
      poleChartSections R n f hf hf0 q m J
        (standardIntersectionTwistedFormRestriction R (n + 1) (d * m) q h w) := by
  let e := projectiveCartierRingEquiv R (n + 1) J
  let u := standardIntersectionEquationUnit R (n + 1) d h
  let v := Units.map e.toMonoidHom u
  have hv : (X).presheaf.map (homOfLE (projectiveCartierOpen_le R (n + 1) h)).op
      (projectiveCartierRingEquiv R (n + 1) I (standardIntersectionEquation R _ f hf I)) =
      v.val * e (standardIntersectionEquation R _ f hf J) := by
    rw [projectiveCartierRingEquiv_restrict, standardIntersectionMap_equation, map_mul]
    rfl
  have ht := cartierTensorFrame_inv_restrict D (omega pX q) (U I)
    (projectiveCartierRingEquiv R (n + 1) I (standardIntersectionEquation R _ f hf I))
    (equationIdeal_on_intersection R (n + 1) f hf I)
    (projectiveCartierEquation_regular R (n + 1) f hf hf0 I) m (U J)
    (projectiveCartierOpen_le R (n + 1) h)
    (e (standardIntersectionEquation R _ f hf J))
    (equationIdeal_on_intersection R (n + 1) f hf J)
    (projectiveCartierEquation_regular R (n + 1) f hf hf0 J)
    v hv (projectiveCartierForms R (n + 1) I q w)
  refine ht.trans (congrArg (poleFrameSections R n f hf hf0 q m J) ?_)
  rw [projectiveCartierForms_restrict R (n + 1) h q w]
  change v.inv ^ m • (show (omega pX q).val.obj (op (U J).val) from _) =
    projectiveCartierForms R (n + 1) J q
    ((↑(standardIntersectionCoordinateUnit R (n + 1) J I.anchor J.anchor
      (h I.anchor_mem) J.anchor_mem)⁻¹ : StandardIntersectionRing R (n + 1) J.val) ^ (d * m) •
      ambientStandardCechRestriction R (n + 1) q h w)
  rw [projectiveCartierForms_smul]
  congr 1
  change e (↑u⁻¹ : StandardIntersectionRing R (n + 1) J.val) ^ m = _
  rw [← map_pow]
  congr 1
  simp only [u, standardIntersectionEquationUnit, Units.inv_pow_eq_pow_inv, pow_mul]

omit [IsDomain R] in
private theorem cartierOpen_eq_inter (I : StandardIntersectionIndex (n + 1)) :
    (U I).val = I.val.inf (cover).opens :=
  (projectiveCartierOpen_eq R (n + 1) I).trans
    (Finset.inf_eq_iInf I.val (projectiveCover R (n + 1))).symm

private def poleOrderedTransport (q m : Nat) (I : StandardIntersectionIndex (n + 1)) :
    OrderedSections.coefficients cover (C[q, m]) I ≃ₗ[R] SecR pX (P[q, m]) (U I).val :=
  (((C[q, m]).obj.mapIso (eqToIso (cartierOpen_eq_inter R n I)).op).toLinearEquiv)

private def poleOrderedSections (q m : Nat) (I : StandardIntersectionIndex (n + 1)) :
    Forms R (StandardIntersectionRing R (n + 1) I.val) q ≃ₗ[R]
      OrderedSections.coefficients cover (C[q, m]) I :=
  (poleChartSections R n f hf hf0 q m I).trans
    (poleOrderedTransport R n f hf hf0 q m I).symm

private theorem poleOrderedSections_restrict (q m : Nat)
    {I J : StandardIntersectionIndex (n + 1)} (h : I.val ⊆ J.val)
    (w : Forms R (StandardIntersectionRing R (n + 1) I.val) q) :
    OrderedSections.restrict cover (C[q, m]) h (poleOrderedSections R n f hf hf0 q m I w) =
      poleOrderedSections R n f hf hf0 q m J
        (standardIntersectionTwistedFormRestriction R (n + 1) (d * m) q h w) :=
  (projectiveSectionTransportInverseRestriction R (C[q, m]).obj
    (cartierOpen_eq_inter R n I) (cartierOpen_eq_inter R n J)
    (projectiveCartierOpen_le R (n + 1) h) (OrderedSections.inter_le cover h)
    (poleChartSections R n f hf hf0 q m I w)).trans
    (congrArg (poleOrderedTransport R n f hf hf0 q m J).symm
      (poleChartSections_restrict R n f hf hf0 q m h w))

set_option maxHeartbeats 1600000 in
-- The explicit cochains and the sheaf cochains use the same intersection indices.
private def poleOrderedIso (q m : Nat) :
    twistedStandardCechRow R n (d * m) q ≅ OrderedSections.complex cover (C[q, m]) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun a => (LinearEquiv.piCongrRight (fun J : StandardCechIndex (n + 1) a =>
      poleOrderedSections R n f hf hf0 q m J.val)).toModuleIso) (by
    rintro a b (rfl : a + 1 = b)
    simp only [twistedStandardCechRow, linearCochainComplex_d]
    dsimp only [OrderedSections.complex]
    rw [CochainComplex.of_d]
    apply ModuleCat.hom_ext
    exact (FiniteOrderedCech.delta_map R
      (fun I => Forms R (StandardIntersectionRing R (n + 1) I.val) q)
      (fun h => standardIntersectionTwistedFormRestriction R (n + 1) (d * m) q h)
      (OrderedSections.coefficients cover (C[q, m]))
      (OrderedSections.restrict cover (C[q, m]))
      (fun I => (poleOrderedSections R n f hf hf0 q m I).toLinearMap)
      (fun h w => poleOrderedSections_restrict R n f hf hf0 q m h w) a))

private theorem poleIntersection_acyclic (q m : Nat) (I : StandardIntersectionIndex (n + 1))
    (a : Nat) (ha : 0 < a) :
    Subsingleton (Sheaf.H.{0} ((moduleSheafToAbelian (U I).val.toScheme).obj
      ((P[q, m]).restrict (U I).val.ι)) a) := by
  let V := (U I).val
  let t := Scheme.Modules.overFunctorEquiv V
  let e := (t.app (P[q, m])).symm ≪≫
    (Scheme.Modules.overEquiv V).functor.mapIso (poleFrame R n f hf hf0 q m I) ≪≫
    t.app (omega pX q)
  have h : Subsingleton (Sheaf.H.{0} ((moduleSheafToAbelian V.toScheme).obj
      ((omega pX q).restrict V.ι)) a) := by
    exact (congrArg (fun W : (X).Opens => Subsingleton (Sheaf.H.{0}
      ((moduleSheafToAbelian W.toScheme).obj ((omega pX q).restrict W.ι)) a))
        (projectiveCartierOpen_eq R (n + 1) I)).mpr
      (projectiveIntersection_ext_acyclic R (n + 1) I q a ha)
  exact (sheafHCongr ((moduleSheafToAbelian V.toScheme).mapIso e) a).injective.subsingleton

set_option maxHeartbeats 1600000 in
-- Restriction to a cover intersection changes the space indexing sheaf cohomology.
private theorem poleRowAcyclic (q m : Nat) : AcyclicOn cover (degreeZero (C[q, m])) := by
  intro k b J a ha
  by_cases hk : k = 0
  · subst k
    change Subsingleton (SheafH (R := R) (T := TopCat.of (inter cover J))
      (((inter cover J).sheafRestrict (C := ModuleCat R)).obj (C[q, m])) a)
    rw [show inter cover J = (U J.val).val from (cartierOpen_eq_inter R n J.val).symm]
    let V := (U J.val).val
    let e : SheafH (R := R) (T := TopCat.of V)
        ((V.sheafRestrict (C := ModuleCat R)).obj (C[q, m])) a ≃+
        Sheaf.H.{0} ((moduleSheafToAbelian V.toScheme).obj ((P[q, m]).restrict V.ι)) a :=
      (godementSheafHComparison (R := R) (T := TopCat.of V) _ a).trans
        (sheafHCongr (moduleSheafOpenRestrictIso V (P[q, m])).symm a)
    let := poleIntersection_acyclic R n f hf hf0 q m J.val a ha
    exact e.injective.subsingleton
  · apply projectiveIntrinsicHZero
    exact ((inter cover J).sheafRestrict (C := ModuleCat R)).map_isZero
      (HomologicalComplex.isZero_single_obj_X _ _ _ k hk)

/-- The fixed-pole row computes the actual cohomology of the Cartier-twisted forms. -/
def projectivePoleSheafComparison (q m a : Nat) :
    (integralStandardCechPoleRow R n f hf q m).homology a ≅ SheafH (C[q, m]) a :=
  HomologicalComplex.homologyMapIso
    ((twistedStandardCechPoleRowIso R n f hf hf0 q m).symm ≪≫
      poleOrderedIso R n f hf hf0 q m ≪≫ projectiveRowOrdinaryTotalIso cover (C[q, m])) a ≪≫
    cechComparison cover (degreeZero (C[q, m])) (poleRowAcyclic R n f hf hf0 q m) a

/-- Positive cohomology vanishes for the sheaf of `q`-forms with pole order at most `q`. -/
theorem projective_bounded_row_vanishing (hd : 0 < d) (q a : Nat) (ha : 0 < a) :
    Subsingleton (SheafH (C[q, q]) a) :=
  ModuleCat.isZero_iff_subsingleton.mp
    ((integralStandardCechBoundedRow_homology_isZero R n f hf hf0 hd q a ha).of_iso
      (projectivePoleSheafComparison R n f hf hf0 q q a).symm)

end Projective.GeometricCohomology
