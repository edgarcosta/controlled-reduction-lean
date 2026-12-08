import PoleReduction.DifferentialForms.CommonResidue.GeometricGenericFiber
import PoleReduction.DifferentialForms.CommonResidue.GeometricLogSheaves
import PoleReduction.DifferentialForms.CommonResidue.GeometricLogSections

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Projective.CommonResidue Projective.CommonResidue.GeometricSNC
local infixr:80 " THEN " => CategoryStruct.comp
local infixl:68 " JOIN " => Max.max

namespace GenericGeometryInputTests

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
  (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

theorem scheme_value : (genericPair G K).X = pullback G.toBase (scalarExtension R K) := rfl

theorem labels_value : (genericPair G K).J = G.J := rfl

theorem boundary_value (j : G.J) :
    (genericPair G K).boundary j = (G.boundary j).comap (genericProjection G K) := rfl

theorem transverse_value :
    (genericPair G K).transverse = G.transverse.comap (genericProjection G K) := rfl

theorem boundary_over_dimension (s : Finset G.J) (h : n < s.card) :
    IsEmpty ((s.sup (genericPair G K).boundary).subscheme) := by
  rcases (genericPair G K).boundaryStrata s with hdim | empty
  next => exact False.elim (Nat.not_le_of_gt h hdim.1)
  next => exact empty

theorem transverse_at_dimension (s : Finset G.J) (h : n <= s.card) :
    IsEmpty ((s.sup (genericPair G K).boundary JOIN (genericPair G K).transverse).subscheme) := by
  rcases (genericPair G K).transverseStrata s with hdim | empty
  next =>
    have hi : s.card + 1 <= n := hdim.1
    omega
  next => exact empty

theorem boundary_empty_indices :
    (genericBoundaryStratumIso G K (Finset.empty : Finset G.J)).hom THEN
      pullback.snd _ _ =
    closedInclusion ((Finset.empty : Finset G.J).sup (genericPair G K).boundary) THEN
      genericToBase G K := genericBoundaryStratum_snd G K _

theorem open_value (U : G.X.affineOpens) :
    (genericOpen G K U).val = TopologicalSpace.Opens.comap (genericProjection G K).base.hom U.val :=
  genericOpen_val G K U

theorem open_projection (U : G.X.affineOpens) :
    (genericOpenIso G K U).hom THEN pullback.fst _ _ THEN openInclusion U.val =
      openInclusion (genericOpen G K U).val THEN genericProjection G K :=
  genericOpen_fst G K U

theorem empty_divisor_pullback :
    CartierIdeal (genericPair G K).X
      ((Top.top : G.X.IdealSheafData).comap (genericProjection G K)) :=
  cartierIdeal_flat_pullback (genericProjection G K) Top.top
    (AlgebraicGeometry.zeroCartierData G.X).property

theorem empty_open :
    (genericOpen G K (Subtype.mk Bot.bot (isAffineOpen_bot G.X))).val = Bot.bot := by
  ext x
  rfl

theorem function_value (U : G.X.affineOpens) (a : AffineSections G.X U) :
    genericOpenFunctionMap G K U a = ((genericProjection G K).app U.val).hom a := rfl

theorem boundary_first_projection (s : Finset G.J) :
    (genericBoundaryStratumIso G K s).hom THEN pullback.fst _ _ THEN
      closedInclusion (s.sup G.boundary) =
    closedInclusion (s.sup (genericPair G K).boundary) THEN genericProjection G K :=
  genericBoundaryStratum_fst G K s

theorem transverse_first_projection (s : Finset G.J) :
    (genericTransverseStratumIso G K s).hom THEN pullback.fst _ _ THEN
      closedInclusion (s.sup G.boundary JOIN G.transverse) =
    closedInclusion (s.sup (genericPair G K).boundary JOIN (genericPair G K).transverse)
      THEN genericProjection G K :=
  genericTransverseStratum_fst G K s

theorem transverse_second_projection (s : Finset G.J) :
    (genericTransverseStratumIso G K s).hom THEN pullback.snd _ _ =
    closedInclusion (s.sup (genericPair G K).boundary JOIN (genericPair G K).transverse)
      THEN genericToBase G K :=
  genericTransverseStratum_snd G K s

theorem boundary_strata (s : Finset G.J) :
    Or (And (s.card <= n) (SmoothOfRelativeDimension (n - s.card)
        (closedInclusion (s.sup (genericPair G K).boundary) THEN genericToBase G K)))
      (IsEmpty ((s.sup (genericPair G K).boundary).subscheme)) :=
  (genericPair G K).boundaryStrata s

theorem transverse_strata (s : Finset G.J) :
    Or (And (s.card + 1 <= n) (SmoothOfRelativeDimension (n - (s.card + 1))
        (closedInclusion (s.sup (genericPair G K).boundary JOIN (genericPair G K).transverse)
          THEN genericToBase G K)))
      (IsEmpty ((s.sup (genericPair G K).boundary JOIN (genericPair G K).transverse).subscheme)) :=
  (genericPair G K).transverseStrata s

local instance sectionAlgebra (U : G.X.affineOpens) : Algebra R (AffineSections G.X U) :=
  (baseOn (beta G) U).toAlgebra

theorem function_tensor (U : G.X.affineOpens) (a : AffineSections G.X U) :
    genericOpenTensorEquiv G K U (genericOpenFunctionMap G K U a) =
      TensorProduct.tmul R (1 : K) a :=
  genericOpenTensorEquiv_function G K U a

theorem scalar_tensor (U : G.X.affineOpens) (k : K) :
    genericOpenTensorEquiv G K U
      (baseOn (beta (genericPair G K)) (genericOpen G K U) k) =
      TensorProduct.tmul R k (1 : AffineSections G.X U) :=
  genericOpenTensorEquiv_scalar G K U k

theorem empty_open_tensor :
    let U : G.X.affineOpens := Subtype.mk Bot.bot (isAffineOpen_bot G.X)
    letI : Algebra R (AffineSections G.X U) := (baseOn (beta G) U).toAlgebra
    Nonempty (RingEquiv (AffineSections (genericPair G K).X (genericOpen G K U))
      (TensorProduct R K (AffineSections G.X U))) := by
  dsimp only
  exact Nonempty.intro (genericOpenTensorEquiv G K _)

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem tensor_first_projection (U : G.X.affineOpens) :
    (genericOpenTensorSpecIso G K U).hom THEN (genericOpenIso G K U).hom THEN
      pullback.fst _ _ =
    Spec.map (CommRingCat.ofHom
      (algebraMap (AffineSections G.X U) (TensorProduct R K (AffineSections G.X U)))) THEN
        U.property.isoSpec.inv :=
  genericOpenTensorSpecIso_fst G K U

theorem tensor_second_projection (U : G.X.affineOpens) :
    (genericOpenTensorSpecIso G K U).hom THEN (genericOpenIso G K U).hom THEN
      pullback.snd _ _ =
    Spec.map (CommRingCat.ofHom (algebraMap K (TensorProduct R K (AffineSections G.X U)))) :=
  genericOpenTensorSpecIso_snd G K U

theorem open_second_projection (U : G.X.affineOpens) :
    (genericOpenIso G K U).hom THEN pullback.snd _ _ =
      openInclusion (genericOpen G K U).val THEN genericToBase G K :=
  genericOpen_snd G K U

end GenericGeometryInputTests


/-! Pair constructors retain the actual labelled ideals, including empty and unit cases. -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Projective.CommonResidue.GeometricSNC

namespace PairConstructorInputTests

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

theorem twist_ideal : (pairTwistData G).val = G.transverse := rfl

theorem boundary_labels : (pairLogBoundary G).J = G.J := rfl

theorem boundary_component (j : G.J) :
    ((pairLogBoundary G).component j).val = G.boundary j := rfl

theorem boundary_union :
    iInf (fun j => ((pairLogBoundary G).component j).val) = iInf G.boundary := rfl

theorem augmented_labels : (pairAugmentedBoundary G).J = Option G.J := rfl

theorem augmented_transverse :
    ((pairAugmentedBoundary G).component none).val = G.transverse := rfl

theorem augmented_boundary (j : G.J) :
    ((pairAugmentedBoundary G).component (some j)).val = G.boundary j := rfl

theorem augmented_union :
    iInf (fun j => ((pairAugmentedBoundary G).component j).val) =
      Min.min G.transverse (iInf G.boundary) := by
  exact iInf_option (fun j : Option G.J => ((pairAugmentedBoundary G).component j).val)

theorem closed_boundary_cartier (j : G.J) :
    CartierIdeal G.transverse.subscheme
      ((G.boundary j).comap (closedInclusion G.transverse)) :=
  divisor_boundaryCartier G j

theorem divisor_labels : (pairDivisorBoundary G).J = G.J := rfl

theorem divisor_component (j : G.J) :
    ((pairDivisorBoundary G).component j).val =
      (G.boundary j).comap (closedInclusion G.transverse) := rfl

theorem divisor_unit_component (j : G.J) (h : G.boundary j = Top.top) :
    ((pairDivisorBoundary G).component j).val = Top.top := by
  rw [divisor_component, h, Scheme.IdealSheafData.comap_top]

theorem divisor_union :
    iInf (fun j => ((pairDivisorBoundary G).component j).val) =
      iInf (fun j => (G.boundary j).comap (closedInclusion G.transverse)) := rfl

theorem divisor_stratum (s : Finset G.J) :
    s.sup (fun j => ((pairDivisorBoundary G).component j).val) =
      (s.sup G.boundary).comap (closedInclusion G.transverse) := by
  classical
  change s.sup (fun j => (G.boundary j).comap (closedInclusion G.transverse)) = _
  induction s using Finset.induction_on with
  | empty => simp [Scheme.IdealSheafData.comap_bot]
  | @insert j s hj ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Scheme.IdealSheafData.comap_sup, ih]

theorem empty_boundary [IsEmpty G.J] : IsEmpty (pairLogBoundary G).J := by
  change IsEmpty G.J
  infer_instance

theorem empty_boundary_union [IsEmpty G.J] :
    iInf (fun j => ((pairLogBoundary G).component j).val) = Top.top := by
  change iInf G.boundary = Top.top
  simp

theorem empty_divisor (h : G.transverse = Top.top) :
    IsEmpty (pairTwistData G).val.subscheme := by
  change IsEmpty G.transverse.subscheme
  rw [h]
  infer_instance

end PairConstructorInputTests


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



section LogarithmicInclusionPartB

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory Opposite
open Projective.CommonResidue.GeometricSNC
open Projective.GeometricCohomology

local instance partBTestSectionModule {X : Scheme} (F : X.Modules)
    (W : X.Opens) : Module (X.presheaf.obj (op W)) (F.val.obj (op W)) :=
  (F.val.obj (op W)).isModule

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (U V : G.X.affineOpens) (h : V.val <= U.val)
variable (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (q s : Nat)

#check (chartRestriction G h C C' :
  LocalChartMap (localChart G U C) (localChart G V C'))

#check (chartRestriction_phi G h C C' :
  forall a : (localChart G U C).P,
    (chartRestriction G h C C').phi a = G.X.presheaf.map (homOfLE h).op a)

#check (chartRestriction_target G h C C' : forall (i : Fin C.r) (j : Fin C'.r),
  (chartRestriction G h C C').boundary.target i = some j <-> C'.labels j = C.labels i)

#check (adaptedTwistFrame_restrict G h C C' s :
  (cartierTwist (pairTwistData G) s).val.map (homOfLE h).op
      (adaptedTwistFrame G U C s) =
    SMul.smul ((Inv.inv (chartRestriction G h C C').transverseUnit).val ^ s)
      (adaptedTwistFrame G V C' s))

#check (chartMMap_restrict G h C C' q : forall a : LocalM (localChart G U C) q,
  (M G q).presheaf.map (homOfLE h).op (chartMMap G U C q a) =
    chartMMap G V C' q ((chartRestriction G h C C').pullM q a))

#check (chartPoleMap_restrict G h C C' q s : forall a : LocalM (localChart G U C) q,
  (PoleSheaf G q s).presheaf.map (homOfLE h).op (chartPoleMap G U C q s a) =
    chartPoleMap G V C' q s
      (SMul.smul ((Inv.inv (chartRestriction G h C C').transverseUnit).val ^ s)
        ((chartRestriction G h C C').pullM q a)))

#check (chartEMap_restrict G h C C' q : forall x : LocalE (localChart G U C) q,
  (E G q).presheaf.map (homOfLE h).op (chartEMap G U C q x) =
    chartEMap G V C' q ((chartRestriction G h C C').pullE q x))

#check (chartLMap_restrict G h C C' q : forall x : LocalL (localChart G U C) q,
  (L G q).presheaf.map (homOfLE h).op (chartLMap G U C q x) =
    chartLMap G V C' q ((chartRestriction G h C C').pullLog q x))

#check (logToESheaf G q : Quiver.Hom (L G q) (E G q))

#check (logToE G U.val q :
  LinearMap (RingHom.id R) (LS G U.val q) (ES G U.val q))

#check (logToE_apply G U.val q : forall x : LS G U.val q,
  logToE G U.val q x = (logToESheaf G q).app U.val x)

#check (chart_logToE G U C q : forall a : LocalL (localChart G U C) q,
  logToE G U.val q (chartLMap G U C q a) = chartEMap G U C q a.val)

#check (poleToE_natural G h q s : forall a : PS G U.val q s,
  (E G q).presheaf.map (homOfLE h).op (poleToE G U.val q s a) =
    poleToE G V.val q s ((PoleSheaf G q s).presheaf.map (homOfLE h).op a))

#check (logToE_natural G h q : forall a : LS G U.val q,
  (E G q).presheaf.map (homOfLE h).op (logToE G U.val q a) =
    logToE G V.val q ((L G q).presheaf.map (homOfLE h).op a))

#check (poleToE_range_succ G U q s :
  LinearMap.range (poleToE G U.val q s) <=
    LinearMap.range (poleToE G U.val q (s + 1)))

#check (logToE_injective G U q : Function.Injective (logToE G U.val q))

#check (poleToE_injective G U q s : Function.Injective (poleToE G U.val q s))

variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

#check (MK G K q : (genericPair G K).X.Modules)
#check (LKSheaf G K q : (genericPair G K).X.Modules)
#check (EKSheaf G K q : (genericPair G K).X.Modules)
#check (NK G K q : (genericPair G K).X.Modules)
#check (PoleSheafK G K q s : (genericPair G K).X.Modules)
#check (MSK G K U q : Type)
#check (LSK G K U q : Type)
#check (ESK G K U q : Type)
#check (NSK G K U q : Type)
#check (PSK G K U q s : Type)

example : LinearMap (RingHom.id K) (LSK G K U q) (ESK G K U q) :=
  logToE (genericPair G K) (genericOpen G K U).val q

example : Function.Injective
    (show LinearMap (RingHom.id K) (LSK G K U q) (ESK G K U q) from
      logToE (genericPair G K) (genericOpen G K U).val q) :=
  logToE_injective (genericPair G K) (genericOpen G K U) q

end LogarithmicInclusionPartB


/-! Audit every public construction and comparison used by the residue theorem. -/
#print axioms Projective.CommonResidue.GeometricSNC.pairTwistData
#print axioms Projective.CommonResidue.GeometricSNC.pairLogBoundary
#print axioms Projective.CommonResidue.GeometricSNC.pairAugmentedBoundary
#print axioms Projective.CommonResidue.GeometricSNC.pairDivisorBoundary
#print axioms Projective.CommonResidue.GeometricSNC.divisor_boundaryCartier
#print axioms Projective.CommonResidue.GeometricSNC.M
#print axioms Projective.CommonResidue.GeometricSNC.L
#print axioms Projective.CommonResidue.GeometricSNC.divisorLogSheaf
#print axioms Projective.CommonResidue.GeometricSNC.N
#print axioms Projective.CommonResidue.GeometricSNC.PoleSheaf
#print axioms Projective.CommonResidue.GeometricSNC.poleTransition
#print axioms Projective.CommonResidue.GeometricSNC.poleDiagram
#print axioms Projective.CommonResidue.GeometricSNC.E
#print axioms Projective.CommonResidue.GeometricSNC.poleToESheaf
#print axioms Projective.CommonResidue.GeometricSNC.MS
#print axioms Projective.CommonResidue.GeometricSNC.LS
#print axioms Projective.CommonResidue.GeometricSNC.NS
#print axioms Projective.CommonResidue.GeometricSNC.ES
#print axioms Projective.CommonResidue.GeometricSNC.PS
#print axioms Projective.CommonResidue.GeometricSNC.poleToE
#print axioms Projective.CommonResidue.GeometricSNC.poleToE_apply
#print axioms Projective.CommonResidue.GeometricSNC.poleToE_succ
#print axioms Projective.CommonResidue.GeometricSNC.adaptedLogFrame
#print axioms Projective.CommonResidue.GeometricSNC.adaptedLogSlot
#print axioms Projective.CommonResidue.GeometricSNC.adaptedLogWedgeSection
#print axioms Projective.CommonResidue.GeometricSNC.adaptedTwistFrame
#print axioms Projective.CommonResidue.GeometricSNC.adaptedTransverseFrame
#print axioms Projective.CommonResidue.GeometricSNC.transverseLogSection
#print axioms Projective.CommonResidue.GeometricSNC.regToLSheaf
#print axioms Projective.CommonResidue.GeometricSNC.leftWedgeL
#print axioms Projective.CommonResidue.GeometricSNC.cartierTwist_fromSpecFrame
#print axioms Projective.CommonResidue.GeometricSNC.chartMMap
#print axioms Projective.CommonResidue.GeometricSNC.chartMMap_bijective
#print axioms Projective.CommonResidue.GeometricSNC.chartMMap_smul
#print axioms Projective.CommonResidue.GeometricSNC.chartMMap_generator
#print axioms Projective.CommonResidue.GeometricSNC.chartPoleMap
#print axioms Projective.CommonResidue.GeometricSNC.chartPoleMap_bijective
#print axioms Projective.CommonResidue.GeometricSNC.chartPoleMap_smul
#print axioms Projective.CommonResidue.GeometricSNC.chartPoleMap_generator
#print axioms Projective.CommonResidue.GeometricSNC.chartEMap
#print axioms Projective.CommonResidue.GeometricSNC.chartEMap_bijective
#print axioms Projective.CommonResidue.GeometricSNC.chartEMap_smul
#print axioms Projective.CommonResidue.GeometricSNC.chart_poleToE
#print axioms Projective.CommonResidue.GeometricSNC.chartLMap
#print axioms Projective.CommonResidue.GeometricSNC.chartLMap_bijective
#print axioms Projective.CommonResidue.GeometricSNC.chartLMap_smul
#print axioms Projective.CommonResidue.GeometricSNC.chartLMap_reg
#print axioms Projective.CommonResidue.GeometricSNC.chartLMap_logWedge
#print axioms Projective.CommonResidue.GeometricSNC.chartNMap
#print axioms Projective.CommonResidue.GeometricSNC.chartNMap_bijective
#print axioms Projective.CommonResidue.GeometricSNC.chartNMap_smul
#print axioms Projective.CommonResidue.GeometricSNC.chartRestriction
#print axioms Projective.CommonResidue.GeometricSNC.chartRestriction_phi
#print axioms Projective.CommonResidue.GeometricSNC.chartRestriction_target
#print axioms Projective.CommonResidue.GeometricSNC.adaptedTwistFrame_restrict
#print axioms Projective.CommonResidue.GeometricSNC.chartMMap_restrict
#print axioms Projective.CommonResidue.GeometricSNC.chartPoleMap_restrict
#print axioms Projective.CommonResidue.GeometricSNC.chartEMap_restrict
#print axioms Projective.CommonResidue.GeometricSNC.chartLMap_restrict
#print axioms Projective.CommonResidue.GeometricSNC.logToESheaf
#print axioms Projective.CommonResidue.GeometricSNC.logToE
#print axioms Projective.CommonResidue.GeometricSNC.logToE_apply
#print axioms Projective.CommonResidue.GeometricSNC.chart_logToE
#print axioms Projective.CommonResidue.GeometricSNC.poleToE_natural
#print axioms Projective.CommonResidue.GeometricSNC.logToE_natural
#print axioms Projective.CommonResidue.GeometricSNC.poleToE_range_succ
#print axioms Projective.CommonResidue.GeometricSNC.logToE_injective
#print axioms Projective.CommonResidue.GeometricSNC.poleToE_injective
#print axioms Projective.CommonResidue.GeometricSNC.MK
#print axioms Projective.CommonResidue.GeometricSNC.LKSheaf
#print axioms Projective.CommonResidue.GeometricSNC.EKSheaf
#print axioms Projective.CommonResidue.GeometricSNC.NK
#print axioms Projective.CommonResidue.GeometricSNC.PoleSheafK
#print axioms Projective.CommonResidue.GeometricSNC.MSK
#print axioms Projective.CommonResidue.GeometricSNC.LSK
#print axioms Projective.CommonResidue.GeometricSNC.ESK
#print axioms Projective.CommonResidue.GeometricSNC.NSK
#print axioms Projective.CommonResidue.GeometricSNC.PSK
#print axioms Projective.CommonResidue.GeometricSNC.scalarExtension
#print axioms Projective.CommonResidue.GeometricSNC.genericScheme
#print axioms Projective.CommonResidue.GeometricSNC.genericProjection
#print axioms Projective.CommonResidue.GeometricSNC.genericToBase
#print axioms Projective.CommonResidue.GeometricSNC.generic_base_square
#print axioms Projective.CommonResidue.GeometricSNC.cartierIdeal_flat_pullback
#print axioms Projective.CommonResidue.GeometricSNC.scalarExtension_flat
#print axioms Projective.CommonResidue.GeometricSNC.genericProjection_flat
#print axioms Projective.CommonResidue.GeometricSNC.genericPair
#print axioms Projective.CommonResidue.GeometricSNC.genericPair_X
#print axioms Projective.CommonResidue.GeometricSNC.genericPair_boundary
#print axioms Projective.CommonResidue.GeometricSNC.genericPair_transverse
#print axioms Projective.CommonResidue.GeometricSNC.genericBoundaryStratumIso
#print axioms Projective.CommonResidue.GeometricSNC.genericTransverseStratumIso
#print axioms Projective.CommonResidue.GeometricSNC.genericBoundaryStratum_fst
#print axioms Projective.CommonResidue.GeometricSNC.genericTransverseStratum_fst
#print axioms Projective.CommonResidue.GeometricSNC.genericBoundaryStratum_snd
#print axioms Projective.CommonResidue.GeometricSNC.genericTransverseStratum_snd
#print axioms Projective.CommonResidue.GeometricSNC.genericOpen
#print axioms Projective.CommonResidue.GeometricSNC.genericOpen_val
#print axioms Projective.CommonResidue.GeometricSNC.genericOpen_mono
#print axioms Projective.CommonResidue.GeometricSNC.genericOpenIso
#print axioms Projective.CommonResidue.GeometricSNC.genericOpen_fst
#print axioms Projective.CommonResidue.GeometricSNC.genericOpenFunctionMap
#print axioms Projective.CommonResidue.GeometricSNC.genericOpenTensorSpecIso
#print axioms Projective.CommonResidue.GeometricSNC.genericOpenTensorEquiv
#print axioms Projective.CommonResidue.GeometricSNC.genericOpenTensorSpecIso_fst
#print axioms Projective.CommonResidue.GeometricSNC.genericOpenTensorSpecIso_snd
#print axioms Projective.CommonResidue.GeometricSNC.genericOpenTensorEquiv_function
#print axioms Projective.CommonResidue.GeometricSNC.genericOpenTensorEquiv_scalar
#print axioms Projective.CommonResidue.GeometricSNC.genericOpen_snd
#print axioms Projective.CommonResidue.GeometricSNC.functionSMul
#print axioms Projective.CommonResidue.GeometricSNC.LocalDivRing
#print axioms Projective.CommonResidue.GeometricSNC.AffineDivisorSections
#print axioms Projective.CommonResidue.GeometricSNC.affineDivisorSectionsAlgebra
#print axioms Projective.CommonResidue.GeometricSNC.restrictFunctionToD
#print axioms Projective.CommonResidue.GeometricSNC.divisorRingMap
#print axioms Projective.CommonResidue.GeometricSNC.divisorRingMap_mk
#print axioms Projective.CommonResidue.GeometricSNC.divisorRingMap_bijective
#print axioms Projective.CommonResidue.GeometricSNC.regularToDivisorSheaf
#print axioms Projective.CommonResidue.GeometricSNC.adaptedDivisorAffineOpen
#print axioms Projective.CommonResidue.GeometricSNC.adaptedDivisorLogFrame
#print axioms Projective.CommonResidue.GeometricSNC.adaptedDivisorLogFrame_label
#print axioms Projective.CommonResidue.GeometricSNC.adaptedDivisorLogFrame_value
#print axioms Projective.CommonResidue.GeometricSNC.adaptedDivisorLogSlot
#print axioms Projective.CommonResidue.GeometricSNC.adaptedDivisorLogWedgeSection
#print axioms Projective.CommonResidue.GeometricSNC.chartNMap_generator
#print axioms Projective.CommonResidue.GeometricSNC.regularToDivisorSheaf_generator
#print axioms Projective.CommonResidue.GeometricSNC.chartNMap_quotient
#print axioms Projective.CommonResidue.GeometricSNC.chartMFromSpecIso
#print axioms Projective.CommonResidue.GeometricSNC.chartPoleFromSpecIso
#print axioms Projective.CommonResidue.GeometricSNC.chartEFromSpecIso
#print axioms Projective.CommonResidue.GeometricSNC.chartLFromSpecIso
#print axioms Projective.CommonResidue.GeometricSNC.divisorFromSpecModel
#print axioms Projective.CommonResidue.GeometricSNC.divisorFromSpecIso
#print axioms Projective.CommonResidue.GeometricSNC.adaptedDivisorEquation
#print axioms Projective.CommonResidue.GeometricSNC.divisorLogSectionEquiv
#print axioms Projective.CommonResidue.GeometricSNC.logCotangentSection
#print axioms Projective.CommonResidue.GeometricSNC.logCotangentSection_d
#print axioms Projective.CommonResidue.GeometricSNC.logCotangentSection_dlog
#print axioms Projective.CommonResidue.GeometricSNC.chartMMap_wedge
#print axioms Projective.CommonResidue.GeometricSNC.augmentedLogFormsEquiv
#print axioms Projective.CommonResidue.GeometricSNC.augmentedLogCotangentSection
#print axioms Projective.CommonResidue.GeometricSNC.augmentedLogCotangentSection_d
#print axioms Projective.CommonResidue.GeometricSNC.augmentedLogCotangentSection_dlog_some
#print axioms Projective.CommonResidue.GeometricSNC.augmentedLogCotangentSection_dlog_none
#print axioms Projective.CommonResidue.GeometricSNC.chartLMap_augmented_wedge
#print axioms Projective.CommonResidue.GeometricSNC.augmentedLogFormsEquiv_d
#print axioms Projective.CommonResidue.GeometricSNC.affineFromSpec_image_eq
#print axioms Projective.CommonResidue.GeometricSNC.affineRestrictionTopEquiv
#print axioms Projective.CommonResidue.GeometricSNC.affineRestrictionTopEquiv_apply
#print axioms Projective.CommonResidue.GeometricSNC.affineBasicSections
#print axioms Projective.CommonResidue.GeometricSNC.affineRestrictionBasicOpenEquiv
#print axioms Projective.CommonResidue.GeometricSNC.affineBasicRestriction
#print axioms Projective.CommonResidue.GeometricSNC.affineRestrictionTop_basic
#print axioms Projective.CommonResidue.GeometricSNC.affineSections_isLocalizedModule

/- Axiom audit of named section-local instance declarations. -/
#print axioms Projective.CommonResidue.GeometricSNC.adaptedBaseAlgebra
#print axioms Projective.CommonResidue.GeometricSNC.poleBaseAlgebra
#print axioms Projective.CommonResidue.GeometricSNC.affineWedgeSectionsModule
#print axioms Projective.CommonResidue.GeometricSNC.adaptedLSectionsModule
#print axioms Projective.CommonResidue.GeometricSNC.adaptedLBaseAlgebra
#print axioms Projective.CommonResidue.GeometricSNC.adaptedNBaseAlgebra
#print axioms Projective.CommonResidue.GeometricSNC.bSectionModule
#print axioms Projective.CommonResidue.GeometricSNC.bAdaptedAlgebra
#print axioms Projective.CommonResidue.GeometricSNC.partBSquaresSectionsModule
#print axioms Projective.CommonResidue.GeometricSNC.affineSectionsAlgebra
#print axioms Projective.CommonResidue.GeometricSNC.genericSectionsAlgebra

/- Full public types, with implicit hypotheses exposed. -/
#check @Projective.CommonResidue.GeometricSNC.functionSMul
#check @Projective.CommonResidue.GeometricSNC.divisorRingMap
#check @Projective.CommonResidue.GeometricSNC.divisorRingMap_mk
#check @Projective.CommonResidue.GeometricSNC.divisorRingMap_bijective
#check @Projective.CommonResidue.GeometricSNC.pairTwistData
#check @Projective.CommonResidue.GeometricSNC.pairLogBoundary
#check @Projective.CommonResidue.GeometricSNC.pairAugmentedBoundary
#check @Projective.CommonResidue.GeometricSNC.pairDivisorBoundary
#check @Projective.CommonResidue.GeometricSNC.divisor_boundaryCartier
#check @Projective.CommonResidue.GeometricSNC.M
#check @Projective.CommonResidue.GeometricSNC.L
#check @Projective.CommonResidue.GeometricSNC.divisorLogSheaf
#check @Projective.CommonResidue.GeometricSNC.N
#check @Projective.CommonResidue.GeometricSNC.PoleSheaf
#check @Projective.CommonResidue.GeometricSNC.poleTransition
#check @Projective.CommonResidue.GeometricSNC.poleDiagram
#check @Projective.CommonResidue.GeometricSNC.E
#check @Projective.CommonResidue.GeometricSNC.poleToESheaf
#check @Projective.CommonResidue.GeometricSNC.MS
#check @Projective.CommonResidue.GeometricSNC.LS
#check @Projective.CommonResidue.GeometricSNC.NS
#check @Projective.CommonResidue.GeometricSNC.ES
#check @Projective.CommonResidue.GeometricSNC.PS
#check @Projective.CommonResidue.GeometricSNC.poleToE
#check @Projective.CommonResidue.GeometricSNC.poleToE_apply
#check @Projective.CommonResidue.GeometricSNC.poleToE_succ
#check @Projective.CommonResidue.GeometricSNC.adaptedLogFrame
#check @Projective.CommonResidue.GeometricSNC.adaptedLogSlot
#check @Projective.CommonResidue.GeometricSNC.adaptedLogWedgeSection
#check @Projective.CommonResidue.GeometricSNC.adaptedTwistFrame
#check @Projective.CommonResidue.GeometricSNC.adaptedTransverseFrame
#check @Projective.CommonResidue.GeometricSNC.transverseLogSection
#check @Projective.CommonResidue.GeometricSNC.regToLSheaf
#check @Projective.CommonResidue.GeometricSNC.leftWedgeL
#check @Projective.CommonResidue.GeometricSNC.cartierTwist_fromSpecFrame
#check @Projective.CommonResidue.GeometricSNC.chartMMap
#check @Projective.CommonResidue.GeometricSNC.chartMMap_bijective
#check @Projective.CommonResidue.GeometricSNC.chartMMap_smul
#check @Projective.CommonResidue.GeometricSNC.chartMMap_generator
#check @Projective.CommonResidue.GeometricSNC.chartPoleMap
#check @Projective.CommonResidue.GeometricSNC.chartPoleMap_bijective
#check @Projective.CommonResidue.GeometricSNC.chartPoleMap_smul
#check @Projective.CommonResidue.GeometricSNC.chartPoleMap_generator
#check @Projective.CommonResidue.GeometricSNC.chartEMap
#check @Projective.CommonResidue.GeometricSNC.chartEMap_bijective
#check @Projective.CommonResidue.GeometricSNC.chartEMap_smul
#check @Projective.CommonResidue.GeometricSNC.chart_poleToE
#check @Projective.CommonResidue.GeometricSNC.chartLMap
#check @Projective.CommonResidue.GeometricSNC.chartLMap_bijective
#check @Projective.CommonResidue.GeometricSNC.chartLMap_smul
#check @Projective.CommonResidue.GeometricSNC.chartLMap_reg
#check @Projective.CommonResidue.GeometricSNC.chartLMap_logWedge
#check @Projective.CommonResidue.GeometricSNC.chartNMap
#check @Projective.CommonResidue.GeometricSNC.chartNMap_bijective
#check @Projective.CommonResidue.GeometricSNC.chartNMap_smul
#check @Projective.CommonResidue.GeometricSNC.chartRestriction
#check @Projective.CommonResidue.GeometricSNC.chartRestriction_phi
#check @Projective.CommonResidue.GeometricSNC.chartRestriction_target
#check @Projective.CommonResidue.GeometricSNC.adaptedTwistFrame_restrict
#check @Projective.CommonResidue.GeometricSNC.chartMMap_restrict
#check @Projective.CommonResidue.GeometricSNC.chartPoleMap_restrict
#check @Projective.CommonResidue.GeometricSNC.chartEMap_restrict
#check @Projective.CommonResidue.GeometricSNC.chartLMap_restrict
#check @Projective.CommonResidue.GeometricSNC.logToESheaf
#check @Projective.CommonResidue.GeometricSNC.logToE
#check @Projective.CommonResidue.GeometricSNC.logToE_apply
#check @Projective.CommonResidue.GeometricSNC.chart_logToE
#check @Projective.CommonResidue.GeometricSNC.poleToE_natural
#check @Projective.CommonResidue.GeometricSNC.logToE_natural
#check @Projective.CommonResidue.GeometricSNC.poleToE_range_succ
#check @Projective.CommonResidue.GeometricSNC.logToE_injective
#check @Projective.CommonResidue.GeometricSNC.poleToE_injective
#check @Projective.CommonResidue.GeometricSNC.MK
#check @Projective.CommonResidue.GeometricSNC.LKSheaf
#check @Projective.CommonResidue.GeometricSNC.EKSheaf
#check @Projective.CommonResidue.GeometricSNC.NK
#check @Projective.CommonResidue.GeometricSNC.PoleSheafK
#check @Projective.CommonResidue.GeometricSNC.MSK
#check @Projective.CommonResidue.GeometricSNC.LSK
#check @Projective.CommonResidue.GeometricSNC.ESK
#check @Projective.CommonResidue.GeometricSNC.NSK
#check @Projective.CommonResidue.GeometricSNC.PSK
#check @Projective.CommonResidue.GeometricSNC.scalarExtension
#check @Projective.CommonResidue.GeometricSNC.genericScheme
#check @Projective.CommonResidue.GeometricSNC.genericProjection
#check @Projective.CommonResidue.GeometricSNC.genericToBase
#check @Projective.CommonResidue.GeometricSNC.generic_base_square
#check @Projective.CommonResidue.GeometricSNC.cartierIdeal_flat_pullback
#check @Projective.CommonResidue.GeometricSNC.scalarExtension_flat
#check @Projective.CommonResidue.GeometricSNC.genericProjection_flat
#check @Projective.CommonResidue.GeometricSNC.genericPair
#check @Projective.CommonResidue.GeometricSNC.genericPair_X
#check @Projective.CommonResidue.GeometricSNC.genericPair_boundary
#check @Projective.CommonResidue.GeometricSNC.genericPair_transverse
#check @Projective.CommonResidue.GeometricSNC.genericBoundaryStratumIso
#check @Projective.CommonResidue.GeometricSNC.genericTransverseStratumIso
#check @Projective.CommonResidue.GeometricSNC.genericBoundaryStratum_fst
#check @Projective.CommonResidue.GeometricSNC.genericTransverseStratum_fst
#check @Projective.CommonResidue.GeometricSNC.genericBoundaryStratum_snd
#check @Projective.CommonResidue.GeometricSNC.genericTransverseStratum_snd
#check @Projective.CommonResidue.GeometricSNC.genericOpen
#check @Projective.CommonResidue.GeometricSNC.genericOpen_val
#check @Projective.CommonResidue.GeometricSNC.genericOpen_mono
#check @Projective.CommonResidue.GeometricSNC.genericOpenIso
#check @Projective.CommonResidue.GeometricSNC.genericOpen_fst
#check @Projective.CommonResidue.GeometricSNC.genericOpenFunctionMap
#check @Projective.CommonResidue.GeometricSNC.genericOpenTensorSpecIso
#check @Projective.CommonResidue.GeometricSNC.genericOpenTensorEquiv
#check @Projective.CommonResidue.GeometricSNC.genericOpenTensorSpecIso_fst
#check @Projective.CommonResidue.GeometricSNC.genericOpenTensorSpecIso_snd
#check @Projective.CommonResidue.GeometricSNC.genericOpenTensorEquiv_function
#check @Projective.CommonResidue.GeometricSNC.genericOpenTensorEquiv_scalar
#check @Projective.CommonResidue.GeometricSNC.genericOpen_snd
#check @Projective.CommonResidue.GeometricSNC.LocalDivRing
#check @Projective.CommonResidue.GeometricSNC.AffineDivisorSections
#check @Projective.CommonResidue.GeometricSNC.affineDivisorSectionsAlgebra
#check @Projective.CommonResidue.GeometricSNC.restrictFunctionToD
#check @Projective.CommonResidue.GeometricSNC.regularToDivisorSheaf
#check @Projective.CommonResidue.GeometricSNC.adaptedDivisorAffineOpen
#check @Projective.CommonResidue.GeometricSNC.adaptedDivisorLogFrame
#check @Projective.CommonResidue.GeometricSNC.adaptedDivisorLogFrame_label
#check @Projective.CommonResidue.GeometricSNC.adaptedDivisorLogFrame_value
#check @Projective.CommonResidue.GeometricSNC.adaptedDivisorLogSlot
#check @Projective.CommonResidue.GeometricSNC.adaptedDivisorLogWedgeSection
#check @Projective.CommonResidue.GeometricSNC.chartNMap_generator
#check @Projective.CommonResidue.GeometricSNC.regularToDivisorSheaf_generator
#check @Projective.CommonResidue.GeometricSNC.chartNMap_quotient
#check @Projective.CommonResidue.GeometricSNC.chartMFromSpecIso
#check @Projective.CommonResidue.GeometricSNC.chartPoleFromSpecIso
#check @Projective.CommonResidue.GeometricSNC.chartEFromSpecIso
#check @Projective.CommonResidue.GeometricSNC.chartLFromSpecIso
#check @Projective.CommonResidue.GeometricSNC.divisorFromSpecModel
#check @Projective.CommonResidue.GeometricSNC.divisorFromSpecIso
#check @Projective.CommonResidue.GeometricSNC.adaptedDivisorEquation
#check @Projective.CommonResidue.GeometricSNC.divisorLogSectionEquiv
#check @Projective.CommonResidue.GeometricSNC.logCotangentSection
#check @Projective.CommonResidue.GeometricSNC.logCotangentSection_d
#check @Projective.CommonResidue.GeometricSNC.logCotangentSection_dlog
#check @Projective.CommonResidue.GeometricSNC.chartMMap_wedge
#check @Projective.CommonResidue.GeometricSNC.augmentedLogFormsEquiv
#check @Projective.CommonResidue.GeometricSNC.augmentedLogCotangentSection
#check @Projective.CommonResidue.GeometricSNC.augmentedLogCotangentSection_d
#check @Projective.CommonResidue.GeometricSNC.augmentedLogCotangentSection_dlog_some
#check @Projective.CommonResidue.GeometricSNC.augmentedLogCotangentSection_dlog_none
#check @Projective.CommonResidue.GeometricSNC.chartLMap_augmented_wedge
#check @Projective.CommonResidue.GeometricSNC.augmentedLogFormsEquiv_d
#check @Projective.CommonResidue.GeometricSNC.affineFromSpec_image_eq
#check @Projective.CommonResidue.GeometricSNC.affineRestrictionTopEquiv
#check @Projective.CommonResidue.GeometricSNC.affineRestrictionTopEquiv_apply
#check @Projective.CommonResidue.GeometricSNC.affineBasicSections
#check @Projective.CommonResidue.GeometricSNC.affineRestrictionBasicOpenEquiv
#check @Projective.CommonResidue.GeometricSNC.affineBasicRestriction
#check @Projective.CommonResidue.GeometricSNC.affineRestrictionTop_basic
#check @Projective.CommonResidue.GeometricSNC.affineSections_isLocalizedModule
#check @Projective.CommonResidue.GeometricSNC.adaptedBaseAlgebra
#check @Projective.CommonResidue.GeometricSNC.poleBaseAlgebra
#check @Projective.CommonResidue.GeometricSNC.affineWedgeSectionsModule
#check @Projective.CommonResidue.GeometricSNC.adaptedLSectionsModule
#check @Projective.CommonResidue.GeometricSNC.adaptedLBaseAlgebra
#check @Projective.CommonResidue.GeometricSNC.adaptedNBaseAlgebra
#check @Projective.CommonResidue.GeometricSNC.bSectionModule
#check @Projective.CommonResidue.GeometricSNC.bAdaptedAlgebra
#check @Projective.CommonResidue.GeometricSNC.partBSquaresSectionsModule
#check @Projective.CommonResidue.GeometricSNC.affineSectionsAlgebra
#check @Projective.CommonResidue.GeometricSNC.genericSectionsAlgebra


/-! Exact applications of the remaining sheaf/chart target propositions. -/

section RequiredChartApplications

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open AlgebraicGeometry CategoryTheory Opposite
open Projective.CommonResidue.GeometricSNC Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (U : G.X.affineOpens) (C : AdaptedChartOn G U)

-- target-application: divisorLogSheaf
example (q : Nat) : G.transverse.subscheme.Modules :=
  divisorLogSheaf G q

-- target-application: N
example (q : Nat) : G.X.Modules :=
  N G q

-- target-application: poleTransition
example (q s : Nat) : Quiver.Hom (PoleSheaf G q s) (PoleSheaf G q (s + 1)) :=
  poleTransition G q s

-- target-application: poleDiagram
example (q : Nat) : CategoryTheory.Functor Nat G.X.Modules :=
  poleDiagram G q

-- target-application: poleToESheaf
example (q s : Nat) : Quiver.Hom (PoleSheaf G q s) (E G q) :=
  poleToESheaf G q s

-- target-application: MS
example (U : G.X.Opens) (q : Nat) : ModuleCat R :=
  MS G U q

-- target-application: NS
example (U : G.X.Opens) (q : Nat) : ModuleCat R :=
  NS G U q

-- target-application: poleToE_apply
example (U : G.X.Opens) (q s : Nat) (x : PS G U q s) :
    poleToE G U q s x = (poleToESheaf G q s).app U x :=
  poleToE_apply G U q s x

-- target-application: poleToE_succ
example (U : G.X.Opens) (q s : Nat) (x : PS G U q s) :
    poleToE G U q (s + 1) ((poleTransition G q s).app U x) = poleToE G U q s x :=
  poleToE_succ G U q s x

-- target-application: adaptedLogFrame
example (i : Fin C.r) : LogFrame (pairLogBoundary G) U.val :=
  adaptedLogFrame G U C i

-- target-application: adaptedLogSlot
example :
    Sum (AffineSections G.X U) (Fin C.r) ->
      (logCotangentSheaf G.toBase (pairLogBoundary G)).val.obj (op U.val) :=
  adaptedLogSlot G U C

-- target-application: adaptedLogWedgeSection
example (q : Nat) (a : AffineSections G.X U)
    (v : Fin q -> Sum (AffineSections G.X U) (Fin C.r)) :
    Sec G (omegaLog G.toBase (pairLogBoundary G) q) U.val :=
  adaptedLogWedgeSection G U C q a v

-- target-application: adaptedTransverseFrame
example : LogFrame (pairAugmentedBoundary G) U.val :=
  adaptedTransverseFrame G U C

-- target-application: transverseLogSection
example : (L G 1).val.obj (op U.val) :=
  transverseLogSection G U C

-- target-application: regToLSheaf
example (q : Nat) : Quiver.Hom (M G q) (L G q) :=
  regToLSheaf G q

-- target-application: leftWedgeL
example (W : G.X.Opens) (q : Nat) (w : (L G 1).val.obj (op W))
    (x : (L G q).val.obj (op W)) : (L G (q + 1)).val.obj (op W) :=
  leftWedgeL G W q w x

-- target-application: cartierTwist_fromSpecFrame
example {X : Scheme} (D : EffectiveCartierData X)
    (U : X.affineOpens) (t : X.presheaf.obj (op U.val))
    (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.val) => t * a))
    (s : Nat) :
    exists e : Iso ((cartierTwist D s).restrict U.property.fromSpec)
        (SheafOfModules.unit
          (Spec (CommRingCat.of (AffineSections X U))).ringCatSheaf),
      forall (V : (Spec (CommRingCat.of (AffineSections X U))).Opens)
        (hV : U.property.fromSpec.opensFunctor.obj V <= U.val)
        (x : ((cartierTwist D s).restrict U.property.fromSpec).val.obj (op V)),
        (show (Spec (CommRingCat.of (AffineSections X U))).presheaf.obj (op V) from
          e.hom.val.app (op V) x) =
        (U.property.fromSpec.appIso V).hom
          ((cartierTwist_affine D U t ht hreg s).hom.val.app
            (op (Over.mk (homOfLE hV)))
            (((cartierTwist D s).restrictAppIso U.property.fromSpec V).hom x)) :=
  cartierTwist_fromSpecFrame D U t ht hreg s

-- target-application: chartMMap_bijective
example (q : Nat) : Function.Bijective (chartMMap G U C q) :=
  chartMMap_bijective G U C q

-- target-application: chartMMap_smul
example (q : Nat) (a : AffineSections G.X U)
    (x : LocalM (localChart G U C) q) :
  chartMMap G U C q (SMul.smul a x) =
    functionSMul G (M G q) U a (chartMMap G U C q x) :=
  chartMMap_smul G U C q a x

-- target-application: chartMMap_generator
example (q : Nat) (a : AffineSections G.X U)
    (v : Fin q -> Sum (AffineSections G.X U) (Fin C.r)) :
    chartMMap G U C q
      (Projective.CommonResidue.weightedLogWedge R
        (localChart G U C).P (localChart G U C).y q a v) =
      adaptedLogWedgeSection G U C q a v :=
  chartMMap_generator G U C q a v

-- target-application: chartPoleMap_bijective
example (q s : Nat) :
  Function.Bijective (chartPoleMap G U C q s) :=
  chartPoleMap_bijective G U C q s

-- target-application: chartPoleMap_smul
example (q s : Nat) (a : AffineSections G.X U)
    (x : LocalM (localChart G U C) q) :
  chartPoleMap G U C q s (SMul.smul a x) =
    functionSMul G (PoleSheaf G q s) U a (chartPoleMap G U C q s x) :=
  chartPoleMap_smul G U C q s a x

-- target-application: chartPoleMap_generator
example (q s : Nat) (a : LocalM (localChart G U C) q) :
    chartPoleMap G U C q s a =
      sheafTensorSection (M G q) (cartierTwist (pairTwistData G) s) (op U.val)
        (chartMMap G U C q a) (adaptedTwistFrame G U C s) :=
  chartPoleMap_generator G U C q s a

-- target-application: chartEMap_bijective
example (q : Nat) : Function.Bijective (chartEMap G U C q) :=
  chartEMap_bijective G U C q

-- target-application: chartEMap_smul
example (q : Nat) (a : AffineSections G.X U)
    (x : LocalE (localChart G U C) q) :
    chartEMap G U C q (SMul.smul a x) =
      functionSMul G (E G q) U a (chartEMap G U C q x) :=
  chartEMap_smul G U C q a x

-- target-application: chart_poleToE
example (q s : Nat) (x : LocalM (localChart G U C) q) :
    poleToE G U.val q s (chartPoleMap G U C q s x) =
      chartEMap G U C q
        (Projective.CommonResidue.divide R
          (localChart G U C).P
          (Localization.Away (localChart G U C).t)
          (localChart G U C).y (localChart G U C).t q s x) :=
  chart_poleToE G U C q s x

-- target-application: chartLMap_bijective
example (q : Nat) : Function.Bijective (chartLMap G U C q) :=
  chartLMap_bijective G U C q

-- target-application: chartLMap_smul
example (q : Nat) (a : AffineSections G.X U)
    (x : LocalL (localChart G U C) q) :
    chartLMap G U C q (SMul.smul a x) =
      functionSMul G (L G q) U a (chartLMap G U C q x) :=
  chartLMap_smul G U C q a x

-- target-application: chartLMap_reg
example (q : Nat) (w : LocalM (localChart G U C) q)
    (hw : Membership.mem (LocalL (localChart G U C) q)
      (Projective.CommonResidue.reg R (localChart G U C).P
        (Localization.Away (localChart G U C).t) (localChart G U C).y q w)) :
    chartLMap G U C q (Subtype.mk _ hw) =
      (regToLSheaf G q).app U.val (chartMMap G U C q w) :=
  chartLMap_reg G U C q w hw

-- target-application: chartLMap_logWedge
example (q : Nat) (w : LocalM (localChart G U C) q)
    (hw : Membership.mem (LocalL (localChart G U C) (q + 1))
      (Projective.CommonResidue.logWedge R (localChart G U C).P
        (Localization.Away (localChart G U C).t) (localChart G U C).y
        (localChart G U C).t q w)) :
    chartLMap G U C (q + 1) (Subtype.mk _ hw) =
      leftWedgeL G U.val q (transverseLogSection G U C)
        ((regToLSheaf G q).app U.val (chartMMap G U C q w)) :=
  chartLMap_logWedge G U C q w hw

-- target-application: chartNMap
example (q : Nat) : LinearMap (RingHom.id R)
  (LocalN (localChart G U C) q) (NS G U.val q) :=
  chartNMap G U C q

-- target-application: chartNMap_bijective
example (q : Nat) : Function.Bijective (chartNMap G U C q) :=
  chartNMap_bijective G U C q

-- target-application: chartNMap_smul
example (q : Nat) (a : AffineSections G.X U)
    (x : LocalN (localChart G U C) q) :
    chartNMap G U C q (SMul.smul a x) =
      functionSMul G (N G q) U a (chartNMap G U C q x) :=
  chartNMap_smul G U C q a x

-- The slot equations retain the specified regular and logarithmic generators.
example (a : AffineSections G.X U) :
    adaptedLogSlot G U C (Sum.inl a) =
      logCotangentD G.toBase (pairLogBoundary G) (op U.val) a := rfl

example (i : Fin C.r) :
    adaptedLogSlot G U C (Sum.inr i) =
      logCotangentDlog G.toBase (pairLogBoundary G) (op U.val)
        (adaptedLogFrame G U C i) := rfl

end RequiredChartApplications
