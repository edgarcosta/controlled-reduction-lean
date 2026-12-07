import PoleReduction.DifferentialForms.CommonResidue.GeometricGenericFiber
import PoleReduction.DifferentialForms.CommonResidue.GeometricLogSheaves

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
