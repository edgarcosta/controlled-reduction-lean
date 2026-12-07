import PoleReduction.DifferentialForms.CommonResidue.GeometricLogSheaves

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
