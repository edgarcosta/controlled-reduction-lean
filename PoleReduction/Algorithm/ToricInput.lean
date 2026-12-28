import PoleReduction.Algorithm.CoefficientInput
import PoleReduction.Toric.ToricFaceFibers
import PoleReduction.Toric.NewtonVertices
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Laurent input and its coefficient lift

Integer inequalities and a bounding box describe the actual Newton polytope.
The specified Teichmuller lift preserves its support, its Newton polytope, and
its face equations modulo the prime. Normality is a separate input condition.
-/

namespace Projective.VerifiedAlgorithm

open Projective.Toric Projective.ToricChart
open scoped BigOperators Pointwise

/-- A Laurent equation with finite polytope data and geometric input conditions. -/
structure ToricInput (C : CoefficientInput) where
  N : Nat
  dimension_pos : 1 <= N
  characteristic_gt : max 2 N < C.p
  equation : AddMonoidAlgebra C.k (Fin N -> Int)
  facets : Nat
  facetNormal : Fin facets -> Fin N -> Int
  facetBound : Fin facets -> Int
  inequalities_valid : newtonPolytope equation =
    {x | forall j, dotProduct (exponentPoint (facetNormal j)) x <= (facetBound j : Real)}
  lower : Fin N -> Int
  upper : Fin N -> Int
  box_valid : forall x, Membership.mem (newtonPolytope equation) x ->
    forall i, (lower i : Real) <= x i /\ x i <= (upper i : Real)
  full_dimensional : affineSpan Real (newtonPolytope equation) =
    (Top.top : AffineSubspace Real (Fin N -> Real))
  special_nondegenerate : FaceNondegenerate equation
  normal : forall m : Nat, 0 < m -> forall v : Fin N -> Int,
    Membership.mem (HSMul.hSMul (m : Real) (newtonPolytope equation)) (exponentPoint v) ->
    exists terms : Fin m -> Fin N -> Int,
      (forall j, Membership.mem (newtonPolytope equation) (exponentPoint (terms j))) /\
        Finset.univ.sum terms = v

theorem ToricInput.unit_vertices {C : CoefficientInput} (I : ToricInput C)
    (v : Fin I.N -> Int) (hv : v ∈ I.equation.coeff.support)
    (_ : Membership.mem ((newtonPolytope I.equation).extremePoints Real) (exponentPoint v)) :
    IsUnit (I.equation.coeff v) :=
  isUnit_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)

/-- Apply the coefficient lift to the supplied finite Laurent polynomial. -/
noncomputable def toricLift {C : CoefficientInput} (I : ToricInput C) :
    AddMonoidAlgebra (WittVector C.p C.k) (Fin I.N -> Int) :=
  AddMonoidAlgebra.ofCoeff (coefficientLift C I.equation.coeff)

theorem toricLift_residue {C : CoefficientInput} (I : ToricInput C) :
    AddMonoidAlgebra.mapRingHom _ WittVector.constantCoeff (toricLift I) = I.equation := by
  ext v
  exact (coefficientLift_residue C I.equation.coeff).1 v

theorem toricLift_support {C : CoefficientInput} (I : ToricInput C) :
    (toricLift I).coeff.support = I.equation.coeff.support :=
  (coefficientLift_residue C I.equation.coeff).2

theorem toricLift_newton {C : CoefficientInput} (I : ToricInput C) :
    newtonPolytope (toricLift I) = newtonPolytope I.equation /\
      forall v, Membership.mem (toricLift I).coeff.support v ->
        Membership.mem ((newtonPolytope (toricLift I)).extremePoints Real) (exponentPoint v) ->
          IsUnit ((toricLift I).coeff v) := by
  constructor
  next => simp only [newtonPolytope, toricLift_support]
  next =>
    intro v hv _
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change Not (WittVector.constantCoeff ((coefficientLift C I.equation.coeff) v) = 0)
    rw [(coefficientLift_residue C I.equation.coeff).1 v]
    exact Finsupp.mem_support_iff.mp (by simpa only [toricLift_support] using hv)

theorem toricLift_initialForm_residue {C : CoefficientInput} (I : ToricInput C)
    (w : Fin I.N -> Int) :
    AddMonoidAlgebra.mapRingHom _ WittVector.constantCoeff (initialForm (toricLift I) w) =
      initialForm I.equation w := by
  have hface : faceSupport (toricLift I) w = faceSupport I.equation w := by
    simp only [faceSupport, toricLift_support]
  simp only [initialForm, map_sum, AddMonoidAlgebra.mapRingHom_single, hface]
  apply Finset.sum_congr rfl
  intro v _
  rw [show WittVector.constantCoeff ((toricLift I).coeff v) = I.equation.coeff v from
    (coefficientLift_residue C I.equation.coeff).1 v]

theorem toricLift_logDeriv_residue {C : CoefficientInput} (I : ToricInput C)
    (w : Fin I.N -> Int) (i : Fin I.N) :
    AddMonoidAlgebra.mapRingHom _ WittVector.constantCoeff
      (logDeriv i (initialForm (toricLift I) w)) = logDeriv i (initialForm I.equation w) := by
  ext v
  have h := congrArg (fun g => g.coeff v) (toricLift_initialForm_residue I w)
  simpa only [logDeriv, AddMonoidAlgebra.coeff_mapRingHom,
    AddMonoidAlgebra.coeff_ofCoeff, CHKToricRow.weighted, Finsupp.onFinset_apply, Pi.zero_apply,
    add_zero, Int.cast_add, Int.cast_zero, map_mul, map_intCast] using
    congrArg (fun c => (v i : C.k) * c) h

private theorem eval_residue {C : CoefficientInput} {N : Nat}
    (L : Type) [Field L] [Algebra C.k L] [Algebra (WittVector C.p C.k) L]
    (htower : forall r, algebraMap (WittVector C.p C.k) L r =
      algebraMap C.k L (WittVector.constantCoeff r))
    (z : Fin N -> Units L) (g : AddMonoidAlgebra (WittVector C.p C.k) (Fin N -> Int)) :
    CHK.evalAlgHom C.k L z (AddMonoidAlgebra.mapRingHom _ WittVector.constantCoeff g) =
      CHK.evalAlgHom (WittVector C.p C.k) L z g := by
  let : Algebra (WittVector C.p C.k) C.k := WittVector.constantCoeff.toAlgebra
  let : IsScalarTower (WittVector C.p C.k) C.k L :=
    IsScalarTower.of_algebraMap_eq htower
  exact AddMonoidAlgebra.lift_mapRingHom_algebraMap
    (R := WittVector C.p C.k) (S := C.k) (CHK.monomialHom L z) g

theorem toricLift_specialFiber {C : CoefficientInput} (I : ToricInput C)
    (L : Type) [Field L] [IsAlgClosed L] [Algebra C.k L]
    [Algebra (WittVector C.p C.k) L]
    (htower : forall r, algebraMap (WittVector C.p C.k) L r =
      algebraMap C.k L (WittVector.constantCoeff r)) :
    FaceNondegenerateOver (toricLift I) L := by
  intro w z hz
  have h := eval_residue L htower z (initialForm (toricLift I) w)
  rw [toricLift_initialForm_residue] at h
  have hspecial := I.special_nondegenerate w L z (h.trans hz)
  cases hspecial with
  | intro i hi =>
    refine Exists.intro i ?_
    have hd := eval_residue L htower z (logDeriv i (initialForm (toricLift I) w))
    rw [toricLift_logDeriv_residue] at hd
    exact fun he => hi (hd.trans he)

theorem toricLift_faceNondegenerate_of_genericFiber {C : CoefficientInput} (I : ToricInput C)
    (hgeneric : FaceNondegenerateOver (toricLift I)
      (AlgebraicClosure (FractionRing (WittVector C.p C.k)))) :
    FaceNondegenerate (toricLift I) := by
  let R := WittVector C.p C.k
  let L := AlgebraicClosure (IsLocalRing.ResidueField R)
  apply faceNondegenerate_of_geometricFibers (toricLift I) hgeneric
  have hmax : RingHom.ker (WittVector.constantCoeff : RingHom R C.k) =
      IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _
      (WittVector.constantCoeff_surjective C.p))
  have hker : RingHom.ker (WittVector.constantCoeff : RingHom R C.k) <=
      RingHom.ker (algebraMap R L) := by
    intro r hr
    change algebraMap R L r = 0
    rw [IsScalarTower.algebraMap_apply R (IsLocalRing.ResidueField R) L]
    have hz : algebraMap R (IsLocalRing.ResidueField R) r = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Eq.mp (congrArg (fun J => Membership.mem J r) hmax) hr)
    rw [hz, map_zero]
  let phi : RingHom C.k L :=
    (WittVector.constantCoeff : RingHom R C.k).liftOfSurjective
      (WittVector.constantCoeff_surjective C.p) (Subtype.mk (algebraMap R L) hker)
  let : Algebra C.k L := phi.toAlgebra
  apply toricLift_specialFiber I L
  intro r
  exact ((WittVector.constantCoeff : RingHom R C.k).liftOfSurjective_comp_apply
    (WittVector.constantCoeff_surjective C.p) (Subtype.mk (algebraMap R L) hker) r).symm

end Projective.VerifiedAlgorithm
