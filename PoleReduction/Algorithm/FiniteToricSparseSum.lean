import PoleReduction.Algorithm.ToricFrobeniusSeries

/-!
# Finite sparse Laurent Frobenius numerators

Evaluate the regrouped Laurent numerator in `A C M`, then extend its Witt
coordinates by zero in the enumerated support window. Truncation commutes with
coefficient Frobenius and finite powers, giving a source-class error in `p^M P`.
The regrouped formula requires no division by `p`.
-/

noncomputable section

namespace Projective.VerifiedAlgorithm

open Projective.Toric Projective.FrobeniusColumn
open scoped BigOperators

variable (C : CoefficientInput) {N : Nat}
local notation "W" => WittVector C.p C.k

/-- Apply finite coefficient Frobenius and multiply Laurent exponents by `p`. -/
def finiteLaurentFrobeniusLift (M : Nat) :
    RingHom (AddMonoidAlgebra (A C M) (Fin N -> Int))
      (AddMonoidAlgebra (A C M) (Fin N -> Int)) :=
  (AddMonoidAlgebra.mapDomainRingHom (A C M) (nsmulAddMonoidHom C.p)).comp
    (AddMonoidAlgebra.mapRingHom _ (finiteFrobenius C M).toRingHom)

theorem finiteLaurentFrobeniusLift_truncate (M : Nat)
    (f : AddMonoidAlgebra W (Fin N -> Int)) :
    finiteLaurentFrobeniusLift C M
      (AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M) f) =
      AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M) (laurentFrobeniusLift C f) := by
  have he : (finiteLaurentFrobeniusLift C (N := N) M).comp
      (AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M)) =
      (AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M)).comp
        (laurentFrobeniusLift C) := by
    apply AddMonoidAlgebra.ringHom_ext <;> intro x <;>
      simp [finiteLaurentFrobeniusLift, laurentFrobeniusLift,
        AddMonoidAlgebra.mapDomainRingHom, finiteFrobenius_truncate]
  exact DFunLike.congr_fun he f

/-- Evaluate each retained sparse numerator, including the logarithmic factor `p^N`. -/
def finiteToricSparseNumerator (M m cutoff : Nat)
    (f g : AddMonoidAlgebra (A C M) (Fin N -> Int)) (j : Fin cutoff) :
    AddMonoidAlgebra (A C M) (Fin N -> Int) :=
  HSMul.hSMul ((C.p : A C M) ^ N * (DworkLift.lemma110Coeff m cutoff j.val : A C M))
    (finiteLaurentFrobeniusLift C M g * finiteLaurentFrobeniusLift C M f ^ j.val)

theorem finiteToricSparseNumerator_spec (M m cutoff : Nat)
    (f g : AddMonoidAlgebra W (Fin N -> Int)) (j : Fin cutoff) :
    finiteToricSparseNumerator C M m cutoff
      (AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M) f)
      (AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M) g) j =
      AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M)
        (laurentFrobeniusSparseNumerator C m cutoff f g j.val) := by
  simp only [finiteToricSparseNumerator, laurentFrobeniusSparseNumerator,
    finiteLaurentFrobeniusLift_truncate, Algebra.smul_def, map_mul, map_pow,
    map_natCast, map_intCast]

variable {C} (I : ToricInput C)

local instance : Module W (ToricOpenCohomology I) :=
  Module.compHom _ (algebraMap W (FractionRing W))

private theorem sparse_supported {m cutoff : Nat}
    (g : supportedNumeratorSpace I W m) (j : Fin cutoff) :
    SupportedIn (newtonPolytope I.equation) (C.p * (m + j.val))
      (laurentFrobeniusSparseNumerator C m cutoff (toricLift I) g.val j.val) := by
  have hf : SupportedIn (newtonPolytope I.equation) 1 (toricLift I) := by
    rw [<- (toricLift_newton I).1]
    exact supportedIn_newtonPolytope _
  exact laurentFrobeniusSparseNumerator_supported C (convex_convexHull Real _)
    hf g.property j.val

/-- The finite evaluation belongs to its enumerated Laurent numerator space. -/
def finiteToricSparseSupported (M m cutoff : Nat)
    (g : supportedNumeratorSpace I W m) (j : Fin cutoff) :
    supportedNumeratorSpace I (A C M) (C.p * (m + j.val)) :=
  Subtype.mk (finiteToricSparseNumerator C M m cutoff
    (AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M) (toricLift I))
    (AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M) g.val) j) (by
      rw [finiteToricSparseNumerator_spec]
      exact (mapToricNumerator I (WittVector.truncate M) _
        (Subtype.mk _ (sparse_supported I g j))).property)

/-- Round the finite numerator using the specified zero extension of its coefficients. -/
def finiteToricSparseLift (M m cutoff : Nat)
    (g : supportedNumeratorSpace I W m) (j : Fin cutoff) :
    supportedNumeratorSpace I W (C.p * (m + j.val)) :=
  toricNumeratorRepresentative I M _ (finiteToricSparseSupported I M m cutoff g j)

private theorem sparse_lift_truncate (M m cutoff : Nat)
    (g : supportedNumeratorSpace I W m) (j : Fin cutoff) :
    mapToricNumerator I (WittVector.truncate M) _ (finiteToricSparseLift I M m cutoff g j) =
      mapToricNumerator I (WittVector.truncate M) _
        (Subtype.mk (laurentFrobeniusSparseNumerator C m cutoff (toricLift I) g.val j.val)
          (sparse_supported I g j)) := by
  rw [finiteToricSparseLift, toricNumeratorRepresentative_spec]
  apply Subtype.ext
  exact finiteToricSparseNumerator_spec C M m cutoff (toricLift I) g.val j

/-- The numerator error is `p^M` times an integral numerator in the same window. -/
theorem finiteToricSparseNumerator_sub_divisible (M m cutoff : Nat)
    (g : supportedNumeratorSpace I W m) (j : Fin cutoff) :
    exists q : supportedNumeratorSpace I W (C.p * (m + j.val)),
      (finiteToricSparseLift I M m cutoff g j).val -
        laurentFrobeniusSparseNumerator C m cutoff (toricLift I) g.val j.val =
          HSMul.hSMul ((C.p : W) ^ M) q.val := by
  apply Exists.elim (toricNumerator_sub_divisible I M _
    (finiteToricSparseLift I M m cutoff g j) (Subtype.mk _ (sparse_supported I g j))
    (sparse_lift_truncate I M m cutoff g j))
  intro q hq
  exact Exists.intro q (congrArg Subtype.val hq)

/-- Every retained rounded class differs from its exact source class by `p^M P`. -/
theorem finiteToricSparseNumerator_congr (M m cutoff : Nat)
    (g : supportedNumeratorSpace I W m) (j : Fin cutoff) :
    Membership.mem (powerLattice (toricSourceLattice I (C.p * (m + j.val))) C.p M)
      (toricNumeratorClass I (C.p * (m + j.val)) (finiteToricSparseLift I M m cutoff g j).val -
        toricNumeratorClass I (C.p * (m + j.val))
          (laurentFrobeniusSparseNumerator C m cutoff (toricLift I) g.val j.val)) :=
  toricSourceLattice_congr I M _ (finiteToricSparseLift I M m cutoff g j)
    (Subtype.mk _ (sparse_supported I g j)) (sparse_lift_truncate I M m cutoff g j)

private theorem representative_zero (M : Nat) : representative C (0 : A C M) = 0 := by
  ext i
  simp [representative_coeff]

private theorem representative_support (M t : Nat)
    (b : supportedNumeratorSpace I (A C M) t) :
    (toricNumeratorRepresentative I M t b).val.coeff.support <= b.val.coeff.support := by
  intro u hu
  have hwindow := (laurentMonomials_complete I t u).mpr
    ((toricNumeratorRepresentative I M t b).property hu)
  apply Exists.elim (List.mem_iff_get.mp hwindow)
  intro i hi
  rw [<- hi] at hu
  rw [<- hi]
  apply Finsupp.mem_support_iff.mpr
  intro hz
  have hne := Finsupp.mem_support_iff.mp hu
  apply hne
  change (supportedSynthesis I W t _).val.coeff _ = 0
  rw [supportedSynthesis_coeff]
  change representative C (b.val.coeff _) = 0
  rw [hz, representative_zero]

/-- Evaluation and rounding add no exponents, and all three supports lie in the window. -/
theorem finiteToricSparse_support (M m cutoff : Nat)
    (g : supportedNumeratorSpace I W m) (j : Fin cutoff) :
    (finiteToricSparseSupported I M m cutoff g j).val.coeff.support <=
        (laurentFrobeniusSparseNumerator C m cutoff (toricLift I) g.val j.val).coeff.support /\
      (finiteToricSparseLift I M m cutoff g j).val.coeff.support <=
        (finiteToricSparseSupported I M m cutoff g j).val.coeff.support /\
      forall u, (Membership.mem
          (laurentFrobeniusSparseNumerator C m cutoff (toricLift I) g.val j.val).coeff.support u \/
        Membership.mem (finiteToricSparseSupported I M m cutoff g j).val.coeff.support u \/
        Membership.mem (finiteToricSparseLift I M m cutoff g j).val.coeff.support u) ->
        Membership.mem (laurentMonomials I (C.p * (m + j.val))) u := by
  have hs : (finiteToricSparseSupported I M m cutoff g j).val.coeff.support <=
      (laurentFrobeniusSparseNumerator C m cutoff (toricLift I) g.val j.val).coeff.support := by
    change (finiteToricSparseNumerator C M m cutoff _ _ j).coeff.support <= _
    rw [finiteToricSparseNumerator_spec]
    exact Finsupp.support_mapRange (hf := map_zero (WittVector.truncate M))
  have hr := representative_support I M _ (finiteToricSparseSupported I M m cutoff g j)
  refine And.intro hs (And.intro hr ?_)
  intro u hu
  apply (laurentMonomials_complete I _ u).mpr
  apply sparse_supported I g j u
  exact hu.elim id (fun h => h.elim (fun h => hs h) (fun h => hs (hr h)))

end Projective.VerifiedAlgorithm
