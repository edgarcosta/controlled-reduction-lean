import PoleReduction.DifferentialForms.FiniteOrderedCech.Basic

/-! # Additive coefficient changes on the actual finite Cech construction -/

noncomputable section
open scoped BigOperators

namespace Projective.FiniteOrderedCech

universe u v w w'
variable {ι : Type v} [LinearOrder ι]
variable (R S : Type u) [CommRing R] [CommRing S]
variable (M : NonemptySet ι → Type w) (N : NonemptySet ι → Type w')
  [∀ I, AddCommGroup (M I)] [∀ I, Module R (M I)]
  [∀ I, AddCommGroup (N I)] [∀ I, Module S (N I)]

omit [LinearOrder ι] in
/-- Additive maps preserve the signs in alternating restrictions. -/
theorem additiveMap_sign (I : NonemptySet ι) (v : M I →+ N I) (a : Nat) (x : M I) :
    v ((-1 : R) ^ a • x) = (-1 : S) ^ a • v x := by
  induction a with
  | zero => simp
  | succ a ih =>
      simp only [pow_succ, mul_neg_one, neg_smul, map_neg, ih]

/-- Change coefficient modules independently on the original finite intersections. -/
def coefficientChange (v : ∀ I, M I →+ N I) (a : Nat) : Cochains M a →+ Cochains N a where
  toFun x I := v I.val (x I)
  map_zero' := by funext I; exact map_zero _
  map_add' _ _ := by funext I; exact map_add _ _ _

variable
  (resM : ∀ {I J : NonemptySet ι}, I.val ⊆ J.val → M I →ₗ[R] M J)
  (resN : ∀ {I J : NonemptySet ι}, I.val ⊆ J.val → N I →ₗ[S] N J)
  (v : ∀ I, M I →+ N I)

/-- Commuting restriction squares give the actual coefficient-change identity for delta. -/
theorem coefficientChange_delta
    (hcomm : ∀ {I J : NonemptySet ι} (hIJ : I.val ⊆ J.val) (x : M I),
      resN hIJ (v I x) = v J (resM hIJ x))
    (a : Nat) (x : Cochains M a) :
    coefficientChange M N v (a + 1) (delta R M resM a x) =
      delta S N resN a (coefficientChange M N v a x) := by
  funext I
  change v I.val (∑ i : I.val.val,
      (-1 : R) ^ (I.val.val.filter (fun j => j < i.val)).card •
        resM (I.face_subset i) (x (I.face i))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [additiveMap_sign R S M N]
  exact congrArg ((-1 : S) ^ (I.val.val.filter (fun j => j < i.val)).card • ·)
    (hcomm (I.face_subset i) (x (I.face i))).symm

end Projective.FiniteOrderedCech
