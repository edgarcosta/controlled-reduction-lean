import PoleReduction.Algorithm.FiniteCoefficientOperations
import PoleReduction.Algorithm.HomogeneousEnumeration
import PoleReduction.Projective.DworkFrobeniusCount

/-!
# Finite sparse projective Frobenius numerators

Evaluate the regrouped numerator of Lemma 1.10 directly in the finite Witt ring
at working precision `M`. Coefficient Frobenius and substitution by prime powers
commute with truncation, so this product is the truncation of the exact numerator.
-/

noncomputable section

namespace Projective.VerifiedAlgorithm

open MvPolynomial DifferentialForms
open scoped BigOperators

variable (C : CoefficientInput) {n d : Nat}

local notation "W" => WittVector C.p C.k

/-- Evaluate the integer coefficient and both Frobenius lifts in `A C M`.
The index is bounded by `cutoff`; the coefficient precision is `M`. -/
def finiteProjectiveSparseNumerator (M m cutoff : Nat)
    (f b : MvPolynomial (Fin (n + 2)) (A C M)) (i : Fin cutoff) :
    MvPolynomial (Fin (n + 2)) (A C M) :=
  HSMul.hSMul (DworkLift.lemma110Coeff m cutoff i : A C M)
    ((Finset.univ.prod fun j : Fin (n + 2) => X j ^ (C.p - 1)) *
      expand C.p (map (finiteFrobenius C M).toRingHom b) *
      expand C.p (map (finiteFrobenius C M).toRingHom f) ^ (i : Nat))

private theorem truncate_dworkLift (M : Nat)
    (g : MvPolynomial (Fin (n + 2)) W) :
    map (WittVector.truncate M) (DworkLift.lift g) =
      expand C.p (map (finiteFrobenius C M).toRingHom
        (map (WittVector.truncate M) g)) := by
  have h : (WittVector.truncate M).comp WittVector.frobenius =
      (finiteFrobenius C M).toRingHom.comp (WittVector.truncate M) := by
    apply RingHom.ext
    intro x
    exact (finiteFrobenius_truncate C M x).symm
  simp only [DworkLift.lift, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, map_expand, map_map, h]

theorem finiteProjectiveSparseNumerator_spec
    (f : MvPolynomial (Fin (n + 2)) W) (hf : f.IsHomogeneous d) (M m cutoff : Nat)
    (b : complementNumeratorSpace W n d m) (i : Fin cutoff) :
    finiteProjectiveSparseNumerator C M m cutoff
      (map (WittVector.truncate M) f) (map (WittVector.truncate M) b.val) i =
      map (WittVector.truncate M)
        (HSMul.hSMul (DworkLift.lemma110Coeff m cutoff i : W)
          (lemma110Numerator f hf m b i).val) := by
  classical
  simp only [finiteProjectiveSparseNumerator, lemma110Numerator, smul_eq_C_mul,
    map_mul, map_intCast, map_prod, map_pow, map_X,
    truncate_dworkLift]

theorem finiteProjectiveSparse_support
    (f : MvPolynomial (Fin (n + 2)) W) (hf : f.IsHomogeneous d) (M m cutoff : Nat)
    (b : complementNumeratorSpace W n d m) (i : Fin cutoff) :
    (finiteProjectiveSparseNumerator C M m cutoff
      (map (WittVector.truncate M) f) (map (WittVector.truncate M) b.val) i).support <=
        (HSMul.hSMul (DworkLift.lemma110Coeff m cutoff i : W)
          (lemma110Numerator f hf m b i).val).support /\
    forall e, Membership.mem (finiteProjectiveSparseNumerator C M m cutoff
      (map (WittVector.truncate M) f) (map (WittVector.truncate M) b.val) i).support e ->
      Membership.mem (homogeneousMonomials (n + 1)
        (((C.p * (m + (i : Nat)) : Nat) : Int) * (d : Int) - (n + 2 : Nat))) (fun j => e j) := by
  classical
  rw [finiteProjectiveSparseNumerator_spec C f hf]
  have hs := support_map_subset (WittVector.truncate M)
    (HSMul.hSMul (DworkLift.lemma110Coeff m cutoff i : W) (lemma110Numerator f hf m b i).val)
  refine And.intro hs (fun e he => ?_)
  rw [homogeneousMonomials_complete]
  have hh := (lemma110Numerator f hf m b i).property
    (mem_support_iff.mp (support_smul (hs he)))
  simpa only [Koszul.weight_one_int, Finsupp.degree_eq_sum] using hh

theorem finiteProjectiveSparse_support_count_le
    (f : MvPolynomial (Fin (n + 2)) W) (hf : f.IsHomogeneous d)
    (hd : 0 < d) (M m cutoff : Nat)
    (b : complementNumeratorSpace W n d m) (hb : b.val.support.card <= 1) :
    (Finset.univ.sum fun i : Fin cutoff => (finiteProjectiveSparseNumerator C M m cutoff
      (map (WittVector.truncate M) f) (map (WittVector.truncate M) b.val) i).support.card) <=
      (d * (cutoff - 1) + n + 2).choose (n + 2) := by
  classical
  calc
    _ <= Finset.univ.sum fun i : Fin cutoff =>
        (HSMul.hSMul (DworkLift.lemma110Coeff m cutoff i : W)
          (lemma110Numerator f hf m b i).val).support.card :=
      Finset.sum_le_sum fun i _ =>
        Finset.card_le_card (finiteProjectiveSparse_support C f hf M m cutoff b i).1
    _ = (Finset.range cutoff).sum (fun i =>
        (HSMul.hSMul (DworkLift.lemma110Coeff m cutoff i : W)
          (lemma110Numerator f hf m b i).val).support.card) :=
      Fin.sum_univ_eq_sum_range (fun i : Nat =>
        (HSMul.hSMul (DworkLift.lemma110Coeff m cutoff i : W)
          (lemma110Numerator f hf m b i).val).support.card) cutoff
    _ <= _ := lemma110Numerator_support_count_le f hf hd m cutoff b hb
      (fun i => (DworkLift.lemma110Coeff m cutoff i : W))

end Projective.VerifiedAlgorithm
