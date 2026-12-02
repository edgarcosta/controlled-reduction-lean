import PoleReduction.Algorithm.ComputedProjectiveSplittings

/-!
# Checking the controlled generator rank

The ordered residue pivots certify that every polynomial at the checked degree
has a generator decomposition. Multiplication by monomials covers higher degrees.
The selected unit minors lift these decompositions to Witt vectors and every
truncation, with no geometric cutoff hypothesis.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open MvPolynomial Koszul
open scoped BigOperators

variable (C : CoefficientInput) {N : Nat}

/-- Check that every row of the mixed generator matrix has a residue pivot. -/
def homogeneousRankCheck
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) (WittVector C.p C.k))
    (e : Fin (N + 1) → Nat) (q : Int) : Bool := by
  classical
  exact decide (∀ i, (residueElimination C (homogeneousRelationMatrix g e q)).pivot i ≠ none)

theorem homogeneousRankCheck_iff_rank
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) (WittVector C.p C.k))
    (e : Fin (N + 1) → Nat) (q : Int) :
    homogeneousRankCheck C g e q = true ↔
      ((homogeneousRelationMatrix g e q).map WittVector.constantCoeff).rank =
        (homogeneousMonomials N q).length := by
  classical
  constructor
  · intro h
    have hp : ∀ i, (residueElimination C (homogeneousRelationMatrix g e q)).pivot i ≠ none :=
      of_decide_eq_true h
    let : IsEmpty (ComplementRows C (homogeneousRelationMatrix g e q)) :=
      ⟨fun i => hp i.val i.property⟩
    have hz := Fintype.card_eq_zero (α := ComplementRows C (homogeneousRelationMatrix g e q))
    rw [complementRows_card] at hz
    exact le_antisymm
      (by simpa using (Matrix.rank_le_card_height
        ((homogeneousRelationMatrix g e q).map WittVector.constantCoeff)))
      (Nat.sub_eq_zero_iff_le.mp hz)
  · intro h
    have hz : Fintype.card (ComplementRows C (homogeneousRelationMatrix g e q)) = 0 := by
      rw [complementRows_card, h, Nat.sub_self]
    let := Fintype.card_eq_zero_iff.mp hz
    apply decide_eq_true
    intro i hi
    exact isEmptyElim (⟨i, hi⟩ : ComplementRows C (homogeneousRelationMatrix g e q))

theorem homogeneousRankCheck_iff
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) (WittVector C.p C.k))
    (e : Fin (N + 1) → Nat) (hg : ∀ i, (g i).IsHomogeneous (e i)) (q : Int) :
    homogeneousRankCheck C g e q = true ↔
      ∀ b : coefficientSpace C.k (Fin (N + 1)) q,
        b.val ∈ Ideal.span (Set.range fun i => map WittVector.constantCoeff (g i)) := by
  classical
  constructor
  · intro h
    have hr := (homogeneousRankCheck_iff_rank C g e q).mp h
    rw [← homogeneousRelationMatrix_map] at hr
    let M := homogeneousRelationMatrix (fun i => map WittVector.constantCoeff (g i)) e q
    have hs : Function.Surjective M.mulVecLin := by
      apply LinearMap.range_eq_top.mp
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_pi, Fintype.card_fin]
      change M.rank = _
      exact hr
    intro b
    obtain ⟨c, hc⟩ := hs ((homogeneousCoefficientCoordinates C.k N q).symm b)
    have he := congrArg (fun x => (homogeneousCoefficientCoordinates C.k N q x).val) hc
    change (homogeneousCoefficientCoordinates C.k N q
      ((homogeneousRelationMatrix (fun i => map WittVector.constantCoeff (g i)) e q).mulVec
        c)).val = _ at he
    rw [homogeneousRelationMatrix_apply _ e (fun i => (hg i).map _),
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at he
    rw [← he]
    change (∑ i, (homogeneousSynthesis C.k N (q - (e i : Int))
      (fun j => c (generatorBlockIndex N e q ⟨i, j⟩))).val *
        map WittVector.constantCoeff (g i)) ∈ _
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_range_self i))
  · intro h
    let := computedProjectiveComplement_empty C g e hg q h
    apply decide_eq_true
    intro i hi
    exact isEmptyElim (⟨i, hi⟩ : ComplementRows C (homogeneousRelationMatrix g e q))

/-- A homogeneous ideal containing one complete degree contains every higher degree. -/
theorem homogeneous_mem_ideal_of_degree_mem {R : Type*} [CommRing R]
    (I : Ideal (MvPolynomial (Fin (N + 1)) R)) {q m : Nat} (hqm : q ≤ m)
    (hmem : ∀ b : coefficientSpace R (Fin (N + 1)) q, b.val ∈ I)
    (b : coefficientSpace R (Fin (N + 1)) m) : b.val ∈ I := by
  classical
  rw [b.val.as_sum]
  apply Ideal.sum_mem
  intro u hu
  have hdeg : u.degree = m := by
    exact_mod_cast (show (u.degree : Int) = m by
      simpa only [weight_one_int] using b.property (mem_support_iff.mp hu))
  obtain ⟨v, hvu, hv⟩ := Finsupp.exists_le_degree_eq u q (hdeg ▸ hqm)
  have hmono : monomial v (1 : R) ∈ I := hmem
    ⟨_, by
      rw [← hv, ← weight_one_int]
      exact isWeightedHomogeneous_monomial _ _ _ rfl⟩
  have he : monomial u (b.val.coeff u) =
      monomial (u - v) (b.val.coeff u) * monomial v 1 := by
    rw [monomial_mul_monomial, tsub_add_cancel_of_le hvu, mul_one]
  rw [he]
  exact Ideal.mul_mem_left I _ hmono

/-- A passing check gives integral and finite decompositions at all higher degrees. -/
theorem homogeneousRankCheck_decompositions
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) (WittVector C.p C.k))
    (e : Fin (N + 1) → Nat) (hg : ∀ i, (g i).IsHomogeneous (e i))
    (q : Nat) (hcheck : homogeneousRankCheck C g e q = true)
    (m : Nat) (hqm : q ≤ m) :
    (∀ b : coefficientSpace (WittVector C.p C.k) (Fin (N + 1)) m,
      ∑ i, ((computedProjectiveSplittings C g e m).2 i b).val * g i = b.val) ∧
    ∀ M (b : coefficientSpace (A C M) (Fin (N + 1)) m),
      ∑ i, ((computedFiniteProjectiveSplittings C g e m M).2 i b).val *
        map (WittVector.truncate M) (g i) = b.val := by
  have hmem := homogeneous_mem_ideal_of_degree_mem _ hqm
    ((homogeneousRankCheck_iff C g e hg q).mp hcheck)
  have hz := computedProjectiveSplittings_remainder_eq_zero C g e hg m hmem
  constructor
  · intro b
    simpa only [hz.1, LinearMap.zero_apply, ZeroMemClass.coe_zero, zero_add] using
      computedProjectiveSplittings_spec C g e hg m b
  · intro M b
    simpa only [hz.2 M, LinearMap.zero_apply, ZeroMemClass.coe_zero, zero_add] using
      computedFiniteProjectiveSplittings_spec C g e hg m M b

end Projective.VerifiedAlgorithm
