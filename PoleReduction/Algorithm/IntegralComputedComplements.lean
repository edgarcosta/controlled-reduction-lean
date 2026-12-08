import PoleReduction.Algorithm.OrderedElimination
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.WittVector.Domain

/-!
# Integral complements from the selected residue minor

The unused coordinate columns represent the quotient by the relation matrix.
The selected columns and these coordinate columns form a square matrix with unit
determinant. Its adjugate and the recursive Witt inverse define the splitting.
For a finite free quotient, equality with the residue quotient rank proves that
these spanning quotient columns are independent. The free quotient rank is its
generic fiber dimension; the residue quotient rank is `m - rank (D mod p)`.
-/

noncomputable section

namespace Projective.VerifiedAlgorithm

open Matrix

variable (C : CoefficientInput) {m n : Nat}

/-- The ordered elimination of the constant coefficients of the relation matrix. -/
abbrev residueElimination (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :=
  orderedElimination C (D.map WittVector.constantCoeff)

/-- The coordinate columns left unused by the residue pivots. -/
abbrev ComplementRows (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :=
  {i : Fin m // (residueElimination C D).pivot i = none}

/-- Selected relation columns, completed by unused coordinate columns. -/
def integralCompletion (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :
    Matrix (Fin m) (Fin m) (WittVector C.p C.k) :=
  fun i j => match (residueElimination C D).pivot j with
    | none => (1 : Matrix (Fin m) (Fin m) (WittVector C.p C.k)) i j
    | some c => D i c

@[simp]
theorem integralCompletion_residue (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :
    (integralCompletion C D).map WittVector.constantCoeff =
      (residueElimination C D).completion (D.map WittVector.constantCoeff) := by
  apply Matrix.ext
  intro i j
  cases hp : (residueElimination C D).pivot j <;>
    simp [integralCompletion, EliminationData.completion, hp, Matrix.one_apply]

theorem integralCompletion_det_residue_ne_zero
    (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :
    (integralCompletion C D).det.coeff 0 ≠ 0 := by
  change WittVector.constantCoeff (integralCompletion C D).det ≠ 0
  rw [RingHom.map_det]
  change ((integralCompletion C D).map WittVector.constantCoeff).det ≠ 0
  rw [integralCompletion_residue]
  exact Matrix.det_ne_zero_of_left_inverse
    (orderedElimination_spec C (D.map WittVector.constantCoeff)).1

/-- The determinant as a unit, with its inverse given by recursive Witt coefficients. -/
def integralDeterminantUnit (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :
    (WittVector C.p C.k)ˣ :=
  WittVector.mkUnit (a := Units.mk0 _ (integralCompletion_det_residue_ne_zero C D)) rfl

/-- The algebraic inverse of the selected-column completion. -/
def integralCompletionInverse (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :
    Matrix (Fin m) (Fin m) (WittVector C.p C.k) :=
  (↑(integralDeterminantUnit C D)⁻¹ : WittVector C.p C.k) • (integralCompletion C D).adjugate

theorem integralCompletion_inverse (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :
    integralCompletion C D * integralCompletionInverse C D = 1 ∧
      integralCompletionInverse C D * integralCompletion C D = 1 := by
  have hu : (↑(integralDeterminantUnit C D) : WittVector C.p C.k) =
      (integralCompletion C D).det := rfl
  constructor
  · rw [integralCompletionInverse, Matrix.mul_smul, Matrix.mul_adjugate,
      smul_smul, ← hu, Units.inv_mul, one_smul]
  · rw [integralCompletionInverse, Matrix.smul_mul, Matrix.adjugate_mul,
      smul_smul, ← hu, Units.inv_mul, one_smul]

/-- The standard coordinate columns indexed by the unused rows. -/
def complementColumns (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :
    Matrix (Fin m) (ComplementRows C D) (WittVector C.p C.k) :=
  (1 : Matrix (Fin m) (Fin m) (WittVector C.p C.k)).submatrix id Subtype.val

/-- Scatter each selected relation column back to its original column index. -/
def selectedColumnInclusion (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :
    Matrix (Fin n) (Fin m) (WittVector C.p C.k) :=
  fun c j => if (residueElimination C D).pivot j = some c then 1 else 0

/-- Coefficients of the selected relation columns in the integral decomposition. -/
def computedRelationCoefficients (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :
    Matrix (Fin n) (Fin m) (WittVector C.p C.k) :=
  selectedColumnInclusion C D * integralCompletionInverse C D

/-- The quotient coordinates are the unused rows of the algebraic inverse. -/
def computedQuotientCoordinates (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :
    Matrix (ComplementRows C D) (Fin m) (WittVector C.p C.k) :=
  (integralCompletionInverse C D).submatrix Subtype.val id

theorem computedDecomposition (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :
    D * computedRelationCoefficients C D +
      complementColumns C D * computedQuotientCoordinates C D = 1 := by
  let U : Matrix (ComplementRows C D) (Fin m) (WittVector C.p C.k) :=
    (1 : Matrix (Fin m) (Fin m) (WittVector C.p C.k)).submatrix Subtype.val id
  have hE : D * selectedColumnInclusion C D + complementColumns C D * U =
      integralCompletion C D := by
    apply Matrix.ext
    intro i j
    cases hp : (residueElimination C D).pivot j with
    | none =>
      simp only [Matrix.add_apply, Matrix.mul_apply, selectedColumnInclusion, hp,
        reduceCtorEq, ite_false, mul_zero, Finset.sum_const_zero, zero_add]
      change ∑ k : ComplementRows C D, (1 : Matrix (Fin m) (Fin m) (WittVector C.p C.k)) i k *
        (1 : Matrix (Fin m) (Fin m) (WittVector C.p C.k)) k j = _
      rw [Finset.sum_eq_single ⟨j, hp⟩]
      · simp [integralCompletion, hp]
      · intro b _ hb
        have hb' : b.val ≠ j := fun h => hb (Subtype.ext h)
        simp [Matrix.one_apply, hb']
      · simp
    | some c =>
      have hn : ¬ (residueElimination C D).pivot j = none := by simp [hp]
      have hu : ∀ k : ComplementRows C D,
          (1 : Matrix (Fin m) (Fin m) (WittVector C.p C.k)) k j = 0 := by
        intro k
        have hkj : k.val ≠ j := fun he => hn (he ▸ k.property)
        simp [hkj]
      simp [Matrix.mul_apply, selectedColumnInclusion, hp, complementColumns, U,
        Function.id_def, hu, integralCompletion]
  have hU : U * integralCompletionInverse C D = computedQuotientCoordinates C D := by
    apply Matrix.ext
    intro i j
    simp [Matrix.mul_apply, U, computedQuotientCoordinates, Matrix.one_apply]
  rw [computedRelationCoefficients, ← hU, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.add_mul, hE]
  exact (integralCompletion_inverse C D).1

theorem computedCoordinates_columns (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :
    computedQuotientCoordinates C D * complementColumns C D = 1 := by
  have hB : complementColumns C D =
      (integralCompletion C D).submatrix id Subtype.val := by
    apply Matrix.ext
    intro i j
    simp [complementColumns, integralCompletion, j.property]
  rw [hB]
  change (integralCompletionInverse C D).submatrix Subtype.val id *
    (integralCompletion C D).submatrix id Subtype.val = _
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    (integralCompletion_inverse C D).2]
  apply Matrix.ext
  intro i j
  simp [Matrix.one_apply, Subtype.ext_iff]

/-- The exact complement is the span of the unused coordinate columns. -/
def computedIntegralComplement (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :
    Submodule (WittVector C.p C.k) (Fin m → WittVector C.p C.k) :=
  LinearMap.range (complementColumns C D).mulVecLin

/-- The actual quotient of the coordinate module by the relation columns. -/
abbrev RelationQuotient (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :=
  (Fin m → WittVector C.p C.k) ⧸ LinearMap.range D.mulVecLin

/-- The coordinate columns followed by the actual quotient projection. -/
def complementQuotientMap (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :
    (ComplementRows C D → WittVector C.p C.k) →ₗ[WittVector C.p C.k] RelationQuotient C D :=
  (LinearMap.range D.mulVecLin).mkQ.comp (complementColumns C D).mulVecLin

theorem computedDecomposition_apply
    (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) (x : Fin m → WittVector C.p C.k) :
    D.mulVec ((computedRelationCoefficients C D).mulVec x) +
      (complementColumns C D).mulVec ((computedQuotientCoordinates C D).mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
    computedDecomposition, Matrix.one_mulVec]

theorem complementQuotientMap_coordinates
    (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) (x : Fin m → WittVector C.p C.k) :
    complementQuotientMap C D ((computedQuotientCoordinates C D).mulVec x) =
      (LinearMap.range D.mulVecLin).mkQ x := by
  have hD (v : Fin n → WittVector C.p C.k) :
      (LinearMap.range D.mulVecLin).mkQ (D.mulVec v) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩
  have h := congrArg (LinearMap.range D.mulVecLin).mkQ (computedDecomposition_apply C D x)
  simpa only [map_add, hD, zero_add, complementQuotientMap,
    LinearMap.comp_apply, Matrix.mulVecLin_apply] using h

theorem complementQuotientMap_surjective
    (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :
    Function.Surjective (complementQuotientMap C D) := by
  intro q
  obtain ⟨x, rfl⟩ := (LinearMap.range D.mulVecLin).mkQ_surjective q
  exact ⟨(computedQuotientCoordinates C D).mulVec x,
    complementQuotientMap_coordinates C D x⟩

theorem complementRows_card (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :
    Fintype.card (ComplementRows C D) = m - (D.map WittVector.constantCoeff).rank := by
  rw [(orderedElimination_spec C (D.map WittVector.constantCoeff)).2.2.2.1]
  simpa [ComplementRows, EliminationData.PivotRows] using
    Fintype.card_subtype_compl (fun i : Fin m => (residueElimination C D).pivot i ≠ none)

/-- The known free quotient rank supplies independence of the spanning columns. -/
theorem complementQuotientMap_bijective
    (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k))
    [Module.Free (WittVector C.p C.k) (RelationQuotient C D)]
    (hrank : Module.finrank (WittVector C.p C.k) (RelationQuotient C D) =
      m - (D.map WittVector.constantCoeff).rank) :
    Function.Bijective (complementQuotientMap C D) := by
  apply OrzechProperty.bijective_of_surjective_of_finrank_le _
    (complementQuotientMap_surjective C D)
  rw [Module.finrank_pi, hrank, complementRows_card]

theorem computedCoordinates_relations
    (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k))
    [Module.Free (WittVector C.p C.k) (RelationQuotient C D)]
    (hrank : Module.finrank (WittVector C.p C.k) (RelationQuotient C D) =
      m - (D.map WittVector.constantCoeff).rank) :
    computedQuotientCoordinates C D * D = 0 := by
  have hzero (v : Fin n → WittVector C.p C.k) :
      (computedQuotientCoordinates C D).mulVec (D.mulVec v) = 0 := by
    apply (complementQuotientMap_bijective C D hrank).1
    rw [complementQuotientMap_coordinates, map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩
  apply Matrix.ext
  intro i j
  have h := congrFun (hzero (Pi.single j 1)) i
  rw [Matrix.mulVec_mulVec] at h
  simpa using h

/-- Explicit coordinates on the selected integral complement. -/
def computedComplementEquiv
    (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :
    (ComplementRows C D → WittVector C.p C.k) ≃ₗ[WittVector C.p C.k]
      computedIntegralComplement C D :=
  { (complementColumns C D).mulVecLin.rangeRestrict with
    invFun := fun x => (computedQuotientCoordinates C D).mulVec x.val
    left_inv := by
      intro v
      change (computedQuotientCoordinates C D).mulVec ((complementColumns C D).mulVec v) = v
      rw [Matrix.mulVec_mulVec, computedCoordinates_columns, Matrix.one_mulVec]
    right_inv := by
      rintro ⟨x, ⟨v, rfl⟩⟩
      apply Subtype.ext
      change (complementColumns C D).mulVec
        ((computedQuotientCoordinates C D).mulVec ((complementColumns C D).mulVec v)) = _
      rw [Matrix.mulVec_mulVec v (computedQuotientCoordinates C D) (complementColumns C D),
        computedCoordinates_columns, Matrix.one_mulVec]
      rfl }

/-- Quotient coordinates descend from the computed matrix, without choosing representatives. -/
def computedQuotientEquiv
    (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k))
    [Module.Free (WittVector C.p C.k) (RelationQuotient C D)]
    (hrank : Module.finrank (WittVector C.p C.k) (RelationQuotient C D) =
      m - (D.map WittVector.constantCoeff).rank) :
    (ComplementRows C D → WittVector C.p C.k) ≃ₗ[WittVector C.p C.k] RelationQuotient C D := by
  let g := (LinearMap.range D.mulVecLin).liftQ (computedQuotientCoordinates C D).mulVecLin
    (by
      rintro _ ⟨v, rfl⟩
      change (computedQuotientCoordinates C D).mulVec (D.mulVec v) = 0
      rw [Matrix.mulVec_mulVec, computedCoordinates_relations C D hrank, Matrix.zero_mulVec])
  exact
    { complementQuotientMap C D with
      invFun := g
      left_inv := by
        intro v
        change (computedQuotientCoordinates C D).mulVec ((complementColumns C D).mulVec v) = v
        rw [Matrix.mulVec_mulVec, computedCoordinates_columns, Matrix.one_mulVec]
      right_inv := by
        intro q
        obtain ⟨x, rfl⟩ := (LinearMap.range D.mulVecLin).mkQ_surjective q
        exact complementQuotientMap_coordinates C D x }

/-- The selected complement maps to the quotient by the actual projection. -/
def computedComplementQuotientEquiv
    (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k))
    [Module.Free (WittVector C.p C.k) (RelationQuotient C D)]
    (hrank : Module.finrank (WittVector C.p C.k) (RelationQuotient C D) =
      m - (D.map WittVector.constantCoeff).rank) :
    computedIntegralComplement C D ≃ₗ[WittVector C.p C.k] RelationQuotient C D :=
  (computedComplementEquiv C D).symm.trans (computedQuotientEquiv C D hrank)

theorem computedComplementQuotientEquiv_apply
    (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k))
    [Module.Free (WittVector C.p C.k) (RelationQuotient C D)]
    (hrank : Module.finrank (WittVector C.p C.k) (RelationQuotient C D) =
      m - (D.map WittVector.constantCoeff).rank)
    (x : computedIntegralComplement C D) :
    computedComplementQuotientEquiv C D hrank x = (LinearMap.range D.mulVecLin).mkQ x.val :=
  complementQuotientMap_coordinates C D x.val

/-- A free quotient of the residue quotient rank has the selected coordinate complement. -/
theorem computedIntegralComplement_spec
    (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k))
    [Module.Free (WittVector C.p C.k) (RelationQuotient C D)]
    (hrank : Module.finrank (WittVector C.p C.k) (RelationQuotient C D) =
      m - (D.map WittVector.constantCoeff).rank) :
    Module.Free (WittVector C.p C.k) (computedIntegralComplement C D) ∧
      Module.finrank (WittVector C.p C.k) (computedIntegralComplement C D) =
        m - (D.map WittVector.constantCoeff).rank ∧
      Function.Bijective ((LinearMap.range D.mulVecLin).mkQ.comp
        (computedIntegralComplement C D).subtype) := by
  refine ⟨Module.Free.of_equiv (computedComplementEquiv C D), ?_, ?_⟩
  · rw [← (computedComplementEquiv C D).finrank_eq, Module.finrank_pi, complementRows_card]
  · have he : (LinearMap.range D.mulVecLin).mkQ.comp (computedIntegralComplement C D).subtype =
        (computedComplementQuotientEquiv C D hrank).toLinearMap := by
      ext x
      exact (computedComplementQuotientEquiv_apply C D hrank x).symm
    rw [he]
    exact (computedComplementQuotientEquiv C D hrank).bijective

/-- Invert the finite completion by the ordered determinant inverse search. -/
def computedFiniteInverse (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) (j : Nat) :
    Matrix (Fin m) (Fin m) (A C j) :=
  (finiteUnitMinorInverse C ((integralCompletion C D).map (WittVector.truncate j))).getD 0

theorem computedFiniteInverse_eq_truncate
    (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) (j : Nat) :
    computedFiniteInverse C D j = (integralCompletionInverse C D).map (WittVector.truncate j) := by
  let E := (integralCompletion C D).map (WittVector.truncate j)
  let T := (integralCompletionInverse C D).map (WittVector.truncate j)
  have hET : E * T = 1 := by
    simpa only [Matrix.map_mul, Matrix.map_one, map_zero, map_one] using
      congrArg (Matrix.map · (WittVector.truncate (p := C.p) (R := C.k) j))
        (integralCompletion_inverse C D).1
  obtain ⟨Q, hQ, _, hQE⟩ := finiteUnitMinorInverse_of_isUnit C E
    (Matrix.isUnit_det_of_right_inverse hET)
  change (finiteUnitMinorInverse C E).getD 0 = T
  rw [hQ, Option.getD_some]
  calc Q = Q * (E * T) := by rw [hET, Matrix.mul_one]
       _ = T := by rw [← Matrix.mul_assoc, hQE, Matrix.one_mul]

/-- Finite relation and quotient matrices from the selected finite unit inverse. -/
def computedSplitting (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) (j : Nat) :
    Matrix (Fin n) (Fin m) (A C j) × Matrix (ComplementRows C D) (Fin m) (A C j) :=
  ((selectedColumnInclusion C D).map (WittVector.truncate j) * computedFiniteInverse C D j,
    (computedFiniteInverse C D j).submatrix Subtype.val id)

theorem computedSplitting_eq_truncate
    (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) (j : Nat) :
    computedSplitting C D j =
      ((computedRelationCoefficients C D).map (WittVector.truncate j),
        (computedQuotientCoordinates C D).map (WittVector.truncate j)) := by
  simp only [computedSplitting, computedFiniteInverse_eq_truncate,
    computedRelationCoefficients, Matrix.map_mul, computedQuotientCoordinates]
  rfl

/-- All three splitting identities hold at every precision, including zero. -/
theorem computedSplitting_truncate
    (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k))
    [Module.Free (WittVector C.p C.k) (RelationQuotient C D)]
    (hrank : Module.finrank (WittVector C.p C.k) (RelationQuotient C D) =
      m - (D.map WittVector.constantCoeff).rank) (j : Nat) :
    let S := (computedSplitting C D j).1
    let Q := (computedSplitting C D j).2
    let Dj := D.map (WittVector.truncate j)
    let B := (complementColumns C D).map (WittVector.truncate j)
    S = (computedRelationCoefficients C D).map (WittVector.truncate j) ∧
      Q = (computedQuotientCoordinates C D).map (WittVector.truncate j) ∧
      Dj * S + B * Q = 1 ∧ Q * B = 1 ∧ Q * Dj = 0 := by
  rw [computedSplitting_eq_truncate]
  dsimp only
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · have h := congrArg (WittVector.truncate (p := C.p) (R := C.k) j).mapMatrix
        (computedDecomposition C D)
    simpa only [map_add, map_one, RingHom.mapMatrix_apply, Matrix.map_mul] using h
  · simpa only [Matrix.map_mul, Matrix.map_one, map_zero, map_one] using
      congrArg (Matrix.map · (WittVector.truncate (p := C.p) (R := C.k) j))
        (computedCoordinates_columns C D)
  · simpa only [Matrix.map_mul, Matrix.map_zero, map_zero] using
      congrArg (Matrix.map · (WittVector.truncate (p := C.p) (R := C.k) j))
        (computedCoordinates_relations C D hrank)

/-- Changing precision reduces the same exact splitting matrices. -/
theorem computedSplitting_transition
    (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) {j M : Nat} (h : j ≤ M) :
    ((computedSplitting C D M).1.map (TruncatedWittVector.truncate h),
      (computedSplitting C D M).2.map (TruncatedWittVector.truncate h)) =
        computedSplitting C D j := by
  rw [computedSplitting_eq_truncate, computedSplitting_eq_truncate]
  apply Prod.ext
  · apply Matrix.ext
    intro i k
    change TruncatedWittVector.truncate h
      (WittVector.truncate M (computedRelationCoefficients C D i k)) = _
    exact TruncatedWittVector.truncate_wittVector_truncate (p := C.p) (R := C.k) h _
  · apply Matrix.ext
    intro i k
    change TruncatedWittVector.truncate h
      (WittVector.truncate M (computedQuotientCoordinates C D i k)) = _
    exact TruncatedWittVector.truncate_wittVector_truncate (p := C.p) (R := C.k) h _

end Projective.VerifiedAlgorithm
