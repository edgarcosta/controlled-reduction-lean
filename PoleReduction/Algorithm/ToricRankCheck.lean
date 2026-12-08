import PoleReduction.Algorithm.ToricKoszulTransfer

/-!
# Checking the toric Jacobian ranks

Ordered elimination checks exactness in degrees 2 through N+1 and full row rank
of the terminal relation matrix over the input field. The complex identity and
the sum of adjacent ranks prove exactness on a passing input. The transfer then
proves exactness for the actual lift over the Witt fraction field.
-/

namespace Projective.VerifiedAlgorithm

open Matrix

variable {C : CoefficientInput} (I : ToricInput C)

private abbrev exteriorFaceOrder (N : Nat) : LinearOrder (Finset (Fin N)) :=
  LinearOrder.lift' (fun s : Finset (Fin N) => s.sort (· ≤ ·)) (by
    intro s t h
    simpa using congrArg List.toFinset h)

/-- The supported exterior faces, including the empty range when q exceeds k. -/
def toricExteriorFaces (N k q : Nat) : Finset (Finset (Fin (N + 1))) :=
  (Finset.univ.powersetCard q).filter (fun _ => q ≤ k)

/-- Order faces lexicographically by their increasing lists of vertices. -/
def toricExteriorEnumeration (N k q : Nat) :
    Fin (toricExteriorFaces N k q).card ≃
      {s : Finset (Fin (N + 1)) // s.card = q ∧ q ≤ k} := by
  letI := exteriorFaceOrder (N + 1)
  exact ((toricExteriorFaces N k q).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight (fun s => by
      by_cases h : q ≤ k <;> simp [toricExteriorFaces, h]))

/-- Retain the first two coordinate orders, then put faces before Laurent monomials. -/
def toricKoszulEnumeration (k : Nat) :
    (q : Nat) → (d : Nat) × (Fin d ≃ ToricKoszulIndex I k q)
  | 0 => ⟨(laurentMonomials I k).length, Equiv.refl _⟩
  | 1 => ⟨(I.N + 1) * (laurentMonomials I (k - 1)).length, Equiv.refl _⟩
  | q + 2 => ⟨(toricExteriorFaces I.N k (q + 2)).card *
      (laurentMonomials I (k - (q + 2))).length,
    finProdFinEquiv.symm.trans
      (Equiv.prodCongr (toricExteriorEnumeration I.N k (q + 2)) (Equiv.refl _))⟩

noncomputable section

/-- Count pivots in the supplied row and column orders. -/
def orderedMatrixRank {m n : Type} [Fintype m] [Fintype n] (D : Matrix m n C.k)
    {r c : Nat} (rows : Fin r ≃ m) (cols : Fin c ≃ n) : Nat :=
  Fintype.card (orderedElimination C (D.submatrix rows cols)).PivotRows

theorem orderedMatrixRank_eq_rank {m n : Type} [Fintype m] [Fintype n]
    (D : Matrix m n C.k) {r c : Nat} (rows : Fin r ≃ m) (cols : Fin c ≃ n) :
    orderedMatrixRank D rows cols = D.rank := by
  rw [orderedMatrixRank, ← (orderedElimination_spec C _).2.2.2.1, Matrix.rank_submatrix]

/-- All tested equalities involve ranks computed by the existing ordered elimination. -/
def toricRankCheck : Bool :=
  ((List.range (I.N + 2)).filter (2 ≤ ·)).all (fun k =>
    (List.range (I.N + 1)).all (fun q => decide
      (orderedMatrixRank (toricKoszulDifferential I I.equation k (q + 1))
          (toricKoszulEnumeration I k (q + 1)).2 (toricKoszulEnumeration I k (q + 2)).2 +
        orderedMatrixRank (toricKoszulDifferential I I.equation k q)
          (toricKoszulEnumeration I k q).2 (toricKoszulEnumeration I k (q + 1)).2 =
          Fintype.card (ToricKoszulIndex I k (q + 1))))) &&
    decide (orderedMatrixRank (toricRelationMatrix I I.equation (I.N + 1))
      (Equiv.refl _) (Equiv.refl _) =
      (laurentMonomials I (I.N + 1)).length)

theorem toricRankCheck_iff : toricRankCheck I = true ↔
    (∀ k, 2 ≤ k → k ≤ I.N + 1 → ∀ q, q ≤ I.N →
      (toricKoszulDifferential I I.equation k (q + 1)).rank +
        (toricKoszulDifferential I I.equation k q).rank =
          Fintype.card (ToricKoszulIndex I k (q + 1))) ∧
    (toricRelationMatrix I I.equation (I.N + 1)).rank =
      (laurentMonomials I (I.N + 1)).length := by
  simp only [toricRankCheck, Bool.and_eq_true, List.all_eq_true,
    List.mem_filter, List.mem_range, decide_eq_true_eq, orderedMatrixRank_eq_rank]
  constructor
  · rintro ⟨h, ht⟩
    exact ⟨fun k hk hkN q hq => h k ⟨by omega, hk⟩ q (by omega), ht⟩
  · rintro ⟨h, ht⟩
    exact ⟨fun k ⟨hkN, hk⟩ q hq => h k hk (by omega) q (by omega), ht⟩

private theorem toricKoszulIndex_empty_above (k q : Nat) (hq : I.N + 1 < q) :
    IsEmpty (ToricKoszulIndex I k q) := by
  match q with
  | 0 => omega
  | 1 => omega
  | q + 2 =>
    refine ⟨fun x => ?_⟩
    have h := Finset.card_le_univ x.1.val
    rw [x.1.property.1, Fintype.card_fin] at h
    omega

/-- A passing residue check proves every positive supported term exact. -/
theorem toricRankCheck_exact (hcheck : toricRankCheck I = true)
    (k : Nat) (hk : 2 ≤ k) (hkN : k ≤ I.N + 1) (q : Nat) :
    Function.Exact (toricKoszulDifferential I I.equation k (q + 1)).mulVecLin
      (toricKoszulDifferential I I.equation k q).mulVecLin := by
  by_cases hq : q ≤ I.N
  · exact (matrix_exact_iff_rank_add _ _
      (toricKoszulDifferential_mul I _ (Projective.Toric.supportedIn_newtonPolytope _)
        k q)).mpr (((toricRankCheck_iff I).mp hcheck).1 k hk hkN q hq)
  · have := toricKoszulIndex_empty_above I k (q + 1) (by omega)
    exact LinearMap.exact_iff.mpr (Subsingleton.elim _ _)

/-- A passing residue check also proves exactness for the actual lift over K. -/
theorem toricRankCheck_exact_fraction (hcheck : toricRankCheck I = true)
    (k : Nat) (hk : 2 ≤ k) (hkN : k ≤ I.N + 1) (q : Nat) :
    Function.Exact
      (toricKoszulDifferential I (AddMonoidAlgebra.mapRingHom _
        (algebraMap (WittVector C.p C.k) (FractionRing (WittVector C.p C.k)))
          (toricLift I)) k (q + 1)).mulVecLin
      (toricKoszulDifferential I (AddMonoidAlgebra.mapRingHom _
        (algebraMap (WittVector C.p C.k) (FractionRing (WittVector C.p C.k)))
          (toricLift I)) k q).mulVecLin :=
  toricKoszulExactness_transfer I k q (toricRankCheck_exact I hcheck k hk hkN q)

end

end Projective.VerifiedAlgorithm
