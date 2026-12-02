import PoleReduction.Algorithm.ComputedGriffithsBasis
import PoleReduction.DifferentialForms.RecursiveNondegenerateReduction
import PoleReduction.DifferentialForms.ControlledProjectiveReduction
import Mathlib.Algebra.BigOperators.Fin

/-!
# Polynomial splittings from the selected minors

The relation coefficients and the unused coordinate columns give linear maps
on actual homogeneous polynomials. Mixed generator degrees include the
controlled Jacobian generators. Truncating these maps gives the finite maps
computed with the same pivots and the finite unit inverse.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open MvPolynomial Koszul Module
open scoped BigOperators

variable {R S : Type*} [CommRing R] [CommRing S] {N : Nat}

/-- Flatten the generator blocks in their given order, including empty blocks. -/
def generatorBlockIndex (N : Nat) (e : Fin (N + 1) → Nat) (q : Int) :
    ((i : Fin (N + 1)) × Fin (homogeneousMonomials N (q - (e i : Int))).length) ≃
      Fin (∑ i, (homogeneousMonomials N (q - (e i : Int))).length) :=
  finSigmaFinEquiv (m := N + 1)
    (n := fun i => (homogeneousMonomials N (q - (e i : Int))).length)

/-- The mixed-degree generator matrix with ordered finite row and column indices. -/
def homogeneousRelationMatrix (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R)
    (e : Fin (N + 1) → Nat) (q : Int) :=
  (homogeneousGeneratorMatrix g e q).submatrix id (generatorBlockIndex N e q).symm

theorem homogeneousRelationMatrix_apply
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R)
    (e : Fin (N + 1) → Nat) (hg : ∀ i, (g i).IsHomogeneous (e i)) (q : Int)
    (c : Fin (∑ i, (homogeneousMonomials N (q - (e i : Int))).length) → R) :
    (homogeneousRelationMatrix g e q).mulVec c =
      (homogeneousCoefficientCoordinates R N q).symm
        (homogeneousGeneratorMap g e hg q (fun i =>
          homogeneousSynthesis R N (q - (e i : Int))
            (fun j => c (generatorBlockIndex N e q ⟨i, j⟩)))) := by
  classical
  rw [← homogeneousGeneratorMatrix_spec g e hg q
    (fun j => c (generatorBlockIndex N e q j))]
  ext row
  exact Fintype.sum_equiv (generatorBlockIndex N e q).symm _ _
    (fun j => by simp [homogeneousRelationMatrix])

theorem homogeneousRelationMatrix_map (φ : R →+* S)
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R)
    (e : Fin (N + 1) → Nat) (q : Int) :
    homogeneousRelationMatrix (fun i => map φ (g i)) e q =
      (homogeneousRelationMatrix g e q).map φ := by
  unfold homogeneousRelationMatrix
  rw [homogeneousGeneratorMatrix_map]
  rfl

/-- Remainder and generator coefficient maps, in actual homogeneous pieces. -/
abbrev PolynomialSplittingMaps (R : Type*) [CommRing R] (N : Nat)
    (e : Fin (N + 1) → Nat) (q : Int) :=
  (coefficientSpace R (Fin (N + 1)) q →ₗ[R] coefficientSpace R (Fin (N + 1)) q) ×
    ((i : Fin (N + 1)) → coefficientSpace R (Fin (N + 1)) q →ₗ[R]
      coefficientSpace R (Fin (N + 1)) (q - (e i : Int)))

/-- Transport displayed coefficient matrices through monomial synthesis. -/
def polynomialSplittingMaps (e : Fin (N + 1) → Nat) (q : Int)
    (S : Matrix (Fin (∑ i, (homogeneousMonomials N (q - (e i : Int))).length))
      (Fin (homogeneousMonomials N q).length) R)
    (P : Matrix (Fin (homogeneousMonomials N q).length)
      (Fin (homogeneousMonomials N q).length) R) : PolynomialSplittingMaps R N e q :=
  ((homogeneousCoefficientCoordinates R N q).toLinearMap ∘ₗ P.mulVecLin ∘ₗ
      (homogeneousCoefficientCoordinates R N q).symm.toLinearMap,
    fun i => (homogeneousCoefficientCoordinates R N (q - (e i : Int))).toLinearMap ∘ₗ
      (LinearMap.pi fun j => LinearMap.proj (generatorBlockIndex N e q ⟨i, j⟩)) ∘ₗ
        S.mulVecLin ∘ₗ (homogeneousCoefficientCoordinates R N q).symm.toLinearMap)

@[simp]
theorem polynomialSplittingMaps_remainder_apply (e : Fin (N + 1) → Nat) (q : Int)
    (S : Matrix (Fin (∑ i, (homogeneousMonomials N (q - (e i : Int))).length))
      (Fin (homogeneousMonomials N q).length) R)
    (P : Matrix (Fin (homogeneousMonomials N q).length)
      (Fin (homogeneousMonomials N q).length) R)
    (b : coefficientSpace R (Fin (N + 1)) q) :
    (polynomialSplittingMaps e q S P).1 b =
      homogeneousSynthesis R N q
        (P.mulVec ((homogeneousCoefficientCoordinates R N q).symm b)) := rfl

@[simp]
theorem polynomialSplittingMaps_coefficient_apply (e : Fin (N + 1) → Nat) (q : Int)
    (S : Matrix (Fin (∑ i, (homogeneousMonomials N (q - (e i : Int))).length))
      (Fin (homogeneousMonomials N q).length) R)
    (P : Matrix (Fin (homogeneousMonomials N q).length)
      (Fin (homogeneousMonomials N q).length) R)
    (b : coefficientSpace R (Fin (N + 1)) q) (i : Fin (N + 1)) :
    (polynomialSplittingMaps e q S P).2 i b =
      homogeneousSynthesis R N (q - (e i : Int)) (fun j =>
        S.mulVec ((homogeneousCoefficientCoordinates R N q).symm b)
          (generatorBlockIndex N e q ⟨i, j⟩)) := rfl

private theorem polynomialSplittingMaps_spec
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R)
    (e : Fin (N + 1) → Nat) (hg : ∀ i, (g i).IsHomogeneous (e i)) (q : Int)
    (S : Matrix (Fin (∑ i, (homogeneousMonomials N (q - (e i : Int))).length))
      (Fin (homogeneousMonomials N q).length) R)
    (P : Matrix (Fin (homogeneousMonomials N q).length)
      (Fin (homogeneousMonomials N q).length) R)
    (h : homogeneousRelationMatrix g e q * S + P = 1)
    (b : coefficientSpace R (Fin (N + 1)) q) :
    ((polynomialSplittingMaps e q S P).1 b).val +
      ∑ i, ((polynomialSplittingMaps e q S P).2 i b).val * g i = b.val := by
  have hv := congrArg (fun M => homogeneousCoefficientCoordinates R N q
    (M.mulVec ((homogeneousCoefficientCoordinates R N q).symm b))) h
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, map_add,
    homogeneousRelationMatrix_apply g e hg, LinearEquiv.apply_symm_apply,
    Matrix.one_mulVec] at hv
  have hv' := congrArg Subtype.val hv
  simp only [polynomialSplittingMaps_remainder_apply, polynomialSplittingMaps_coefficient_apply]
  exact (add_comm _ _).trans hv'

variable (C : CoefficientInput)

/-- Exact maps from the ordered residue pivots and their integral unit minor. -/
def computedProjectiveSplittings
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) (WittVector C.p C.k))
    (e : Fin (N + 1) → Nat) (q : Int) :
    PolynomialSplittingMaps (WittVector C.p C.k) N e q :=
  polynomialSplittingMaps e q
    (computedRelationCoefficients C (homogeneousRelationMatrix g e q))
    (complementColumns C (homogeneousRelationMatrix g e q) *
      computedQuotientCoordinates C (homogeneousRelationMatrix g e q))

/-- The computed remainder and coefficients decompose the polynomial itself. -/
theorem computedProjectiveSplittings_spec
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) (WittVector C.p C.k))
    (e : Fin (N + 1) → Nat) (hg : ∀ i, (g i).IsHomogeneous (e i)) (q : Int)
    (b : coefficientSpace (WittVector C.p C.k) (Fin (N + 1)) q) :
    ((computedProjectiveSplittings C g e q).1 b).val +
      ∑ i, ((computedProjectiveSplittings C g e q).2 i b).val * g i = b.val := by
  exact polynomialSplittingMaps_spec g e hg q _ _
    (computedDecomposition C (homogeneousRelationMatrix g e q)) b

/-- Finite maps use the same pivots and the finite determinant inverse search. -/
def computedFiniteProjectiveSplittings
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) (WittVector C.p C.k))
    (e : Fin (N + 1) → Nat) (q : Int) (j : Nat) :
    PolynomialSplittingMaps (A C j) N e q :=
  polynomialSplittingMaps e q
    (computedSplitting C (homogeneousRelationMatrix g e q) j).1
    ((complementColumns C (homogeneousRelationMatrix g e q)).map (WittVector.truncate j) *
      (computedSplitting C (homogeneousRelationMatrix g e q) j).2)

/-- The finite identity holds for every finite polynomial, including at precision zero. -/
theorem computedFiniteProjectiveSplittings_spec
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) (WittVector C.p C.k))
    (e : Fin (N + 1) → Nat) (hg : ∀ i, (g i).IsHomogeneous (e i)) (q : Int) (j : Nat)
    (b : coefficientSpace (A C j) (Fin (N + 1)) q) :
    ((computedFiniteProjectiveSplittings C g e q j).1 b).val +
      ∑ i, ((computedFiniteProjectiveSplittings C g e q j).2 i b).val *
        map (WittVector.truncate j) (g i) = b.val := by
  unfold computedFiniteProjectiveSplittings
  refine polynomialSplittingMaps_spec (fun i => map (WittVector.truncate j) (g i)) e
    (fun i => (hg i).map _) q _ _ ?_ b
  have h := congrArg (WittVector.truncate (p := C.p) (R := C.k) j).mapMatrix
    (computedDecomposition C (homogeneousRelationMatrix g e q))
  simpa only [computedSplitting_eq_truncate, homogeneousRelationMatrix_map,
    RingHom.mapMatrix_apply, map_add, map_one, Matrix.map_mul] using h

/-- Coefficient extension of an actual homogeneous polynomial. -/
def mapHomogeneous (φ : R →+* S) (q : Int)
    (b : coefficientSpace R (Fin (N + 1)) q) :
    coefficientSpace S (Fin (N + 1)) q :=
  ⟨map φ b.val, by
    intro u hu
    apply b.property
    intro hz
    apply hu
    rw [MvPolynomial.coeff_map, hz, map_zero]⟩

theorem homogeneousSynthesis_map (φ : R →+* S) (q : Int)
    (c : Fin (homogeneousMonomials N q).length → R) :
    (homogeneousSynthesis S N q (fun i => φ (c i))).val =
      map φ (homogeneousSynthesis R N q c).val := by
  classical
  simp only [homogeneousSynthesis, Submodule.coe_sum, Submodule.coe_smul, map_sum,
    Koszul.homogeneousMonomial_val, smul_monomial, smul_eq_mul, mul_one,
    MvPolynomial.map_monomial]

theorem polynomialSplittingMaps_map (φ : R →+* S)
    (e : Fin (N + 1) → Nat) (q : Int)
    (S : Matrix (Fin (∑ i, (homogeneousMonomials N (q - (e i : Int))).length))
      (Fin (homogeneousMonomials N q).length) R)
    (P : Matrix (Fin (homogeneousMonomials N q).length)
      (Fin (homogeneousMonomials N q).length) R)
    (b : coefficientSpace R (Fin (N + 1)) q) :
    ((polynomialSplittingMaps e q (S.map φ) (P.map φ)).1 (mapHomogeneous φ q b)).val =
        map φ ((polynomialSplittingMaps e q S P).1 b).val ∧
      ∀ i, ((polynomialSplittingMaps e q (S.map φ) (P.map φ)).2 i
          (mapHomogeneous φ q b)).val =
        map φ ((polynomialSplittingMaps e q S P).2 i b).val := by
  have hx : (homogeneousCoefficientCoordinates _ N q).symm (mapHomogeneous φ q b) =
      fun i => φ ((homogeneousCoefficientCoordinates R N q).symm b i) := by
    funext i
    exact MvPolynomial.coeff_map φ _ _
  constructor
  · change (homogeneousSynthesis _ N q ((P.map φ).mulVec _)).val = _
    simp only [LinearEquiv.coe_coe] at *
    rw [hx]
    simpa only [RingHom.map_mulVec, Function.comp_def,
      polynomialSplittingMaps_remainder_apply] using
      homogeneousSynthesis_map φ q
        (P.mulVec ((homogeneousCoefficientCoordinates R N q).symm b))
  · intro i
    change (homogeneousSynthesis _ N (q - (e i : Int))
      (fun j => (S.map φ).mulVec _ (generatorBlockIndex N e q ⟨i, j⟩))).val = _
    simp only [LinearEquiv.coe_coe] at *
    rw [hx]
    simpa only [RingHom.map_mulVec, Function.comp_def,
      polynomialSplittingMaps_coefficient_apply] using
      homogeneousSynthesis_map φ (q - (e i : Int))
        (fun j => S.mulVec ((homogeneousCoefficientCoordinates R N q).symm b)
          (generatorBlockIndex N e q ⟨i, j⟩))

/-- Every finite polynomial map is reduction of its exact integral map. -/
theorem computedProjectiveSplittings_eq_truncate
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) (WittVector C.p C.k))
    (e : Fin (N + 1) → Nat) (q : Int) (j : Nat)
    (b : coefficientSpace (WittVector C.p C.k) (Fin (N + 1)) q) :
    ((computedFiniteProjectiveSplittings C g e q j).1
        (mapHomogeneous (WittVector.truncate j) q b)).val =
      map (WittVector.truncate j) ((computedProjectiveSplittings C g e q).1 b).val ∧
    ∀ i, ((computedFiniteProjectiveSplittings C g e q j).2 i
        (mapHomogeneous (WittVector.truncate j) q b)).val =
      map (WittVector.truncate j) ((computedProjectiveSplittings C g e q).2 i b).val := by
  unfold computedFiniteProjectiveSplittings computedProjectiveSplittings
  rw [computedSplitting_eq_truncate]
  dsimp only
  rw [← Matrix.map_mul]
  exact polynomialSplittingMaps_map _ e q _ _ b

theorem homogeneousRelationMatrix_range
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R)
    (e : Fin (N + 1) → Nat) (hg : ∀ i, (g i).IsHomogeneous (e i)) (q : Int) :
    LinearMap.range (homogeneousRelationMatrix g e q).mulVecLin =
      LinearMap.ker (((quotientProjection (Ideal.span (Set.range g)) q).rangeRestrict).comp
        (homogeneousCoefficientCoordinates R N q).toLinearMap) := by
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change (Ideal.span (Set.range g)).mkQ
      (homogeneousCoefficientCoordinates R N q ((homogeneousRelationMatrix g e q).mulVec c)).val = 0
    rw [homogeneousRelationMatrix_apply g e hg, LinearEquiv.apply_symm_apply]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change (∑ i, (homogeneousSynthesis R N (q - (e i : Int))
      (fun j => c (generatorBlockIndex N e q ⟨i, j⟩))).val * g i) ∈ _
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_range_self i))
  · intro hx
    have hx' : (homogeneousCoefficientCoordinates R N q x).val ∈
        Ideal.span (Set.range g) := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      exact congrArg Subtype.val hx
    obtain ⟨a, ha⟩ := homogeneousGeneratorMap_surjects_ideal g e hg q
      (homogeneousCoefficientCoordinates R N q x) hx'
    let ac : ((i : Fin (N + 1)) × Fin (homogeneousMonomials N (q - (e i : Int))).length) → R :=
      fun ij => (homogeneousCoefficientCoordinates R N (q - (e ij.1 : Int))).symm (a ij.1) ij.2
    let c := ac ∘ (generatorBlockIndex N e q).symm
    have hca (ij) : c (generatorBlockIndex N e q ij) = ac ij :=
      congrArg ac ((generatorBlockIndex N e q).symm_apply_apply ij)
    refine ⟨c, ?_⟩
    change (homogeneousRelationMatrix g e q).mulVec c = x
    rw [homogeneousRelationMatrix_apply g e hg]
    have hc : (fun i => homogeneousSynthesis R N (q - (e i : Int))
        (fun j => c (generatorBlockIndex N e q ⟨i, j⟩))) = a := by
      simp_rw [hca]
      funext i
      exact (homogeneousCoefficientCoordinates R N _).apply_symm_apply (a i)
    rw [hc, ha, LinearEquiv.symm_apply_apply]

/-- Ideal membership makes the actual mixed generator matrix surjective. -/
theorem homogeneousRelationMatrix_surjective
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R)
    (e : Fin (N + 1) → Nat) (hg : ∀ i, (g i).IsHomogeneous (e i)) (q : Int)
    (hmem : ∀ b : coefficientSpace R (Fin (N + 1)) q,
      b.val ∈ Ideal.span (Set.range g)) :
    Function.Surjective (homogeneousRelationMatrix g e q).mulVecLin := by
  apply LinearMap.range_eq_top.mp
  rw [homogeneousRelationMatrix_range g e hg]
  apply top_le_iff.mp
  intro x _
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hmem _)

theorem homogeneousRelationMatrix_rank {K : Type*} [Field K]
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K)
    (e : Fin (N + 1) → Nat) (hg : ∀ i, (g i).IsHomogeneous (e i)) (q : Int) :
    (homogeneousMonomials N q).length - (homogeneousRelationMatrix g e q).rank =
      Module.finrank K (quotientPiece (Ideal.span (Set.range g)) q) := by
  let P := ((quotientProjection (Ideal.span (Set.range g)) q).rangeRestrict).comp
    (homogeneousCoefficientCoordinates K N q).toLinearMap
  have hs : Function.Surjective P := by
    rintro ⟨x, b, rfl⟩
    exact ⟨(homogeneousCoefficientCoordinates K N q).symm b, by
      apply Subtype.ext
      change (quotientProjection _ q) ((homogeneousCoefficientCoordinates K N q)
        ((homogeneousCoefficientCoordinates K N q).symm b)) = _
      rw [LinearEquiv.apply_symm_apply]⟩
  have h := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_pi, Fintype.card_fin] at h
  rw [Matrix.rank, homogeneousRelationMatrix_range g e hg]
  exact Nat.sub_eq_of_eq_add h.symm

/-- Above a residue cutoff there are no unused rows in the selected complement. -/
theorem computedProjectiveComplement_empty
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) (WittVector C.p C.k))
    (e : Fin (N + 1) → Nat) (hg : ∀ i, (g i).IsHomogeneous (e i)) (q : Int)
    (hmem : ∀ b : coefficientSpace C.k (Fin (N + 1)) q,
      b.val ∈ Ideal.span (Set.range fun i => map WittVector.constantCoeff (g i))) :
    IsEmpty (ComplementRows C (homogeneousRelationMatrix g e q)) := by
  apply Fintype.card_eq_zero_iff.mp
  rw [complementRows_card, ← homogeneousRelationMatrix_map]
  have hs := homogeneousRelationMatrix_surjective
    (fun i => map WittVector.constantCoeff (g i)) e (fun i => (hg i).map _) q hmem
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_pi,
    Fintype.card_fin, Nat.sub_self]

/-- Both exact and finite remainders vanish whenever the residue piece vanishes. -/
theorem computedProjectiveSplittings_remainder_eq_zero
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) (WittVector C.p C.k))
    (e : Fin (N + 1) → Nat) (hg : ∀ i, (g i).IsHomogeneous (e i)) (q : Int)
    (hmem : ∀ b : coefficientSpace C.k (Fin (N + 1)) q,
      b.val ∈ Ideal.span (Set.range fun i => map WittVector.constantCoeff (g i))) :
    (computedProjectiveSplittings C g e q).1 = 0 ∧
      ∀ j, (computedFiniteProjectiveSplittings C g e q j).1 = 0 := by
  let _ := computedProjectiveComplement_empty C g e hg q hmem
  have hP : complementColumns C (homogeneousRelationMatrix g e q) *
      computedQuotientCoordinates C (homogeneousRelationMatrix g e q) = 0 := by
    ext i k
    simp [Matrix.mul_apply]
  constructor
  · apply LinearMap.ext
    intro b
    change (polynomialSplittingMaps e q _ _).1 b = 0
    rw [polynomialSplittingMaps_remainder_apply, hP, Matrix.zero_mulVec]
    exact (homogeneousCoefficientCoordinates (WittVector C.p C.k) N q).map_zero
  · intro j
    have hPj : (complementColumns C (homogeneousRelationMatrix g e q)).map
        (WittVector.truncate j) *
          (computedSplitting C (homogeneousRelationMatrix g e q) j).2 = 0 := by
      ext i k
      simp [Matrix.mul_apply]
    apply LinearMap.ext
    intro b
    change (polynomialSplittingMaps e q _ _).1 b = 0
    rw [polynomialSplittingMaps_remainder_apply, hPj, Matrix.zero_mulVec]
    exact (homogeneousCoefficientCoordinates (A C j) N q).map_zero

/-- Macaulay's cited cutoff applies to the mixed-degree controlled generators. -/
theorem computedProjectiveSplittings_zero_above
    (hmac : DifferentialForms.MacaulayCutoff C.k)
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) (WittVector C.p C.k))
    (e : Fin (N + 1) → Nat) (hg : ∀ i, (g i).IsHomogeneous (e i))
    (he : ∀ i, 1 ≤ e i)
    (hpowers : ∀ i, ∃ t : Nat, X i ^ t ∈
      Ideal.span (Set.range fun i => map WittVector.constantCoeff (g i)))
    (q : Nat) (hq : ∑ i, (e i - 1) < q) :
    (computedProjectiveSplittings C g e q).1 = 0 ∧
      ∀ j, (computedFiniteProjectiveSplittings C g e q j).1 = 0 := by
  apply computedProjectiveSplittings_remainder_eq_zero C g e hg q
  intro b
  exact hmac (N + 1) _ e (fun i => (hg i).map _) he hpowers b.val q
    (homogeneous_nat_of_int b.property) hq

/-- Equal-degree cutoffs use the proved homogeneous ideal theorem. -/
theorem computedProjectiveSplittings_equal_degree_zero_above
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) (WittVector C.p C.k))
    (d : Nat) (hg : ∀ i, (g i).IsHomogeneous d)
    (hpowers : ∀ i, ∃ t : Nat, X i ^ t ∈
      Ideal.span (Set.range fun i => map WittVector.constantCoeff (g i)))
    (q : Nat) (hq : (N + 1) * (d - 1) < q) :
    (computedProjectiveSplittings C g (fun _ => d) q).1 = 0 ∧
      ∀ j, (computedFiniteProjectiveSplittings C g (fun _ => d) q j).1 = 0 := by
  apply computedProjectiveSplittings_remainder_eq_zero C g (fun _ => d) hg q
  intro b
  exact homogeneous_mem_ideal_above (fun i => map WittVector.constantCoeff (g i))
    hpowers d (fun i => (hg i).map _) b.val q (homogeneous_nat_of_int b.property) hq

/-- Finite splittings reduce the exact maps, and their remainders vanish above the cutoff. -/
theorem computedProjectiveSplittings_truncate
    (hmac : DifferentialForms.MacaulayCutoff C.k)
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) (WittVector C.p C.k))
    (e : Fin (N + 1) → Nat) (hg : ∀ i, (g i).IsHomogeneous (e i))
    (he : ∀ i, 1 ≤ e i)
    (hpowers : ∀ i, ∃ t : Nat, X i ^ t ∈
      Ideal.span (Set.range fun i => map WittVector.constantCoeff (g i)))
    (q : Nat) (hq : ∑ i, (e i - 1) < q) (j : Nat)
    (b : coefficientSpace (WittVector C.p C.k) (Fin (N + 1)) q) :
    (((computedFiniteProjectiveSplittings C g e q j).1
        (mapHomogeneous (WittVector.truncate j) q b)).val =
      map (WittVector.truncate j) ((computedProjectiveSplittings C g e q).1 b).val ∧
      ∀ i, ((computedFiniteProjectiveSplittings C g e q j).2 i
          (mapHomogeneous (WittVector.truncate j) q b)).val =
        map (WittVector.truncate j) ((computedProjectiveSplittings C g e q).2 i b).val) ∧
    (computedProjectiveSplittings C g e q).1 = 0 ∧
      (computedFiniteProjectiveSplittings C g e q j).1 = 0 := by
  exact ⟨computedProjectiveSplittings_eq_truncate C g e q j b,
    (computedProjectiveSplittings_zero_above C hmac g e hg he hpowers q hq).1,
    (computedProjectiveSplittings_zero_above C hmac g e hg he hpowers q hq).2 j⟩

/-- Above the Jacobian cutoff, the same coefficient maps give homogeneous reduction. -/
def computedHomogeneousSplitting
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) (WittVector C.p C.k))
    (d : Nat) (hg : ∀ i, (g i).IsHomogeneous d)
    (hpowers : ∀ i, ∃ t : Nat, X i ^ t ∈
      Ideal.span (Set.range fun i => map WittVector.constantCoeff (g i)))
    (q : Nat) (hq : (N + 1) * (d - 1) < q) :
    HomogeneousSplitting g d hg q where
  sectionMap := LinearMap.pi (computedProjectiveSplittings C g (fun _ => d) q).2
  right_inv := by
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    change ∑ i, ((computedProjectiveSplittings C g (fun _ => d) q).2 i b).val * g i = b.val
    have h := computedProjectiveSplittings_spec C g (fun _ => d) hg q b
    have hz := (computedProjectiveSplittings_equal_degree_zero_above C g d hg hpowers q hq).1
    simpa only [hz, LinearMap.zero_apply, ZeroMemClass.coe_zero, zero_add] using h

private theorem homogeneousRelationQuotient_free_rank
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) (WittVector C.p C.k))
    (d : Nat) (hd : 0 < d) (hg : ∀ i, (g i).IsHomogeneous d)
    (hpowers : ∀ i, ∃ t : Nat, X i ^ t ∈
      Ideal.span (Set.range fun i => map WittVector.constantCoeff (g i))) (q : Int) :
    Module.Free (WittVector C.p C.k)
      (RelationQuotient C (homogeneousRelationMatrix g (fun _ => d) q)) ∧
      Module.finrank (WittVector C.p C.k)
        (RelationQuotient C (homogeneousRelationMatrix g (fun _ => d) q)) =
          (homogeneousMonomials N q).length -
            ((homogeneousRelationMatrix g (fun _ => d) q).map WittVector.constantCoeff).rank := by
  classical
  let P := ((quotientProjection (Ideal.span (Set.range g)) q).rangeRestrict).comp
    (homogeneousCoefficientCoordinates (WittVector C.p C.k) N q).toLinearMap
  have hs : Function.Surjective P := by
    rintro ⟨x, b, rfl⟩
    exact ⟨(homogeneousCoefficientCoordinates (WittVector C.p C.k) N q).symm b, by
      apply Subtype.ext
      change (quotientProjection _ q) ((homogeneousCoefficientCoordinates _ N q)
        ((homogeneousCoefficientCoordinates _ N q).symm b)) = _
      rw [LinearEquiv.apply_symm_apply]⟩
  let E : RelationQuotient C (homogeneousRelationMatrix g (fun _ => d) q) ≃ₗ[WittVector C.p C.k]
      quotientPiece (Ideal.span (Set.range g)) q :=
    (Submodule.quotEquivOfEq _ _ (homogeneousRelationMatrix_range g (fun _ => d) hg q)).trans
      (P.quotKerEquivOfSurjective hs)
  obtain ⟨hli, hspan⟩ := liftedQuotientMonomial_basis g d hd hg hpowers q
  let B := Basis.mk hli (by rw [hspan])
  let _ := Module.Free.of_basis B
  refine ⟨Module.Free.of_equiv E.symm, ?_⟩
  calc
    _ = Module.finrank (WittVector C.p C.k)
        (quotientPiece (Ideal.span (Set.range g)) q) := E.finrank_eq
    _ = Nat.card (residueMonomialIndex
        (WittVector.constantCoeff : WittVector C.p C.k →+* C.k) g q) :=
      Module.finrank_eq_nat_card_basis B
    _ = Module.finrank C.k (quotientPiece
        (Ideal.span (Set.range fun i => map WittVector.constantCoeff (g i))) q) :=
      card_quotientMonomialBasisIndex C.k (Fin (N + 1)) _ q
    _ = _ := by
      rw [← homogeneousRelationMatrix_map]
      exact (homogeneousRelationMatrix_rank _ (fun _ => d) (fun i => (hg i).map _) q).symm

/-- Equal-degree remainders kill the actual ideal, using its proved free quotient rank. -/
def computedRemainderSplitting
    (g : Fin (N + 1) → MvPolynomial (Fin (N + 1)) (WittVector C.p C.k))
    (d : Nat) (hd : 0 < d) (hg : ∀ i, (g i).IsHomogeneous d)
    (hpowers : ∀ i, ∃ t : Nat, X i ^ t ∈
      Ideal.span (Set.range fun i => map WittVector.constantCoeff (g i))) (q : Int) :
    RemainderSplitting g d q where
  remainder := (computedProjectiveSplittings C g (fun _ => d) q).1
  coeff := (computedProjectiveSplittings C g (fun _ => d) q).2
  equation := computedProjectiveSplittings_spec C g (fun _ => d) hg q
  kills := by
    intro b hb
    obtain ⟨hfree, hrank⟩ := homogeneousRelationQuotient_free_rank C g d hd hg hpowers q
    let _ := hfree
    have hx : (homogeneousCoefficientCoordinates (WittVector C.p C.k) N q).symm b ∈
        LinearMap.range (homogeneousRelationMatrix g (fun _ => d) q).mulVecLin := by
      rw [homogeneousRelationMatrix_range g (fun _ => d) hg]
      apply Subtype.ext
      change (Ideal.span (Set.range g)).mkQ
        (homogeneousCoefficientCoordinates (WittVector C.p C.k) N q
          ((homogeneousCoefficientCoordinates (WittVector C.p C.k) N q).symm b)).val = 0
      rw [LinearEquiv.apply_symm_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hb
    obtain ⟨a, ha⟩ := hx
    change (polynomialSplittingMaps _ q _ _).1 b = 0
    rw [polynomialSplittingMaps_remainder_apply]
    rw [← Matrix.mulVec_mulVec, ← ha]
    simp only [Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec a (computedQuotientCoordinates C
      (homogeneousRelationMatrix g (fun _ => d) q)), computedCoordinates_relations C _ hrank,
      Matrix.zero_mulVec, Matrix.mulVec_zero]
    exact (homogeneousCoefficientCoordinates (WittVector C.p C.k) N q).map_zero

/-- The ordinary derivative specialization is defined in every numerator degree. -/
abbrev computedDerivativeSplittings
    (f : MvPolynomial (Fin (N + 1)) (WittVector C.p C.k)) (d : Nat) (q : Int) :=
  computedProjectiveSplittings C (fun i => pderiv i f) (fun _ => d - 1) q

/-- The mixed degrees of the controlled Jacobian generators. -/
def controlledGeneratorDegree {n : Nat} (d : Nat) (T : Finset (Fin (n + 2)))
    (i : Fin (n + 2)) : Nat := if i ∈ T then d - 1 else d

theorem controlledGeneratorDegree_homogeneous {n d : Nat}
    (f : MvPolynomial (Fin (n + 2)) R) (hf : f.IsHomogeneous d) (T : Finset (Fin (n + 2))) :
    ∀ i, (DifferentialForms.controlledGenerator f T i).IsHomogeneous
      (controlledGeneratorDegree d T i) := by
  intro i
  by_cases hi : i ∈ T
  · simpa only [DifferentialForms.controlledGenerator, controlledGeneratorDegree, ite_eq_left hi]
      using hf.pderiv (i := i)
  · simpa only [DifferentialForms.controlledGenerator, controlledGeneratorDegree, ite_eq_right hi]
      using logGenerator_homogeneous f d hf i

/-- Controlled reduction uses the computed coefficients once the residue piece vanishes. -/
def computedControlledSplitting {n d : Nat}
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k)) (hf : f.IsHomogeneous d)
    (hd : 0 < d) (T : Finset (Fin (n + 2))) (q : Nat)
    (hmem : ∀ b : coefficientSpace C.k (Fin (n + 2)) q,
      b.val ∈ Ideal.span (Set.range fun i => map WittVector.constantCoeff
        (DifferentialForms.controlledGenerator f T i))) :
    DifferentialForms.ControlledSplitting f d T q where
  coeff := fun i => (coefficientSpace (WittVector C.p C.k) (Fin (n + 2))
    ((q : Int) - (controlledGeneratorDegree d T i : Int))).subtype ∘ₗ
      (computedProjectiveSplittings C (DifferentialForms.controlledGenerator f T)
        (controlledGeneratorDegree d T) q).2 i
  coeff_homogeneous := by
    intro i b
    have h := ((computedProjectiveSplittings C (DifferentialForms.controlledGenerator f T)
      (controlledGeneratorDegree d T) q).2 i b).property
    change (((computedProjectiveSplittings C (DifferentialForms.controlledGenerator f T)
      (controlledGeneratorDegree d T) q).2 i b).val).IsWeightedHomogeneous
        (1 : Fin (n + 2) → Int) ((q : Int) - (controlledGeneratorDegree d T i : Int)) at h
    change (((computedProjectiveSplittings C (DifferentialForms.controlledGenerator f T)
      (controlledGeneratorDegree d T) q).2 i b).val).IsWeightedHomogeneous _ _
    convert h using 1
    dsimp only [controlledGeneratorDegree]
    split_ifs <;> push_cast [Nat.cast_sub hd] <;> ring
  equation := by
    intro b
    change ∑ i, ((computedProjectiveSplittings C (DifferentialForms.controlledGenerator f T)
      (controlledGeneratorDegree d T) q).2 i b).val *
        DifferentialForms.controlledGenerator f T i = b.val
    have h := computedProjectiveSplittings_spec C (DifferentialForms.controlledGenerator f T)
      (controlledGeneratorDegree d T) (controlledGeneratorDegree_homogeneous f hf T) q b
    have hz := (computedProjectiveSplittings_remainder_eq_zero C
      (DifferentialForms.controlledGenerator f T) (controlledGeneratorDegree d T)
        (controlledGeneratorDegree_homogeneous f hf T) q hmem).1
    simpa only [hz, LinearMap.zero_apply, ZeroMemClass.coe_zero, zero_add] using h

/-- Recursive reduction keeps a separate computed complement in every graded piece. -/
def computedRecursiveSplittings {n d : Nat}
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k)) (hf : f.IsHomogeneous d)
    (hd : 0 < d)
    (hpowers : ∀ i, ∃ t : Nat, X i ^ t ∈ Ideal.span (Set.range fun i =>
      map WittVector.constantCoeff (DifferentialForms.logJacobianGenerator f i))) (r : Nat) :
    DifferentialForms.RecursiveSplittings f d r := fun l =>
  computedRemainderSplitting C (DifferentialForms.logJacobianGenerator f) d hd
    (logGenerator_homogeneous f d hf) hpowers ((d * l + r : Nat) : Int)

/-- Each recursive block is the actual homogeneous quotient, with its own cutoff. -/
theorem computedRecursiveSplittings_spec {n d : Nat}
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k)) (hf : f.IsHomogeneous d)
    (hd : 0 < d)
    (hpowers : ∀ i, ∃ t : Nat, X i ^ t ∈ Ideal.span (Set.range fun i =>
      map WittVector.constantCoeff (DifferentialForms.logJacobianGenerator f i))) (r : Nat) :
    let s := computedRecursiveSplittings C f hf hd hpowers r
    (∀ l, Nonempty (DifferentialForms.RecursiveComplement s l ≃ₗ[WittVector C.p C.k]
      quotientPiece (Ideal.span (Set.range (DifferentialForms.logJacobianGenerator f)))
        ((d * l + r : Nat) : Int))) ∧
    (∀ l, (n + 2) * (d - 1) < d * l + r → (s l).remainder = 0) := by
  dsimp only
  constructor
  · intro l
    exact ⟨(computedRecursiveSplittings C f hf hd hpowers r l).quotientEquiv⟩
  · intro l hl
    exact (computedProjectiveSplittings_equal_degree_zero_above C
      (DifferentialForms.logJacobianGenerator f) d (logGenerator_homogeneous f d hf)
        hpowers (d * l + r) hl).1

end Projective.VerifiedAlgorithm
