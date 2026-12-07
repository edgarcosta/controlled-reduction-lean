import PoleReduction.Algorithm.ProjectiveReductionRounding

/-!
# Terminal coordinates in the computed Griffiths basis

Derivative reduction carries `(j - 1)!` with each pole-j block. Dividing by
that block's unit factorial gives its integral coordinates when `p > N`.
Here `N = n + 1`. The finite matrices use the selected pivots and ordered
unit inverse search.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open MvPolynomial Koszul DifferentialForms Module
open scoped BigOperators

universe u
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

variable (C : CoefficientInput.{u}) {n d : Nat}
variable (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k))

local notation "W" => WittVector C.p C.k
private abbrev terminalDegree (n d j : Nat) : Int := (j : Int) * d - (n + 2 : Nat)
local notation "q" => terminalDegree n d

/-- All numerator monomials at every retained pole, including empty pieces. -/
abbrev TerminalInputIndex :=
  Σ j : Fin (n + 2), Fin (homogeneousMonomials (n + 1) (q j.val)).length

abbrev TerminalRelations (R : Type*) := (j : Nat) →
  Matrix (Fin ((n + 2) * (homogeneousMonomials (n + 1)
    (q j - ((d - 1 : Nat) : Int))).length))
    (Fin (homogeneousMonomials (n + 1) (q j)).length) R

abbrev TerminalQuotients (R : Type*) := (j : Nat) →
  Matrix (GriffithsRows C (d := d) f (q j))
    (Fin (homogeneousMonomials (n + 1) (q j)).length) R

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Insert the quotient remainder at its own pole in the ordered basis. -/
def terminalRemainderMatrix (Q : TerminalQuotients C (d := d) f R) (j : Fin (n + 2)) :
    Matrix (ComputedGriffithsIndex C (d := d) f)
      (Fin (homogeneousMonomials (n + 1) (q j.val)).length) R :=
  fun i col => if h : i.1 = j then by subst j; exact Q i.1.val i.2 col else 0

/-- The displayed derivative coefficients use the computed relation matrix. -/
def terminalCoefficient (B : TerminalRelations (n := n) (d := d) R) (j : Nat)
    (i : Fin (n + 2)) :
    (Fin (homogeneousMonomials (n + 1) (q (j + 1))).length → R) →ₗ[R]
      coefficientSpace R (Fin (n + 2))
        (q (j + 1) - ((d - 1 : Nat) : Int)) :=
  (homogeneousCoefficientCoordinates R (n + 1)
    (q (j + 1) - ((d - 1 : Nat) : Int))).toLinearMap ∘ₗ
    (LinearMap.pi fun col : Fin (homogeneousMonomials (n + 1)
        (q (j + 1) - ((d - 1 : Nat) : Int))).length =>
      (LinearMap.proj (generatorColumnIndex (n + 1) d (q (j + 1)) ⟨i, col⟩) :
        (Fin ((n + 2) * (homogeneousMonomials (n + 1)
          (q (j + 1) - ((d - 1 : Nat) : Int))).length) → R) →ₗ[R] R)) ∘ₗ
      (B (j + 1)).mulVecLin

/-- Matrix of the divergence of the computed derivative coefficients. -/
def terminalDivergenceMatrix (B : TerminalRelations (n := n) (d := d) R) (j : Nat) :
    Matrix (Fin (homogeneousMonomials (n + 1) (q j)).length)
      (Fin (homogeneousMonomials (n + 1) (q (j + 1))).length) R :=
  LinearMap.toMatrix' (LinearMap.pi fun row =>
    (lcoeff R (homogeneousMonomialIndex (n + 1) (q j) row).val) ∘ₗ
      (∑ i, (pderiv i).toLinearMap ∘ₗ
        (coefficientSpace R (Fin (n + 2)) _).subtype ∘ₗ
          terminalCoefficient (n := n) (d := d) B j i))

/-- Factorial-cleared recursion uses no division. -/
def terminalClearedMatrix (B : TerminalRelations (n := n) (d := d) R)
    (Q : TerminalQuotients C (d := d) f R) : (j : Nat) →
    Matrix (ComputedGriffithsIndex C (d := d) f)
      (Fin (homogeneousMonomials (n + 1) (q j)).length) R
  | 0 => 0
  | j + 1 => if hj : j + 1 < n + 2 then
      (j.factorial : R) • terminalRemainderMatrix C (d := d) f Q ⟨j + 1, hj⟩ +
        terminalClearedMatrix B Q j * terminalDivergenceMatrix (n := n) (d := d) B j
    else 0

private theorem terminalCoefficient_map (φ : R →+* S)
    (B : TerminalRelations (n := n) (d := d) R) (j : Nat)
    (x : Fin (homogeneousMonomials (n + 1) (q (j + 1))).length → R) (i : Fin (n + 2)) :
    (terminalCoefficient (n := n) (d := d) (fun j => (B j).map φ) j i (fun col => φ (x col))).val =
      map φ (terminalCoefficient (n := n) (d := d) B j i x).val := by
  change (homogeneousSynthesis S (n + 1) _
    (fun col => ((B (j + 1)).map φ).mulVec (fun col => φ (x col))
      (generatorColumnIndex (n + 1) d _ ⟨i, col⟩))).val = _
  have hx : ((B (j + 1)).map φ).mulVec (fun col => φ (x col)) =
      fun row => φ ((B (j + 1)).mulVec x row) := by
    ext row
    exact (RingHom.map_mulVec φ (B (j + 1)) x row).symm
  rw [hx]
  exact homogeneousSynthesis_map φ _ _

private theorem terminalDivergenceMatrix_map (φ : R →+* S)
    (B : TerminalRelations (n := n) (d := d) R) (j : Nat) :
    terminalDivergenceMatrix (n := n) (d := d) (fun j => (B j).map φ) j =
      (terminalDivergenceMatrix (n := n) (d := d) B j).map φ := by
  classical
  ext row col
  simp only [terminalDivergenceMatrix, LinearMap.toMatrix'_apply,
    LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    Submodule.subtype_apply, lcoeff_apply, Matrix.map_apply]
  rw [← coeff_map, map_sum]
  have hx : (Pi.single col (1 : S)) =
      fun k : Fin (homogeneousMonomials (n + 1) (q (j + 1))).length =>
        φ ((Pi.single col (1 : R) : _ → R) k) := by
    ext k
    simp [Pi.single_apply]
  rw [hx]
  apply congrArg (fun b : MvPolynomial (Fin (n + 2)) S =>
    b.coeff (homogeneousMonomialIndex (n + 1) (q j) row).val)
  apply Finset.sum_congr rfl
  intro i _
  rw [terminalCoefficient_map]
  exact MvPolynomial.pderiv_map

private theorem terminalClearedMatrix_map (φ : R →+* S)
    (B : TerminalRelations (n := n) (d := d) R) (Q : TerminalQuotients C (d := d) f R) (j : Nat) :
    terminalClearedMatrix C (d := d) f (fun j => (B j).map φ) (fun j => (Q j).map φ) j =
      (terminalClearedMatrix C (d := d) f B Q j).map φ := by
  classical
  induction j with
  | zero => simp [terminalClearedMatrix]
  | succ j ih =>
    by_cases hj : j + 1 < n + 2
    · rw [terminalClearedMatrix, terminalClearedMatrix, dite_eq_left hj, dite_eq_left hj,
        ih, terminalDivergenceMatrix_map]
      rw [Matrix.map_add φ (fun _ _ => φ.map_add _ _), Matrix.map_mul]
      congr 1
      ext i col
      rcases i with ⟨a, row⟩
      by_cases h : a = (⟨j + 1, hj⟩ : Fin (n + 2))
      · subst a
        simp [terminalRemainderMatrix, smul_eq_mul]
      · simp [terminalRemainderMatrix, h, smul_eq_mul]
    · simp [terminalClearedMatrix, hj]

private def terminalExactRelations : TerminalRelations (n := n) (d := d) W :=
  fun j => computedRelationCoefficients C (griffithsRelationMatrix f d (q j))

private def terminalExactQuotients : TerminalQuotients C (d := d) f W :=
  fun j => computedQuotientCoordinates C (griffithsRelationMatrix f d (q j))

private def terminalFiniteRelations (M : Nat) : TerminalRelations (n := n) (d := d) (A C M) :=
  fun j => (computedSplitting C (griffithsRelationMatrix f d (q j)) M).1

private def terminalFiniteQuotients (M : Nat) : TerminalQuotients C (d := d) f (A C M) :=
  fun j => (computedSplitting C (griffithsRelationMatrix f d (q j)) M).2

private theorem terminalFactorial_nonzero (hp : n + 1 < C.p) (j : Fin (n + 2)) :
    ((j.val - 1).factorial : C.k) ≠ 0 := by
  rw [ne_eq, CharP.cast_eq_zero_iff C.k C.p, Nat.Prime.dvd_factorial C.prime.out]
  have hj := j.isLt
  omega

/-- Recursive Witt inversion fixes the exact terminal unit explicitly. -/
def terminalFactorialUnit (hp : n + 1 < C.p) (j : Fin (n + 2)) : Wˣ :=
  WittVector.mkUnit (a := Units.mk0 _ (terminalFactorial_nonzero C hp j))
    (map_natCast (WittVector.constantCoeff : W →+* C.k) (j.val - 1).factorial)

/-- The integral matrix converts every low-pole numerator to the computed basis. -/
def exactTerminalCoordinates (hp : n + 1 < C.p) :
    Matrix (ComputedGriffithsIndex C (d := d) f) (TerminalInputIndex (n := n) (d := d)) W :=
  fun i col => (↑(terminalFactorialUnit C hp col.1)⁻¹ : W) *
    terminalClearedMatrix C (d := d) f (terminalExactRelations C (d := d) f)
      (terminalExactQuotients C (d := d) f)
      col.1.val i col.2

/-- Finite terminal conversion divides each block by its own unit factorial. -/
def terminalCoordinates (M : Nat) :
    Matrix (ComputedGriffithsIndex C (d := d) f) (TerminalInputIndex (n := n) (d := d)) (A C M) :=
  fun i col => (unitInverse C ((col.1.val - 1).factorial : A C M)).getD 0 *
    terminalClearedMatrix C (d := d) f (terminalFiniteRelations C (d := d) f M)
      (terminalFiniteQuotients C (d := d) f M)
      col.1.val i col.2

/-- Finite unit division and every derivative step reduce the integral matrix. -/
theorem terminalCoordinates_truncate (hp : n + 1 < C.p) (M : Nat) :
    terminalCoordinates C (d := d) f M =
      (exactTerminalCoordinates C (d := d) f hp).map (WittVector.truncate M) := by
  have hB : terminalFiniteRelations C (d := d) f M =
      fun j => (terminalExactRelations C (d := d) f j).map (WittVector.truncate M) := by
    funext j
    exact congrArg Prod.fst (computedSplitting_eq_truncate C _ M)
  have hQ : terminalFiniteQuotients C (d := d) f M =
      fun j => (terminalExactQuotients C (d := d) f j).map (WittVector.truncate M) := by
    funext j
    exact congrArg Prod.snd (computedSplitting_eq_truncate C _ M)
  ext i col
  dsimp only [terminalCoordinates, exactTerminalCoordinates, Matrix.map_apply]
  rw [hB, hQ, terminalClearedMatrix_map, map_mul]
  simp only [Matrix.map_apply]
  suffices hinv : (unitInverse C ((col.1.val - 1).factorial : A C M)).getD 0 =
      WittVector.truncate M (↑(terminalFactorialUnit C hp col.1)⁻¹ : W) by
    rw [hinv]
  let u := terminalFactorialUnit C hp col.1
  have hu : (u : W) = ((col.1.val - 1).factorial : W) := rfl
  have hmul : ((col.1.val - 1).factorial : A C M) *
      WittVector.truncate M (↑u⁻¹ : W) = 1 := by
    rw [← map_natCast (WittVector.truncate (p := C.p) (R := C.k) M), ← hu,
      ← map_mul, Units.mul_inv, map_one]
  obtain ⟨v, hv, he⟩ := unitInverse_spec C _ (IsUnit.of_mul_eq_one _ hmul)
  rw [hv, Option.getD_some]
  calc
    v = v * (((col.1.val - 1).factorial : A C M) *
        WittVector.truncate M (↑u⁻¹ : W)) := by rw [hmul, mul_one]
    _ = _ := by rw [← mul_assoc, mul_comm v, he, one_mul]

variable (K : Type u) [Field K] [Algebra (WittVector C.p C.k) K]
variable (hf : f.IsHomogeneous d) (hd : 0 < d)

local notation "cl" => complementNumeratorClass W K f hf hd
local notation "H" => HomologicalComplex.homology (C := ModuleCat K)
  (complementGlobalDeRhamComplex K (map (algebraMap W K) f) (hf.map _) hd) (n + 1)

/-- Synthesize a coordinate vector as actual global de Rham classes. -/
def terminalClassMap : (ComputedGriffithsIndex C (d := d) f → W) →ₗ[W] H :=
  Fintype.linearCombination W (computedGriffithsFamily C f K hf hd)

private theorem terminalRemainder_spec (j : Fin (n + 2))
    (x : Fin (homogeneousMonomials (n + 1) (q j.val)).length → W) :
    terminalClassMap C f K hf hd
        ((terminalRemainderMatrix C (d := d) f (terminalExactQuotients C (d := d) f) j).mulVec x) =
      cl j.val (∑ row, (terminalExactQuotients C (d := d) f j.val).mulVec x row •
        computedGriffithsMonomial C f (q j.val) row) := by
  classical
  rw [terminalClassMap, Fintype.linearCombination_apply, Fintype.sum_sigma]
  have he (a : Fin (n + 2)) :
      (∑ row : GriffithsRows C (d := d) f (q a.val),
        (terminalRemainderMatrix C (d := d) f
          (terminalExactQuotients C (d := d) f) j).mulVec x ⟨a, row⟩ •
          computedGriffithsFamily C f K hf hd ⟨a, row⟩) =
        if h : a = j then by
          subst a
          exact ∑ row, (terminalExactQuotients C (d := d) f j.val).mulVec x row •
            computedGriffithsFamily C f K hf hd ⟨j, row⟩
        else 0 := by
    by_cases h : a = j
    · subst a
      simp [terminalRemainderMatrix, Matrix.mulVec, dotProduct]
    · simp [terminalRemainderMatrix, Matrix.mulVec, dotProduct, h]
  simp_rw [he]
  simp only [Finset.sum_dite_eq', Finset.mem_univ, ite_true]
  simp only [map_sum, map_smul, computedGriffithsFamily]

private theorem terminalCoefficient_homogeneous (hd : 0 < d) (j : Nat)
    (x : Fin (homogeneousMonomials (n + 1) (q (j + 1))).length → W) (i : Fin (n + 2)) :
    (terminalCoefficient (n := n) (d := d)
      (terminalExactRelations C (d := d) f) j i x).val.IsWeightedHomogeneous
      (1 : Fin (n + 2) → Int) ((j : Int) * d - (n + 1 : Nat)) := by
  have h : (terminalCoefficient (n := n) (d := d)
      (terminalExactRelations C (d := d) f) j i x).val.IsWeightedHomogeneous
      (1 : Fin (n + 2) → Int) (q (j + 1) - ((d - 1 : Nat) : Int)) :=
    (terminalCoefficient (n := n) (d := d) (terminalExactRelations C (d := d) f) j i x).property
  convert h using 1
  dsimp [terminalDegree]
  rw [Nat.cast_sub hd]
  push_cast
  ring

include hf in
private theorem terminalDecomposition (j : Nat)
    (x : Fin (homogeneousMonomials (n + 1) (q (j + 1))).length → W) :
    (∑ row, (terminalExactQuotients C (d := d) f (j + 1)).mulVec x row •
      computedGriffithsMonomial C f (q (j + 1)) row).val +
      ∑ i, (terminalCoefficient (n := n) (d := d) (terminalExactRelations C (d := d) f) j i x).val *
        pderiv i f = (homogeneousSynthesis W (n + 1) (q (j + 1)) x).val := by
  classical
  have h := congrArg (homogeneousCoefficientCoordinates W (n + 1) (q (j + 1)))
    (computedDecomposition_apply C (griffithsRelationMatrix f d (q (j + 1))) x)
  simp only [map_add, griffithsRelationMatrix_apply f hf,
    LinearEquiv.apply_symm_apply] at h
  rw [complementColumns_synthesis C f (q (j + 1))] at h
  exact (add_comm _ _).trans (congrArg Subtype.val h)

private theorem terminalDivergence_spec (j : Nat)
    (x : Fin (homogeneousMonomials (n + 1) (q (j + 1))).length → W) :
    (terminalDivergenceMatrix (n := n) (d := d) (terminalExactRelations C (d := d) f) j).mulVec x =
      (homogeneousCoefficientCoordinates W (n + 1) (q j)).symm
        (complementNumeratorDivergence W j
          (fun i => (terminalCoefficient (n := n) (d := d)
            (terminalExactRelations C (d := d) f) j i x).val)
          (terminalCoefficient_homogeneous C f hd j x)) := by
  rw [terminalDivergenceMatrix, LinearMap.toMatrix'_mulVec]
  funext row
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    Submodule.subtype_apply, lcoeff_apply]
  rfl

/-- The recursion retains the factorial of the input pole in actual cohomology. -/
theorem terminalClearedMatrix_spec (j : Nat) (hj : j < n + 2)
    (b : complementNumeratorSpace W n d j) :
    terminalClassMap C f K hf hd
      ((terminalClearedMatrix C (d := d) f (terminalExactRelations C (d := d) f)
          (terminalExactQuotients C (d := d) f) j).mulVec
        ((homogeneousCoefficientCoordinates W (n + 1) (q j)).symm b)) =
      (j - 1).factorial • cl j b := by
  classical
  induction j with
  | zero =>
    have hb : b = 0 := complementNumeratorSpace_eq_zero_of_neg W 0 (by
      simp only [Nat.cast_zero, zero_mul, zero_sub]; omega) b
    simp [terminalClearedMatrix, hb]
  | succ j ih =>
    let x := (homogeneousCoefficientCoordinates W (n + 1) (q (j + 1))).symm b
    let a := fun i => (terminalCoefficient (n := n) (d := d)
      (terminalExactRelations C (d := d) f) j i x).val
    let ha := terminalCoefficient_homogeneous C f hd j x
    let r : complementNumeratorSpace W n d (j + 1) :=
      ∑ row, (terminalExactQuotients C (d := d) f (j + 1)).mulVec x row •
        computedGriffithsMonomial C f (q (j + 1)) row
    have he : r.val + ∑ i, a i * pderiv i f = b.val := by
      have h := terminalDecomposition C f hf j x
      change r.val + ∑ i, a i * pderiv i f =
        ((homogeneousCoefficientCoordinates W (n + 1) (q (j + 1)))
          ((homogeneousCoefficientCoordinates W (n + 1) (q (j + 1))).symm b)).val at h
      simpa only [LinearEquiv.apply_symm_apply] using h
    change terminalClassMap C f K hf hd
      ((terminalClearedMatrix C (d := d) f (terminalExactRelations C (d := d) f)
          (terminalExactQuotients C (d := d) f) (j + 1)).mulVec x) = _
    rw [terminalClearedMatrix, dite_eq_left hj, Matrix.add_mulVec,
      Matrix.smul_mulVec, map_add, map_smul, ← Matrix.mulVec_mulVec,
      terminalDivergence_spec C f hd, terminalRemainder_spec, ih (by omega)]
    change (j.factorial : W) • cl (j + 1) r +
      (j - 1).factorial • cl j (complementNumeratorDivergence W j a ha) = _
    by_cases hz : j = 0
    · subst j
      have hz' := complementNumeratorClass_jacobian_one_eq_zero W K f hf hd
        (b - r) a (by simpa using ha)
        (show ∑ i, a i * pderiv i f = (b - r).val from
          (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he)))
      have hdiv : complementNumeratorDivergence W 0 a ha = 0 :=
        complementNumeratorSpace_eq_zero_of_neg W 0 (by
          simp only [Nat.cast_zero, zero_mul, zero_sub]; omega) _
      simp only [map_sub] at hz'
      have hr : cl 1 r = cl 1 b := (sub_eq_zero.mp hz').symm
      simp [hdiv, hr]
    · have hred := complementNumeratorClass_remainder_reduction W K f hf hd j b r a ha he
      have h := congrArg (fun z => (j - 1).factorial • z) hred
      simp only [smul_add, smul_smul] at h
      have hfac : (j - 1).factorial * j = j.factorial := by
        rw [mul_comm, Nat.mul_factorial_pred hz]
      simpa only [hfac, Nat.add_sub_cancel, Nat.cast_smul_eq_nsmul] using h.symm

/-- Unit division converts the cleared recursion to the actual class of every block. -/
theorem exactTerminalCoordinates_spec (hp : n + 1 < C.p)
    (x : TerminalInputIndex (n := n) (d := d) → W) :
    terminalClassMap C f K hf hd ((exactTerminalCoordinates C (d := d) f hp).mulVec x) =
      ∑ j : Fin (n + 2), cl j.val
        (homogeneousSynthesis W (n + 1) (q j.val) (fun col => x ⟨j, col⟩)) := by
  classical
  have hx : (exactTerminalCoordinates C (d := d) f hp).mulVec x =
      ∑ j : Fin (n + 2), (↑(terminalFactorialUnit C hp j)⁻¹ : W) •
        (terminalClearedMatrix C (d := d) f (terminalExactRelations C (d := d) f)
          (terminalExactQuotients C (d := d) f) j.val).mulVec (fun col => x ⟨j, col⟩) := by
    ext i
    simp [Matrix.mulVec, dotProduct, exactTerminalCoordinates, Fintype.sum_sigma,
      Finset.mul_sum, mul_assoc]
  rw [hx, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  have h := terminalClearedMatrix_spec C f K hf hd j.val j.isLt
    ((homogeneousCoefficientCoordinates W (n + 1) (q j.val)) (fun col => x ⟨j, col⟩))
  rw [LinearEquiv.symm_apply_apply] at h
  rw [h, ← Nat.cast_smul_eq_nsmul W, smul_smul]
  have hu : (↑(terminalFactorialUnit C hp j)⁻¹ : W) *
      ((j.val - 1).factorial : W) = 1 := (terminalFactorialUnit C hp j).inv_mul
  rw [hu, one_smul]
  rfl

/-- Every low-pole output has integral computed coordinates in the actual lattice. -/
theorem terminalCoordinates_mem (hp : n + 1 < C.p)
    (x : TerminalInputIndex (n := n) (d := d) → W) :
    (∑ j : Fin (n + 2), cl j.val
      (homogeneousSynthesis W (n + 1) (q j.val) (fun col => x ⟨j, col⟩))) ∈
        wittGriffithsNumeratorLattice K f hf hd := by
  classical
  rw [← exactTerminalCoordinates_spec C f K hf hd hp x,
    ← computedGriffithsFamily_span C f K hf hd hp]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

/-- Each retained block keeps its own factorial through terminal conversion. -/
theorem terminalCoordinates_factorial (hp : n + 1 < C.p)
    (x : TerminalInputIndex (n := n) (d := d) → W) :
    terminalClassMap C f K hf hd
      ((exactTerminalCoordinates C (d := d) f hp).mulVec
        (fun col => ((col.1.val - 1).factorial : W) * x col)) =
      ∑ j : Fin (n + 2), (j.val - 1).factorial • cl j.val
        (homogeneousSynthesis W (n + 1) (q j.val) (fun col => x ⟨j, col⟩)) := by
  classical
  rw [exactTerminalCoordinates_spec C f K hf hd hp]
  apply Finset.sum_congr rfl
  intro j _
  change cl j.val ((homogeneousCoefficientCoordinates W (n + 1) (q j.val))
    (((j.val - 1).factorial : W) • (fun col => x ⟨j, col⟩))) = _
  rw [map_smul, map_smul, Nat.cast_smul_eq_nsmul]
  rfl

/-- Changing the finite precision reduces the same terminal matrix. -/
theorem terminalCoordinates_transition (hp : n + 1 < C.p) {j M : Nat} (h : j ≤ M) :
    (terminalCoordinates C (d := d) f M).map (TruncatedWittVector.truncate h) =
      terminalCoordinates C (d := d) f j := by
  rw [terminalCoordinates_truncate C f hp M, terminalCoordinates_truncate C f hp j]
  apply Matrix.ext
  intro row col
  simp only [Matrix.map_apply]
  exact TruncatedWittVector.truncate_wittVector_truncate (p := C.p) (R := C.k) h _

variable [IsFractionRing (WittVector C.p C.k) K] (h0 : f ≠ 0)
  [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector C.p C.k) (n + 1) f hf)]
  (hpd : ¬C.p ∣ d)

/-- The finite coordinates represent the actual factorial-weighted class and are
integral coordinates in the computed Griffiths basis. -/
theorem terminalCoordinates_spec (hp : n + 1 < C.p) (M : Nat)
    (x : TerminalInputIndex (n := n) (d := d) → W) :
    let weighted := fun col : TerminalInputIndex (n := n) (d := d) =>
      ((col.1.val - 1).factorial : W) * x col
    let coords := (exactTerminalCoordinates C (d := d) f hp).mulVec weighted
    let z := ∑ j : Fin (n + 2), (j.val - 1).factorial • cl j.val
      (homogeneousSynthesis W (n + 1) (q j.val) (fun col => x ⟨j, col⟩))
    terminalClassMap C f K hf hd coords = z ∧
      z ∈ wittGriffithsNumeratorLattice K f hf hd ∧
      (∀ i, (computedGriffithsCohomologyBasis C f K hf hd h0 hpd hp).repr z i =
        algebraMap W K (coords i)) ∧
      (terminalCoordinates C (d := d) f M).mulVec
          (fun col => WittVector.truncate M (weighted col)) =
        fun i => WittVector.truncate M (coords i) := by
  classical
  dsimp only
  have hc := terminalCoordinates_factorial C f K hf hd hp x
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [← hc, ← computedGriffithsFamily_span C f K hf hd hp]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  · intro i
    rw [← hc, terminalClassMap, Fintype.linearCombination_apply]
    simp_rw [← computedGriffithsCohomologyBasis_apply C f K hf hd h0 hpd hp,
      ← IsScalarTower.algebraMap_smul (R := W) (A := K)]
    rw [map_sum, Finsupp.finsetSum_apply]
    simp only [map_smul, Finsupp.smul_apply,
      Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [terminalCoordinates_truncate C f hp M]
    funext i
    exact (RingHom.map_mulVec (WittVector.truncate M) _ _ i).symm

end Projective.VerifiedAlgorithm
