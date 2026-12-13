import PoleReduction.Algorithm.IntegralComputedComplements
import PoleReduction.Algorithm.ProjectiveCoefficientMatrices
import PoleReduction.Algorithm.ProjectiveInput
import PoleReduction.Projective.GriffithsCohomologyBasis

/-!
# Computed Griffiths monomials in actual cohomology

The unused rows of the ordered Jacobian elimination select coefficient-one
monomials. The Witt quotient ranks count them. Since the input has `p > N`,
low-pole Jacobian reduction proves that their integral span is the actual
Griffiths lattice, independently of its earlier choice of monomials.
Here the ambient dimension is `N = n + 1`, as in the projective cohomology files.
-/

noncomputable section

namespace Projective.VerifiedAlgorithm

open MvPolynomial Module DifferentialForms Koszul
open scoped BigOperators

universe u
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

/-- Flatten the ordered generator blocks, keeping the monomial index last. -/
def generatorColumnIndex (N d : Nat) (q : Int) :
    ((_i : Fin (N + 1)) × Fin (homogeneousMonomials N (q - ((d - 1 : Nat) : Int))).length) ≃
      Fin ((N + 1) * (homogeneousMonomials N (q - ((d - 1 : Nat) : Int))).length) :=
  (Equiv.sigmaEquivProd _ _).trans finProdFinEquiv

/-- The projective Jacobian matrix with both indices in explicitly ordered finite sets. -/
def griffithsRelationMatrix {R : Type*} [CommRing R] {N : Nat}
    (f : MvPolynomial (Fin (N + 1)) R) (d : Nat) (q : Int) :=
  (projectiveGeneratorMatrix f d q).submatrix id (generatorColumnIndex N d q).symm

theorem griffithsRelationMatrix_apply {R : Type*} [CommRing R] {N d : Nat}
    (f : MvPolynomial (Fin (N + 1)) R) (hf : f.IsHomogeneous d) (q : Int)
    (c : Fin ((N + 1) * (homogeneousMonomials N (q - ((d - 1 : Nat) : Int))).length) → R) :
    (griffithsRelationMatrix f d q).mulVec c =
      (homogeneousCoefficientCoordinates R N q).symm
        (homogeneousGeneratorMap (fun i => pderiv i f) (fun _ => d - 1)
          (fun _ => hf.pderiv) q (fun i => homogeneousSynthesis R N
            (q - ((d - 1 : Nat) : Int)) (fun j => c (generatorColumnIndex N d q ⟨i, j⟩)))) := by
  classical
  rw [← projectiveGeneratorMatrix_spec f d hf q
    (fun j => c (generatorColumnIndex N d q j))]
  ext row
  exact Fintype.sum_equiv (generatorColumnIndex N d q).symm _ _
    (fun j => by simp [griffithsRelationMatrix])

theorem griffithsRelationMatrix_range {R : Type*} [CommRing R] {N d : Nat}
    (f : MvPolynomial (Fin (N + 1)) R) (hf : f.IsHomogeneous d) (q : Int) :
    LinearMap.range (griffithsRelationMatrix f d q).mulVecLin =
      LinearMap.ker (((quotientProjection
        (Ideal.span (Set.range fun i => pderiv i f)) q).rangeRestrict).comp
          (homogeneousCoefficientCoordinates R N q).toLinearMap) := by
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change (Ideal.span (Set.range fun i => pderiv i f)).mkQ
      (homogeneousCoefficientCoordinates R N q ((griffithsRelationMatrix f d q).mulVec c)).val = 0
    rw [griffithsRelationMatrix_apply f hf, LinearEquiv.apply_symm_apply]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change (∑ i, (homogeneousSynthesis R N (q - ((d - 1 : Nat) : Int))
      (fun j => c (generatorColumnIndex N d q ⟨i, j⟩))).val * pderiv i f) ∈ _
    apply Ideal.sum_mem
    intro i _
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
  · intro hx
    have hx' : (homogeneousCoefficientCoordinates R N q x).val ∈
        Ideal.span (Set.range fun i => pderiv i f) := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      exact congrArg Subtype.val hx
    obtain ⟨a, ha⟩ := homogeneousGeneratorMap_surjects_ideal _ _ (fun _ => hf.pderiv) q
      (homogeneousCoefficientCoordinates R N q x) hx'
    refine ⟨fun j => (homogeneousCoefficientCoordinates R N
      (q - ((d - 1 : Nat) : Int))).symm (a ((generatorColumnIndex N d q).symm j).1)
        ((generatorColumnIndex N d q).symm j).2, ?_⟩
    change (griffithsRelationMatrix f d q).mulVec _ = x
    rw [griffithsRelationMatrix_apply f hf]
    simp only [Equiv.symm_apply_apply]
    have he : (fun i => homogeneousSynthesis R N (q - ((d - 1 : Nat) : Int))
        (fun j => (homogeneousCoefficientCoordinates R N (q - ((d - 1 : Nat) : Int))).symm
          (a i) j)) = a := by
      funext i
      exact (homogeneousCoefficientCoordinates R N _).apply_symm_apply (a i)
    rw [he, ha, LinearEquiv.symm_apply_apply]

theorem griffithsRelationMatrix_rank {K : Type*} [Field K] {N d : Nat}
    (f : MvPolynomial (Fin (N + 1)) K) (hf : f.IsHomogeneous d) (q : Int) :
    (homogeneousMonomials N q).length - (griffithsRelationMatrix f d q).rank =
      finrank K (quotientPiece (Ideal.span (Set.range fun i => pderiv i f)) q) := by
  let P := ((quotientProjection (Ideal.span (Set.range fun i => pderiv i f)) q).rangeRestrict).comp
    (homogeneousCoefficientCoordinates K N q).toLinearMap
  have hs : Function.Surjective P := by
    rintro ⟨x, b, rfl⟩
    refine ⟨(homogeneousCoefficientCoordinates K N q).symm b, ?_⟩
    apply Subtype.ext
    change (quotientProjection _ q) ((homogeneousCoefficientCoordinates K N q)
      ((homogeneousCoefficientCoordinates K N q).symm b)) = _
    rw [LinearEquiv.apply_symm_apply]
  have h := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_pi, Fintype.card_fin] at h
  rw [Matrix.rank, griffithsRelationMatrix_range f hf]
  exact Nat.sub_eq_of_eq_add h.symm

variable (C : CoefficientInput.{u}) {n d : Nat}
variable (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k))

/-- The computed monomials in one homogeneous Jacobian quotient. -/
abbrev GriffithsRows (q : Int) := ComplementRows C (griffithsRelationMatrix f d q)

theorem griffithsRows_card (hf : f.IsHomogeneous d) (q : Int) :
    Fintype.card (GriffithsRows C (d := d) f q) =
      finrank C.k (quotientPiece (Ideal.span (Set.range fun i =>
        pderiv i (map WittVector.constantCoeff f))) q) := by
  classical
  rw [complementRows_card]
  have he : (griffithsRelationMatrix f d q).map WittVector.constantCoeff =
      griffithsRelationMatrix (map WittVector.constantCoeff f) d q := by
    unfold griffithsRelationMatrix
    rw [projectiveGeneratorMatrix_truncate]
    rfl
  rw [he]
  exact griffithsRelationMatrix_rank _ (hf.map _) q

/-- The selected coefficient-one numerator, with no representative selection. -/
def computedGriffithsMonomial (q : Int) (i : GriffithsRows C (d := d) f q) :
    coefficientSpace (WittVector C.p C.k) (Fin (n + 2)) q :=
  homogeneousMonomial _ _ q (homogeneousMonomialIndex (n + 1) q i.val)

theorem complementColumns_synthesis (q : Int)
    (c : GriffithsRows C (d := d) f q → WittVector C.p C.k) :
    homogeneousCoefficientCoordinates (WittVector C.p C.k) (n + 1) q
      ((complementColumns C (griffithsRelationMatrix f d q)).mulVec c) =
        ∑ i, c i • computedGriffithsMonomial C f q i := by
  classical
  change homogeneousSynthesis (WittVector C.p C.k) (n + 1) q _ = _
  simp only [homogeneousSynthesis, complementColumns,
    Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.id_def]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.one_apply, ite_mul, computedGriffithsMonomial]

/-- Quotient coefficients are entries of the computed inverse matrix. -/
def computedGriffithsRemainderCoordinates (q : Int)
    (b : coefficientSpace (WittVector C.p C.k) (Fin (n + 2)) q) :
    GriffithsRows C (d := d) f q → WittVector C.p C.k :=
  (computedQuotientCoordinates C (griffithsRelationMatrix f d q)).mulVec
    ((homogeneousCoefficientCoordinates (WittVector C.p C.k) (n + 1) q).symm b)

theorem computedGriffithsDecomposition (hf : f.IsHomogeneous d) (q : Int)
    (b : coefficientSpace (WittVector C.p C.k) (Fin (n + 2)) q) :
    ∃ (a : Fin (n + 2) → coefficientSpace (WittVector C.p C.k) (Fin (n + 2))
        (q - ((d - 1 : Nat) : Int))),
      (∑ i, computedGriffithsRemainderCoordinates C (d := d) f q b i •
        computedGriffithsMonomial C f q i) +
        homogeneousGeneratorMap (fun i => pderiv i f) (fun _ => d - 1)
          (fun _ => hf.pderiv) q a = b := by
  classical
  let D := griffithsRelationMatrix f d q
  let x := (homogeneousCoefficientCoordinates (WittVector C.p C.k) (n + 1) q).symm b
  let v := (computedRelationCoefficients C D).mulVec x
  refine ⟨fun i => homogeneousSynthesis _ (n + 1) (q - ((d - 1 : Nat) : Int))
      (fun j => v (generatorColumnIndex (n + 1) d q ⟨i, j⟩)), ?_⟩
  have h := congrArg (homogeneousCoefficientCoordinates (WittVector C.p C.k) (n + 1) q)
    (computedDecomposition_apply C D x)
  dsimp only [D, x] at h
  simp only [map_add, griffithsRelationMatrix_apply f hf, LinearEquiv.apply_symm_apply] at h
  rw [complementColumns_synthesis] at h
  exact (add_comm _ _).trans h

/-- Pole orders first, followed by the unused rows in the monomial order. -/
abbrev ComputedGriffithsIndex :=
  Σ j : Fin (n + 2), GriffithsRows C (d := d) f ((j.val : Int) * d - (n + 2 : Nat))

instance : Fintype (ComputedGriffithsIndex C (d := d) f) :=
  inferInstanceAs (Fintype (Σ j : Fin (n + 2),
    GriffithsRows C (d := d) f ((j.val : Int) * d - (n + 2 : Nat))))

instance : LinearOrder (ComputedGriffithsIndex C (d := d) f) :=
  LinearOrder.lift'
    (fun i : ComputedGriffithsIndex C (d := d) f => toLex (i.1.val, i.2.val.val)) (by
    intro i j h
    have h' : (i.1.val, i.2.val.val) = (j.1.val, j.2.val.val) := h
    have hij : i.1 = j.1 := Fin.ext (congrArg Prod.fst h')
    rcases i with ⟨i, x⟩
    rcases j with ⟨j, y⟩
    dsimp at hij
    subst j
    congr 1
    exact Subtype.ext (Fin.ext (congrArg Prod.snd h')))

/-- The pole of a selected monomial is part of its finite index. -/
def computedGriffithsPole (i : ComputedGriffithsIndex C (d := d) f) : Nat := i.1.val

theorem computedGriffithsPole_bounds (i : ComputedGriffithsIndex C (d := d) f) :
    1 ≤ computedGriffithsPole C f i ∧ computedGriffithsPole C f i ≤ n + 1 := by
  have hi := i.1.isLt
  have hz : i.1.val ≠ 0 := by
    intro h
    have hx : 0 < (homogeneousMonomials (n + 1)
      ((i.1.val : Int) * d - (n + 2 : Nat))).length := Nat.zero_lt_of_lt i.2.val.isLt
    have hneg : (i.1.val : Int) * d - (n + 2 : Nat) < 0 := by rw [h]; push_cast; omega
    rw [homogeneousMonomials_eq_nil_of_neg (n + 1) hneg] at hx
    exact Nat.not_lt_zero _ hx
  change 1 ≤ i.1.val ∧ i.1.val ≤ n + 1
  omega

theorem computedGriffithsIndex_card (hf : f.IsHomogeneous d) :
    Fintype.card (ComputedGriffithsIndex C (d := d) f) =
      Nat.card (wittGriffithsNumeratorIndex (d := d) f (n + 1)) := by
  classical
  let (j : Fin (n + 2)) : Fintype (wittJacobianMonomialIndex f
      ((j.val : Int) * d - (n + 2 : Nat))) := Fintype.ofFinite _
  change Fintype.card (Σ j : Fin (n + 2), _) = Nat.card (Σ j : Fin (n + 2), _)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [griffithsRows_card C f hf, ← Nat.card_eq_fintype_card]
  symm
  simpa only [wittJacobianMonomialIndex, residueMonomialIndex, pderiv_map] using
    card_quotientMonomialBasisIndex C.k (Fin (n + 2))
      (Ideal.span (Set.range fun i => pderiv i (map WittVector.constantCoeff f))) _

variable (F : Type u) [Field F] [Algebra (WittVector C.p C.k) F]
  [IsFractionRing (WittVector C.p C.k) F]
variable (hf : f.IsHomogeneous d) (hd : 0 < d)

/-- The ordered monomials mapped to the actual global de Rham classes. -/
def computedGriffithsFamily (i : ComputedGriffithsIndex C (d := d) f) :
    (complementGlobalDeRhamComplex F (map (algebraMap (WittVector C.p C.k) F) f)
      (hf.map _) hd).homology (n + 1) :=
  complementNumeratorClass (WittVector C.p C.k) F f hf hd i.1.val
    (computedGriffithsMonomial C f _ i.2)

set_option maxRecDepth 2048 in
-- The low-pole unit-reduction rewrite exceeds the default recursion depth.
omit [IsFractionRing (WittVector C.p C.k) F] in
private theorem computed_lowPole_mem (hp : n + 1 < C.p)
    (j : Nat) (hj : j ≤ n + 1)
    (b : complementNumeratorSpace (WittVector C.p C.k) n d j) :
    complementNumeratorClass (WittVector C.p C.k) F f hf hd j b ∈
      Submodule.span (WittVector C.p C.k) (Set.range (computedGriffithsFamily C f F hf hd)) := by
  classical
  let W := WittVector C.p C.k
  let L := Submodule.span W (Set.range (computedGriffithsFamily C f F hf hd))
  change _ ∈ L
  induction j with
  | zero =>
    have hb : b = 0 := complementNumeratorSpace_eq_zero_of_neg W 0 (by
      simp only [Nat.cast_zero, zero_mul, zero_sub]; omega) b
    rw [hb, map_zero]
    exact L.zero_mem
  | succ j ih =>
    let q : Int := ((j + 1 : Nat) : Int) * d - (n + 2 : Nat)
    obtain ⟨a, he⟩ := computedGriffithsDecomposition C f hf q b
    let c := computedGriffithsRemainderCoordinates C (d := d) f q b
    let r := ∑ i, c i • computedGriffithsMonomial C f q i
    have hr : complementNumeratorClass W F f hf hd (j + 1) r ∈ L := by
      rw [map_sum]
      apply L.sum_mem
      intro i _
      rw [map_smul]
      exact L.smul_mem _ (Submodule.subset_span ⟨⟨⟨j + 1, by omega⟩, i⟩, rfl⟩)
    have hadegree : q - ((d - 1 : Nat) : Int) =
        (j : Int) * d - (n + 1 : Nat) := by
      dsimp only [q]
      rw [Nat.cast_sub hd]
      push_cast
      ring
    have ha : ∀ i, (a i).val.IsWeightedHomogeneous (1 : Fin (n + 2) → Int)
        ((j : Int) * d - (n + 1 : Nat)) := by
      intro i
      have hi : (a i).val.IsWeightedHomogeneous (1 : Fin (n + 2) → Int)
        (q - ((d - 1 : Nat) : Int)) := (a i).property
      simpa only [hadegree] using hi
    have hsum : ∑ i, (a i).val * pderiv i f = (b - r).val := by
      exact congrArg Subtype.val (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he))
    have hrest : complementNumeratorClass W F f hf hd (j + 1) (b - r) ∈ L := by
      by_cases hj0 : j = 0
      · subst j
        rw [complementNumeratorClass_jacobian_one_eq_zero W F f hf hd (b - r)
          (fun i => (a i).val) (by simpa using ha) hsum]
        exact L.zero_mem
      · obtain ⟨u, hu⟩ := witt_natCast_isUnit_of_pos_of_lt (p := C.p) (k := C.k)
          (Nat.pos_of_ne_zero hj0) (by omega : j < C.p)
        have hinv : (↑(u⁻¹) : W) * (j : W) = 1 := by rw [← hu]; exact u.inv_mul
        rw [complementNumeratorClass_jacobian_reduction_unit W F f hf hd j (b - r)
          (fun i => (a i).val) ha hsum (↑(u⁻¹) : W) hinv]
        exact L.smul_mem _ (ih (by omega) _)
    rw [map_sub] at hrest
    exact (L.sub_mem_iff_left hr).mp hrest

omit [IsFractionRing (WittVector C.p C.k) F] in
/-- Ordered pivots and the earlier selected monomials generate the same actual lattice. -/
theorem computedGriffithsFamily_span (hp : n + 1 < C.p) :
    Submodule.span (WittVector C.p C.k) (Set.range (computedGriffithsFamily C f F hf hd)) =
      wittGriffithsNumeratorLattice F f hf hd := by
  change _ = wittGriffithsNumeratorSubmodule F f hf hd (n + 1)
  rw [← complementNumeratorPoleSubmodule_eq_wittGriffiths F f hf hd (n + 1) hp.le]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact complementNumeratorClass_mem_poleSubmodule _ _ _ _ _ (by omega : i.1.val ≤ n + 1) _
  · apply iSup_le
    intro j
    apply iSup_le
    intro hj
    rintro _ ⟨b, rfl⟩
    exact computed_lowPole_mem C f F hf hd hp j hj b

include hf in
/-- The selected monomial classes span each actual integral homogeneous quotient. -/
theorem computedGriffithsQuotient_span (q : Int) :
    Submodule.span (WittVector C.p C.k) (Set.range fun i : GriffithsRows C (d := d) f q =>
      quotientMonomial (WittVector C.p C.k) (Fin (n + 2))
        (Ideal.span (Set.range fun j => pderiv j f)) q
        (homogeneousMonomialIndex (n + 1) q i.val)) = ⊤ := by
  classical
  let P : coefficientSpace (WittVector C.p C.k) (Fin (n + 2)) q →ₗ[WittVector C.p C.k]
      quotientPiece (Ideal.span (Set.range fun j => pderiv j f)) q :=
    (quotientProjection (Ideal.span (Set.range fun j => pderiv j f)) q).rangeRestrict
  apply top_le_iff.mp
  rintro ⟨x, b, rfl⟩ _
  obtain ⟨a, ha⟩ := computedGriffithsDecomposition C f hf q b
  have hz : P (homogeneousGeneratorMap (fun i => pderiv i f) (fun _ => d - 1)
      (fun _ => hf.pderiv) q a) = 0 := by
    apply Subtype.ext
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change (∑ i, (a i).val * pderiv i f) ∈ _
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_range_self i))
  have he := congrArg P ha
  rw [map_add, hz, add_zero, map_sum] at he
  change P b ∈ _
  rw [← he]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

variable (h0 : f ≠ 0)
  [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector C.p C.k) (n + 1) f hf)]
  (hpd : ¬C.p ∣ d) (hp : n + 1 < C.p)

/-- The Witt quotient rank proves that the computed homogeneous classes are a basis. -/
def computedGriffithsQuotientBasis (q : Int) :
    Basis (GriffithsRows C (d := d) f q) (WittVector C.p C.k)
      (quotientPiece (Ideal.span (Set.range fun j => pderiv j f)) q) :=
  basisOfTopLeSpanOfCardEqFinrank (fun i => quotientMonomial (WittVector C.p C.k)
    (Fin (n + 2)) (Ideal.span (Set.range fun j => pderiv j f)) q
      (homogeneousMonomialIndex (n + 1) q i.val))
    (computedGriffithsQuotient_span C f hf q).ge (by
      rw [finrank_eq_nat_card_basis (wittJacobianMonomialBasis f hf h0 hpd q),
        griffithsRows_card C f hf]
      symm
      simpa only [wittJacobianMonomialIndex, residueMonomialIndex, pderiv_map] using
        card_quotientMonomialBasisIndex C.k (Fin (n + 2))
          (Ideal.span (Set.range fun i => pderiv i (map WittVector.constantCoeff f))) q)

/-- Quotient coordinates agree with the computed matrix on every numerator. -/
theorem computedGriffithsQuotient_coordinates (q : Int)
    (b : coefficientSpace (WittVector C.p C.k) (Fin (n + 2)) q)
    (i : GriffithsRows C (d := d) f q) :
    (computedGriffithsQuotientBasis C f hf h0 hpd q).repr
      ((quotientProjection (Ideal.span (Set.range fun j => pderiv j f)) q).rangeRestrict b) i =
        computedGriffithsRemainderCoordinates C (d := d) f q b i := by
  classical
  let B := computedGriffithsQuotientBasis C f hf h0 hpd q
  let P : coefficientSpace (WittVector C.p C.k) (Fin (n + 2)) q →ₗ[WittVector C.p C.k]
      quotientPiece (Ideal.span (Set.range fun j => pderiv j f)) q :=
    (quotientProjection (Ideal.span (Set.range fun j => pderiv j f)) q).rangeRestrict
  obtain ⟨a, ha⟩ := computedGriffithsDecomposition C f hf q b
  have hz : P (homogeneousGeneratorMap (fun i => pderiv i f) (fun _ => d - 1)
      (fun _ => hf.pderiv) q a) = 0 := by
    apply Subtype.ext
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change (∑ i, (a i).val * pderiv i f) ∈ _
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_range_self i))
  have he := congrArg P ha
  rw [map_add, hz, add_zero, map_sum] at he
  have hP (j : GriffithsRows C (d := d) f q) :
      P (computedGriffithsMonomial C f q j) = B j := by
    simp only [B, computedGriffithsQuotientBasis, coe_basisOfTopLeSpanOfCardEqFinrank]
    rfl
  have he' : (∑ j, computedGriffithsRemainderCoordinates C (d := d) f q b j • B j) = P b := by
    simpa only [map_smul, hP] using he
  change B.repr (P b) i = _
  rw [← he', map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

include h0 hpd hp

/-- The computed monomial family is independent in the actual integral cohomology space. -/
theorem computedGriffithsFamily_linearIndependent :
    LinearIndependent (WittVector C.p C.k) (computedGriffithsFamily C f F hf hd) := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card _ = finrank (WittVector C.p C.k)
    (Submodule.span (WittVector C.p C.k) (Set.range (computedGriffithsFamily C f F hf hd)))
  rw [computedGriffithsFamily_span C f F hf hd hp,
    wittGriffithsNumeratorLattice_finrank F f hf hd h0 hpd,
    computedGriffithsIndex_card C f hf]

/-- The computed monomials form a basis of the actual Griffiths lattice. -/
def computedGriffithsBasis :
    Basis (ComputedGriffithsIndex C (d := d) f) (WittVector C.p C.k)
      (wittGriffithsNumeratorLattice F f hf hd) :=
  (Basis.span (computedGriffithsFamily_linearIndependent C f F hf hd h0 hpd hp)).map
    (LinearEquiv.ofEq _ _ (computedGriffithsFamily_span C f F hf hd hp))

@[simp] theorem computedGriffithsBasis_apply (i : ComputedGriffithsIndex C (d := d) f) :
    (computedGriffithsBasis C f F hf hd h0 hpd hp i).val =
      computedGriffithsFamily C f F hf hd i := by
  simp [computedGriffithsBasis]

/-- The same computed classes span the entire fraction-field cohomology. -/
theorem computedGriffithsFamily_fieldSpan :
    Submodule.span F (Set.range (computedGriffithsFamily C f F hf hd)) = ⊤ := by
  rw [← Submodule.span_span_of_tower (WittVector C.p C.k),
    computedGriffithsFamily_span C f F hf hd hp]
  let : CharZero F := wittFractionField_charZero (p := C.p) (k := C.k) F
  exact wittGriffithsNumeratorLattice_span_allPrimes F f hf hd h0 hpd

/-- The computed monomials form a basis of actual top de Rham cohomology. -/
def computedGriffithsCohomologyBasis :
    Basis (ComputedGriffithsIndex C (d := d) f) F
      ((complementGlobalDeRhamComplex F (map (algebraMap (WittVector C.p C.k) F) f)
        (hf.map _) hd).homology (n + 1)) :=
  basisOfTopLeSpanOfCardEqFinrank (computedGriffithsFamily C f F hf hd)
    (computedGriffithsFamily_fieldSpan C f F hf hd h0 hpd hp).ge (by
      rw [computedGriffithsIndex_card C f hf,
        wittGriffithsCohomology_finrank F f hf hd h0 hpd])

@[simp] theorem computedGriffithsCohomologyBasis_apply
    (i : ComputedGriffithsIndex C (d := d) f) :
    computedGriffithsCohomologyBasis C f F hf hd h0 hpd hp i =
      computedGriffithsFamily C f F hf hd i := by
  simp [computedGriffithsCohomologyBasis]

/-- The finite monomial array is the filter of unused rows, in the original order. -/
def computedGriffithsMonomials (q : Int) : List (Fin (n + 2) → Nat) :=
  ((List.finRange (homogeneousMonomials (n + 1) q).length).filter
    (fun i => (residueElimination C (griffithsRelationMatrix f d q)).pivot i = none)).map
      (fun i => (homogeneousMonomials (n + 1) q).get i)

omit h0 hpd hp in
theorem mem_computedGriffithsMonomials (q : Int) (v : Fin (n + 2) → Nat) :
    v ∈ computedGriffithsMonomials C (d := d) f q ↔
      ∃ i : GriffithsRows C (d := d) f q,
        (homogeneousMonomials (n + 1) q).get i.val = v := by
  simp only [computedGriffithsMonomials, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hv⟩
    exact ⟨⟨i, hi⟩, hv⟩
  · rintro ⟨i, hv⟩
    exact ⟨i.val, i.property, hv⟩

/-- The computed lattice basis and the field basis have the same coordinates on
each actual integral class, through the given Witt algebra map. -/
theorem computedGriffithsCoordinates (x : wittGriffithsNumeratorLattice F f hf hd)
    (i : ComputedGriffithsIndex C (d := d) f) :
    (computedGriffithsCohomologyBasis C f F hf hd h0 hpd hp).repr x.val i =
      algebraMap (WittVector C.p C.k) F
        ((computedGriffithsBasis C f F hf hd h0 hpd hp).repr x i) := by
  classical
  let b := computedGriffithsBasis C f F hf hd h0 hpd hp
  let B := computedGriffithsCohomologyBasis C f F hf hd h0 hpd hp
  have h := congrArg Subtype.val (b.sum_repr x)
  simp only [Submodule.coe_sum, Submodule.coe_smul, b, computedGriffithsBasis_apply,
    ← computedGriffithsCohomologyBasis_apply C f F hf hd h0 hpd hp] at h
  have hsum : (∑ j, algebraMap (WittVector C.p C.k) F (b.repr x j) • B j) = x.val := by
    simpa only [algebraMap_smul, b, B] using h
  rw [← hsum, map_sum, Finsupp.finsetSum_apply]
  dsimp only [B]
  simp only [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- The specification records the poles, the ordered pivot monomials, their
actual class maps, and the agreement of integral and field coordinates. -/
theorem computedGriffithsBasis_spec :
    (∀ i : ComputedGriffithsIndex C (d := d) f,
      1 ≤ computedGriffithsPole C f i ∧ computedGriffithsPole C f i ≤ n + 1) ∧
    (∀ q, computedGriffithsMonomials C (d := d) f q =
      ((List.finRange (homogeneousMonomials (n + 1) q).length).filter
        (fun row => (residueElimination C (griffithsRelationMatrix f d q)).pivot row = none)).map
          (fun row => (homogeneousMonomials (n + 1) q).get row)) ∧
    (∀ q (b : coefficientSpace (WittVector C.p C.k) (Fin (n + 2)) q) i,
      (computedGriffithsQuotientBasis C f hf h0 hpd q).repr
        ((quotientProjection (Ideal.span (Set.range fun j => pderiv j f)) q).rangeRestrict b) i =
          (computedQuotientCoordinates C (griffithsRelationMatrix f d q)).mulVec
            ((homogeneousCoefficientCoordinates (WittVector C.p C.k) (n + 1) q).symm b) i) ∧
    (∀ i : ComputedGriffithsIndex C (d := d) f,
      (computedGriffithsBasis C f F hf hd h0 hpd hp i).val =
        complementNumeratorClass (WittVector C.p C.k) F f hf hd (computedGriffithsPole C f i)
          (computedGriffithsMonomial C f _ i.2) ∧
      computedGriffithsCohomologyBasis C f F hf hd h0 hpd hp i =
        (computedGriffithsBasis C f F hf hd h0 hpd hp i).val) ∧
    (∀ (x : wittGriffithsNumeratorLattice F f hf hd) i,
      (computedGriffithsCohomologyBasis C f F hf hd h0 hpd hp).repr x.val i =
        algebraMap (WittVector C.p C.k) F
          ((computedGriffithsBasis C f F hf hd h0 hpd hp).repr x i)) := by
  refine ⟨computedGriffithsPole_bounds C f, fun _ => rfl,
    computedGriffithsQuotient_coordinates C f hf h0 hpd, ?_,
    computedGriffithsCoordinates C f F hf hd h0 hpd hp⟩
  intro i
  simp only [computedGriffithsBasis_apply, computedGriffithsCohomologyBasis_apply]
  exact ⟨rfl, trivial⟩

/-- An empty computed index gives rank zero in both the lattice and actual cohomology. -/
theorem computedGriffithsBasis_empty [IsEmpty (ComputedGriffithsIndex C (d := d) f)] :
    finrank (WittVector C.p C.k) (wittGriffithsNumeratorLattice F f hf hd) = 0 ∧
    finrank F ((complementGlobalDeRhamComplex F
      (map (algebraMap (WittVector C.p C.k) F) f) (hf.map _) hd).homology (n + 1)) = 0 := by
  rw [finrank_eq_card_basis (computedGriffithsBasis C f F hf hd h0 hpd hp),
    finrank_eq_card_basis (computedGriffithsCohomologyBasis C f F hf hd h0 hpd hp)]
  simp

end Projective.VerifiedAlgorithm
