import PoleReduction.Projective.GriffithsCohomologySpanAllPrimes
import PoleReduction.Projective.GriffithsIndependence
import PoleReduction.Projective.IntegralQuotientComplements
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.RingTheory.Flat.Localization

/-! # The specified Griffiths basis and its integral lattice

The selected coefficient-one monomial classes are independent in actual global
cohomology. Consequently they give an explicit Witt basis of their specified
integral span. With the global spanning theorem they also give a basis of the
entire generic-fiber top cohomology.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Module AlgebraicGeometry
open scoped TensorProduct

namespace Projective.DifferentialForms

open Hypersurface
universe u
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
variable (F : Type u) [Field F] [Algebra (WittVector p k) F]
  [IsFractionRing (WittVector p k) F] {n d : ℕ}
local notation "W" => WittVector p k
variable (f : MvPolynomial (Fin (n + 2)) (WittVector p k))
  (hf : f.IsHomogeneous d) (hd : 0 < d) (h0 : f ≠ 0)
  [hSmooth : Smooth (divisorToBase (WittVector p k) (n + 1) f hf)]
  (hpd : ¬p ∣ d)

include h0 hSmooth hpd

/-- The selected Griffiths classes, with their original indexing, form a Witt
basis of the specified integral lattice. -/
def wittGriffithsNumeratorLatticeBasis :
    Basis (wittGriffithsNumeratorIndex (d := d) f (n + 1)) W
      (wittGriffithsNumeratorLattice F f hf hd) := by
  letI : CharZero F := wittFractionField_charZero (p := p) (k := k) F
  exact (Basis.span ((wittGriffithsNumeratorFamily_linearIndependent F f hf h0 hpd hd
    (n + 1)).restrict_scalars' W)).map
      (LinearEquiv.ofEq _ _ (wittGriffithsNumeratorSubmodule_eq_span F f hf hd (n + 1)).symm)

/-- The lattice basis consists of the literal selected global numerator classes. -/
@[simp] theorem wittGriffithsNumeratorLatticeBasis_apply
    (i : wittGriffithsNumeratorIndex (d := d) f (n + 1)) :
    (wittGriffithsNumeratorLatticeBasis F f hf hd h0 hpd i :
      (complementGlobalDeRhamComplex F (map (algebraMap W F) f)
        (hf.map (algebraMap W F)) hd).homology (n + 1)) =
      wittGriffithsNumeratorFamily F f hf hd (n + 1) i := by
  simp [wittGriffithsNumeratorLatticeBasis]

/-- The rank of the specified Witt lattice is the number of selected monomials. -/
theorem wittGriffithsNumeratorLattice_finrank :
    finrank W (wittGriffithsNumeratorLattice F f hf hd) =
      Nat.card (wittGriffithsNumeratorIndex (d := d) f (n + 1)) := by
  let := Fintype.ofFinite (wittGriffithsNumeratorIndex (d := d) f (n + 1))
  simpa only [Nat.card_eq_fintype_card] using
    finrank_eq_card_basis (wittGriffithsNumeratorLatticeBasis F f hf hd h0 hpd)

section Full

local notation "H" => HomologicalComplex.homology (C := ModuleCat F)
  (complementGlobalDeRhamComplex F (MvPolynomial.map (algebraMap W F) f)
    (hf.map (algebraMap W F)) hd) (n + 1)

/-- The specified Griffiths monomials form a basis of the entire actual
fraction-field top de Rham cohomology for every residue characteristic. -/
def wittGriffithsCohomologyBasis :
    Basis (wittGriffithsNumeratorIndex (d := d) f (n + 1)) F H := by
  letI : CharZero F := wittFractionField_charZero (p := p) (k := k) F
  exact Basis.mk (wittGriffithsNumeratorFamily_linearIndependent F f hf h0 hpd hd (n + 1))
    (by rw [wittGriffithsNumeratorFamily_span_allPrimes F f hf hd h0 hpd])

/-- The cohomology basis keeps the actual selected classes unchanged. -/
@[simp] theorem wittGriffithsCohomologyBasis_apply
    (i : wittGriffithsNumeratorIndex (d := d) f (n + 1)) :
    wittGriffithsCohomologyBasis F f hf hd h0 hpd i =
      wittGriffithsNumeratorFamily F f hf hd (n + 1) i := by
  simp [wittGriffithsCohomologyBasis]

/-- The actual top de Rham cohomology is finite-dimensional. -/
theorem wittGriffithsCohomology_finite : Module.Finite F H :=
  Module.Finite.of_basis (wittGriffithsCohomologyBasis F f hf hd h0 hpd)

/-- The cohomological dimension is the number of specified Griffiths monomials. -/
theorem wittGriffithsCohomology_finrank :
    finrank F H = Nat.card (wittGriffithsNumeratorIndex (d := d) f (n + 1)) := by
  let := Fintype.ofFinite (wittGriffithsNumeratorIndex (d := d) f (n + 1))
  simpa only [Nat.card_eq_fintype_card] using
    finrank_eq_card_basis (wittGriffithsCohomologyBasis F f hf hd h0 hpd)

/-- The specified integral lattice has the full generic-fiber rank. -/
theorem wittGriffithsNumeratorLattice_finrank_eq :
    finrank W (wittGriffithsNumeratorLattice F f hf hd) = finrank F H := by
  rw [wittGriffithsNumeratorLattice_finrank F f hf hd h0 hpd,
    wittGriffithsCohomology_finrank F f hf hd h0 hpd]

/-- The canonical scalar-extension map from the specified Witt lattice to
actual generic-fiber cohomology is a linear equivalence. -/
def wittGriffithsNumeratorLatticeBaseChange :
    F ⊗[W] wittGriffithsNumeratorLattice F f hf hd ≃ₗ[F] H := by
  letI : CharZero F := wittFractionField_charZero (p := p) (k := k) F
  letI : Module.Flat W F := IsLocalization.flat F (nonZeroDivisors W)
  exact ((wittGriffithsNumeratorLattice F f hf hd).tensorEquivSpan F).trans
    ((LinearEquiv.ofEq _ _
      (wittGriffithsNumeratorLattice_span_allPrimes F f hf hd h0 hpd)).trans
        Submodule.topEquiv)

/-- This is the canonical map: a pure tensor is sent to scalar multiplication
of the actual integral cohomology class. -/
@[simp] theorem wittGriffithsNumeratorLatticeBaseChange_tmul
    (a : F) (x : wittGriffithsNumeratorLattice F f hf hd) :
    wittGriffithsNumeratorLatticeBaseChange F f hf hd h0 hpd (a ⊗ₜ[W] x) =
      a • (x : H) := rfl

/-- Extending each specified integral basis vector gives the specified
cohomology basis vector with the same index. -/
@[simp] theorem wittGriffithsNumeratorLatticeBaseChange_basis
    (i : wittGriffithsNumeratorIndex (d := d) f (n + 1)) :
    wittGriffithsNumeratorLatticeBaseChange F f hf hd h0 hpd
      (1 ⊗ₜ[W] wittGriffithsNumeratorLatticeBasis F f hf hd h0 hpd i) =
        wittGriffithsCohomologyBasis F f hf hd h0 hpd i := by
  simp

/-- A class belongs to the specified integral lattice exactly when all its
coordinates in the specified Griffiths basis are integral Witt scalars. -/
theorem mem_wittGriffithsNumeratorLattice_iff_coordinates (x : H) :
    x ∈ wittGriffithsNumeratorLattice F f hf hd ↔
      ∀ i, (wittGriffithsCohomologyBasis F f hf hd h0 hpd).repr x i ∈
        Set.range (algebraMap W F) := by
  rw [wittGriffithsNumeratorLattice, wittGriffithsNumeratorSubmodule_eq_span]
  simpa only [wittGriffithsCohomologyBasis, Basis.coe_mk] using
    (wittGriffithsCohomologyBasis F f hf hd h0 hpd).mem_span_iff_repr_mem W x

end Full

omit h0 hSmooth hpd
open Koszul
open scoped BigOperators

/-- At pole `j + 1`, the chosen coefficient-one monomials reduce to a basis of
the corresponding graded piece of the Jacobian quotient. -/
structure GriffithsLiftingFamily (d : ℕ) (f : MvPolynomial (Fin (n + 2)) W) where
  monomials (j : Fin (n + 1)) :
    Set (degreeMonomials (Fin (n + 2)) ((j.succ.val : ℤ) * d - (n + 2 : ℕ)))
  residueBasis (j : Fin (n + 1)) : Basis (monomials j) k
    (quotientPiece (Ideal.span (Set.range fun i => map WittVector.constantCoeff (pderiv i f)))
      ((j.succ.val : ℤ) * d - (n + 2 : ℕ)))
  residueBasis_apply (j : Fin (n + 1)) (i : monomials j) :
    residueBasis j i = quotientMonomial k _ _ _ i.val

namespace GriffithsLiftingFamily

variable {f} (B : GriffithsLiftingFamily d f)

abbrev Index := (j : Fin (n + 1)) × B.monomials j

local notation "H" => HomologicalComplex.homology (C := ModuleCat F)
  (complementGlobalDeRhamComplex F (MvPolynomial.map (algebraMap W F) f)
    (hf.map (algebraMap W F)) hd) (n + 1)

/-- The classes of the supplied monomials at their given poles. -/
def family (i : B.Index) : H :=
  complementNumeratorClass W F f hf hd i.1.succ.val (homogeneousMonomial W _ _ i.2.val)

include hf in
/-- At each chosen pole, Nakayama's lemma shows that the supplied lifts generate the graded
integral Jacobian quotient. -/
theorem quotient_span (j : Fin (n + 1)) :
    Submodule.span W (Set.range fun i : B.monomials j =>
      quotientMonomial W _ (Ideal.span (Set.range fun a => pderiv a f)) _ i.val) = ⊤ :=
  quotientMonomial_span_of_residue_basis WittVector.constantCoeff
    (WittVector.constantCoeff_surjective p) (p : W) witt_constantCoeff_eq_zero_iff_dvd
    witt_p_mem_jacobson (fun a => pderiv a f) (d - 1) (fun _ => hf.pderiv) _
    Subtype.val (B.residueBasis j) (B.residueBasis_apply j)

omit [IsFractionRing W F] in
/-- A submodule containing the chosen classes contains the whole cutoff stage
if it allows cancellation of the positive pole factors below the cutoff. -/
theorem poleSubmodule_le (L : Submodule W H) (hB : ∀ i, B.family F hf hd i ∈ L)
    (hcancel : ∀ j : ℕ, 0 < j → j < n + 1 → ∀ x : H, j • x ∈ L → x ∈ L) :
    complementNumeratorPoleSubmodule W F f hf hd (n + 1) ≤ L := by
  refine iSup_le fun m => iSup_le fun hm => ?_
  rintro _ ⟨b, rfl⟩
  induction m with
  | zero =>
    rw [complementNumeratorSpace_eq_zero_of_neg W 0 (by simp; omega) b, map_zero]
    exact L.zero_mem
  | succ j ih =>
    let t : Fin (n + 1) := ⟨j, by omega⟩
    let q : ℤ := (t.succ.val : ℤ) * d - (n + 2 : ℕ)
    let J := Ideal.span (Set.range fun i => pderiv i f)
    let P := (quotientProjection J q).rangeRestrict
    let T := L.comap (complementNumeratorClass W F f hf hd (j + 1))
    have hker : LinearMap.ker P ≤ T := by
      intro c hc
      have hJ : c.val ∈ J := (Submodule.Quotient.mk_eq_zero _).mp
        (congrArg Subtype.val (show P c = 0 from hc))
      obtain ⟨a, ha⟩ := homogeneousGeneratorMap_surjects_ideal _ _ (fun _ => hf.pderiv) q c hJ
      have hdeg : q - ((d - 1 : ℕ) : ℤ) = (j : ℤ) * d - (n + 1 : ℕ) := by
        dsimp [q, t]
        rw [Nat.cast_sub hd]
        push_cast
        ring
      have hhom (i) : (a i).val.IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
          ((j : ℤ) * d - (n + 1 : ℕ)) := hdeg ▸ (a i).property
      have hsum : ∑ i, (a i).val * pderiv i f = c.val := congrArg Subtype.val ha
      change complementNumeratorClass W F f hf hd (j + 1) c ∈ L
      by_cases hj : j = 0
      · subst j
        rw [complementNumeratorClass_jacobian_one_eq_zero W F f hf hd c _ (by simpa using hhom)
          hsum]
        exact L.zero_mem
      · apply hcancel j (Nat.pos_of_ne_zero hj) (by omega)
        rw [complementNumeratorClass_jacobian_reduction W F f hf hd j c _ hhom hsum]
        exact ih (by omega) _
    have hmap : T.map P = ⊤ := by
      apply top_unique
      apply (B.quotient_span hf t).ge.trans
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨homogeneousMonomial W _ _ i.val, hB ⟨t, i⟩, rfl⟩
    have htop : T = ⊤ := by rw [← Submodule.comap_map_eq_self hker, hmap, Submodule.comap_top]
    exact (show b ∈ T from htop.ge Submodule.mem_top)

omit [IsFractionRing W F] in
/-- If the prime is at least the projective dimension, invertible pole factors give the cutoff
lattice as the span of the supplied classes. -/
theorem span_eq_lattice (hp : n + 1 ≤ p) :
    Submodule.span W (Set.range (B.family F hf hd)) = wittGriffithsNumeratorLattice F f hf hd := by
  rw [wittGriffithsNumeratorLattice,
    ← complementNumeratorPoleSubmodule_eq_wittGriffiths F f hf hd (n + 1) hp]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact complementNumeratorClass_mem_poleSubmodule W F f hf hd (Nat.succ_le_of_lt i.1.isLt) _
  · apply B.poleSubmodule_le F hf hd _ (fun i => Submodule.subset_span (Set.mem_range_self i))
    intro j hj hjn x hx
    obtain ⟨u, hu⟩ := witt_natCast_isUnit_of_pos_of_lt (k := k) hj (lt_of_lt_of_le hjn hp)
    rw [← Nat.cast_smul_eq_nsmul W, ← hu] at hx
    simpa only [← mul_smul, Units.inv_mul, one_smul] using
      (Submodule.span W (Set.range (B.family F hf hd))).smul_mem (↑(u⁻¹) : W) hx

omit [CharP k p] [PerfectRing k p] in
/-- The supplied family and the selected family count the same graded residue dimensions,
so their index sets have equal cardinality. -/
theorem card_index :
    Nat.card B.Index = Nat.card (wittGriffithsNumeratorIndex (d := d) f (n + 1)) := by
  classical
  change Nat.card (Sigma _) = Nat.card (Sigma _)
  rw [Nat.card_sigma, Nat.card_sigma]
  conv_rhs => rw [Fin.sum_univ_succ]
  let : IsEmpty (wittJacobianMonomialIndex f
      (((0 : Fin (n + 2)).val : ℤ) * d - (n + 2 : ℕ))) :=
    wittJacobianMonomialIndex_isEmpty f (by simp; omega)
  rw [Nat.card_of_isEmpty, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [← finrank_eq_nat_card_basis (B.residueBasis j)]
  exact (card_quotientMonomialBasisIndex k _ _ _).symm

include h0 hSmooth hpd

/-- The supplied classes form a basis at every prime allowed by smoothness
and the prime-to-degree hypothesis, including when cohomology has rank zero. -/
def cohomologyBasis : Basis B.Index F H := by
  classical
  letI : CharZero F := wittFractionField_charZero (p := p) (k := k) F
  letI : Fintype B.Index := Fintype.ofFinite _
  let V := Submodule.span F (Set.range (B.family F hf hd))
  have hlow : complementNumeratorPoleSubmodule W F f hf hd (n + 1) ≤ V.restrictScalars W := by
    apply B.poleSubmodule_le F hf hd (V.restrictScalars W)
      (fun i => Submodule.subset_span (R := F) (Set.mem_range_self i))
    intro j hj _ x hx
    exact (V.smul_mem_iff (Nat.cast_ne_zero.mpr hj.ne' : (j : F) ≠ 0)).mp
      (by rwa [Nat.cast_smul_eq_nsmul])
  apply basisOfTopLeSpanOfCardEqFinrank (B.family F hf hd)
  · rw [← wittGriffithsNumeratorFamily_span_allPrimes F f hf hd h0 hpd]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hlow (complementNumeratorClass_mem_poleSubmodule W F f hf hd
      (Nat.le_of_lt_succ i.1.isLt) _)
  · rw [← Nat.card_eq_fintype_card, B.card_index, wittGriffithsCohomology_finrank F f hf hd h0 hpd]

@[simp] theorem cohomologyBasis_apply (i : B.Index) :
    B.cohomologyBasis F hf hd h0 hpd i = B.family F hf hd i := by
  simp [cohomologyBasis]

end GriffithsLiftingFamily
end Projective.DifferentialForms
