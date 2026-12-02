import PoleReduction.Algorithm.FiniteProjectiveSparseSum
import PoleReduction.Projective.DworkFrobeniusCount

/-!
# Source congruences for finite projective sparse numerators

Zero extension of the finite coefficients gives the literal rounded polynomial.
Its error lies in `p^M` times the source pole submodule, independently of the
final column precision. The exact retained classes satisfy Lemma 1.10 with
its common factor `p^(m-1)` outside the sum.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true

namespace Projective.DifferentialForms

open MvPolynomial

def roundedPolynomial {p : Nat} [Fact p.Prime] {k : Type} [Field k]
    {v : Type} (g : MvPolynomial v (WittVector p k)) (s : Nat) :
    MvPolynomial v (WittVector p k) :=
  g.support.sum (fun e => monomial e (WittVector.init s (g.coeff e)))

end Projective.DifferentialForms

namespace Projective.VerifiedAlgorithm

open MvPolynomial DifferentialForms Koszul FrobeniusColumn
open scoped BigOperators

attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

variable (C : CoefficientInput) {n d : Nat}
local notation "W" => WittVector C.p C.k

/-- Extend the evaluated finite coefficients by zero in the ordered numerator basis. -/
def finiteProjectiveSparseLift (M m cutoff : Nat)
    (f b : MvPolynomial (Fin (n + 2)) (A C M)) (i : Fin cutoff) :
    complementNumeratorSpace W n d (C.p * (m + i.val)) :=
  homogeneousSynthesis W (n + 1)
    (((C.p * (m + i.val) : Nat) : Int) * d - (n + 2 : Nat))
    (fun j => representative C ((finiteProjectiveSparseNumerator C M m cutoff f b i).coeff
      (homogeneousMonomialIndex (n + 1) _ j).val))

private theorem rounded_coeff (g : MvPolynomial (Fin (n + 2)) W) (M : Nat)
    (e : Fin (n + 2) →₀ Nat) :
    (roundedPolynomial g M).coeff e = WittVector.init M (g.coeff e) := by
  classical
  by_cases he : e ∈ g.support
  · simp [roundedPolynomial, coeff_monomial, he]
  · have hz : g.coeff e = 0 := notMem_support_iff.mp he
    simp only [roundedPolynomial, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
      Finset.sum_apply, coeff_monomial, Finset.sum_ite_eq', he, ↓reduceIte, hz]
    ext j
    simp [WittVector.init, WittVector.select]

theorem finiteProjectiveSparseLift_eq_rounded
    (f : MvPolynomial (Fin (n + 2)) W) (hf : f.IsHomogeneous d) (M m cutoff : Nat)
    (b : complementNumeratorSpace W n d m) (i : Fin cutoff) :
    (finiteProjectiveSparseLift C (d := d) M m cutoff
      (map (WittVector.truncate M) f) (map (WittVector.truncate M) b.val) i).val =
      roundedPolynomial
        (HSMul.hSMul (DworkLift.lemma110Coeff m cutoff i : W)
          (lemma110Numerator f hf m b i).val) M := by
  classical
  let q : Int := ((C.p * (m + i.val) : Nat) : Int) * d - (n + 2 : Nat)
  let g : complementNumeratorSpace W n d (C.p * (m + i.val)) :=
    (DworkLift.lemma110Coeff m cutoff i : W) • lemma110Numerator f hf m b i
  apply MvPolynomial.ext
  intro e
  rw [rounded_coeff]
  by_cases he : Finsupp.weight (1 : Fin (n + 2) → Int) e = q
  · obtain ⟨j, hj⟩ := (homogeneousMonomialIndex (n + 1) q).surjective ⟨e, he⟩
    have hje : (homogeneousMonomialIndex (n + 1) q j).val = e :=
      congrArg Subtype.val hj
    rw [← hje]
    change (homogeneousSynthesis W (n + 1) q _).val.coeff _ = _
    rw [homogeneousSynthesis_coeff, finiteProjectiveSparseNumerator_spec C f hf, coeff_map]
    simpa only [g, q, representative, Submodule.coe_smul, WittVector.truncate,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] using
      (WittVector.out_truncateFun (n := M)
        (g.val.coeff (homogeneousMonomialIndex (n + 1) q j).val))
  · have hleft : (finiteProjectiveSparseLift C (d := d) M m cutoff
        (map (WittVector.truncate M) f) (map (WittVector.truncate M) b.val) i).val.coeff e = 0 := by
      by_contra h
      exact he ((finiteProjectiveSparseLift C (d := d) M m cutoff _ _ i).property h)
    have hg : g.val.coeff e = 0 := by
      by_contra h
      exact he (g.property h)
    rw [hleft, show (HSMul.hSMul (DworkLift.lemma110Coeff m cutoff i : W)
      (lemma110Numerator f hf m b i).val).coeff e = 0 from hg]
    ext j
    simp [WittVector.init, WittVector.select]

variable (F : Type) [Field F] [Algebra (WittVector C.p C.k) F]
  [IsFractionRing (WittVector C.p C.k) F]
variable (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k))
  (hf : f.IsHomogeneous d) (hd : 0 < d)
local notation "cl" => complementNumeratorClass W F f hf hd
local notation "P" => complementNumeratorPoleSubmodule W F f hf hd

omit [IsFractionRing W F] in
/-- Quotient arithmetic gives the source congruence at working precision `M`. -/
theorem finiteProjectiveSparse_class_congr (M m cutoff : Nat)
    (b : complementNumeratorSpace W n d m) (i : Fin cutoff) :
    cl (C.p * (m + i.val)) (finiteProjectiveSparseLift C (d := d) M m cutoff
      (map (WittVector.truncate M) f) (map (WittVector.truncate M) b.val) i) -
      lemma110Term F f hf hd m cutoff b i.val ∈
        powerLattice (P (C.p * (m + i.val))) C.p M := by
  classical
  let a := finiteProjectiveSparseLift C (d := d) M m cutoff
    (map (WittVector.truncate M) f) (map (WittVector.truncate M) b.val) i
  let g : complementNumeratorSpace W n d (C.p * (m + i.val)) :=
    (DworkLift.lemma110Coeff m cutoff i : W) • lemma110Numerator f hf m b i
  let q : Int := ((C.p * (m + i.val) : Nat) : Int) * d - (n + 2 : Nat)
  let c := (homogeneousCoefficientCoordinates W (n + 1) q).symm (a - g)
  have hc (j) : (C.p : W) ^ M ∣ c j := by
    apply (truncate_eq_iff_dvd C M _ _).mp
    change WittVector.truncate M (a.val.coeff _) = WittVector.truncate M (g.val.coeff _)
    dsimp only [a, finiteProjectiveSparseLift]
    rw [homogeneousSynthesis_coeff, representative_spec,
      finiteProjectiveSparseNumerator_spec C f hf, coeff_map]
    rfl
  have he : a - g = homogeneousSynthesis W (n + 1) q c :=
    ((homogeneousCoefficientCoordinates W (n + 1) q).apply_symm_apply (a - g)).symm
  rw [lemma110Term, ← map_smul]
  change cl (C.p * (m + i.val)) a - cl (C.p * (m + i.val)) g ∈ _
  rw [← map_sub, he]
  simp only [homogeneousSynthesis, map_sum, map_smul]
  apply Submodule.sum_mem
  intro j _
  obtain ⟨z, hz⟩ := hc j
  rw [hz, mul_smul]
  refine ⟨z • cl (C.p * (m + i.val)) (homogeneousMonomial W _ _ _), ?_, rfl⟩
  exact Submodule.smul_mem _ _
    (complementNumeratorClass_mem_poleSubmodule W F f hf hd le_rfl _)

/-- The exact retained source classes regroup with the common factor outside the sum. -/
theorem finiteProjectiveSparse_regroup (m cutoff : Nat)
    (b : complementNumeratorSpace W n d m) :
    (C.p : W) ^ (m - 1) • ∑ i : Fin cutoff,
      cl (C.p * (m + i.val))
        ((DworkLift.lemma110Coeff m cutoff i : W) • lemma110Numerator f hf m b i) =
      ∑ i ∈ Finset.range cutoff, dworkTerm F f hf hd m b i := by
  simp only [map_smul]
  change (C.p : W) ^ (m - 1) •
    (∑ i : Fin cutoff, lemma110Term F f hf hd m cutoff b i.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun i : Nat => lemma110Term F f hf hd m cutoff b i) cutoff]
  exact lemma110_regroup F f hf hd m cutoff b

end Projective.VerifiedAlgorithm
