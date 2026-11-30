import PoleReduction.Projective.FrobeniusColumnWitt
import PoleReduction.DifferentialForms.DworkFrobeniusLift
import PoleReduction.DifferentialForms.FrobeniusColumnSeries
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Dwork series in the cohomology of a hypersurface complement

The polynomial lift gives integral terms and the finite regrouping of Costa's
Lemma 1.10. Completeness of the Griffiths lattice supplies their sum when
`p > n + 1`. The comparison with geometric Frobenius remains a hypothesis.
-/

noncomputable section

open MvPolynomial
open scoped BigOperators

namespace Projective.DifferentialForms

open Module AlgebraicGeometry Hypersurface FrobeniusColumn
universe u
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
variable (F : Type u) [Field F] [Algebra (WittVector p k) F]
  [IsFractionRing (WittVector p k) F] {n d : ℕ}
local notation "W" => WittVector p k
variable (f : MvPolynomial (Fin (n + 2)) (WittVector p k))
  (hf : f.IsHomogeneous d) (hd : 0 < d)

local notation "H" => HomologicalComplex.homology (C := ModuleCat F)
  (complementGlobalDeRhamComplex F (MvPolynomial.map (algebraMap W F) f)
    (hf.map (algebraMap W F)) hd) (n + 1)
local notation "P" => complementNumeratorPoleSubmodule W F f hf hd
local notation "L" => wittGriffithsNumeratorLattice F f hf hd

omit [CharP k p] [PerfectRing k p] in
include hf in
/-- The numerator `x^(p*1 - 1) sigma(b) (sigma(f) - f^p)^i` of the `i`-th term of (1.6) applied to
`b Omega / f^m` has the degree of pole order `p * (m + i)`.
Here `sigma(Omega) = p^(n+1) x^(p*1-1) Omega`. -/
theorem dworkTermNumerator_mem (m : ℕ) (b : complementNumeratorSpace W n d m) (i : ℕ) :
    (∏ j : Fin (n + 2), X j ^ (p - 1)) * DworkLift.lift b.val *
        (DworkLift.lift f - f ^ p) ^ i ∈
      complementNumeratorSpace W n d (p * (m + i)) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hX : IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      (∏ j : Fin (n + 2), (X j : MvPolynomial (Fin (n + 2)) W) ^ (p - 1))
      (∑ _j : Fin (n + 2), ((p - 1 : ℕ) : ℤ)) := by
    apply IsWeightedHomogeneous.prod
    intro j _
    simpa using (isWeightedHomogeneous_X (R := W) (1 : Fin (n + 2) → ℤ) j).pow (p - 1)
  have hb : b.val.IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((m : ℤ) * (d : ℤ) - (n + 2 : ℕ)) := b.property
  have hlb := DworkLift.lift_isWeightedHomogeneous hb
  have hfW := Koszul.homogeneous_int_of_nat hf
  have hfp : (f ^ p).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) ((p : ℤ) * d) := by
    simpa [nsmul_eq_mul] using hfW.pow p
  have hΔ := (DworkLift.lift_isWeightedHomogeneous hfW).sub hfp
  have htot := (hX.mul hlb).mul (hΔ.pow i)
  change _ ∈ weightedHomogeneousSubmodule W (1 : Fin (n + 2) → ℤ) _
  rw [mem_weightedHomogeneousSubmodule]
  convert htot using 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast [Nat.cast_sub hp1]
  ring

/-- The numerator of the `i`-th term of (1.7), as an element of the numerator space of
pole order `p * (m + i)`. -/
def dworkTermNumerator (m : ℕ) (b : complementNumeratorSpace W n d m) (i : ℕ) :
    complementNumeratorSpace W n d (p * (m + i)) :=
  ⟨_, dworkTermNumerator_mem f hf m b i⟩

/-- The `i`-th term `omega_i` of (1.7) for the class of `b Omega / f^m`:
`p^(m-1) binom(-m, i) x^(p*1-1) sigma(b) (sigma(f) - f^p)^i Omega / f^(p(m+i))`. -/
def dworkTerm (m : ℕ) (b : complementNumeratorSpace W n d m) (i : ℕ) : H :=
  ((p : W) ^ (m - 1) * (DworkLift.negBinom m i : W)) •
    complementNumeratorClass W F f hf hd (p * (m + i)) (dworkTermNumerator f hf m b i)

/-- Term membership of (1.7): `omega_i in p^(m-1+i) P (p (m + i))`, using `p | sigma(f) - f^p`.
This is the `terms` field of `Expansion`. -/
theorem dworkTerm_mem (m : ℕ) (b : complementNumeratorSpace W n d m) (i : ℕ) :
    dworkTerm F f hf hd m b i ∈ powerLattice (P (p * (m + i))) p (m - 1 + i) := by
  obtain ⟨g, hg, he⟩ := DworkLift.exists_homogeneous_lift_sub_pow_eq
    (Koszul.homogeneous_int_of_nat hf)
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hX : IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      (∏ j : Fin (n + 2), (X j : MvPolynomial (Fin (n + 2)) W) ^ (p - 1))
      (∑ _j : Fin (n + 2), ((p - 1 : ℕ) : ℤ)) := by
    apply IsWeightedHomogeneous.prod
    intro j _
    simpa using (isWeightedHomogeneous_X (R := W) (1 : Fin (n + 2) → ℤ) j).pow (p - 1)
  have hb : b.val.IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((m : ℤ) * (d : ℤ) - (n + 2 : ℕ)) := b.property
  have hq : (∏ j : Fin (n + 2), X j ^ (p - 1)) * DworkLift.lift b.val * g ^ i ∈
      complementNumeratorSpace W n d (p * (m + i)) := by
    have htot := (hX.mul (DworkLift.lift_isWeightedHomogeneous hb)).mul (hg.pow i)
    change _ ∈ weightedHomogeneousSubmodule W (1 : Fin (n + 2) → ℤ) _
    rw [mem_weightedHomogeneousSubmodule]
    convert htot using 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast [Nat.cast_sub hp1]
    ring
  let q : complementNumeratorSpace W n d (p * (m + i)) := ⟨_, hq⟩
  have hnum : dworkTermNumerator f hf m b i = (p : W) ^ i • q := by
    apply Subtype.ext
    change (∏ j : Fin (n + 2), X j ^ (p - 1)) * DworkLift.lift b.val *
      (DworkLift.lift f - f ^ p) ^ i = (p : W) ^ i • q.val
    rw [he, mul_pow, ← map_pow, MvPolynomial.smul_eq_C_mul]
    dsimp [q]
    ring
  refine ⟨(DworkLift.negBinom m i : W) •
    complementNumeratorClass W F f hf hd (p * (m + i)) q,
    (P (p * (m + i))).smul_mem _
      (complementNumeratorClass_mem_poleSubmodule W F f hf hd le_rfl q), ?_⟩
  rw [dworkTerm, hnum, map_smul, pow_add]
  simp only [smul_smul]
  congr 1
  ring

omit [CharP k p] [PerfectRing k p] in
include hf in
/-- The numerator `x^(p*1-1) sigma(b) sigma(f)^j` of the `j`-th regrouped term of Lemma 1.10
has the degree of pole order `p * (m + j)`. -/
theorem lemma110Numerator_mem (m : ℕ) (b : complementNumeratorSpace W n d m) (j : ℕ) :
    (∏ i : Fin (n + 2), X i ^ (p - 1)) * DworkLift.lift b.val * DworkLift.lift f ^ j ∈
      complementNumeratorSpace W n d (p * (m + j)) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hX : IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      (∏ i : Fin (n + 2), (X i : MvPolynomial (Fin (n + 2)) W) ^ (p - 1))
      (∑ _i : Fin (n + 2), ((p - 1 : ℕ) : ℤ)) := by
    apply IsWeightedHomogeneous.prod
    intro i _
    simpa using (isWeightedHomogeneous_X (R := W) (1 : Fin (n + 2) → ℤ) i).pow (p - 1)
  have hb : b.val.IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((m : ℤ) * (d : ℤ) - (n + 2 : ℕ)) := b.property
  have hlb := DworkLift.lift_isWeightedHomogeneous hb
  have hlf := DworkLift.lift_isWeightedHomogeneous (Koszul.homogeneous_int_of_nat hf)
  have htot := (hX.mul hlb).mul (hlf.pow j)
  change _ ∈ weightedHomogeneousSubmodule W (1 : Fin (n + 2) → ℤ) _
  rw [mem_weightedHomogeneousSubmodule]
  convert htot using 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast [Nat.cast_sub hp1]
  ring

/-- The numerator of the `j`-th regrouped term of Lemma 1.10. -/
def lemma110Numerator (m : ℕ) (b : complementNumeratorSpace W n d m) (j : ℕ) :
    complementNumeratorSpace W n d (p * (m + j)) :=
  ⟨_, lemma110Numerator_mem f hf m b j⟩

/-- The `j`-th regrouped class of Lemma 1.10 for truncation index `N`, without the
common factor `p^(m-1)`: `D_{j,m} x^(p*1-1) sigma(b) sigma(f)^j Omega / f^(p(m+j))`. -/
def lemma110Term (m N : ℕ) (b : complementNumeratorSpace W n d m) (j : ℕ) : H :=
  (DworkLift.lemma110Coeff m N j : W) •
    complementNumeratorClass W F f hf hd (p * (m + j)) (lemma110Numerator f hf m b j)

omit [CharP k p] [PerfectRing k p] in
include hf in
/-- Multiplication by an equation power raises the numerator degree accordingly. -/
private theorem numerator_pow_mem (t s : ℕ) (b : complementNumeratorSpace W n d t) :
    f ^ s * b.val ∈ complementNumeratorSpace W n d (t + s) := by
  have h := ((Koszul.homogeneous_int_of_nat hf).pow s).mul b.property
  change (f ^ s * b.val).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) _
  convert h using 1
  push_cast
  simp only [nsmul_eq_mul]
  ring

omit [IsFractionRing W F] in
/-- Repeated denominator raising preserves a numerator class. -/
private theorem class_raise_pow (t s : ℕ) (b : complementNumeratorSpace W n d t)
    (q : complementNumeratorSpace W n d (t + s)) (hq : q.val = f ^ s * b.val) :
    complementNumeratorClass W F f hf hd (t + s) q =
      complementNumeratorClass W F f hf hd t b := by
  induction s with
  | zero =>
    have he : q = b := Subtype.ext (by simpa using hq)
    subst q
    rfl
  | succ s ih =>
    let v : complementNumeratorSpace W n d (t + s) :=
      ⟨f ^ s * b.val, numerator_pow_mem f hf t s b⟩
    have he : q = complementNumeratorRaise W f hf (t + s) v := by
      apply Subtype.ext
      change q.val = f * (f ^ s * b.val)
      rw [hq, pow_succ]
      ring
    rw [he]
    exact (complementNumeratorClass_raise W F f hf hd (t + s) v).trans (ih v rfl)

/-- Taking the homogeneous component extends the numerator class map to all polynomials. -/
private def componentClass (t : ℕ) : MvPolynomial (Fin (n + 2)) W →ₗ[W] H :=
  (complementNumeratorClass W F f hf hd t).comp
    ((weightedHomogeneousComponent (1 : Fin (n + 2) → ℤ)
      ((t : ℤ) * d - (n + 2 : ℕ))).codRestrict _
        (fun _ => weightedHomogeneousComponent_isWeightedHomogeneous _ _))

omit [CharP k p] [PerfectRing k p] [IsFractionRing W F] in
/-- The extension agrees with the class map on homogeneous numerators. -/
private theorem componentClass_eq (t : ℕ) (b : complementNumeratorSpace W n d t) :
    componentClass F f hf hd t b.val = complementNumeratorClass W F f hf hd t b := by
  apply congrArg (complementNumeratorClass W F f hf hd t)
  apply Subtype.ext
  exact b.property.weightedHomogeneousComponent_same

/-- The extended class map expresses denominator raising without dependent arguments. -/
private theorem componentClass_raise (t s : ℕ) (b : complementNumeratorSpace W n d t) :
    componentClass F f hf hd (t + s) (f ^ s * b.val) =
      complementNumeratorClass W F f hf hd t b := by
  let q : complementNumeratorSpace W n d (t + s) :=
    ⟨_, numerator_pow_mem f hf t s b⟩
  exact (componentClass_eq F f hf hd (t + s) q).trans
    (class_raise_pow F f hf hd t s b q rfl)

/-- Lemma 1.10, exact finite regrouping in `H`: this is the hypothesis `hregroup`
of `witt_column_precision` with `a = lemma110Term` and `omega = dworkTerm`. -/
theorem lemma110_regroup (m N : ℕ) (b : complementNumeratorSpace W n d m) :
    (p : W) ^ (m - 1) • ∑ j ∈ Finset.range N, lemma110Term F f hf hd m N b j =
      ∑ i ∈ Finset.range N, dworkTerm F f hf hd m b i := by
  classical
  by_cases hN : N = 0
  · simp [hN]
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  let T := p * (m + N - 1)
  let U := (∏ i : Fin (n + 2), (X i : MvPolynomial (Fin (n + 2)) W) ^ (p - 1)) *
    DworkLift.lift b.val
  let A := DworkLift.lift f
  let B := f ^ p
  let Q := componentClass F f hf hd T
  have hraise (i : ℕ) (hi : i < N) (v : complementNumeratorSpace W n d (p * (m + i))) :
      Q (v.val * B ^ (N - 1 - i)) =
        complementNumeratorClass W F f hf hd (p * (m + i)) v := by
    have he : p * (m + i) + p * (N - 1 - i) = T := by
      dsimp [T]
      rw [← Nat.mul_add]
      congr 1
      omega
    dsimp [Q, B]
    rw [← he, ← pow_mul, mul_comm v.val]
    exact componentClass_raise F f hf hd _ _ v
  have hc (j : ℕ) :
      (∑ i ∈ Finset.Ico j N,
        (-1 : MvPolynomial (Fin (n + 2)) W) ^ (i + j) *
          C (DworkLift.negBinom m i : W) * (i.choose j : MvPolynomial (Fin (n + 2)) W)) =
        C (DworkLift.lemma110Coeff m N j : W) := by
    simp [DworkLift.lemma110Coeff]
  have he := DworkLift.regroup A B (fun i => C (DworkLift.negBinom m i : W)) N
  simp_rw [hc] at he
  have hleft : Q (U * ∑ i ∈ Finset.range N,
      C (DworkLift.negBinom m i : W) * (A - B) ^ i * B ^ (N - 1 - i)) =
      ∑ i ∈ Finset.range N, (DworkLift.negBinom m i : W) •
        complementNumeratorClass W F f hf hd (p * (m + i))
          (dworkTermNumerator f hf m b i) := by
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hiN := Finset.mem_range.mp hi
    calc
      _ = (DworkLift.negBinom m i : W) • Q
          ((dworkTermNumerator f hf m b i).val * B ^ (N - 1 - i)) := by
        rw [← map_smul]
        congr 1
        change U * (C _ * (A - B) ^ i * B ^ _) =
          (DworkLift.negBinom m i : W) • (U * (A - B) ^ i * B ^ _)
        rw [MvPolynomial.smul_eq_C_mul]
        ring
      _ = _ := by rw [hraise i hiN]
  have hright : Q (U * ∑ j ∈ Finset.range N,
      C (DworkLift.lemma110Coeff m N j : W) * A ^ j * B ^ (N - 1 - j)) =
      ∑ j ∈ Finset.range N, lemma110Term F f hf hd m N b j := by
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjN := Finset.mem_range.mp hj
    calc
      _ = (DworkLift.lemma110Coeff m N j : W) • Q
          ((lemma110Numerator f hf m b j).val * B ^ (N - 1 - j)) := by
        rw [← map_smul]
        congr 1
        change U * (C _ * A ^ j * B ^ _) =
          (DworkLift.lemma110Coeff m N j : W) • (U * A ^ j * B ^ _)
        rw [MvPolynomial.smul_eq_C_mul]
        ring
      _ = _ := by rw [hraise j hjN]; rfl
  rw [← hright, ← he, hleft, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (mul_smul _ _ _).symm

omit [CharP k p] [PerfectRing k p] [IsFractionRing W F] in
/-- The Griffiths lattice is generated by its finite selected numerator family. -/
private theorem witt_lattice_finite : Module.Finite W L := by
  change Module.Finite W (wittGriffithsNumeratorSubmodule F f hf hd (n + 1))
  rw [wittGriffithsNumeratorSubmodule_eq_span]
  exact Module.Finite.span_of_finite W (Set.finite_range _)

/-- The specified Griffiths lattice is `p`-adically precomplete. It is a finitely generated
torsion-free module over the discrete valuation ring `W`, hence free of finite rank. -/
theorem wittGriffithsNumeratorLattice_isPrecomplete :
    IsPrecomplete (Ideal.span {(p : W)}) (wittGriffithsNumeratorLattice F f hf hd) := by
  let := witt_lattice_finite F f hf hd
  let : Module.IsTorsionFree W H := Module.IsTorsionFree.comap (algebraMap W F)
    (fun r hr => IsRegular.of_ne_zero (fun hz => hr.ne_zero
      ((IsFractionRing.injective W F) (by simpa using hz)))) (fun _ _ => algebraMap_smul F _ _)
  exact isPrecomplete_of_basis _ (Module.Free.chooseBasis W L)

/-- The sum of the series (1.7) in `H` (a chosen limit; see `dworkSeries_unique`). -/
def dworkSeries (m : ℕ) (b : complementNumeratorSpace W n d m) : H :=
  seriesSum P L p m (dworkTerm F f hf hd m b)

/-! ## Part D. The column theorem without `hexp` and `hregroup` -/

/-- The literature comparison with geometric Frobenius, normalized by
`p^m frob [b Omega / f^m] = p^(n+2) dworkSeries m b` for `m >= 1`.
The terms, their integrality, and convergence are proved independently above.
References: Costa, Sections 1.2.3 and 1.3; Abbott--Kedlaya--Roe;
Monsky--Washnitzer and Kato/Berthelot comparisons. -/
def DworkComparison (frob : H → H) : Prop :=
  ∀ (m : ℕ) (b : complementNumeratorSpace W n d m), 1 ≤ m →
    (p : W) ^ m • frob (complementNumeratorClass W F f hf hd m b) =
      (p : W) ^ (n + 2) • dworkSeries F f hf hd m b

variable (h0 : f ≠ 0) [hSmooth : Smooth (divisorToBase (WittVector p k) (n + 1) f hf)]

include h0 hSmooth in
/-- The series (1.7) is an `Expansion` of its sum: both fields are proved,
with no literature hypothesis. -/
theorem expansion_dworkSeries (hnp : n + 1 < p) {m : ℕ} (hm : 1 ≤ m)
    (b : complementNumeratorSpace W n d m) :
    Expansion P L p m (dworkSeries F f hf hd m b) (dworkTerm F f hf hd m b) := by
  apply expansion_seriesSum
  exact exists_expansion (Fact.out : p.Prime) hnp hm
    (fun t _ => complementNumeratorPoleSubmodule_poleExponent_clears_lattice
      F f hf hd h0 hnp.le t)
    (wittGriffithsNumeratorLattice_isPrecomplete F f hf hd) (dworkTerm_mem F f hf hd m b)

include h0 hSmooth in
/-- Any class whose partial-sum differences converge as in `Expansion` is the sum
`dworkSeries`. The Griffiths lattice is `p`-adically Hausdorff. -/
theorem dworkSeries_unique (hnp : n + 1 < p) {m : ℕ} (hm : 1 ≤ m)
    (b : complementNumeratorSpace W n d m) {x : H}
    (hx : Expansion P L p m x (dworkTerm F f hf hd m b)) :
    x = dworkSeries F f hf hd m b := by
  let := witt_lattice_finite F f hf hd
  have hproper : (Ideal.span {(p : W)} : Ideal W) ≠ ⊤ := by
    intro h
    exact (WittVector.irreducible p).not_isUnit (Ideal.span_singleton_eq_top.mp h)
  exact Expansion.unique (Fact.out : p.Prime) hnp hm
    (fun t _ => complementNumeratorPoleSubmodule_poleExponent_clears_lattice
      F f hf hd h0 hnp.le t)
    (IsHausdorff.of_isLocalRing _ _ hproper) hx
    (expansion_dworkSeries F f hf hd h0 hnp hm b)

/-- The exact precision function supplies a lattice-clearing inclusion. -/
theorem griffithsPhi_clears (hpd : ¬p ∣ d) (t : ℕ) :
    Clears P L p t (griffithsPhi F f hf hd h0 hpd t) :=
  (griffithsCoordinatesClear_iff_clears F f hf hd h0 hpd t _).mp
    (griffithsCoordinatesClear_phi F f hf hd h0 hpd t)

/-- The existing numerical cutoff implies the thesis's cutoff because `phi <= E`. -/
theorem griffithsPhi_tail_of_gap (hpd : ¬p ∣ d) (hnp : n + 1 < p)
    {m N r : ℕ} (hm : 1 ≤ m)
    (hgap : r ≤ frobeniusGap p (n + 1) (m + N)) :
    ∀ i, N ≤ i → r + griffithsPhi F f hf hd h0 hpd (p * (m + i)) ≤ m - 1 + i :=
  tail_bound_of_gap (Fact.out : p.Prime) hnp hm (griffithsPhi F f hf hd h0 hpd)
    (griffithsPhi_le_poleExponent F f hf hd h0 hpd hnp.le) hgap

/-- Equation (1.8), with the thesis's least clearing exponent, bounds the Dwork tail. -/
theorem dworkSeries_truncation_phi (hpd : ¬p ∣ d) (hnp : n + 1 < p)
    {m N r : ℕ} (hm : 1 ≤ m) (b : complementNumeratorSpace W n d m)
    (htail : ∀ i, N ≤ i → r + griffithsPhi F f hf hd h0 hpd (p * (m + i)) ≤ m - 1 + i) :
    dworkSeries F f hf hd m b - ∑ i ∈ Finset.range N, dworkTerm F f hf hd m b i ∈
      powerLattice L p r :=
  truncation_of_tail (Fact.out : p.Prime) hm (griffithsPhi F f hf hd h0 hpd)
    (fun t _ => griffithsPhi_clears F f hf hd h0 hpd t)
    (expansion_dworkSeries F f hf hd h0 hnp hm b) htail

/-- Sparse regrouping and coefficient reduction modulo `p^(N+m-1)` under (1.8). -/
theorem dworkSeries_coefficient_truncation_phi (hpd : ¬p ∣ d) (hnp : n + 1 < p)
    {m N r : ℕ} (hm : 1 ≤ m) (b : complementNumeratorSpace W n d m)
    (htail : ∀ i, N ≤ i → r + griffithsPhi F f hf hd h0 hpd (p * (m + i)) ≤ m - 1 + i)
    (v : ℕ → H)
    (herr : ∀ i, i < N →
      (p : W) ^ (m - 1) • lemma110Term F f hf hd m N b i - v i ∈
        powerLattice (P (p * (m + i))) p (N + m - 1)) :
    dworkSeries F f hf hd m b - ∑ i ∈ Finset.range N, v i ∈ powerLattice L p r := by
  apply coefficient_truncation_of_tail (Fact.out : p.Prime) hm
    (griffithsPhi F f hf hd h0 hpd) (griffithsPhi_monotone F f hf hd h0 hpd)
    (fun t _ => griffithsPhi_clears F f hf hd h0 hpd t)
    (expansion_dworkSeries F f hf hd h0 hnp hm b) htail
    (fun i => (p : W) ^ (m - 1) • lemma110Term F f hf hd m N b i) v ?_ herr
  rw [← Finset.smul_sum]
  exact lemma110_regroup F f hf hd m N b

include h0 hSmooth in
/-- `witt_column_precision` for the actual Dwork series: the expansion and the finite
regrouping are proved. The remaining inputs are the integral reductions `red` and the
computational congruences `hcoeff`, `hround`, whose targets are the exact regrouped
classes `lemma110Term` of Lemma 1.10. -/
theorem witt_dwork_column_precision_phi (hpd : ¬p ∣ d) {m : ℕ} (hnp : n + 1 < p)
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (r cutoff : ℕ → ℕ)
    (b : complementNumeratorSpace W n d m)
    (htail : ∀ i, cutoff m ≤ i →
      r m + griffithsPhi F f hf hd h0 hpd (p * (m + i)) ≤ m - 1 + i)
    (red : ∀ i, i < cutoff m → IntegralReduction P p (m + i) (n + 1))
    {c : ℕ → H} {carried : H}
    (hcoeff : ∀ i, i < cutoff m → c i - lemma110Term F f hf hd m (cutoff m) b i ∈
      powerLattice (P (p * (m + i))) p (workingPrecision p n r cutoff))
    (hround : carried - (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : W) •
      (∑ i ∈ Finset.range (cutoff m), c i) ∈
        powerLattice L p (workingPrecision p n r cutoff)) :
    (p : W) ^ (n + 1 - m) • dworkSeries F f hf hd m b ∈ powerLattice L p (n + 1 - m) ∧
      (p : W) ^ (n + 1 - m) • dworkSeries F f hf hd m b -
          ((p : F) ^ n / (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : F)) •
            carried ∈ powerLattice L p (n + 1 - m + r m) :=
  witt_column_precision_of_tail F f hf hd h0 hnp hm hmn r cutoff
    (expansion_dworkSeries F f hf hd h0 hnp hm b)
    (griffithsPhi F f hf hd h0 hpd)
    (fun t _ => griffithsPhi_clears F f hf hd h0 hpd t) htail red
    (lemma110_regroup F f hf hd m (cutoff m) b) hcoeff hround

include h0 hSmooth in
/-- The Dwork column theorem with the sufficient pole-exponent cutoff. -/
theorem witt_dwork_column_precision {m : ℕ} (hnp : n + 1 < p)
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (r cutoff : ℕ → ℕ)
    (b : complementNumeratorSpace W n d m)
    (hgap : r m ≤ frobeniusGap p (n + 1) (m + cutoff m))
    (red : ∀ i, i < cutoff m → IntegralReduction P p (m + i) (n + 1))
    {c : ℕ → H} {carried : H}
    (hcoeff : ∀ i, i < cutoff m → c i - lemma110Term F f hf hd m (cutoff m) b i ∈
      powerLattice (P (p * (m + i))) p (workingPrecision p n r cutoff))
    (hround : carried - (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : W) •
      (∑ i ∈ Finset.range (cutoff m), c i) ∈
        powerLattice L p (workingPrecision p n r cutoff)) :
    (p : W) ^ (n + 1 - m) • dworkSeries F f hf hd m b ∈ powerLattice L p (n + 1 - m) ∧
      (p : W) ^ (n + 1 - m) • dworkSeries F f hf hd m b -
          ((p : F) ^ n / (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : F)) •
            carried ∈ powerLattice L p (n + 1 - m + r m) := by
  by_cases hpd : ¬p ∣ d
  · exact witt_dwork_column_precision_phi F f hf hd h0 hpd hnp hm hmn r cutoff b
      (griffithsPhi_tail_of_gap F f hf hd h0 hpd hnp hm hgap) red hcoeff hround
  · exact witt_column_precision F f hf hd h0 hnp hm hmn r cutoff
      (expansion_dworkSeries F f hf hd h0 hnp hm b) hgap red
      (lemma110_regroup F f hf hd m (cutoff m) b) hcoeff hround

omit [PerfectRing k p] hSmooth in
/-- The comparison's powers of `p` identify the normalized column with the Dwork sum. -/
private theorem frobenius_column_eq_dworkSeries (frob : H → H)
    (hfrob : DworkComparison F f hf hd frob) {m : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (b : complementNumeratorSpace W n d m) :
    (p : F)⁻¹ • frob (complementNumeratorClass W F f hf hd m b) =
      (p : W) ^ (n + 1 - m) • dworkSeries F f hf hd m b := by
  have : CharZero F := wittFractionField_charZero (p := p) (k := k) F
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hcol : (p : F)⁻¹ • frob (complementNumeratorClass W F f hf hd m b) =
      (p : W) ^ (n + 1 - m) • dworkSeries F f hf hd m b := by
    have h := hfrob m b hm
    rw [← algebraMap_smul F ((p : W) ^ m), ← algebraMap_smul F ((p : W) ^ (n + 2))] at h
    rw [← algebraMap_smul F ((p : W) ^ (n + 1 - m))]
    simp only [map_pow, map_natCast] at h ⊢
    have hc : frob (complementNumeratorClass W F f hf hd m b) =
        ((p : F) ^ m)⁻¹ • (p : F) ^ (n + 2) • dworkSeries F f hf hd m b := by
      rw [← h, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hp0), one_smul]
    rw [hc, smul_smul, smul_smul]
    congr 1
    rw [show n + 2 = (n + 1 - m) + m + 1 by omega, pow_add, pow_add]
    field_simp
  exact hcol

include h0 hSmooth in
/-- The column of `p^(-1) sigma` for the class of `b Omega / f^m`, with `1 <= m <= n + 1`: it is
divisible by `p^(n+1-m)` and the computed column agrees with it to absolute precision
`p^(n+1-m+r m)`. Literature inputs: `hfrob` (the series computes Frobenius) and `red`
(integral scaled reductions); `hcoeff` and `hround` describe the executed computation. -/
theorem witt_frobenius_column_precision_phi (hpd : ¬p ∣ d) (frob : H → H)
    (hfrob : DworkComparison F f hf hd frob) {m : ℕ} (hnp : n + 1 < p)
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (r cutoff : ℕ → ℕ)
    (b : complementNumeratorSpace W n d m)
    (htail : ∀ i, cutoff m ≤ i →
      r m + griffithsPhi F f hf hd h0 hpd (p * (m + i)) ≤ m - 1 + i)
    (red : ∀ i, i < cutoff m → IntegralReduction P p (m + i) (n + 1))
    {c : ℕ → H} {carried : H}
    (hcoeff : ∀ i, i < cutoff m → c i - lemma110Term F f hf hd m (cutoff m) b i ∈
      powerLattice (P (p * (m + i))) p (workingPrecision p n r cutoff))
    (hround : carried - (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : W) •
      (∑ i ∈ Finset.range (cutoff m), c i) ∈
        powerLattice L p (workingPrecision p n r cutoff)) :
    (p : F)⁻¹ • frob (complementNumeratorClass W F f hf hd m b) ∈
        powerLattice L p (n + 1 - m) ∧
      (p : F)⁻¹ • frob (complementNumeratorClass W F f hf hd m b) -
          ((p : F) ^ n / (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : F)) •
            carried ∈ powerLattice L p (n + 1 - m + r m) := by
  rw [frobenius_column_eq_dworkSeries F f hf hd frob hfrob hm hmn b]
  exact witt_dwork_column_precision_phi F f hf hd h0 hpd hnp hm hmn
    r cutoff b htail red hcoeff hround

include h0 hSmooth in
/-- The Frobenius column theorem with the sufficient pole-exponent cutoff. -/
theorem witt_frobenius_column_precision (frob : H → H)
    (hfrob : DworkComparison F f hf hd frob) {m : ℕ} (hnp : n + 1 < p)
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (r cutoff : ℕ → ℕ)
    (b : complementNumeratorSpace W n d m)
    (hgap : r m ≤ frobeniusGap p (n + 1) (m + cutoff m))
    (red : ∀ i, i < cutoff m → IntegralReduction P p (m + i) (n + 1))
    {c : ℕ → H} {carried : H}
    (hcoeff : ∀ i, i < cutoff m → c i - lemma110Term F f hf hd m (cutoff m) b i ∈
      powerLattice (P (p * (m + i))) p (workingPrecision p n r cutoff))
    (hround : carried - (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : W) •
      (∑ i ∈ Finset.range (cutoff m), c i) ∈
        powerLattice L p (workingPrecision p n r cutoff)) :
    (p : F)⁻¹ • frob (complementNumeratorClass W F f hf hd m b) ∈
        powerLattice L p (n + 1 - m) ∧
      (p : F)⁻¹ • frob (complementNumeratorClass W F f hf hd m b) -
          ((p : F) ^ n / (((p * (cutoff m + m - 1) - 1).factorial : ℕ) : F)) •
            carried ∈ powerLattice L p (n + 1 - m + r m) := by
  by_cases hpd : ¬p ∣ d
  · exact witt_frobenius_column_precision_phi F f hf hd h0 hpd frob hfrob hnp hm hmn
      r cutoff b (griffithsPhi_tail_of_gap F f hf hd h0 hpd hnp hm hgap) red hcoeff hround
  rw [frobenius_column_eq_dworkSeries F f hf hd frob hfrob hm hmn b]
  exact witt_dwork_column_precision F f hf hd h0 hnp hm hmn r cutoff b hgap red hcoeff hround

end Projective.DifferentialForms
