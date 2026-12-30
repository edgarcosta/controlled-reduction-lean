import PoleReduction.Projective.DworkFrobeniusSeries
import PoleReduction.Projective.FrobeniusSummaryWitt
import PoleReduction.DifferentialForms.ControlledProjectiveReduction

/-!
# Frobenius precision and polynomial recovery in thesis Chapter 1

Controlled reduction paths give factorial-scaled Dwork sums. The supplied Dwork
comparison, tail bounds, and rounding bounds turn these into column approximations.
Coefficient congruences at sufficient precision, size bounds, and duality then
certify integer polynomial recovery.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open MvPolynomial AlgebraicGeometry
open scoped BigOperators

namespace Projective.DifferentialForms
open Hypersurface FrobeniusColumn FrobeniusPrecision FrobeniusSummary
universe u
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower
variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [hchar : CharP k p]
    [hperfect : PerfectRing k p]
variable (F : Type u) [Field F] [Algebra (WittVector p k) F]
  [hFrac : IsFractionRing (WittVector p k) F] {n d : ℕ}
local notation "W" => WittVector p k
variable (f : MvPolynomial (Fin (n + 2)) (WittVector p k)) (hf : f.IsHomogeneous d) (hd : 0 < d)
local notation "H" => HomologicalComplex.homology (C := ModuleCat F)
  (complementGlobalDeRhamComplex F (MvPolynomial.map (algebraMap W F) f)
    (hf.map (algebraMap W F)) hd) (n + 1)
local notation "P" => complementNumeratorPoleSubmodule W F f hf hd
local notation "L" => wittGriffithsNumeratorLattice F f hf hd

/-- Exact controlled paths give the factorial-scaled carried class of Step V. -/
theorem controlled_dwork_carried (hnp : n + 1 < p) (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N)
    (b : complementNumeratorSpace W n d m)
    (path : (i : Fin N) → (j : ℕ) → complementNumeratorSpace W n d j)
    (htop : ∀ i : Fin N, complementNumeratorClass W F f hf hd (p * (m + i.val))
      (path i (p * (m + i.val))) = lemma110Term F f hf hd m N b i.val)
    (hstep : ∀ (i : Fin N) (j : ℕ), n + 1 ≤ j → j < p * (m + i.val) →
      j • complementNumeratorClass W F f hf hd (j + 1) (path i (j + 1)) =
        complementNumeratorClass W F f hf hd j (path i j)) :
    (∑ i : Fin N,
      ((((p * (m + N - 1) - 1).factorial / (p * (m + i.val) - 1).factorial) *
        n.factorial : ℕ) : W) •
      complementNumeratorClass W F f hf hd (n + 1) (path i (n + 1))) =
      (((p * (m + N - 1) - 1).factorial : ℕ) : W) •
        ∑ i ∈ Finset.range N, lemma110Term F f hf hd m N b i := by
  rw [← Fin.sum_univ_eq_sum_range, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hmi : 1 ≤ m + i.val := by
    omega
  have hpe : n + 1 ≤ p * (m + i.val) :=
    le_trans hnp.le (Nat.le_mul_of_pos_right p hmi)
  have ht :
      n.factorial •
          complementNumeratorClass W F f hf hd (n + 1) (path i (n + 1)) =
        (p * (m + i.val) - 1).factorial •
          lemma110Term F f hf hd m N b i.val := by
    simpa only [Nat.add_sub_cancel, htop i] using
      (complementNumeratorClass_factorial_telescope W F f hf hd
        (l := n + 1) (e := p * (m + i.val))
        (by omega) hpe (path i) (hstep i))
  have hi : i.val < N := i.isLt
  have hindex : m + i.val ≤ m + N - 1 := by
    omega
  have hmul : p * (m + i.val) ≤ p * (m + N - 1) :=
    Nat.mul_le_mul_left p hindex
  have hdiv :
      (p * (m + i.val) - 1).factorial ∣
        (p * (m + N - 1) - 1).factorial :=
    Nat.factorial_dvd_factorial (by omega)
  have hcancel :
      ((p * (m + N - 1) - 1).factorial /
          (p * (m + i.val) - 1).factorial) *
          (p * (m + i.val) - 1).factorial =
        (p * (m + N - 1) - 1).factorial := by
    rw [Nat.mul_comm, Nat.mul_div_cancel' hdiv]
  simp only [Nat.cast_smul_eq_nsmul]
  rw [mul_smul, ht, ← mul_smul, hcancel]

variable (h0 : f ≠ 0) [hSmooth : Smooth (divisorToBase (WittVector p k) (n + 1) f hf)]
include h0 hSmooth hFrac hchar hperfect

/-- The normalized Frobenius column at the cutoff of thesis equation (1.8). -/
theorem thesis_frobenius_column_phi (hpd : ¬p ∣ d) (frob : H → H)
    (hfrob : DworkComparison F f hf hd frob) {m : ℕ} (hnp : n + 1 < p)
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (r cutoff : ℕ → ℕ)
    (b : complementNumeratorSpace W n d m)
    (htail : ∀ i, cutoff m ≤ i →
      r m + griffithsPhi F f hf hd h0 hpd (p * (m + i)) ≤ m - 1 + i)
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
  refine witt_frobenius_column_precision_phi F f hf hd h0 hpd frob hfrob hnp hm hmn
    r cutoff b htail ?_ hcoeff hround
  intro i hi
  exact wittIntegralReduction F f hf hd h0 hnp (m + i) (by omega)

theorem thesis_frobenius_column (frob : H → H)
    (hfrob : DworkComparison F f hf hd frob) {m : ℕ} (hnp : n + 1 < p)
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (r cutoff : ℕ → ℕ)
    (b : complementNumeratorSpace W n d m)
    (hgap : r m ≤ frobeniusGap p (n + 1) (m + cutoff m))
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
  refine witt_frobenius_column_precision F f hf hd h0 frob hfrob hnp hm hmn
    r cutoff b hgap ?_ hcoeff hround
  intro i hi
  exact wittIntegralReduction F f hf hd h0 hnp (m + i) (by omega)

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  (frob :
    (HomologicalComplex.homology (C := ModuleCat F)
      (complementGlobalDeRhamComplex F (MvPolynomial.map (algebraMap (WittVector p k) F) f)
        (hf.map (algebraMap (WittVector p k) F)) hd) (n + 1)) →
    (HomologicalComplex.homology (C := ModuleCat F)
      (complementGlobalDeRhamComplex F (MvPolynomial.map (algebraMap (WittVector p k) F) f)
        (hf.map (algebraMap (WittVector p k) F)) hd) (n + 1)))
    (hfrob : DworkComparison F f hf hd frob) (hnp : n + 1 < p)
  (m : ι → ℕ) (r cutoff : ℕ → ℕ)
  (hm : ∀ j, 1 ≤ m j) (hmn : ∀ j, m j ≤ n + 1)
  (num : (j : ι) → complementNumeratorSpace (WittVector p k) n d (m j))
  (hgap : ∀ j, r (m j) ≤ frobeniusGap p (n + 1) (m j + cutoff (m j)))
  (approx : ι → ℕ →
    (HomologicalComplex.homology (C := ModuleCat F)
      (complementGlobalDeRhamComplex F (MvPolynomial.map (algebraMap (WittVector p k) F) f)
        (hf.map (algebraMap (WittVector p k) F)) hd) (n + 1)))
  (carried : ι →
    (HomologicalComplex.homology (C := ModuleCat F)
      (complementGlobalDeRhamComplex F (MvPolynomial.map (algebraMap (WittVector p k) F) f)
        (hf.map (algebraMap (WittVector p k) F)) hd) (n + 1)))
  (hcoeff : ∀ j i, i < cutoff (m j) →
    approx j i - lemma110Term F f hf hd (m j) (cutoff (m j)) (num j) i ∈
      powerLattice ((complementNumeratorPoleSubmodule (WittVector p k) F f hf hd) (p * (m j + i))) p
        (workingPrecision p n r cutoff))
  (hround : ∀ j,
    carried j - (((p * (cutoff (m j) + m j - 1) - 1).factorial : ℕ) : (WittVector p k)) •
    (∑ i ∈ Finset.range (cutoff (m j)), approx j i) ∈
      powerLattice (wittGriffithsNumeratorLattice F f hf hd) p (workingPrecision p n r cutoff))

def thesisColumnApproximation : ColumnApproximation L p n m r where
  column j := (p : F)⁻¹ • frob (complementNumeratorClass W F f hf hd (m j) (num j))
  computed j := ((p : F) ^ n /
    (((p * (cutoff (m j) + m j - 1) - 1).factorial : ℕ) : F)) • carried j
  pole_pos := hm
  pole_le := hmn
  precision j := thesis_frobenius_column F f hf hd h0 frob hfrob hnp (hm j) (hmn j)
    r cutoff (num j) (hgap j) (hcoeff j) (hround j)

local notation "data" => thesisColumnApproximation F f hf hd h0 frob hfrob hnp
  m r cutoff hm hmn num hgap approx carried hcoeff hround

theorem thesis_frobenius_polynomial (b : Module.Basis ι W L)
    (hb : ∀ j, (b j).val = complementNumeratorClass W F f hf hd (m j) (num j))
    (σ : W →+* W) (a e kdeg h : ℕ) (s : ℕ → ℕ)
    (he : ∀ j, e ≤ n + 1 - m j + r (m j))
    (hbudget : ∀ i, i ≤ h →
      ∀ t ∈ (Finset.univ : Finset ι).powersetCard i, ∀ j : t,
        s i ≤ (∑ l : ↥t, (n + 1 - m l.1)) +
          if a ≤ 1 then r (m j.1) else min (r (m j.1)) e)
    {Q Qcomputed : Polynomial ℤ} (bound D E : ℕ → ℤ)
    (hQmap : Q.map (Int.castRingHom W) =
      (frobeniusProduct σ ((data).matrix b) a).charpolyRev)
    (hcover : kdeg ≤ 2 * h + 1) (hQdeg : Q.natDegree ≤ kdeg)
    (hComputedDeg : Qcomputed.natDegree ≤ kdeg)
    (hD : ∀ i, i ≤ kdeg → D i ≠ 0)
    (hQdual : ∀ i, i ≤ kdeg → D i * Q.coeff (kdeg - i) = E i * Q.coeff i)
    (hComputedDual : ∀ i, i ≤ kdeg →
      D i * Qcomputed.coeff (kdeg - i) = E i * Qcomputed.coeff i)
    (hQbound : ∀ i, i ≤ h → |Q.coeff i| ≤ bound i)
    (hComputedBound : ∀ i, i ≤ h → |Qcomputed.coeff i| ≤ bound i)
    (hmodulus : ∀ i, i ≤ h → 2 * bound i < (p : ℤ) ^ s i)
    (hcomputed : ∀ i, i ≤ h → (p : W) ^ s i ∣ (Qcomputed.coeff i : W) -
      (frobeniusProduct σ ((data).computedMatrix b) a).charpolyRev.coeff i) :
    (∀ j, (data).column j = (p : F)⁻¹ • frob (b j).val) ∧
      PrecisionSummary p n m r σ ((data).matrix b) ((data).computedMatrix b) ∧ Q = Qcomputed := by
  constructor
  · intro j
    change
      (p : F)⁻¹ • frob
          (complementNumeratorClass W F f hf hd (m j) (num j)) =
        (p : F)⁻¹ • frob (b j).val
    rw [hb j]
  · exact witt_end_to_end_precision data b σ a e kdeg h s
      he hbudget bound D E hQmap hcover hQdeg hComputedDeg hD
      hQdual hComputedDual hQbound hComputedBound hmodulus hcomputed

section PhiCutoff

variable (hpd : ¬p ∣ d)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  (frob :
    (HomologicalComplex.homology (C := ModuleCat F)
      (complementGlobalDeRhamComplex F (MvPolynomial.map (algebraMap (WittVector p k) F) f)
        (hf.map (algebraMap (WittVector p k) F)) hd) (n + 1)) →
    (HomologicalComplex.homology (C := ModuleCat F)
      (complementGlobalDeRhamComplex F (MvPolynomial.map (algebraMap (WittVector p k) F) f)
        (hf.map (algebraMap (WittVector p k) F)) hd) (n + 1)))
    (hfrob : DworkComparison F f hf hd frob) (hnp : n + 1 < p)
  (m : ι → ℕ) (r cutoff : ℕ → ℕ)
  (hm : ∀ j, 1 ≤ m j) (hmn : ∀ j, m j ≤ n + 1)
  (num : (j : ι) → complementNumeratorSpace (WittVector p k) n d (m j))
  (htail : ∀ j i, cutoff (m j) ≤ i →
    r (m j) + griffithsPhi F f hf hd h0 hpd (p * (m j + i)) ≤ m j - 1 + i)
  (approx : ι → ℕ →
    (HomologicalComplex.homology (C := ModuleCat F)
      (complementGlobalDeRhamComplex F (MvPolynomial.map (algebraMap (WittVector p k) F) f)
        (hf.map (algebraMap (WittVector p k) F)) hd) (n + 1)))
  (carried : ι →
    (HomologicalComplex.homology (C := ModuleCat F)
      (complementGlobalDeRhamComplex F (MvPolynomial.map (algebraMap (WittVector p k) F) f)
        (hf.map (algebraMap (WittVector p k) F)) hd) (n + 1)))
  (hcoeff : ∀ j i, i < cutoff (m j) →
    approx j i - lemma110Term F f hf hd (m j) (cutoff (m j)) (num j) i ∈
      powerLattice ((complementNumeratorPoleSubmodule (WittVector p k) F f hf hd) (p * (m j + i))) p
        (workingPrecision p n r cutoff))
  (hround : ∀ j,
    carried j - (((p * (cutoff (m j) + m j - 1) - 1).factorial : ℕ) : (WittVector p k)) •
    (∑ i ∈ Finset.range (cutoff (m j)), approx j i) ∈
      powerLattice (wittGriffithsNumeratorLattice F f hf hd) p (workingPrecision p n r cutoff))

/-- Column data with the exact precision cutoff from equation (1.8). -/
def thesisColumnApproximationPhi : ColumnApproximation L p n m r where
  column j := (p : F)⁻¹ • frob (complementNumeratorClass W F f hf hd (m j) (num j))
  computed j := ((p : F) ^ n /
    (((p * (cutoff (m j) + m j - 1) - 1).factorial : ℕ) : F)) • carried j
  pole_pos := hm
  pole_le := hmn
  precision j := thesis_frobenius_column_phi F f hf hd h0 hpd frob hfrob hnp (hm j) (hmn j)
    r cutoff (num j) (htail j) (hcoeff j) (hround j)

local notation "phiData" => thesisColumnApproximationPhi F f hf hd h0 hpd frob hfrob hnp
  m r cutoff hm hmn num htail approx carried hcoeff hround

/-- Polynomial recovery from columns satisfying the thesis's exact cutoff. -/
theorem thesis_frobenius_polynomial_phi (b : Module.Basis ι W L)
    (hb : ∀ j, (b j).val = complementNumeratorClass W F f hf hd (m j) (num j))
    (σ : W →+* W) (a e kdeg h : ℕ) (s : ℕ → ℕ)
    (he : ∀ j, e ≤ n + 1 - m j + r (m j))
    (hbudget : ∀ i, i ≤ h →
      ∀ t ∈ (Finset.univ : Finset ι).powersetCard i, ∀ j : t,
        s i ≤ (∑ l : ↥t, (n + 1 - m l.1)) +
          if a ≤ 1 then r (m j.1) else min (r (m j.1)) e)
    {Q Qcomputed : Polynomial ℤ} (bound D E : ℕ → ℤ)
    (hQmap : Q.map (Int.castRingHom W) =
      (frobeniusProduct σ ((phiData).matrix b) a).charpolyRev)
    (hcover : kdeg ≤ 2 * h + 1) (hQdeg : Q.natDegree ≤ kdeg)
    (hComputedDeg : Qcomputed.natDegree ≤ kdeg)
    (hD : ∀ i, i ≤ kdeg → D i ≠ 0)
    (hQdual : ∀ i, i ≤ kdeg → D i * Q.coeff (kdeg - i) = E i * Q.coeff i)
    (hComputedDual : ∀ i, i ≤ kdeg →
      D i * Qcomputed.coeff (kdeg - i) = E i * Qcomputed.coeff i)
    (hQbound : ∀ i, i ≤ h → |Q.coeff i| ≤ bound i)
    (hComputedBound : ∀ i, i ≤ h → |Qcomputed.coeff i| ≤ bound i)
    (hmodulus : ∀ i, i ≤ h → 2 * bound i < (p : ℤ) ^ s i)
    (hcomputed : ∀ i, i ≤ h → (p : W) ^ s i ∣ (Qcomputed.coeff i : W) -
      (frobeniusProduct σ ((phiData).computedMatrix b) a).charpolyRev.coeff i) :
    (∀ j, (phiData).column j = (p : F)⁻¹ • frob (b j).val) ∧
      PrecisionSummary p n m r σ ((phiData).matrix b) ((phiData).computedMatrix b) ∧ Q =
        Qcomputed := by
  constructor
  · intro j
    change
      (p : F)⁻¹ • frob
          (complementNumeratorClass W F f hf hd (m j) (num j)) =
        (p : F)⁻¹ • frob (b j).val
    rw [hb j]
  · exact witt_end_to_end_precision phiData b σ a e kdeg h s
      he hbudget bound D E hQmap hcover hQdeg hComputedDeg hD
      hQdual hComputedDual hQbound hComputedBound hmodulus hcomputed


end PhiCutoff

end Projective.DifferentialForms
