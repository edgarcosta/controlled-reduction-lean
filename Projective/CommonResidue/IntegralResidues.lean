import Projective.CommonResidue.ResidueComplex
import Projective.DenominatorRecordValuation
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Integral clearing of residue denominators

A ring in which integers prime to `p` are units contains `p^e/r` whenever
`v_p(r) ≤ e`. Decreasing denominator records supply this valuation bound.
-/

noncomputable section
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Projective.CommonResidue
open DecreasingDenominatorRecords FiniteOrderedCech
universe u v w
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K] [CharZero K]
  (p : ℕ) [Fact p.Prime]
  (hunit : ∀ k : ℕ, ¬ p ∣ k → IsUnit (k : R))

include hunit in
/-- Removing the prime-to-`p` unit gives an integral clearing scalar. -/
theorem scaled_inverse_natCast_integral (r e : ℕ) (hr : r ≠ 0)
    (he : padicValNat p r ≤ e) :
    ∃ a : R, algebraMap R K a = (p : K)^e * (r : K)⁻¹ := by
  obtain ⟨u, hu⟩ := hunit (r.divMaxPow p)
    (Nat.not_dvd_divMaxPow (Fact.out : p.Prime).one_lt hr)
  have hfactor : (r : R) = (p : R)^padicValNat p r * u := by
    rw [hu]
    simpa only [Nat.cast_mul, Nat.cast_pow] using
      congrArg (fun a : ℕ => (a : R)) (Nat.pow_padicValNat_mul_divMaxPow p r).symm
  let a : R := (p : R)^(e - padicValNat p r) * (↑(u⁻¹) : R)
  have ha : a * (r : R) = (p : R)^e := by
    rw [hfactor]
    calc
      _ = ((p : R)^(e - padicValNat p r) * (p : R)^padicValNat p r) *
          ((↑(u⁻¹) : R) * (u : R)) := by dsimp [a]; ring
      _ = (p : R)^e := by rw [Units.inv_mul, mul_one, ← pow_add, Nat.sub_add_cancel he]
  refine ⟨a, ?_⟩
  have haK := congrArg (algebraMap R K) ha
  simp only [map_mul, map_natCast, map_pow] at haK
  have hrK : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr hr
  apply mul_right_cancel₀ hrK
  rw [mul_assoc, inv_mul_cancel₀ hrK, mul_one]
  exact haK

include hunit in
/-- Records of residue-bearing length admit the common clearing exponent. -/
theorem scaled_inverse_record_integral {m current : ℕ} (r : Record R m current)
    (hc : r.originalScalar = 1) (N : ℕ) (hlen : r.path.weights.length ≤ N - 1) :
    ∃ a : R, algebraMap R K a =
      (p : K)^poleExponent p N m * (algebraMap R K r.denominator)⁻¹ := by
  rw [Record.map_denominator, hc, map_one, one_mul]
  exact scaled_inverse_natCast_integral p hunit r.path.weights.prod _
    (Nat.ne_of_gt r.path.product_pos)
    (r.path.padicValNat_product_le_poleExponent p N Fact.out hlen)

/-- The unit hypothesis holds for Witt vectors over a field of characteristic `p`. -/
theorem witt_natCast_isUnit {k : Type u} [Field k] [CharP k p]
    (r : ℕ) (hr : ¬ p ∣ r) : IsUnit (r : WittVector p k) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have he : (r : WittVector p k).coeff 0 = (r : k) :=
    map_natCast (WittVector.constantCoeff : WittVector p k →+* k) r
  rw [he, ne_eq, CharP.cast_eq_zero_iff k p]
  exact hr

namespace AdaptedCover
variable {ι : Type v} [LinearOrder ι] (C : AdaptedCover.{u, v, w} R K ι)

abbrev DivCochain (a q : ℕ) := CechTotal.Cochain (fun q σ => C.Div σ q) a q
abbrev DivTotal (a q : ℕ) := CechTotal.Total (fun q σ => C.Div σ q) a q
abbrev divDifferential :=
  CechTotal.differential R (fun q σ => C.Div σ q) C.restrictDiv C.dDiv

/-- Base change of divisor cochains. -/
def divCochainToK (a q : ℕ) : C.DivCochain a q →ₛₗ[algebraMap R K] C.DivKCochain a q where
  toFun x I := C.divToK I.val q (x I)
  map_add' _ _ := by ext I; exact map_add _ _ _
  map_smul' _ _ := by ext I; exact map_smulₛₗ _ _ _

/-- Base change of a finite divisor diagonal. -/
def divTotalToK (a q : ℕ) : C.DivTotal a q →ₛₗ[algebraMap R K] C.DivKTotal a q :=
  match q with
  | 0 => C.divCochainToK a 0
  | q + 1 =>
      { toFun := fun x => (C.divCochainToK a (q + 1) x.1, divTotalToK (a + 1) q x.2)
        map_add' := fun x y => Prod.ext (map_add _ _ _) (map_add _ _ _)
        map_smul' := fun c x => Prod.ext (map_smulₛₗ _ _ _) (map_smulₛₗ _ _ _) }

@[simp]
theorem divTotalToK_zero (a : ℕ) (x : C.DivTotal a 0) :
    C.divTotalToK a 0 x = C.divCochainToK a 0 x := rfl

@[simp]
theorem divTotalToK_succ (a q : ℕ) (x : C.DivTotal a (q + 1)) :
    C.divTotalToK a (q + 1) x =
      (C.divCochainToK a (q + 1) x.1, C.divTotalToK (a + 1) q x.2) := rfl

variable (hC : C.IsAdapted)
include hC in
/-- Integral divisor diagonals inject into their generic fibers. -/
theorem divTotalToK_injective (a q : ℕ) : Function.Injective (C.divTotalToK a q) := by
  induction q generalizing a with
  | zero =>
    intro x y h
    funext I
    exact hC.divToK_injective I.val 0 (congrFun h I)
  | succ q ih =>
    intro x y h
    apply Prod.ext
    · funext I
      exact hC.divToK_injective I.val (q + 1) (congrFun (congrArg Prod.fst h) I)
    · exact ih (a + 1) (congrArg Prod.snd h)

include hC in
/-- Base change commutes with the integral divisor total differential. -/
theorem divTotalToK_differential (a q : ℕ) (x : C.DivTotal a q) :
    C.divTotalToK a (q + 1) (C.divDifferential a q x) =
      C.divKDifferential a q (C.divTotalToK a q x) := by
  have hd (a q : ℕ) (x : C.DivCochain a q) :
      C.divCochainToK a (q + 1)
          (CechTotal.derivative R (fun q σ => C.Div σ q) C.dDiv a q x) =
        C.divKDerivative a q (C.divCochainToK a q x) := by
    funext I
    exact hC.divToK_d I.val q (x I)
  have hdelta (a q : ℕ) (x : C.DivCochain a q) :
      C.divCochainToK (a + 1) q
          (CechTotal.delta R (fun q σ => C.Div σ q) C.restrictDiv a q x) =
        C.divKDelta a q (C.divCochainToK a q x) := by
    funext I
    change C.divToK I.val q (∑ i : I.val.val, _) = ∑ i : I.val.val, _
    simp only [map_sum, map_smulₛₗ, hC.divToK_restrict]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    simp [FiniteOrderedCech.sign]
  have hhead (a q : ℕ) (x : C.DivCochain a q) :
      C.divTotalToK a q (CechTotal.head R (fun q σ => C.Div σ q) a q x) =
        C.divKHead a q (C.divCochainToK a q x) := by
    cases q <;> simp only [CechTotal.head_zero, CechTotal.head_succ,
      divKHead, divTotalToK_zero, divTotalToK_succ, map_zero]
  induction q generalizing a with
  | zero =>
    change
      (C.divCochainToK a 1
          ((-1 : R)^a • CechTotal.derivative R (fun q σ => C.Div σ q) C.dDiv a 0 x),
        C.divCochainToK (a + 1) 0
          (CechTotal.delta R (fun q σ => C.Div σ q) C.restrictDiv a 0 x)) = _
    simp only [map_smulₛₗ, map_pow, map_neg, map_one, hd, hdelta]
    rfl
  | succ q ih =>
    change
      (C.divCochainToK a (q + 2)
          ((-1 : R)^a • CechTotal.derivative R (fun q σ => C.Div σ q) C.dDiv a (q + 1) x.1),
        C.divTotalToK (a + 1) (q + 1)
          (CechTotal.head R (fun q σ => C.Div σ q) (a + 1) (q + 1)
              (CechTotal.delta R (fun q σ => C.Div σ q) C.restrictDiv a (q + 1) x.1) +
            C.divDifferential (a + 1) q x.2)) = _
    simp only [map_smulₛₗ, map_pow, map_neg, map_one, hd, map_add, hhead,
      hdelta, ih]
    rfl

include hunit in
/-- Incoming records clear a signed residue in one bidegree. -/
theorem ResidueWitness.integral {m a q N : ℕ} {rho : C.GenCochain a (q + 1)}
    (h : C.ResidueWitness 1 m a q rho) (hdegree : a + (q + 1) ≤ N) :
    ∃ z : C.DivCochain a q, C.divCochainToK a q z =
      (p : K)^poleExponent p N m • ((-1 : K)^a • C.residueCochain a q rho) := by
  have hex (I : Index ι a) : ∃ z : C.Div I.val q, C.divToK I.val q z =
      (p : K)^poleExponent p N m • C.residueCochain a q rho I := by
    let x := h.incoming I
    have hlen (j : x.Index) : (x.records j).path.weights.length ≤ N - 1 := by
      rw [x.length_eq j]
      omega
    choose r hr using fun j => scaled_inverse_record_integral (K := K) p hunit
      (x.records j) (x.originalScalar_eq j) N (hlen j)
    refine ⟨∑ j, r j • h.numerator I j, ?_⟩
    rw [residueCochain_apply, residueMap_eq C _ _ ⟨_, h.logarithmic I⟩, h.residue_eq I]
    simp only [map_sum, map_smulₛₗ, hr, Finset.smul_sum, mul_smul]
    rfl
  choose z hz using hex
  refine ⟨fun I => (-1 : R)^a • z I, ?_⟩
  funext I
  change C.divToK I.val q ((-1 : R)^a • z I) = _
  rw [map_smulₛₗ, map_pow, map_neg, map_one, hz I]
  exact smul_comm _ _ _

include hunit in
/-- All recorded residues have integral preimages with the same exponent. -/
theorem residueWitnesses_integral (N m a q : ℕ) (rho : C.GenTotal a (q + 1))
    (h : C.ResidueWitnesses 1 m a (q + 1) rho) (hdegree : a + (q + 1) ≤ N) :
    ∃ z : C.DivTotal a q, C.divTotalToK a q z =
      (p : K)^poleExponent p N m • C.signedResidue a q rho := by
  induction q generalizing a with
  | zero =>
    obtain ⟨⟨head⟩, _⟩ := h
    exact ResidueWitness.integral p hunit C head hdegree
  | succ q ih =>
    obtain ⟨⟨head⟩, tail⟩ := h
    obtain ⟨z, hz⟩ := ResidueWitness.integral p hunit C head hdegree
    obtain ⟨w, hw⟩ := ih (a + 1) rho.2 tail (by omega)
    refine ⟨(z, w), ?_⟩
    change (C.divCochainToK a (q + 1) z, C.divTotalToK (a + 1) q w) = _
    rw [hz, hw]
    rfl

include hunit hC in
/-- The scaled integral preimages of a logarithmic cocycle form an integral cocycle. -/
theorem integralResidue_cocycle (N m a q : ℕ) (rho : C.GenTotal a (q + 1))
    (hlog : C.TotalLogarithmic a (q + 1) rho)
    (h : C.ResidueWitnesses 1 m a (q + 1) rho) (hdegree : a + (q + 1) ≤ N)
    (hclosed : C.genDifferential a (q + 1) rho = 0) :
    ∃ z : C.DivTotal a q,
      C.divTotalToK a q z = (p : K)^poleExponent p N m • C.signedResidue a q rho ∧
      C.divDifferential a q z = 0 := by
  obtain ⟨z, hz⟩ := C.residueWitnesses_integral p hunit N m a q rho h hdegree
  refine ⟨z, hz, ?_⟩
  apply C.divTotalToK_injective hC a (q + 1)
  rw [C.divTotalToK_differential hC, hz, map_smul,
    C.signedResidue_cocycle hC a q rho hlog hclosed, smul_zero, map_zero]

end AdaptedCover
end Projective.CommonResidue
