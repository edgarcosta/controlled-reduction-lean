import PoleReduction.Projective.GriffithsPrecision
import PoleReduction.DifferentialForms.CoarseNumeratorClearing
import PoleReduction.Projective.LinearHypersurfaceAllPoles
import PoleReduction.Projective.WittCharacteristicZero
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # Factorial precision in Griffiths coordinates

This file proves Lemma 1.7 for the repository's Griffiths coordinates.
The hypersurface is smooth over the Witt ring, with positive degree prime to the residue
characteristic. Monomial/Jacobian reduction retains every integer pole factor, and the degree-one
case uses hyperplane-complement vanishing. Removing the factorial's unit factor gives the bound
on `griffithsPhi` at every residue prime.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry
open scoped BigOperators

namespace Projective.DifferentialForms

open Hypersurface
universe u
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

private theorem thesis_boundedMonomials_isEmpty
    (n d m : ℕ) (hd : 2 ≤ d) (hm : n + 1 < m) :
    IsEmpty (Koszul.boundedMonomials (Fin (n + 2)) (d - 1)
      ((m : ℤ) * (d : ℤ) - (n + 2 : ℕ))) := by
  have hq : ((Fintype.card (Fin (n + 2)) * (d - 1 - 1) : ℕ) : ℤ) <
      (m : ℤ) * (d : ℤ) - (n + 2 : ℕ) := by
    have hd' : ((d - 1 - 1 : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
    have hm' : (n + 2 : ℤ) ≤ m := by exact_mod_cast hm
    have hd0 : (0 : ℤ) ≤ d := by omega
    simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hd']
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') hd0]
  rw [Koszul.boundedMonomials_eq_empty_of_gt (d - 1) _ hq]
  infer_instance

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k]
  [hchar : CharP k p] [hperfect : PerfectRing k p]
variable (F : Type u) [Field F] [Algebra (WittVector p k) F]
  [IsFractionRing (WittVector p k) F] {n d : ℕ}
local notation "W" => WittVector p k
variable (f : MvPolynomial (Fin (n + 2)) (WittVector p k))
  (hf : f.IsHomogeneous d) (hd : 0 < d)
variable (h0 : f ≠ 0)
  [hSmooth : Smooth (divisorToBase (WittVector p k) (n + 1) f hf)] (hpd : ¬p ∣ d)

include hchar hperfect
include h0 hSmooth hpd in
/-- Factorial clearing reaches the specified lattice at every residue prime. -/
theorem factorial_mem_griffiths_lattice (m : ℕ) (b : complementNumeratorSpace W n d m) :
    (((m - 1).factorial : ℕ) : W) • complementNumeratorClass W F f hf hd m b ∈
      wittGriffithsNumeratorLattice F f hf hd := by
  classical
  by_cases hd1 : d = 1
  · subst d
    let : CharZero F := wittFractionField_charZero (p := p) (k := k) F
    have hmap : MvPolynomial.map (algebraMap W F) f ≠ 0 := by
      intro h
      apply h0
      apply MvPolynomial.map_injective
        (algebraMap W F) (IsFractionRing.injective W F)
      simpa using h
    rw [LinearHypersurface.numeratorClass_eq_zero W F f hf hmap m b,
      smul_zero]
    exact (wittGriffithsNumeratorLattice F f hf hd).zero_mem
  · let L := wittGriffithsNumeratorLattice F f hf hd
    have hmono : ∀ (j : ℕ)
        (u : Koszul.wittJacobianMonomialIndex f
          ((j : ℤ) * (d : ℤ) - (n + 2 : ℕ))),
        wittGriffithsNumeratorClass F f hf hd j u ∈ L := by
      intro j u
      by_cases hj : j ≤ n + 1
      · exact wittGriffithsNumeratorClass_mem F f hf hd hj u
      · let : IsEmpty (Koszul.boundedMonomials (Fin (n + 2)) (d - 1)
            ((j : ℤ) * (d : ℤ) - (n + 2 : ℕ))) :=
          thesis_boundedMonomials_isEmpty n d j (by omega) (by omega)
        let I := Koszul.wittJacobianMonomialIndex f
          ((j : ℤ) * (d : ℤ) - (n + 2 : ℕ))
        let : Fintype I := Fintype.ofFinite I
        have hcard : Nat.card I = 0 := by
          dsimp only [I]
          rw [Koszul.wittJacobianMonomialIndex_card_of_smooth f hf h0 hpd]
          simp only [Nat.card_of_isEmpty]
        let : IsEmpty I := Fintype.card_eq_zero_iff.mp
          (by simpa only [Nat.card_eq_fintype_card] using hcard)
        exact isEmptyElim u
    induction m with
    | zero =>
        have hb : b = 0 :=
          complementNumeratorSpace_eq_zero_of_neg W 0
            (by simp only [Nat.cast_zero, zero_mul]; omega) b
        simp [hb]
    | succ m ih =>
        let q : ℤ := ((m + 1 : ℕ) : ℤ) * (d : ℤ) - (n + 2 : ℕ)
        let := Fintype.ofFinite (Koszul.wittJacobianMonomialIndex f q)
        obtain ⟨c, a, ha, hs⟩ :=
          Koszul.exists_witt_monomialJacobian_decomposition f hf q b
        let r : complementNumeratorSpace W n d (m + 1) :=
          ∑ u, c u • Koszul.wittJacobianMonomialLift f q u
        have hsum : r.val + ∑ i, a i * pderiv i f = b.val := by
          simpa [r] using hs
        have hr : complementNumeratorClass W F f hf hd (m + 1) r ∈ L := by
          dsimp only [r]
          rw [map_sum]
          apply L.sum_mem
          intro u hu
          rw [map_smul]
          apply L.smul_mem
          change wittGriffithsNumeratorClass F f hf hd (m + 1) u ∈ L
          exact hmono (m + 1) u
        cases m with
        | zero =>
            have ha0 : ∀ i, (a i).IsWeightedHomogeneous
                (1 : Fin (n + 2) → ℤ) (-(n + 1 : ℕ) : ℤ) := by
              intro i
              convert ha i using 1
              dsimp only [q]
              rw [Nat.cast_sub hd]
              push_cast
              ring
            have hz := complementNumeratorClass_jacobian_one_eq_zero
              W F f hf hd (b - r) a ha0 (by
                change (∑ i, a i * pderiv i f) = b.val - r.val
                exact eq_sub_of_add_eq' hsum)
            have heq : complementNumeratorClass W F f hf hd 1 b =
                complementNumeratorClass W F f hf hd 1 r := by
              exact sub_eq_zero.mp (by simpa only [map_sub] using hz)
            simpa only [Nat.succ_sub_one, Nat.factorial_zero, Nat.cast_one,
              one_smul, heq] using hr
        | succ k =>
            have ha1 : ∀ i, (a i).IsWeightedHomogeneous
                (1 : Fin (n + 2) → ℤ)
                (((k + 1 : ℕ) : ℤ) * (d : ℤ) - (n + 1 : ℕ)) := by
              intro i
              convert ha i using 1
              dsimp only [q]
              rw [Nat.cast_sub hd]
              push_cast
              ring
            have hred := complementNumeratorClass_remainder_reduction
              W F f hf hd (k + 1) b r a ha1 hsum
            have hy : (k.factorial : W) •
                complementNumeratorClass W F f hf hd (k + 1)
                  (complementNumeratorDivergence W (k + 1) a ha1) ∈ L := by
              simpa only [Nat.add_sub_cancel] using
                ih (complementNumeratorDivergence W (k + 1) a ha1)
            have hh := congrArg (fun z => (k.factorial : W) • z) hred
            have heq : ((k + 1).factorial : W) •
                complementNumeratorClass W F f hf hd (k + 1 + 1) b =
                ((k + 1).factorial : W) •
                  complementNumeratorClass W F f hf hd (k + 1 + 1) r +
                (k.factorial : W) •
                  complementNumeratorClass W F f hf hd (k + 1)
                    (complementNumeratorDivergence W (k + 1) a ha1) := by
              simpa only [smul_add, ← Nat.cast_smul_eq_nsmul W, ← mul_smul,
                Nat.factorial_succ, Nat.cast_mul, mul_comm] using hh
            simpa only [Nat.succ_sub_one, heq] using
              L.add_mem (L.smul_mem ((k + 1).factorial : W) hr) hy

/-- The precision function of Definition 1.6 satisfies the first bound of Lemma 1.7. -/
theorem griffithsPhi_le_factorial (m : ℕ) :
    griffithsPhi F f hf hd h0 hpd m ≤ padicValNat p (m - 1).factorial := by
  apply (griffithsPhi_le_iff F f hf hd h0 hpd m _).2
  apply (griffithsCoordinatesClear_iff_clears F f hf hd h0 hpd m _).2
  intro x hx
  rw [complementNumeratorPoleSubmodule_eq_range W F f hf hd m] at hx
  rcases hx with ⟨b, rfl⟩
  obtain ⟨u, hu⟩ :
      ∃ u : Wˣ, (((m - 1).factorial : ℕ) : W) =
        (p : W) ^ padicValNat p (m - 1).factorial * u :=
    witt_natCast_factorization (p := p) (K := k)
      (m - 1).factorial (Nat.factorial_ne_zero _)
  have h := (wittGriffithsNumeratorLattice F f hf hd).smul_mem
    (↑(u⁻¹) : W)
    (factorial_mem_griffiths_lattice F f hf hd h0 hpd m b)
  have he : (↑(u⁻¹) : W) * ((m - 1).factorial : W) =
      (p : W) ^ padicValNat p (m - 1).factorial := by
    rw [hu, mul_left_comm, Units.inv_mul, mul_one]
  simpa only [smul_smul, he] using h

set_option linter.unusedVariables false in
/-- Lemma 1.7, including the floor bound, without a dimension restriction on p. -/
theorem thesis_lemma_1_7 (m : ℕ) (hm : 0 < m) :
    griffithsPhi F f hf hd h0 hpd m ≤ padicValNat p (m - 1).factorial ∧
      padicValNat p (m - 1).factorial ≤ (m - 1) / (p - 1) := by
  refine ⟨griffithsPhi_le_factorial F f hf hd h0 hpd m, ?_⟩
  have hp : 0 < p - 1 :=
    Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  apply (Nat.le_div_iff_mul_le hp).2
  rw [Nat.mul_comm, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _

end Projective.DifferentialForms
