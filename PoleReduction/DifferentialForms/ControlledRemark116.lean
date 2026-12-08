import PoleReduction.DifferentialForms.ControlledMissingCoordinates
import PoleReduction.DifferentialForms.ControlledExactCutoff

/-! # Controlled reduction on the restricted polynomial domain

The exponent `v` is the thesis exponent, including its zero coordinates on `T`.
The maps are chosen before `u` and the pole order. The identities are in the
existing numerator classes of the projective complement.
-/

set_option autoImplicit false
noncomputable section
universe u
open MvPolynomial
open scoped BigOperators
namespace Projective.DifferentialForms.Remark116
open Hypersurface
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

private theorem mul_monomial_cancel {R : Type u} [CommRing R] {n : Nat}
    (a : Exponent n) {b c : Polynomial R n}
    (h : b * monomial a 1 = c * monomial a 1) : b = c := by
  simpa using congrArg (fun f : Polynomial R n => divMonomial f a) h

theorem controlled_polynomial_reduction (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] {n d D : Nat} (f : Polynomial R n) (hf : f.IsHomogeneous d)
    (hd : 0 < d) {T : Finset (Vars n)} {v : Exponent n}
    (σ : ControlledSplitting f d T D) (q : SeedMap R n d D T v)
    (hq : ∀ g, (q g).val * monomial (controlledShift T) 1 = monomial v 1 * g.val)
    (hD : D + T.card = baseDegree n d + d) (u : Exponent n) (m : Nat)
    (hu : u.degree + d + baseDegree n d + (n + 2) = (m + 1) * d + T.card)
    (g : Numerators R n d T v) (b : complementNumeratorSpace R n d (m + 1))
    (hb : b.val * monomial (controlledShift T) 1 = monomial (u + v) 1 * g.val) :
    ∃ b' : complementNumeratorSpace R n d m,
      b'.val * monomial (controlledShift T) 1 =
        monomial u 1 * rawMatrix σ q (fun i => (u i : R)) g ∧
      m • complementNumeratorClass R S f hf hd (m + 1) b =
        complementNumeratorClass R S f hf hd m b' := by
  classical
  let w := q g
  let a (i : Fin (n + 2)) : Coordinates R (n + 1) :=
    if i ∈ T then monomial u 1 * σ.coeff i w else monomial u 1 * X i * σ.coeff i w
  have hmon : (monomial u (1 : R)).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      (u.degree : ℤ) := by
    rw [← Koszul.weight_one_int]
    exact isWeightedHomogeneous_monomial _ _ _ rfl
  have hdeg : (u.degree : ℤ) + (D : ℤ) - (d : ℤ) + 1 =
      (m : ℤ) * (d : ℤ) - (n + 1 : ℕ) := by
    have huZ : (u.degree : ℤ) + (d : ℤ) + (baseDegree n d : ℤ) + (n + 2 : ℕ) =
        (((m + 1) * d : ℕ) : ℤ) + T.card := by exact_mod_cast hu
    have hDZ : (D : ℤ) + T.card = (baseDegree n d : ℤ) + d := by exact_mod_cast hD
    push_cast at huZ hDZ ⊢
    nlinarith
  have ha (i : Fin (n + 2)) : (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((m : ℤ) * (d : ℤ) - (n + 1 : ℕ)) := by
    have hc := σ.coeff_homogeneous i w
    dsimp [a]
    split_ifs with hi
    · have h := hmon.mul hc
      have hdeg' : (u.degree : ℤ) + ((D : ℤ) - d + 1) =
          (m : ℤ) * d - (n + 1 : ℕ) := by linarith [hdeg]
      simpa only [ite_eq_left hi, hdeg', Nat.cast_add, Nat.cast_one] using h
    · have h := (hmon.mul (isWeightedHomogeneous_X R (1 : Fin (n + 2) → ℤ) i)).mul hc
      have hdeg' : ((u.degree : ℤ) + 1) + ((D : ℤ) - d + 0) =
          (m : ℤ) * d - (n + 1 : ℕ) := by linarith [hdeg]
      simpa only [ite_eq_right hi, Pi.one_apply, hdeg', Nat.cast_add, Nat.cast_one] using h
  have hsum : ∑ i, a i * pderiv i f = b.val := by
    calc
      _ = monomial u 1 * ∑ i, σ.coeff i w * controlledGenerator f T i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [a, controlledGenerator]
        split_ifs <;> ring
      _ = monomial u 1 * w.val := by rw [σ.equation]
      _ = b.val := by
        apply mul_monomial_cancel (controlledShift T)
        rw [mul_assoc]
        change monomial u 1 * ((q g).val * monomial (controlledShift T) 1) = _
        rw [hq g, ← mul_assoc, monomial_mul_monomial, mul_one]
        exact hb.symm
  refine ⟨complementNumeratorDivergence R m a ha, ?_,
    complementNumeratorClass_jacobian_reduction R S f hf hd m b a ha hsum⟩
  have hT : (monomial (controlledShift T) (1 : R)) = ∏ j ∈ T, X j :=
    monomial_controlledShift T
  change (∑ i, pderiv i (a i)) * monomial (controlledShift T) 1 = _
  rw [hT]
  simp only [rawMatrix, monomial_controlledShift]
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hmono : X i * pderiv i (monomial u (1 : R)) = (u i : R) • monomial u 1 := by
    simpa only [Nat.cast_smul_eq_nsmul] using
      (X_mul_pderiv_monomial (i := i) (m := u) (r := (1 : R)))
  dsimp [a]
  split_ifs with hi
  · rw [← Finset.mul_prod_erase T (fun j => (X j : MvPolynomial _ R)) hi,
      pderiv_mul]
    dsimp [w]
    simp only [add_mul, mul_add]
    have hmono' := congrArg (fun z => z * (σ.coeff i (q g)) *
      (∏ j ∈ T.erase i, X j)) hmono
    simp only [Algebra.smul_def, algebraMap_eq] at hmono' ⊢
    linear_combination hmono'
  · rw [pderiv_mul, pderiv_mul, pderiv_X_self]
    dsimp [w]
    simp only [mul_one, add_mul, mul_add]
    have hmono' := congrArg (fun z => z * (σ.coeff i (q g)) *
      (∏ j ∈ T, X j)) hmono
    simp only [Algebra.smul_def, algebraMap_eq, map_add, map_one] at hmono' ⊢
    linear_combination hmono'

/-- Polynomial-domain reading of Proposition 1.15, including all positive degrees. -/
theorem witt_controlled_polynomial_reduction (p : Nat) [Fact p.Prime]
    (k S : Type u) [Field k] [CharP k p] [PerfectRing k p]
    [CommRing S] [Algebra (WittVector p k) S] (n d : Nat) :
  MacaulayCutoff k → forall (f : Polynomial (WittVector p k) n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (T : Finset (Vars n)),
    IsControlledSmooth (map (WittVector.constantCoeff : RingHom (WittVector p k) k) f) T →
    forall v : Exponent n, v.degree = d →
    exists (A : Module.End (WittVector p k) (Numerators (WittVector p k) n d T v))
      (B : Vars n → Module.End (WittVector p k) (Numerators (WittVector p k) n d T v)),
    forall u : Exponent n,
      (forall i, Membership.mem (missing T v) i → u i = 0) →
    forall m : Nat,
      u.degree + d + baseDegree n d + (n + 2) = (m + 1) * d + T.card →
    forall (g : Numerators (WittVector p k) n d T v)
      (b : complementNumeratorSpace (WittVector p k) n d (m + 1)),
      b.val * monomial (controlledShift T) 1 = monomial (u + v) 1 * g.val →
    exists b' : complementNumeratorSpace (WittVector p k) n d m,
      b'.val * monomial (controlledShift T) 1 =
        monomial u 1 * (A g + Finset.univ.sum
          (fun i => HSMul.hSMul (u i : WittVector p k) (B i g))).val /\
      HSMul.hSMul m (complementNumeratorClass (WittVector p k) S f hf hd (m + 1) b) =
        complementNumeratorClass (WittVector p k) S f hf hd m b' := by
  classical
  intro hmac f hf hd T hT v hv
  by_cases hz : d = 1 ∧ 1 < T.card
  · obtain ⟨rfl, hcard⟩ := hz
    refine ⟨0, fun _ => 0, ?_⟩
    intro u _hu m _hm g b hb
    have hg := linear_degree_domain_zero (WittVector p k) n T v hv hcard g
    subst g
    have hb0 : b = 0 := by
      apply Subtype.ext
      apply mul_monomial_cancel (controlledShift T)
      simpa using hb
    subst b
    exact ⟨0, by simp, by simp⟩
  · let D := baseDegree n d + d - T.card
    have hD : D + T.card = baseDegree n d + d := by
      by_cases hd2 : 2 ≤ d
      · exact exact_degree_balance n d hd2 T
      · have hd1 : d = 1 := by omega
        simpa [D, hd1, baseDegree] using Nat.sub_add_cancel (show T.card ≤ 1 by omega)
    have hs : Nonempty (ControlledSplitting f d T D) := by
      by_cases hd2 : 2 ≤ d
      · exact witt_exact_controlledSplitting p k n d hmac f hf hd2 T hT
      · have hd1 : d = 1 := by omega
        simpa [D, hd1, baseDegree] using
          witt_controlledSplitting_linear_nonempty hmac f (hd1 ▸ hf) T hT
    obtain ⟨s⟩ := hs
    obtain ⟨q, hq⟩ := polynomial_seed (WittVector p k) n d D T v hv hD
    obtain ⟨A, B, _hB, hmap⟩ := affine_domain_maps (WittVector p k) n d D f T v hv hD s q
    refine ⟨A, B, ?_⟩
    intro u hu m hm g b hb
    obtain ⟨b', hval, hclass⟩ := controlled_polynomial_reduction (WittVector p k) S
      f hf hd s q (fun g => (hq g).2) hD u m hm g b hb
    refine ⟨b', ?_, hclass⟩
    rw [hval, hmap (fun i => (u i : WittVector p k)) (by
      intro i hi
      simp [hu i hi]) g]

/-- Remark 1.16 on the polynomial domain, with every missing coordinate of `u` zero. -/
theorem witt_remark116 (p : Nat) [Fact p.Prime]
    (k S : Type u) [Field k] [CharP k p] [PerfectRing k p]
    [CommRing S] [Algebra (WittVector p k) S] (n d : Nat) :
  MacaulayCutoff k -> forall (f : Polynomial (WittVector p k) n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (T : Finset (Vars n)),
    IsControlledSmooth (map (WittVector.constantCoeff : RingHom (WittVector p k) k) f) T ->
    forall v : Exponent n, v.degree = d -> d < T.card ->
    exists (A : Module.End (WittVector p k) (Numerators (WittVector p k) n d T v))
      (B : Vars n -> Module.End (WittVector p k) (Numerators (WittVector p k) n d T v)),
    forall u : Exponent n,
      (forall i, Membership.mem (missing T v) i -> u i = 0) ->
    forall m : Nat,
      u.degree + d + baseDegree n d + (n + 2) = (m + 1) * d + T.card ->
    forall (g : Numerators (WittVector p k) n d T v)
      (b : complementNumeratorSpace (WittVector p k) n d (m + 1)),
      b.val * monomial (controlledShift T) 1 = monomial (u + v) 1 * g.val ->
    exists b' : complementNumeratorSpace (WittVector p k) n d m,
      b'.val * monomial (controlledShift T) 1 =
        monomial u 1 * (A g + Finset.univ.sum
          (fun i => HSMul.hSMul (u i : WittVector p k) (B i g))).val /\
      HSMul.hSMul m (complementNumeratorClass (WittVector p k) S f hf hd (m + 1) b) =
        complementNumeratorClass (WittVector p k) S f hf hd m b' := by
  intro hmac f hf hd T hT v hv _hcard
  exact witt_controlled_polynomial_reduction p k S n d hmac f hf hd T hT v hv

end Projective.DifferentialForms.Remark116
