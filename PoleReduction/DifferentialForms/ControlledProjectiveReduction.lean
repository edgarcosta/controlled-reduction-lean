import PoleReduction.DifferentialForms.CoarseNumeratorClearing

/-!
# Controlled reduction on the projective complement

This is Costa's Proposition 1.15 (thesis, 2015, Section 1.4) for the actual
numerator classes `complementNumeratorClass`. The projective dimension is `n + 1`,
so there are `n + 2` coordinates and the thesis space `P_{dn-n}` is the homogeneous
piece of degree `(n + 1) * (d - 1)`. A subset `T` of the coordinates plays the role
of the thesis's `S`; the letter `S` is the coefficient extension here.

For `v = v' + 1_T` with `|v| = d`, the pole-`(m + 1)` numerator `x^(u+v) g / x_T`
equals `x^(u + v') g`, so no division is needed on the input side. In the
declarations below the argument `v` is this `v'`. The output
numerator `x^u R_{u,v}(g) / x_T` is described by the product
`b' * x_T = x^u * R_{u,v}(g)`. The map `R_{u,v}` is `controlledMatrix` with the
scalars `c i = u i`; it is affine in `c`, which is the thesis's statement that
`R_{(x_0,...,x_n),v}` is a matrix whose entries have degree at most one.

The ideal `J_T` and `T`-smoothness are Definition 1.12. Macaulay's theorem
(thesis Theorem 1.4) enters only through `MacaulayCutoff`, an explicit hypothesis.
For `T` equal to all coordinates (Remark 1.17) the needed splitting comes from
smoothness and `p` not dividing `d`, with no Macaulay hypothesis.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial AlgebraicGeometry
open scoped BigOperators

namespace Projective.DifferentialForms

open Hypersurface
universe u

attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

/-! ## Definitions (fixed; do not change) -/

section Definitions

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The exponent of `x_T`, the product of the coordinates indexed by `T`. -/
def controlledShift (T : Finset (Fin (n + 2))) : Fin (n + 2) →₀ ℕ :=
  ∑ i ∈ T, Finsupp.single i 1

/-- The generators of Costa's ideal `J_T` (Definition 1.12): `df/dx_i` for `i` in `T`
and `x_i df/dx_i` for `i` not in `T`. -/
def controlledGenerator (f : MvPolynomial (Fin (n + 2)) R) (T : Finset (Fin (n + 2)))
    (i : Fin (n + 2)) : MvPolynomial (Fin (n + 2)) R :=
  if i ∈ T then pderiv i f else X i * pderiv i f

/-- Definition 1.12 over a field: `f` is `T`-smooth when `J_T` contains a power of
every coordinate, so that `J_T` cuts out the empty projective scheme. -/
def IsControlledSmooth {K : Type*} [Field K] (f : MvPolynomial (Fin (n + 2)) K)
    (T : Finset (Fin (n + 2))) : Prop :=
  ∀ i, ∃ t : ℕ, X i ^ t ∈ Ideal.span (Set.range (controlledGenerator f T))

/-- A fixed `R`-linear choice of `J_T` coefficients for every homogeneous
polynomial of degree `D`. The coefficient of `df/dx_i` (for `i` in `T`) has degree
`D - d + 1`, and that of `x_i df/dx_i` (for `i` not in `T`) has degree `D - d`. -/
structure ControlledSplitting (f : MvPolynomial (Fin (n + 2)) R) (d : ℕ)
    (T : Finset (Fin (n + 2))) (D : ℕ) where
  /-- The coefficient of the `i`-th generator of `J_T`. -/
  coeff : Fin (n + 2) →
    Koszul.coefficientSpace R (Fin (n + 2)) (D : ℤ) →ₗ[R] MvPolynomial (Fin (n + 2)) R
  /-- The coefficients are homogeneous of the complementary degree. -/
  coeff_homogeneous : ∀ i w, (coeff i w).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
    ((D : ℤ) - (d : ℤ) + if i ∈ T then 1 else 0)
  /-- The coefficients reproduce the input. -/
  equation : ∀ w, ∑ i, coeff i w * controlledGenerator f T i = w.val

/-- Multiplication by the monomial `x^v` between homogeneous pieces. -/
def monomialShift (v : Fin (n + 2) →₀ ℕ) {D₀ D : ℕ} (hD : D₀ + v.degree = D) :
    Koszul.coefficientSpace R (Fin (n + 2)) (D₀ : ℤ) →ₗ[R]
      Koszul.coefficientSpace R (Fin (n + 2)) (D : ℤ) where
  toFun g := ⟨monomial v 1 * g.val, by
    have hm : (monomial v (1 : R)).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
        (v.degree : ℤ) := by
      rw [← Koszul.weight_one_int]
      exact isWeightedHomogeneous_monomial _ _ _ rfl
    have h := hm.mul g.property
    rw [← hD, Koszul.coefficientSpace, mem_weightedHomogeneousSubmodule, Nat.cast_add,
      add_comm (D₀ : ℤ)]
    exact h⟩
  map_add' g h := Subtype.ext (mul_add _ _ _)
  map_smul' r g := Subtype.ext (by
    change monomial v 1 * (r • g.val) = r • (monomial v 1 * g.val)
    exact mul_smul_comm r _ _)

/-- Costa's map `R_{u,v}` of Proposition 1.15, with `v = v' + 1_T` and the entries
of `u` replaced by scalars `c i`. With `g_i` the `J_T` coefficients of `x^(v') g`,
it is `sum_{i in T} (c_i g_i + x_i dg_i/dx_i) x_T / x_i +
sum_{i not in T} ((c_i + 1) g_i + x_i dg_i/dx_i) x_T`. -/
def controlledMatrix {f : MvPolynomial (Fin (n + 2)) R} {d : ℕ}
    {T : Finset (Fin (n + 2))} {D : ℕ} (σ : ControlledSplitting f d T D)
    (v : Fin (n + 2) →₀ ℕ) (hD : (n + 1) * (d - 1) + v.degree = D)
    (c : Fin (n + 2) → R) :
    Koszul.coefficientSpace R (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ) →ₗ[R]
      MvPolynomial (Fin (n + 2)) R :=
  ∑ i, (LinearMap.mulRight R (if i ∈ T then ∏ j ∈ T.erase i, X j else ∏ j ∈ T, X j) ∘ₗ
      ((if i ∈ T then c i else c i + 1) • LinearMap.id +
        LinearMap.mulLeft R (X i) ∘ₗ (pderiv i).toLinearMap)) ∘ₗ
    σ.coeff i ∘ₗ monomialShift v hD

end Definitions

/-! ## Proposition 1.15 over an arbitrary coefficient ring -/

section General

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] {n d : ℕ}

/-- `R_{u,v}` maps the thesis space `P_{dn-n}` to itself when `|v| + |T| = d`. -/
theorem controlledMatrix_homogeneous {f : MvPolynomial (Fin (n + 2)) R}
    {T : Finset (Fin (n + 2))} {D : ℕ} (σ : ControlledSplitting f d T D)
    (v : Fin (n + 2) →₀ ℕ) (hv : v.degree + T.card = d)
    (hD : (n + 1) * (d - 1) + v.degree = D) (c : Fin (n + 2) → R)
    (g : Koszul.coefficientSpace R (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ)) :
    (controlledMatrix σ v hD c g).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      (((n + 1) * (d - 1) : ℕ) : ℤ) := by
  classical
  have hprod (U : Finset (Fin (n + 2))) :
      (∏ j ∈ U, (X j : MvPolynomial (Fin (n + 2)) R)).IsWeightedHomogeneous
        (1 : Fin (n + 2) → ℤ) (U.card : ℤ) := by
    simpa using IsWeightedHomogeneous.prod U (fun j => (X j : MvPolynomial _ R))
      (fun _ => (1 : ℤ)) (fun j _ => isWeightedHomogeneous_X R (1 : Fin (n + 2) → ℤ) j)
  simp only [controlledMatrix, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulRight_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe]
  apply Submodule.sum_mem (weightedHomogeneousSubmodule R (1 : Fin (n + 2) → ℤ) _)
  intro i _
  have hc := σ.coeff_homogeneous i (monomialShift v hD g)
  have hx := (isWeightedHomogeneous_X R (1 : Fin (n + 2) → ℤ) i).mul
    (pderiv_weighted_homogeneous R hc i)
  have hx' : (X i * pderiv i (σ.coeff i (monomialShift v hD g))).IsWeightedHomogeneous
      (1 : Fin (n + 2) → ℤ) ((D : ℤ) - d + if i ∈ T then 1 else 0) := by
    convert hx using 1
    simp only [Pi.one_apply]
    ring
  have hadd := ((weightedHomogeneousSubmodule R (1 : Fin (n + 2) → ℤ) _).smul_mem
    (if i ∈ T then c i else c i + 1) hc).add hx'
  have hDz : ((n + 1) * (d - 1) : ℕ) + (v.degree : ℤ) = (D : ℤ) := by
    exact_mod_cast hD
  have hvz : (v.degree : ℤ) + (T.card : ℤ) = (d : ℤ) := by exact_mod_cast hv
  split_ifs with hi
  · have h := hadd.mul (hprod (T.erase i))
    have hcard : (T.erase i).card + 1 = T.card := Finset.card_erase_add_one hi
    have hcz : ((T.erase i).card : ℤ) + 1 = (T.card : ℤ) := by exact_mod_cast hcard
    have hdeg : (D : ℤ) - d + 1 + ((T.erase i).card : ℤ) =
        (((n + 1) * (d - 1) : ℕ) : ℤ) := by omega
    simpa only [mem_weightedHomogeneousSubmodule, ite_eq_left hi, hdeg] using h
  · have h := hadd.mul (hprod T)
    have hdeg : (D : ℤ) - d + 0 + (T.card : ℤ) =
        (((n + 1) * (d - 1) : ℕ) : ℤ) := by omega
    simpa only [mem_weightedHomogeneousSubmodule, ite_eq_right hi, hdeg] using h

/-- `R_{u,v}` has entries of degree at most one in `u` (last sentence of
Proposition 1.15): it is a constant map plus `sum c_i` times fixed maps. -/
theorem controlledMatrix_affine {f : MvPolynomial (Fin (n + 2)) R}
    {T : Finset (Fin (n + 2))} {D : ℕ} (σ : ControlledSplitting f d T D)
    (v : Fin (n + 2) →₀ ℕ) (hD : (n + 1) * (d - 1) + v.degree = D)
    (c : Fin (n + 2) → R) :
    controlledMatrix σ v hD c = controlledMatrix σ v hD 0 +
      ∑ i, c i • (controlledMatrix σ v hD (Pi.single i 1) - controlledMatrix σ v hD 0) := by
  classical
  let Q (i : Fin (n + 2)) :=
    (LinearMap.mulRight R (if i ∈ T then ∏ j ∈ T.erase i, X j else ∏ j ∈ T, X j)) ∘ₗ
      σ.coeff i ∘ₗ monomialShift v hD
  have hdiff (c : Fin (n + 2) → R) :
      controlledMatrix σ v hD c - controlledMatrix σ v hD 0 = ∑ i, c i • Q i := by
    apply LinearMap.ext
    intro g
    simp only [controlledMatrix, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, Pi.zero_apply]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [Q]
    split_ifs <;> simp [add_smul, add_mul]
  have hsingle (i : Fin (n + 2)) :
      controlledMatrix σ v hD (Pi.single i 1) - controlledMatrix σ v hD 0 = Q i := by
    rw [hdiff]
    simp [Pi.single_apply]
  simp_rw [hsingle]
  exact (sub_eq_iff_eq_add'.mp (hdiff c))

/-- Proposition 1.15, class identity: `m x^(u+v) g / x_T Omega / f^(m+1)` and
`x^u R_{u,v}(g) / x_T Omega / f^m` have the same class; here the thesis's `v` is
`v + 1_T`.
The lower numerator `b'` is characterized by `b' * x_T = x^u * R_{u,v}(g)`. -/
theorem controlled_reduction (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)
    (hd : 0 < d) {T : Finset (Fin (n + 2))} {D : ℕ} (σ : ControlledSplitting f d T D)
    (v : Fin (n + 2) →₀ ℕ) (hD : (n + 1) * (d - 1) + v.degree = D)
    (u : Fin (n + 2) →₀ ℕ) (m : ℕ)
    (hu : u.degree + v.degree + (n + 1) * (d - 1) + (n + 2) = (m + 1) * d)
    (g : Koszul.coefficientSpace R (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ))
    (b : complementNumeratorSpace R n d (m + 1))
    (hb : b.val = monomial (u + v) 1 * g.val) :
    ∃ b' : complementNumeratorSpace R n d m,
      b'.val * monomial (controlledShift T) 1 =
          monomial u 1 * controlledMatrix σ v hD (fun i => (u i : R)) g ∧
        m • complementNumeratorClass R S f hf hd (m + 1) b =
          complementNumeratorClass R S f hf hd m b' := by
  classical
  let w := monomialShift v hD g
  let a (i : Fin (n + 2)) : Coordinates R (n + 1) :=
    if i ∈ T then monomial u 1 * σ.coeff i w else monomial u 1 * X i * σ.coeff i w
  have hmon : (monomial u (1 : R)).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      (u.degree : ℤ) := by
    rw [← Koszul.weight_one_int]
    exact isWeightedHomogeneous_monomial _ _ _ rfl
  have hdeg : (u.degree : ℤ) + (D : ℤ) - (d : ℤ) + 1 =
      (m : ℤ) * (d : ℤ) - (n + 1 : ℕ) := by
    have huZ : (u.degree : ℤ) + (v.degree : ℤ) +
        (((n + 1) * (d - 1) : ℕ) : ℤ) + (n + 2 : ℕ) =
          (((m + 1) * d : ℕ) : ℤ) := by exact_mod_cast hu
    have hDZ : (((n + 1) * (d - 1) : ℕ) : ℤ) + (v.degree : ℤ) = (D : ℤ) := by
      exact_mod_cast hD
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
        rw [hb]
        dsimp [w, monomialShift]
        rw [← mul_assoc, monomial_mul_monomial, mul_one]
  refine ⟨complementNumeratorDivergence R m a ha, ?_,
    complementNumeratorClass_jacobian_reduction R S f hf hd m b a ha hsum⟩
  have hT : (monomial (controlledShift T) (1 : R)) = ∏ j ∈ T, X j := by
    simp only [controlledShift, monomial_sum_one, X]
  change (∑ i, pderiv i (a i)) * monomial (controlledShift T) 1 = _
  rw [hT]
  simp only [controlledMatrix, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulRight_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe]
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
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    have hmono' := congrArg (fun q => q * (σ.coeff i (monomialShift v hD g)) *
      (∏ j ∈ T.erase i, X j)) hmono
    simp only [Algebra.smul_def] at hmono' ⊢
    linear_combination hmono'
  · rw [pderiv_mul, pderiv_mul, pderiv_X_self]
    dsimp [w]
    simp only [mul_one, add_mul, mul_add, add_smul, one_smul,
      smul_mul_assoc, mul_smul_comm]
    have hmono' := congrArg (fun q => q * (σ.coeff i (monomialShift v hD g)) *
      (∏ j ∈ T, X j)) hmono
    simp only [Algebra.smul_def] at hmono' ⊢
    linear_combination hmono'

/-- A controlled splitting gives affine integral maps satisfying the class identity. -/
private theorem controlled_reduction_affine (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hd : 0 < d) {T : Finset (Fin (n + 2))} {D : ℕ}
    (σ : ControlledSplitting f d T D) (v : Fin (n + 2) →₀ ℕ)
    (hv : v.degree + T.card = d) (hD : (n + 1) * (d - 1) + v.degree = D) :
    ∃ (A : Koszul.coefficientSpace R (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ) →ₗ[R]
        Koszul.coefficientSpace R (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ))
      (B : Fin (n + 2) →
        Koszul.coefficientSpace R (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ) →ₗ[R]
          Koszul.coefficientSpace R (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ)),
      ∀ (u : Fin (n + 2) →₀ ℕ) (m : ℕ),
        u.degree + v.degree + (n + 1) * (d - 1) + (n + 2) = (m + 1) * d →
        ∀ (g : Koszul.coefficientSpace R (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ))
          (b : complementNumeratorSpace R n d (m + 1)),
          b.val = monomial (u + v) 1 * g.val →
          ∃ b' : complementNumeratorSpace R n d m,
            b'.val * monomial (controlledShift T) 1 =
                monomial u 1 * (A g + ∑ i, (u i : R) • B i g).val ∧
              m • complementNumeratorClass R S f hf hd (m + 1) b =
                complementNumeratorClass R S f hf hd m b' := by
  classical
  let M (c : Fin (n + 2) → R) :=
    (controlledMatrix σ v hD c).codRestrict
      (Koszul.coefficientSpace R (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ))
      (fun g => controlledMatrix_homogeneous R σ v hv hD c g)
  have hM (c : Fin (n + 2) → R)
      (q : Koszul.coefficientSpace R (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ)) :
      (M c q).val = controlledMatrix σ v hD c q := rfl
  refine ⟨M 0, fun i => M (Pi.single i 1) - M 0, ?_⟩
  intro u m hu g b hb
  obtain ⟨b', hval, hclass⟩ := controlled_reduction R S f hf hd σ v hD u m hu g b hb
  refine ⟨b', ?_, hclass⟩
  rw [hval]
  congr 1
  have h := LinearMap.congr_fun (controlledMatrix_affine R σ v hD (fun i => (u i : R))) g
  simpa only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul,
    Submodule.coe_sub, hM] using h

/-- Iterated reduction (Section 1.5.5, Step V): a chain of one-step reductions
`j [b_(j+1)] = [b_j]` for `l <= j < e` gives `(l - 1)! [b_l] = (e - 1)! [b_e]`. -/
theorem complementNumeratorClass_factorial_telescope (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hd : 0 < d) {l e : ℕ} (hl : 1 ≤ l) (hle : l ≤ e)
    (b : (j : ℕ) → complementNumeratorSpace R n d j)
    (hstep : ∀ j, l ≤ j → j < e →
      j • complementNumeratorClass R S f hf hd (j + 1) (b (j + 1)) =
        complementNumeratorClass R S f hf hd j (b j)) :
    (l - 1).factorial • complementNumeratorClass R S f hf hd l (b l) =
      (e - 1).factorial • complementNumeratorClass R S f hf hd e (b e) := by
  induction e, hle using Nat.le_induction with
  | base => rfl
  | succ e hle ih =>
    have he : 1 ≤ e := hl.trans hle
    have ih' := ih (fun j hj hje => hstep j hj (by omega))
    rw [ih', ← hstep e hle (by omega), smul_smul]
    congr 1
    rw [Nat.add_sub_cancel, mul_comm]
    simpa only [Nat.sub_add_cancel he] using (Nat.factorial_succ (e - 1)).symm

end General

/-! ## Integral splittings over the Witt vectors -/

section Witt

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
variable (S : Type u) [CommRing S] [Algebra (WittVector p k) S] {n d : ℕ}

local notation "W" => WittVector p k

/-- Macaulay's theorem (thesis Theorem 1.4) in the cutoff form used by
Proposition 1.15, as a hypothesis: over the field `K`, if homogeneous `g i` of
degrees `e i >= 1` in `r` variables generate an ideal containing a power of each
variable, then that ideal contains every homogeneous polynomial of degree
greater than `sum (e i - 1)`. The equal-degree case is
`Projective.Koszul.homogeneous_mem_ideal_above`. -/
def MacaulayCutoff (K : Type*) [Field K] : Prop :=
  ∀ (r : ℕ) (g : Fin r → MvPolynomial (Fin r) K) (e : Fin r → ℕ),
    (∀ i, (g i).IsHomogeneous (e i)) → (∀ i, 1 ≤ e i) →
    (∀ i, ∃ t : ℕ, X i ^ t ∈ Ideal.span (Set.range g)) →
    ∀ (q : MvPolynomial (Fin r) K) (D : ℕ), q.IsHomogeneous D →
      ∑ i, (e i - 1) < D → q ∈ Ideal.span (Set.range g)

/-- Nakayama lift with generators of two degrees: if every homogeneous residue
polynomial of degree `D` lies in `J_T` of the residue equation, there is a fixed
integral splitting in degree `D`. -/
theorem controlledSplitting_nonempty_of_residue (f : MvPolynomial (Fin (n + 2)) W)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (T : Finset (Fin (n + 2))) (D : ℕ)
    (hres : ∀ q : MvPolynomial (Fin (n + 2)) k, q.IsHomogeneous D →
      q ∈ Ideal.span (Set.range
        (controlledGenerator (map (WittVector.constantCoeff : W →+* k) f) T))) :
    Nonempty (ControlledSplitting f d T D) := by
  classical
  let φ : W →+* k := WittVector.constantCoeff
  let e (i : Fin (n + 2)) : ℕ := if i ∈ T then d - 1 else d
  have he (i : Fin (n + 2)) : (controlledGenerator f T i).IsHomogeneous (e i) := by
    dsimp [controlledGenerator, e]
    split_ifs
    · exact hf.pderiv
    · simpa only [Nat.add_sub_cancel' hd] using (isHomogeneous_X W i).mul hf.pderiv
  have hmap (i : Fin (n + 2)) :
      map φ (controlledGenerator f T i) = controlledGenerator (map φ f) T i := by
    dsimp [controlledGenerator]
    split_ifs <;> simp only [pderiv_map, map_mul, map_X]
  have hmem (q : MvPolynomial (Fin (n + 2)) W) (hq : q.IsHomogeneous D) :
      q ∈ Ideal.span (Set.range (controlledGenerator f T)) := by
    apply Koszul.homogeneous_mem_ideal_of_residue_mixed φ
      (WittVector.constantCoeff_surjective p) (p : W) Koszul.witt_constantCoeff_eq_zero_iff_dvd
      Koszul.witt_p_mem_jacobson (controlledGenerator f T) e he D ?_ q hq
    intro b hb
    simpa only [hmap] using hres (map φ b) (hb.map φ)
  let C := (i : Fin (n + 2)) →
    Koszul.coefficientSpace W (Fin (n + 2)) ((D : ℤ) - (e i : ℤ))
  let μ : C →ₗ[W] Koszul.coefficientSpace W (Fin (n + 2)) (D : ℤ) :=
    { toFun := fun a => ⟨∑ i, (a i).val * controlledGenerator f T i, by
        apply Submodule.sum_mem
        intro i _
        simpa only [Koszul.coefficientSpace, mem_weightedHomogeneousSubmodule,
          sub_add_cancel] using (a i).property.mul (Koszul.homogeneous_int_of_nat (he i))⟩
      map_add' := fun a b => by
        apply Subtype.ext
        change (∑ i, ((a i).val + (b i).val) * controlledGenerator f T i) = _
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        apply Subtype.ext
        change (∑ i, (r • (a i).val) * controlledGenerator f T i) = _
        simp [Finset.smul_sum] }
  have hsurj : Function.Surjective μ := by
    intro b
    obtain ⟨a, ha, hsum⟩ := Koszul.homogeneous_ideal_decomposition_mixed
      (controlledGenerator f T) e he b.val D (Koszul.homogeneous_nat_of_int b.property)
      (hmem b.val (Koszul.homogeneous_nat_of_int b.property))
    exact ⟨fun i => ⟨a i, ha i⟩, Subtype.ext hsum⟩
  obtain ⟨s, hs⟩ := μ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨{
    coeff := fun i =>
      (Koszul.coefficientSpace W (Fin (n + 2)) ((D : ℤ) - (e i : ℤ))).subtype ∘ₗ
        (LinearMap.proj i ∘ₗ s)
    coeff_homogeneous := ?_
    equation := ?_ }⟩
  · intro i b
    have h := (s b i).property
    change (s b i).val.IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((D : ℤ) - (e i : ℤ)) at h
    change (s b i).val.IsWeightedHomogeneous _ _
    convert h using 1
    dsimp [e]
    split_ifs <;> push_cast [Nat.cast_sub hd] <;> ring
  · intro b
    exact congrArg Subtype.val (LinearMap.congr_fun hs b)

/-- Under Macaulay's theorem, `T`-smoothness of the residue equation gives an integral
splitting in the degree `(n + 1)(d - 1) + d - |T|` of `x^v g / x_T`. -/
theorem witt_controlledSplitting_nonempty (hmac : MacaulayCutoff k)
    (f : MvPolynomial (Fin (n + 2)) W) (hf : f.IsHomogeneous d) (hd2 : 2 ≤ d)
    (T : Finset (Fin (n + 2)))
    (hT : IsControlledSmooth (map (WittVector.constantCoeff : W →+* k) f) T) :
    Nonempty (ControlledSplitting f d T ((n + 1) * (d - 1) + (d - T.card))) := by
  classical
  apply controlledSplitting_nonempty_of_residue f hf (by omega) T
  intro q hq
  let e (i : Fin (n + 2)) : ℕ := if i ∈ T then d - 1 else d
  have he (i : Fin (n + 2)) :
      (controlledGenerator (map (WittVector.constantCoeff : W →+* k) f) T i).IsHomogeneous
        (e i) := by
    dsimp [controlledGenerator, e]
    split_ifs
    · exact (hf.map _).pderiv
    · convert (isHomogeneous_X k i).mul (hf.map (WittVector.constantCoeff : W →+* k)).pderiv
        using 1
      omega
  have hsum : (∑ i, (e i - 1)) + T.card = (n + 2) * (d - 1) := by
    calc
      _ = ∑ i : Fin (n + 2), ((e i - 1) + if i ∈ T then 1 else 0) := by
        simp [Finset.sum_add_distrib]
      _ = ∑ _ : Fin (n + 2), (d - 1) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [e]
        split_ifs <;> omega
      _ = _ := by simp
  have hcut : (∑ i, (e i - 1)) < (n + 1) * (d - 1) + (d - T.card) := by
    have hsub : d ≤ d - T.card + T.card := by omega
    have hd : d - 1 + 1 = d := by omega
    nlinarith
  exact hmac (n + 2) _ e he (fun i => by dsimp [e]; split_ifs <;> omega) hT
    q _ hq hcut

/-- A linear equation that is `T`-smooth for nonempty `T` has `J_T = (1)`.
If all partials on `T` vanished, evaluation at a coordinate of `T` would
annihilate `J_T`, contradicting the coordinate-power condition. -/
theorem controlledIdeal_eq_top_of_linear (f : MvPolynomial (Fin (n + 2)) k)
    (hf : f.IsHomogeneous 1) (T : Finset (Fin (n + 2))) (hne : T.Nonempty)
    (hT : IsControlledSmooth f T) :
    Ideal.span (Set.range (controlledGenerator f T)) = ⊤ := by
  classical
  have hc (j : Fin (n + 2)) : pderiv j f = C ((pderiv j f).coeff 0) := by
    have h := hf.pderiv (i := j)
    change (pderiv j f).IsHomogeneous 0 at h
    rw [← totalDegree_zero_iff_isHomogeneous] at h
    exact totalDegree_eq_zero_iff_eq_C.mp h
  have hex : ∃ j ∈ T, (pderiv j f).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨i, hi⟩ := hne
    let ev : MvPolynomial (Fin (n + 2)) k →+* k :=
      eval₂Hom (RingHom.id k) (fun j => if j = i then 1 else 0)
    have hker : Ideal.span (Set.range (controlledGenerator f T)) ≤ RingHom.ker ev := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      change ev (controlledGenerator f T j) = 0
      by_cases hj : j ∈ T
      · rw [controlledGenerator, ite_eq_left hj, hc j, h j hj]
        simp
      · have hji : j ≠ i := fun he => hj (he ▸ hi)
        simp [controlledGenerator, hj, ev, hji]
    obtain ⟨t, ht⟩ := hT i
    have hz := hker ht
    change ev (X i ^ t) = 0 at hz
    simp [ev] at hz
  obtain ⟨j, hj, hnonzero⟩ := hex
  have hunit : IsUnit (controlledGenerator f T j) := by
    rw [controlledGenerator, ite_eq_left hj, hc j]
    exact (isUnit_iff_ne_zero.mpr hnonzero).map (C : k →+* MvPolynomial (Fin (n + 2)) k)
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self j)) hunit

/-- Degree-one controlled splittings use a constant generator when `T` is
nonempty, and Macaulay's degree-one cutoff when `T` is empty. -/
theorem witt_controlledSplitting_linear_nonempty (hmac : MacaulayCutoff k)
    (f : MvPolynomial (Fin (n + 2)) W) (hf : f.IsHomogeneous 1)
    (T : Finset (Fin (n + 2)))
    (hT : IsControlledSmooth (map (WittVector.constantCoeff : W →+* k) f) T) :
    Nonempty (ControlledSplitting f 1 T (1 - T.card)) := by
  classical
  apply controlledSplitting_nonempty_of_residue f hf (by decide) T
  intro q hq
  by_cases hne : T.Nonempty
  · rw [controlledIdeal_eq_top_of_linear _ (hf.map _) T hne hT]
    trivial
  · have hTempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst T
    apply hmac (n + 2) _ (fun _ => 1) ?_ (by simp) hT q _ hq (by simp)
    intro i
    simpa [controlledGenerator] using
      (isHomogeneous_X k i).mul (hf.map (WittVector.constantCoeff : W →+* k)).pderiv

/-- For `T` equal to all coordinates (Remark 1.17), smoothness over `W` and `p` not
dividing `d` give the splitting above the Jacobian cutoff, with no Macaulay hypothesis. -/
theorem witt_controlledSplitting_univ_nonempty (f : MvPolynomial (Fin (n + 2)) W)
    (hf : f.IsHomogeneous d) (h0 : f ≠ 0) [Smooth (divisorToBase W (n + 1) f hf)]
    (hpd : ¬p ∣ d) (D : ℕ) (hD : (n + 2) * (d - 2) < D) :
    Nonempty (ControlledSplitting f d Finset.univ D) := by
  obtain ⟨s⟩ := Hypersurface.witt_homogeneousSplitting_of_smooth f hf h0 hpd D hD
  have hd : 1 ≤ d := by
    by_contra h
    have : d = 0 := by omega
    exact hpd (this ▸ dvd_zero p)
  refine ⟨{
    coeff := s.coefficient
    coeff_homogeneous := ?_
    equation := ?_ }⟩
  · intro i b
    have h := (s.sectionMap b i).property
    change (s.coefficient i b).IsWeightedHomogeneous _ _ at h
    simp only [Finset.mem_univ, ite_true]
    convert h using 1
    push_cast [Nat.cast_sub hd]
    ring
  · intro b
    simpa only [controlledGenerator, Finset.mem_univ, ite_true] using s.equation b

/-- Proposition 1.15 over `W`, assuming Macaulay's theorem: for `T`-smooth `f` and
the thesis's `v` equal to `v + 1_T`, there are integral maps `A` and `B i` on
`P_{dn-n}` such that `R_{u,v} = A + sum u_i B_i` satisfies the class identity for every `u`. -/
theorem witt_controlled_reduction (hmac : MacaulayCutoff k)
    (f : MvPolynomial (Fin (n + 2)) W) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (hd2 : 2 ≤ d) (T : Finset (Fin (n + 2)))
    (hT : IsControlledSmooth (map (WittVector.constantCoeff : W →+* k) f) T)
    (v : Fin (n + 2) →₀ ℕ) (hv : v.degree + T.card = d) :
    ∃ (A : Koszul.coefficientSpace W (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ) →ₗ[W]
        Koszul.coefficientSpace W (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ))
      (B : Fin (n + 2) →
        Koszul.coefficientSpace W (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ) →ₗ[W]
          Koszul.coefficientSpace W (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ)),
      ∀ (u : Fin (n + 2) →₀ ℕ) (m : ℕ),
        u.degree + v.degree + (n + 1) * (d - 1) + (n + 2) = (m + 1) * d →
        ∀ (g : Koszul.coefficientSpace W (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ))
          (b : complementNumeratorSpace W n d (m + 1)),
          b.val = monomial (u + v) 1 * g.val →
          ∃ b' : complementNumeratorSpace W n d m,
            b'.val * monomial (controlledShift T) 1 =
                monomial u 1 * (A g + ∑ i, (u i : W) • B i g).val ∧
              m • complementNumeratorClass W S f hf hd (m + 1) b =
                complementNumeratorClass W S f hf hd m b' := by
  obtain ⟨σ⟩ := witt_controlledSplitting_nonempty hmac f hf hd2 T hT
  apply controlled_reduction_affine W S f hf hd σ v hv
  omega

/-- Mixed-degree controlled reduction for every positive degree, including hyperplanes. -/
theorem witt_controlled_reduction_of_pos (hmac : MacaulayCutoff k)
    (f : MvPolynomial (Fin (n + 2)) W) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (T : Finset (Fin (n + 2)))
    (hT : IsControlledSmooth (map (WittVector.constantCoeff : W →+* k) f) T)
    (v : Fin (n + 2) →₀ ℕ) (hv : v.degree + T.card = d) :
    ∃ (A : Koszul.coefficientSpace W (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ) →ₗ[W]
        Koszul.coefficientSpace W (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ))
      (B : Fin (n + 2) →
        Koszul.coefficientSpace W (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ) →ₗ[W]
          Koszul.coefficientSpace W (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ)),
      ∀ (u : Fin (n + 2) →₀ ℕ) (m : ℕ),
        u.degree + v.degree + (n + 1) * (d - 1) + (n + 2) = (m + 1) * d →
        ∀ (g : Koszul.coefficientSpace W (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ))
          (b : complementNumeratorSpace W n d (m + 1)),
          b.val = monomial (u + v) 1 * g.val →
          ∃ b' : complementNumeratorSpace W n d m,
            b'.val * monomial (controlledShift T) 1 =
                monomial u 1 * (A g + ∑ i, (u i : W) • B i g).val ∧
              m • complementNumeratorClass W S f hf hd (m + 1) b =
                complementNumeratorClass W S f hf hd m b' := by
  by_cases hd1 : d = 1
  · cases hd1
    obtain ⟨σ⟩ := witt_controlledSplitting_linear_nonempty hmac f hf T hT
    apply controlled_reduction_affine W S f hf hd σ v hv
    simp only [Nat.sub_self, mul_zero, zero_add]
    omega
  · exact witt_controlled_reduction S hmac f hf hd (by omega) T hT v hv

/-- Proposition 1.15 with Remark 1.17, unconditionally: the same conclusion for
`T` equal to all coordinates, from smoothness over `W` and `p` not dividing `d`;
here `|v| + (n + 2) = d` forces `d >= n + 2`. -/
theorem witt_controlled_reduction_smooth (f : MvPolynomial (Fin (n + 2)) W)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (h0 : f ≠ 0)
    [Smooth (divisorToBase W (n + 1) f hf)] (hpd : ¬p ∣ d)
    (v : Fin (n + 2) →₀ ℕ) (hv : v.degree + (n + 2) = d) :
    ∃ (A : Koszul.coefficientSpace W (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ) →ₗ[W]
        Koszul.coefficientSpace W (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ))
      (B : Fin (n + 2) →
        Koszul.coefficientSpace W (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ) →ₗ[W]
          Koszul.coefficientSpace W (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ)),
      ∀ (u : Fin (n + 2) →₀ ℕ) (m : ℕ),
        u.degree + v.degree + (n + 1) * (d - 1) + (n + 2) = (m + 1) * d →
        ∀ (g : Koszul.coefficientSpace W (Fin (n + 2)) (((n + 1) * (d - 1) : ℕ) : ℤ))
          (b : complementNumeratorSpace W n d (m + 1)),
          b.val = monomial (u + v) 1 * g.val →
          ∃ b' : complementNumeratorSpace W n d m,
            b'.val * monomial (controlledShift (Finset.univ : Finset (Fin (n + 2)))) 1 =
                monomial u 1 * (A g + ∑ i, (u i : W) • B i g).val ∧
              m • complementNumeratorClass W S f hf hd (m + 1) b =
                complementNumeratorClass W S f hf hd m b' := by
  have hd2 : 2 ≤ d := by omega
  have hD : (n + 2) * (d - 2) < (n + 1) * (d - 1) + v.degree := by
    have h1 : d - 1 + 1 = d := by omega
    have h2 : d - 2 + 2 = d := by omega
    nlinarith
  obtain ⟨σ⟩ := witt_controlledSplitting_univ_nonempty f hf h0 hpd
    ((n + 1) * (d - 1) + v.degree) hD
  exact controlled_reduction_affine W S f hf hd σ v (by simpa using hv) rfl


end Witt

end Projective.DifferentialForms
