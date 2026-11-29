import PoleReduction.DifferentialForms.EulerReductionPrimitive

/-! # Euler forms and reduction primitives under arbitrary rescaling

A rank-one perturbation formula and a symmetric double alternatization prove
the Euler scaling identity without a normalized coordinate. No scalar or
integer is inverted. This applies separately to every primitive summand.
-/

noncomputable section
open scoped BigOperators
open KaehlerDifferential

namespace Projective.DifferentialForms

section Alternating

variable {A M N ι : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

/-- Terms with two copies of the perturbing vector vanish by alternation. -/
theorem alternatingMap_rankOne [Fintype ι] [DecidableEq ι]
    (F : M [⋀^ι]→ₗ[A] N) (v : ι → M) (c : ι → A) (z : M) :
    F (fun i => v i + c i • z) = F v + ∑ i, c i • F (Function.update v i z) := by
  have h (s : Finset ι) :
      F (fun i => if i ∈ s then v i + c i • z else v i) =
        F v + ∑ i ∈ s, c i • F (Function.update v i z) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      let w : ι → M := fun l => if l ∈ s then v l + c l • z else v l
      have hiw : w i = v i := by simp [w, his]
      have he : (fun l => if l ∈ insert i s then v l + c l • z else v l) =
          Function.update w i (v i + c i • z) := by
        funext l
        by_cases hli : l = i
        · subst l; simp
        · simp [w, hli]
      have hz : F (Function.update w i z) = F (Function.update v i z) := by
        let b := Function.update v i z
        let a : ι → A := fun l => if l ∈ s then c l else 0
        have hai : a i = 0 := by simp [a, his]
        have heq : Function.update w i z = (fun l => b l + a l • b i) := by
          funext l
          by_cases hli : l = i
          · subst l; simp [b, a, his]
          · by_cases hls : l ∈ s <;> simp [w, b, a, hli, hls]
        rw [heq]
        exact alternatingMap_add_column F b a i hai
      rw [he, F.map_update_add, F.map_update_smul, ← hiw, Function.update_eq_self, hz]
      change F (fun l => if l ∈ s then v l + c l • z else v l) + _ = _
      rw [ih, Finset.sum_insert his]
      abel
  simpa using h Finset.univ

/-- Separate the first argument of an alternatized scalar-weighted map. -/
theorem alternatize_smulRight_cons {q : ℕ} (p : M →ₗ[A] A)
    (G : M [⋀^Fin (q + 1)]→ₗ[A] N) (z : M) (v : Fin (q + 1) → M) :
    AlternatingMap.alternatizeUncurryFin (p.smulRight G) (Fin.cons z v) =
      p z • G v -
        AlternatingMap.alternatizeUncurryFin (p.smulRight (G.curryLeft z)) v := by
  rw [AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.cons_succ,
    Fin.val_succ, pow_succ, LinearMap.smulRight_apply, AlternatingMap.smul_apply]
  have h0 : (0 : Fin (q + 2)).removeNth (Fin.cons z v : Fin (q + 2) → M) = v := by
    ext i
    simp [Fin.removeNth]
  rw [h0, sub_eq_add_neg, AlternatingMap.alternatizeUncurryFin_apply,
    ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.succ.removeNth (Fin.cons z v : Fin (q + 2) → M) =
      Fin.cons z (i.removeNth v) := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Fin.removeNth]
    · simp [Fin.removeNth]
  rw [hi]
  simp only [mul_neg_one, neg_smul, LinearMap.smulRight_apply,
    AlternatingMap.smul_apply, AlternatingMap.curryLeft_apply_apply, Matrix.vecCons]

/-- A shear in the kernel of the scalar functional preserves its alternating form. -/
theorem alternatize_smulRight_shear {q : ℕ} (p : M →ₗ[A] A)
    (G : M [⋀^Fin q]→ₗ[A] N) (v : Fin (q + 1) → M) (z : M) (hz : p z = 0) :
    AlternatingMap.alternatizeUncurryFin (p.smulRight G)
        (fun i => v i + p (v i) • z) =
      AlternatingMap.alternatizeUncurryFin (p.smulRight G) v := by
  classical
  cases q with
  | zero =>
    have he : Fin.tail (fun i => v i + p (v i) • z) = Fin.tail v := Subsingleton.elim _ _
    simpa [AlternatingMap.alternatizeUncurryFin_apply, hz] using
      congrArg (fun w => p (v 0) • G w) he
  | succ q =>
    let F := AlternatingMap.alternatizeUncurryFin (p.smulRight G)
    let H := AlternatingMap.alternatizeUncurryFin (p.smulRight (G.curryLeft z))
    have hi (i : Fin (q + 2)) :
        F (Function.update v i z) = -((-1 : ℤ) ^ (i : ℕ) • H (i.removeNth v)) := by
      rw [← Fin.insertNth_removeNth, F.map_insertNth]
      change (-1 : ℤ) ^ (i : ℕ) •
        AlternatingMap.alternatizeUncurryFin (p.smulRight G)
          (Fin.cons z (i.removeNth v)) = _
      rw [alternatize_smulRight_cons, hz, zero_smul, zero_sub, smul_neg]
    let b := p.smulRight (p.smulRight (G.curryLeft z))
    have hb : ∀ x y, b x y = b y x := by
      intro x y
      simp only [b, LinearMap.smulRight_apply, LinearMap.smul_apply]
      exact smul_comm (p x) (p y) _
    have h := DFunLike.congr_fun
      (AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric hb) v
    have hs : ∑ i : Fin (q + 2),
        (-1 : ℤ) ^ (i : ℕ) • (p (v i) • H (i.removeNth v)) = 0 := by
      simpa only [AlternatingMap.alternatizeUncurryFin_apply,
        AlternatingMap.alternatizeUncurryFinLM_apply, LinearMap.comp_apply,
        b, H, LinearMap.smulRight_apply, LinearMap.smul_apply,
        AlternatingMap.smul_apply, Finset.smul_sum, AlternatingMap.zero_apply,
        smul_comm (p _) ((-1 : ℤ) ^ (_ : ℕ))] using h
    change F (fun i => v i + p (v i) • z) = F v
    rw [alternatingMap_rankOne]
    have hzero : ∑ i, p (v i) • F (Function.update v i z) = 0 := by
      simp only [hi, smul_neg, smul_comm (p (v _)) ((-1 : ℤ) ^ (_ : ℕ)),
        Finset.sum_neg_distrib, hs, neg_zero]
    rw [hzero, add_zero]

end Alternating

universe u v
variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

/-- Values occur once and differential entries occur q times in the Euler expression. -/
theorem eulerAlternating_scale_components {q : ℕ}
    (v : Fin (q + 1) → A × Ω[A⁄R]) (a b : A) :
    eulerAlternating R A q (fun i => (a * (v i).1, b • (v i).2)) =
      (a * b ^ q) • eulerAlternating R A q v := by
  simp only [eulerAlternating_apply, AlternatingMap.map_smul_univ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  module

/-- The additional derivative of a varying scale cancels integrally. -/
theorem eulerAlternating_shear {q : ℕ}
    (v : Fin (q + 1) → A × Ω[A⁄R]) (w : Ω[A⁄R]) :
    eulerAlternating R A q (fun i => ((v i).1, (v i).2 + (v i).1 • w)) =
      eulerAlternating R A q v := by
  have he : (fun i => ((v i).1, (v i).2 + (v i).1 • w)) =
      (fun i => v i + (v i).1 • (0, w)) := by
    funext i
    apply Prod.ext <;> simp
  rw [he]
  exact alternatize_smulRight_shear (LinearMap.fst A A Ω[A⁄R])
    ((exteriorPower.ιMulti A q).compLinearMap (LinearMap.snd A A Ω[A⁄R])) v (0, w) rfl

/-- Euler forms rescale without any normalization or invertibility hypothesis. -/
theorem coordinateEulerForm_scale_all {q : ℕ} (t : Fin (q + 1) → A) (s : A) :
    coordinateEulerForm R A (fun i => s * t i) =
      s ^ (q + 1) • coordinateEulerForm R A t := by
  rw [coordinateEulerForm_eq, coordinateEulerForm_eq]
  calc
    eulerAlternating R A q (fun i => (s * t i, D R A (s * t i))) =
        s • eulerAlternating R A q
          (fun i => (t i, s • D R A (t i) + t i • D R A s)) := by
      simpa only [one_smul, one_pow, mul_one, Derivation.leibniz] using
        eulerAlternating_scale_components R A
          (fun i => (t i, s • D R A (t i) + t i • D R A s)) s 1
    _ = s • eulerAlternating R A q (fun i => (t i, s • D R A (t i))) := by
      rw [eulerAlternating_shear R A (fun i => (t i, s • D R A (t i))) (D R A s)]
    _ = s • (s ^ q • eulerAlternating R A q (fun i => (t i, D R A (t i)))) := by
      congr 1
      simpa only [one_mul] using
        eulerAlternating_scale_components R A (fun i => (t i, D R A (t i))) 1 s
    _ = _ := by rw [smul_smul, ← pow_succ']

/-- Simultaneous coordinate and numerator rescaling of the displayed primitive. -/
theorem eulerReductionPrimitive_scale {n : ℕ} (t a : Fin (n + 2) → A)
    (u s c : A) (k : ℕ) :
    eulerReductionPrimitive R A (fun i => s * t i) (fun i => c * a i) u k =
      (c * s ^ (n + 1)) • eulerReductionPrimitive R A t a u k := by
  simp only [eulerReductionPrimitive, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : i.removeNth (fun l => s * t l) = fun l => s * i.removeNth t l := rfl
  rw [he, coordinateEulerForm_scale_all]
  module

/-- Rescaling the denominator inverse contributes its pole-index power. -/
theorem eulerReductionPrimitive_scale_inverse {n : ℕ} (t a : Fin (n + 2) → A)
    (u c : A) (k : ℕ) :
    eulerReductionPrimitive R A t a (c * u) k =
      c ^ k • eulerReductionPrimitive R A t a u k := by
  simp only [eulerReductionPrimitive, mul_pow, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  module

/-- Homogeneous weights cancel in the primitive under a change of projective normalization. -/
theorem eulerReductionPrimitive_transition {n : ℕ} (t a : Fin (n + 2) → A)
    (u s : A) (q d k : ℕ) (hdeg : q + (n + 1) = d * k) :
    eulerReductionPrimitive R A (fun i => s * t i) (fun i => s ^ q * a i) u k =
      eulerReductionPrimitive R A t a (s ^ d * u) k := by
  rw [eulerReductionPrimitive_scale, eulerReductionPrimitive_scale_inverse,
    ← pow_add, ← pow_mul, hdeg]

@[simp]
theorem eulerReductionPrimitive_zero_coeff {n : ℕ} (t : Fin (n + 2) → A)
    (u : A) (k : ℕ) :
    eulerReductionPrimitive R A t (fun _ => 0) u k = 0 := by
  simp [eulerReductionPrimitive]

/-- Pullbacks of primitives agree when coordinates, numerators and inverses have these weights. -/
theorem formMapOfHom_eulerReductionPrimitive_eq {B C : Type v}
    [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
    (h : A →ₐ[R] C) (g : B →ₐ[R] C) {n : ℕ}
    (t a : Fin (n + 2) → A) (v b : Fin (n + 2) → B) (u : A) (w : B)
    (s : C) (q d k : ℕ) (hdeg : q + (n + 1) = d * k)
    (ht : ∀ i, h (t i) = s * g (v i))
    (ha : ∀ i, h (a i) = s ^ q * g (b i))
    (hu : g w = s ^ d * h u) :
    formMapOfHom R A C h n (eulerReductionPrimitive R A t a u k) =
      formMapOfHom R B C g n (eulerReductionPrimitive R B v b w k) := by
  simp only [formMapOfHom_eulerReductionPrimitive]
  rw [funext ht, funext ha, hu]
  exact eulerReductionPrimitive_transition R C _ _ (h u) s q d k hdeg

end Projective.DifferentialForms
