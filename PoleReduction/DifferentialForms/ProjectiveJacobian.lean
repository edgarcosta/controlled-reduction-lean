import PoleReduction.DifferentialForms.ChartGeometry
import PoleReduction.DifferentialForms.HypersurfaceJacobian

/-!
# Jacobian exclusion from geometric smoothness

A nonzero homogeneous equation over a domain defines a divisor whose smoothness
implies the Jacobian condition at every field-valued point of that divisor.
If the degree is nonzero in the field, Euler's identity excludes a common
nonzero zero of all homogeneous partials anywhere on projective space.

The formal-smoothness hypothesis used in the affine Jacobian lemma is derived
from the actual scheme chart here; it is not an additional input.
-/

noncomputable section
open MvPolynomial AlgebraicGeometry

namespace Projective.Hypersurface
universe u v
variable (R : Type u) [CommRing R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

theorem dehomogenize_pderiv (i : Fin (n + 1))
    (j : {j : Fin (n + 1) // j ≠ i}) (f : Coordinates R n) :
    dehomogenize R n i (pderiv j.1 f) = pderiv j (dehomogenize R n i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [dehomogenize]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f l hf =>
    by_cases hl : l = i
    · subst l
      simp [pderiv_X, j.2, dehomogenize_self, hf]
    · simp [pderiv_X, Pi.single_apply,
        dehomogenize_other R n i ⟨l, hl⟩, hf, Subtype.ext_iff, apply_ite]

theorem eval₂_dehomogenize {L : Type v} [CommRing L] (c : R →+* L)
    (i : Fin (n + 1)) (x : Fin (n + 1) → L) (hi : x i = 1) (f : Coordinates R n) :
    eval₂ c (fun j : {j : Fin (n + 1) // j ≠ i} => x j.1)
      (dehomogenize R n i f) = eval₂ c x f := by
  have h : (eval₂Hom c (fun j : {j : Fin (n + 1) // j ≠ i} => x j.1)).comp
      (dehomogenize R n i) = eval₂Hom c x := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [dehomogenize]
    · intro j
      by_cases hj : j = i
      · subst j
        simp [dehomogenize, hi]
      · simp [dehomogenize, hj]
  exact congrArg (fun φ : Coordinates R n →+* L => φ f) h

theorem dehomogenize_ne_zero [IsDomain R] {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (h0 : f ≠ 0) (i : Fin (n + 1)) :
    dehomogenize R n i f ≠ 0 := by
  intro h
  have he := val_sliceToChart_dehomogenize R n i f hf
  rw [h, map_zero, HomogeneousLocalization.val_zero] at he
  have he' := he.symm
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at he'
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := he'
  exact h0 ((mul_eq_zero.mp hk).resolve_left (pow_ne_zero k (X_ne_zero i)))

theorem exists_partial_ne_zero_of_smooth [IsDomain R] {d : ℕ}
    (f : Coordinates R n) (hf : f.IsHomogeneous d) (h0 : f ≠ 0)
    [Smooth (divisorToBase R n f hf)]
    {L : Type v} [Field L] (c : R →+* L) (x : Fin (n + 1) → L)
    (hx : x ≠ 0) (hfx : eval₂ c x f = 0) :
    ∃ j, eval₂ c x (pderiv j f) ≠ 0 := by
  classical
  by_contra! hp
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let y : Fin (n + 1) → L := fun j => (x i)⁻¹ * x j
  have hy : y i = 1 := by simp [y, hi]
  let _ : Algebra R L := c.toAlgebra
  have scale_zero {g : Coordinates R n} {k : ℕ} (hg : g.IsHomogeneous k)
      (hz : eval₂ c x g = 0) : eval₂ c y g = 0 := by
    have hscale := aeval_mul_of_isHomogeneous R hg (x i)⁻¹ x
    change eval₂ c y g = (x i)⁻¹ ^ k * eval₂ c x g at hscale
    simpa [hz] using hscale
  have hys : eval₂ c y f = 0 := scale_zero hf hfx
  have hyp : ∀ j, eval₂ c y (pderiv j f) = 0 := fun j => scale_zero hf.pderiv (hp j)
  have := sliceDivisor_formallySmooth_of_smooth R n f hf i
  have hz : dehomogenize R n i f = 0 :=
    eq_zero_of_formallySmooth_of_singular (dehomogenize R n i f) c (fun j => y j.1)
      (by rw [eval₂_dehomogenize R n c i y hy]; exact hys)
      (fun j => by rw [← dehomogenize_pderiv, eval₂_dehomogenize R n c i y hy]; exact hyp j.1)
  exact dehomogenize_ne_zero R n f hf h0 i hz

theorem no_common_projective_zero_of_partials [IsDomain R] {d : ℕ}
    (f : Coordinates R n) (hf : f.IsHomogeneous d) (h0 : f ≠ 0)
    [Smooth (divisorToBase R n f hf)]
    {L : Type v} [Field L] (c : R →+* L) (hd : (d : L) ≠ 0)
    (x : Fin (n + 1) → L) (hx : x ≠ 0) :
    ∃ j, eval₂ c x (pderiv j f) ≠ 0 := by
  classical
  by_contra! hp
  obtain ⟨j, hj⟩ := exists_partial_ne_zero_of_smooth R n f hf h0 c x hx
    (eval_eq_zero_of_partials R n f hf c x hd hp)
  exact hj (hp j)

end Projective.Hypersurface
