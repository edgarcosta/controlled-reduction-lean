import PoleReduction.DifferentialForms.ComplementGlobalAlgebra
import PoleReduction.DifferentialForms.EulerReductionPrimitive
import PoleReduction.DifferentialForms.GeneralFormMaps
import PoleReduction.DifferentialForms.ExteriorWedge

/-! # Pullback of global complement forms to the affine cone

The degree-zero complement ring maps to the actual localization of the
homogeneous polynomial ring. Its differentials are horizontal for the Euler
functional. These statements concern actual Kaehler differential forms.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open KaehlerDifferential MvPolynomial HomogeneousLocalization

namespace Projective.Hypersurface

variable (R : Type*) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The literal inclusion of degree-zero fractions in the affine cone localization. -/
def complementConeInclusion (f : Coordinates R n) :
    ComplementRing R n f →ₐ[R] Localization.Away f where
  __ := algebraMap (ComplementRing R n f) (Localization.Away f)
  commutes' r := by
    change Localization.mk (C r) 1 = algebraMap R (Localization.Away f) r
    rw [Localization.mk_one_eq_algebraMap]
    rfl

/-- A homogeneous fraction has its expected value in the cone. -/
theorem complementConeInclusion_mk (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (m : ℕ) (b : Coordinates R n) (hb : b.IsHomogeneous (m * d)) :
    complementConeInclusion R f (Away.mk (grading R n) hf m b (by simpa using hb)) =
      algebraMap (Coordinates R n) (Localization.Away f) b *
        IsLocalization.Away.invSelf (S := Localization.Away f) f ^ m := by
  change Localization.mk b ⟨f ^ m, by use m⟩ = _
  apply (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).pow m
    |>.mul_left_cancel
  rw [← map_pow]
  have hspec : algebraMap (Coordinates R n) (Localization.Away f) (f ^ m) *
      Localization.mk b ⟨f ^ m, by use m⟩ =
        algebraMap (Coordinates R n) (Localization.Away f) b := by
    simpa only [Localization.mk_eq_mk'] using
      (IsLocalization.mk'_spec' (M := Submonoid.powers f)
        (Localization.Away f) b ⟨f ^ m, by use m⟩)
  rw [hspec]
  have h : algebraMap (Coordinates R n) (Localization.Away f) f *
      IsLocalization.Away.invSelf (S := Localization.Away f) f = 1 :=
    IsLocalization.Away.mul_invSelf f
  symm
  calc
    _ = algebraMap (Coordinates R n) (Localization.Away f) b *
        (algebraMap (Coordinates R n) (Localization.Away f) f *
          IsLocalization.Away.invSelf (S := Localization.Away f) f) ^ m := by
            rw [mul_pow, map_pow]
            ring
    _ = _ := by rw [h, one_pow, mul_one]

/-- Every global function is a homogeneous fraction of degree zero in the cone. -/
theorem exists_complementConeInclusion_fraction (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (a : ComplementRing R n f) :
    ∃ m : ℕ, ∃ b : Coordinates R n, b.IsHomogeneous (m * d) ∧
      complementConeInclusion R f a =
        algebraMap (Coordinates R n) (Localization.Away f) b *
          IsLocalization.Away.invSelf (S := Localization.Away f) f ^ m := by
  obtain ⟨m, b, hb, rfl⟩ := Away.mk_surjective (grading R n) hf a
  refine ⟨m, b, by simpa using hb, ?_⟩
  exact complementConeInclusion_mk R f hf m b (by simpa using hb)

end Projective.Hypersurface

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The Euler functional kills the differential of every actual global function. -/
theorem eulerFunctional_D_complementConeInclusion (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (a : ComplementRing R n f) :
    eulerFunctional R (Localization.Away f) f
      (D R (Localization.Away f) (complementConeInclusion R f a)) = 0 := by
  obtain ⟨m, b, hb, ha⟩ := exists_complementConeInclusion_fraction R f hf a
  rw [ha]
  have h := euler_D_pole R (Localization.Away f)
    (eulerFunctional R (Localization.Away f) f)
    (eulerFunctional_D_coordinate R (Localization.Away f) f)
    f b (d : ℤ) ((m * d : ℕ) : ℤ)
    (Koszul.homogeneous_int_of_nat hf) (Koszul.homogeneous_int_of_nat hb)
    (IsLocalization.Away.invSelf (S := Localization.Away f) f)
    (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf f) m
  simpa only [Nat.cast_mul, sub_self, Int.cast_zero, zero_mul] using h

/-- Actual global forms pull back functorially to the cone. -/
def complementConeForm (f : Coordinates R n) (q : ℕ) :
    Forms R (ComplementRing R n f) q →ₗ[R] Forms R (Localization.Away f) q :=
  formMapOfHom R _ _ (complementConeInclusion R f) q

/-- Every positive-degree global form is horizontal on the cone. -/
theorem complementConeForm_horizontal (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (q : ℕ)
    (w : Forms R (ComplementRing R n f) (q + 1)) :
    contraction R (Localization.Away f) (eulerFunctional R (Localization.Away f) f) q
      (complementConeForm R f (q + 1) w) = 0 := by
  have hw : w ∈ Submodule.span (ComplementRing R n f)
      (Set.range (fun t : Fin (q + 1) → ComplementRing R n f =>
        exteriorPower.ιMulti (ComplementRing R n f) (q + 1)
          (fun i => D R (ComplementRing R n f) (t i)))) := by
    rw [span_exactWedges R (ComplementRing R n f)]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨t, rfl⟩ := hw
      simp only [complementConeForm, formMapOfHom_exact_wedge, contraction_ιMulti,
        eulerFunctional_D_complementConeInclusion R f hf, zero_smul, smul_zero,
        Finset.sum_const_zero]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy, add_zero]
  | smul a x _ hx =>
      simp only [complementConeForm, formMapOfHom_smul, map_smul] at hx ⊢
      rw [hx, smul_zero]

/-- Contraction of an exact wedge of horizontal functions has only its first term. -/
theorem contraction_wedgeLeft_exact_horizontal
    (A : Type*) [CommRing A] [Algebra R A] (e : Ω[A⁄R] →ₗ[A] A)
    (q : ℕ) (v : Ω[A⁄R]) (t : Fin q → A)
    (ht : ∀ i, e (D R A (t i)) = 0) :
    contraction R A e q
      (wedgeLeft R A q v (exteriorPower.ιMulti A q (fun i => D R A (t i)))) =
        e v • exteriorPower.ιMulti A q (fun i => D R A (t i)) := by
  cases q with
  | zero =>
      rw [wedgeLeft_ιMulti, contraction_ιMulti, Fin.sum_univ_one]
      have htail : (0 : Fin 1).removeNth
          (Fin.cons v (fun i => D R A (t i)) : Fin 1 → Ω[A⁄R]) =
            (fun i => D R A (t i)) := by
        funext i
        exact Fin.elim0 i
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, htail]
  | succ q =>
      rw [wedgeLeft_ιMulti, contraction_cons]
      simp only [ht, zero_smul, Finset.sum_const_zero, sub_zero]

/-- Wedging any pulled-back global form with a one-form splits Euler contraction. -/
theorem complementConeForm_contraction_wedge (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (q : ℕ) (v : Ω[Localization.Away f⁄R])
    (w : Forms R (ComplementRing R n f) q) :
    contraction R (Localization.Away f) (eulerFunctional R (Localization.Away f) f) q
      (wedgeLeft R (Localization.Away f) q v (complementConeForm R f q w)) =
        eulerFunctional R (Localization.Away f) f v • complementConeForm R f q w := by
  have hw : w ∈ Submodule.span (ComplementRing R n f)
      (Set.range (fun t : Fin q → ComplementRing R n f =>
        exteriorPower.ιMulti (ComplementRing R n f) q
          (fun i => D R (ComplementRing R n f) (t i)))) := by
    rw [span_exactWedges R (ComplementRing R n f)]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨t, rfl⟩ := hw
      simp only [complementConeForm, formMapOfHom_exact_wedge]
      exact contraction_wedgeLeft_exact_horizontal R (Localization.Away f) _ q v _
        (fun i => eulerFunctional_D_complementConeInclusion R f hf (t i))
  | zero => simp only [map_zero, smul_zero]
  | add x y _ _ hx hy => simp only [map_add, smul_add, hx, hy]
  | smul a x _ hx =>
      simp only [complementConeForm, formMapOfHom_smul, map_smul] at hx ⊢
      rw [hx, smul_comm]

/-- An explicit cone lift of every actual global form under Euler contraction. -/
def complementConeEulerLift (f : Coordinates R n) (c : R) (q : ℕ)
    (w : Forms R (ComplementRing R n f) q) : Forms R (Localization.Away f) (q + 1) :=
  (algebraMap R (Localization.Away f) c *
      IsLocalization.Away.invSelf (S := Localization.Away f) f) •
    wedgeLeft R (Localization.Away f) q
      (D R (Localization.Away f) (algebraMap (Coordinates R n) (Localization.Away f) f))
      (complementConeForm R f q w)

/-- Inverting the degree makes `df/(d*f)` a section for Euler contraction on global forms. -/
theorem complementConeEulerLift_contract (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (c : R) (hc : c * (d : R) = 1) (q : ℕ)
    (w : Forms R (ComplementRing R n f) q) :
    contraction R (Localization.Away f) (eulerFunctional R (Localization.Away f) f) q
        (complementConeEulerLift R f c q w) = complementConeForm R f q w := by
  have he := euler_D_polynomial R (Localization.Away f)
    (eulerFunctional R (Localization.Away f) f)
    (eulerFunctional_D_coordinate R (Localization.Away f) f) f (d : ℤ)
    (Koszul.homogeneous_int_of_nat hf)
  have hu : IsLocalization.Away.invSelf (S := Localization.Away f) f *
      algebraMap (Coordinates R n) (Localization.Away f) f = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf f
  have hc' : algebraMap R (Localization.Away f) c * (d : Localization.Away f) = 1 := by
    simpa only [map_mul, map_natCast, map_one] using
      congrArg (algebraMap R (Localization.Away f)) hc
  simp only [complementConeEulerLift, map_smul,
    complementConeForm_contraction_wedge R f hf, he, Int.cast_natCast, smul_smul]
  have hs : (algebraMap R (Localization.Away f) c *
      IsLocalization.Away.invSelf (S := Localization.Away f) f) *
      ((d : Localization.Away f) *
        algebraMap (Coordinates R n) (Localization.Away f) f) = 1 := by
    calc
      _ = (algebraMap R (Localization.Away f) c * (d : Localization.Away f)) *
          (IsLocalization.Away.invSelf (S := Localization.Away f) f *
            algebraMap (Coordinates R n) (Localization.Away f) f) := by ring
      _ = 1 := by rw [hc', hu, one_mul]
  rw [hs, one_smul]

end Projective.DifferentialForms
