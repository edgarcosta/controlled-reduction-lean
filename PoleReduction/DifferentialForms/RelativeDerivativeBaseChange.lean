import PoleReduction.DifferentialForms.ComplementBaseChangeCohomology

/-! # Base-changing relative form maps commute with the intrinsic differential -/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

section General

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- Additive maps on relative forms are determined on coefficient-weighted exact wedges. -/
theorem forms_addMonoidHom_ext {M : Type*} [AddCommGroup M] (q : ℕ)
    (F G : Forms R A q →+ M)
    (h : ∀ (a : A) (t : Fin q → A),
      F (a • exteriorPower.ιMulti A q (fun i => D R A (t i))) =
        G (a • exteriorPower.ιMulti A q (fun i => D R A (t i)))) : F = G := by
  apply AddMonoidHom.ext
  intro w
  have hw : w ∈ Submodule.span A (Set.range (fun t : Fin q → A =>
      exteriorPower.ιMulti A q (fun i => D R A (t i)))) := by
    rw [span_exactWedges R A]
    trivial
  have hw' : ∀ a : A, F (a • w) = G (a • w) := by
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨t, rfl⟩ := hw; exact fun a => h a t
    | zero => intro a; simp only [smul_zero, map_zero]
    | add x y _ _ hx hy => intro a; simp only [smul_add, map_add, hx, hy]
    | smul b x _ hx => intro a; simpa only [smul_smul] using hx (a * b)
  simpa only [one_smul] using hw' 1

variable (S B : Type*) [CommRing S] [CommRing B]
  [Algebra R S] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]

/-- The elementary formula for differentiation proves naturality under base extension. -/
theorem relativeFormMap_derivative_natural (q : ℕ)
    (dA : Forms R A q →ₗ[R] Forms R A (q + 1))
    (dB : Forms S B q →ₗ[S] Forms S B (q + 1))
    (hA : ∀ (a : A) (t : Fin q → A),
      dA (a • exteriorPower.ιMulti A q (fun i => D R A (t i))) =
        exteriorPower.ιMulti A (q + 1)
          (fun i => D R A ((Fin.cons a t : Fin (q + 1) → A) i)))
    (hB : ∀ (a : B) (t : Fin q → B),
      dB (a • exteriorPower.ιMulti B q (fun i => D S B (t i))) =
        exteriorPower.ιMulti B (q + 1)
          (fun i => D S B ((Fin.cons a t : Fin (q + 1) → B) i)))
    (w : Forms R A q) :
    relativeFormMap R S A B (q + 1) (dA w) = dB (relativeFormMap R S A B q w) := by
  have h : ((relativeFormMap R S A B (q + 1)).toAddMonoidHom.comp dA.toAddMonoidHom) =
      dB.toAddMonoidHom.comp (relativeFormMap R S A B q).toAddMonoidHom := by
    apply forms_addMonoidHom_ext R A q
    intro a t
    change relativeFormMap R S A B (q + 1)
        (dA (a • exteriorPower.ιMulti A q (fun i => D R A (t i)))) =
      dB (relativeFormMap R S A B q
        (a • exteriorPower.ιMulti A q (fun i => D R A (t i))))
    rw [hA, relativeFormMap_exact_wedge, relativeFormMap_smul,
      relativeFormMap_exact_wedge, hB]
    apply congrArg (exteriorPower.ιMulti B (q + 1))
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  exact DFunLike.congr_fun h w

end General

open Hypersurface
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] complementCoefficientAlgebra complementCoefficientTower
attribute [local instance] complementBaseChangeAlgebra complementBaseChangeTower

/-- The actual global differentials commute with extension of the coefficient ring. -/
theorem complementBaseChangeForm_derivative
    (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) (hd : 0 < d) (q : ℕ)
    (w : Forms R (ComplementRing R (n + 1) f) q) :
    complementBaseChangeForm R S f (q + 1) (complementGlobalDerivative R f hf hd q w) =
      complementGlobalDerivative S (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) hd q (complementBaseChangeForm R S f q w) :=
  relativeFormMap_derivative_natural R (ComplementRing R (n + 1) f) S
    (ComplementRing S (n + 1) (MvPolynomial.map (algebraMap R S) f)) q
    (complementGlobalDerivative R f hf hd q)
    (complementGlobalDerivative S (MvPolynomial.map (algebraMap R S) f)
      (hf.map (algebraMap R S)) hd q)
    (complementGlobalDerivative_smul_exact_wedge R f hf hd q)
    (complementGlobalDerivative_smul_exact_wedge S (MvPolynomial.map (algebraMap R S) f)
      (hf.map (algebraMap R S)) hd q) w

end Projective.DifferentialForms
