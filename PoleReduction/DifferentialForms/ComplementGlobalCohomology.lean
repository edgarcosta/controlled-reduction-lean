import PoleReduction.DifferentialForms.ComplementGlobalDeRham

/-! # Exact forms and top cohomology of the global complement ring -/

set_option backward.isDefEq.respectTransparency true

noncomputable section
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Submodule.module

variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) (hd : 0 < d)

/-- Every global exterior derivative belongs to the base-ring span of exact wedges. -/
theorem complementGlobalDerivative_mem_exact (q : ℕ)
    (w : Forms R (ComplementRing R (n + 1) f) q) :
    complementGlobalDerivative R f hf hd q w ∈
      exactDifferentialSpan R (ComplementRing R (n + 1) f) q := by
  have hw : w ∈ Submodule.span (ComplementRing R (n + 1) f)
      (Set.range (fun t : Fin q → ComplementRing R (n + 1) f =>
        exteriorPower.ιMulti (ComplementRing R (n + 1) f) q
          (fun i => D R (ComplementRing R (n + 1) f) (t i)))) := by
    rw [span_exactWedges R (ComplementRing R (n + 1) f)]
    trivial
  have h : ∀ a : ComplementRing R (n + 1) f,
      complementGlobalDerivative R f hf hd q (a • w) ∈
        exactDifferentialSpan R (ComplementRing R (n + 1) f) q := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨t, rfl⟩ := hw
      intro a
      rw [complementGlobalDerivative_smul_exact_wedge]
      exact Submodule.subset_span ⟨Fin.cons a t, rfl⟩
    | zero => intro a; simp only [smul_zero, map_zero, Submodule.zero_mem]
    | add x y _ _ hx hy =>
      intro a
      rw [smul_add, map_add]
      exact Submodule.add_mem _ (hx a) (hy a)
    | smul b x _ hx => intro a; simpa only [smul_smul] using hx (a * b)
  simpa only [one_smul] using h 1

/-- The exact-wedge span is exactly the image of the actual global differential. -/
theorem complementGlobalDerivative_range (q : ℕ) :
    LinearMap.range (complementGlobalDerivative R f hf hd q) =
      exactDifferentialSpan R (ComplementRing R (n + 1) f) q := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    exact complementGlobalDerivative_mem_exact R f hf hd q w
  · apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    refine ⟨t 0 • exteriorPower.ιMulti (ComplementRing R (n + 1) f) q
      (fun i => D R (ComplementRing R (n + 1) f) (t i.succ)), ?_⟩
    rw [complementGlobalDerivative_smul_exact_wedge]
    congr 1
    funext i
    congr 1
    exact congrFun (Fin.cons_self_tail t) i

/-- The differential above the projective top degree vanishes globally. -/
theorem complementGlobalDerivative_top (w : Forms R (ComplementRing R (n + 1) f) (n + 1)) :
    complementGlobalDerivative R f hf hd (n + 1) w = 0 := by
  apply (complementGlobalFormsEquiv R f hf hd (n + 1 + 1)).injective
  exact (complementGlobalDerivative_compatible R f hf hd (n + 1) w).trans
    ((complementCompatibleDerivative_top R f hf _).trans
      ((complementGlobalFormsEquiv R f hf hd (n + 1 + 1)).map_zero).symm)

set_option maxHeartbeats 800000 in
-- Compare the actual homology construction with the proved range of the global differential.
/-- Top cohomology of the global ring is its actual top forms modulo exact wedges. -/
def complementGlobalTopIso :
    (complementGlobalDeRhamComplex R f hf hd).homology (n + 1) ≅
      ModuleCat.of R (ExactQuotient R (ComplementRing R (n + 1) f) n) := by
  let C := complementGlobalDeRhamComplex R f hf hd
  let S := C.sc' n (n + 1) (n + 2)
  have hg : S.g = 0 := by
    change C.d (n + 1) (n + 1 + 1) = 0
    rw [complementGlobalDeRhamComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    exact complementGlobalDerivative_top R f hf hd w
  have hr : LinearMap.range S.f.hom = exactDifferentialSpan R (ComplementRing R (n + 1) f) n := by
    change LinearMap.range (C.d n (n + 1)).hom = _
    rw [complementGlobalDeRhamComplex_d]
    exact complementGlobalDerivative_range R f hf hd n
  exact C.homologyIsoSc' n (n + 1) (n + 2) (by simp) (by simp) ≪≫
    S.asIsoHomologyι hg ≪≫ S.moduleCatOpcyclesIso ≪≫
    (Submodule.quotEquivOfEq _ _ hr).toModuleIso

/-- The canonical class of a global top form in the homology of the global de Rham complex. -/
def complementGlobalTopClass :
    Forms R (ComplementRing R (n + 1) f) (n + 1) →ₗ[R]
      (complementGlobalDeRhamComplex R f hf hd).homology (n + 1) :=
  (complementGlobalTopIso R f hf hd).symm.toLinearEquiv.toLinearMap.comp
    (exactDifferentialSpan R (ComplementRing R (n + 1) f) n).mkQ

theorem complementGlobalTopClass_eq_iff
    (w z : Forms R (ComplementRing R (n + 1) f) (n + 1)) :
    complementGlobalTopClass R f hf hd w = complementGlobalTopClass R f hf hd z ↔
      w - z ∈ LinearMap.range (complementGlobalDerivative R f hf hd n) := by
  rw [complementGlobalDerivative_range]
  exact (complementGlobalTopIso R f hf hd).symm.toLinearEquiv.injective.eq_iff.trans
    (Submodule.Quotient.eq _)

end Projective.DifferentialForms
