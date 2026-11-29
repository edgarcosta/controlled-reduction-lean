import PoleReduction.DifferentialForms.ComplementCompatibleReduction

/-! # Reduction in the cohomology of the compatible-family complex

This is the homology object of the explicitly constructed equalizer complex.
Its comparison with global scheme de Rham cohomology remains a separate theorem.
-/

set_option backward.isDefEq.respectTransparency true

noncomputable section
open CategoryTheory KaehlerDifferential MvPolynomial AlgebraicGeometry

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d m : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

theorem complementCompatibleDeRhamComplex_d (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (q : ℕ) :
    (complementCompatibleDeRhamComplex R f hf).d q (q + 1) =
      ModuleCat.ofHom (complementCompatibleDerivative R f hf q) := by
  simp only [complementCompatibleDeRhamComplex, CochainComplex.of_d]

set_option maxHeartbeats 800000 in
-- The homology and quotient interfaces compare several copies of the original chart submodule.
/-- Top cohomology of the equalizer complex is its top forms modulo compatible derivatives. -/
def complementCompatibleTopIso (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) :
    (complementCompatibleDeRhamComplex R f hf).homology (n + 1) ≅
      ModuleCat.of R (complementCompatibleForms R f hf (n + 1) ⧸
        LinearMap.range (complementCompatibleDerivative R f hf n)) := by
  let C := complementCompatibleDeRhamComplex R f hf
  let S := C.sc' n (n + 1) (n + 2)
  have hg : S.g = 0 := by
    change C.d (n + 1) (n + 1 + 1) = 0
    rw [complementCompatibleDeRhamComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    exact complementCompatibleDerivative_top R f hf w
  have hr : LinearMap.range S.f.hom =
      LinearMap.range (complementCompatibleDerivative R f hf n) := by
    change LinearMap.range (C.d n (n + 1)).hom = _
    rw [complementCompatibleDeRhamComplex_d]
    rfl
  exact C.homologyIsoSc' n (n + 1) (n + 2) (by simp) (by simp) ≪≫
    S.asIsoHomologyι hg ≪≫ S.moduleCatOpcyclesIso ≪≫
    (Submodule.quotEquivOfEq _ _ hr).toModuleIso

/-- The class of a compatible top form in the actual homology object of this complex. -/
def complementCompatibleTopClass (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) :
    complementCompatibleForms R f hf (n + 1) →ₗ[R]
      (complementCompatibleDeRhamComplex R f hf).homology (n + 1) :=
  (complementCompatibleTopIso R f hf).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.range (complementCompatibleDerivative R f hf n)).mkQ

theorem complementCompatibleTopClass_eq_iff (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (w z : complementCompatibleForms R f hf (n + 1)) :
    complementCompatibleTopClass R f hf w = complementCompatibleTopClass R f hf z ↔
      w - z ∈ LinearMap.range (complementCompatibleDerivative R f hf n) :=
  (complementCompatibleTopIso R f hf).symm.toLinearEquiv.injective.eq_iff.trans
    (Submodule.Quotient.eq _)

@[simp]
theorem complementCompatibleTopClass_derivative (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (w : complementCompatibleForms R f hf n) :
    complementCompatibleTopClass R f hf (complementCompatibleDerivative R f hf n w) = 0 := by
  have h := (complementCompatibleTopClass_eq_iff R f hf
    (complementCompatibleDerivative R f hf n w) 0).mpr
      (by simpa only [sub_zero] using
        (show complementCompatibleDerivative R f hf n w ∈
          LinearMap.range (complementCompatibleDerivative R f hf n) from ⟨w, rfl⟩))
  simpa only [map_zero] using h

/-- One fixed integral splitting reduces compatible cohomology classes without dividing by k. -/
theorem complementCompatible_splitting_reduction (f : Coordinates R (n + 1))
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun l => pderiv l f) (d - 1) (fun _ => hf.pderiv) m)
    (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ))
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d) :
    k • complementCompatibleTopClass R f hf (complementCompatibleSplittingInput R f hf b k hm) =
      complementCompatibleTopClass R f hf
        (complementCompatibleSplittingOutput R f hd hf s b k hm) := by
  calc
    _ = complementCompatibleTopClass R f hf
        (k • complementCompatibleSplittingInput R f hf b k hm) :=
      (map_nsmul (complementCompatibleTopClass R f hf)
        k (complementCompatibleSplittingInput R f hf b k hm)).symm
    _ = _ := (complementCompatibleTopClass_eq_iff R f hf
      (k • complementCompatibleSplittingInput R f hf b k hm)
      (complementCompatibleSplittingOutput R f hd hf s b k hm)).mpr
        (complementCompatibleSplitting_exact R f hd hf s b k hm)

/-- Different integral splittings give the same reduced class in compatible cohomology. -/
theorem complementCompatible_splitting_independent (f : Coordinates R (n + 1))
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s t : Koszul.HomogeneousSplitting (fun l => pderiv l f) (d - 1) (fun _ => hf.pderiv) m)
    (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ))
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d) :
    complementCompatibleTopClass R f hf (complementCompatibleSplittingOutput R f hd hf s b k hm) =
      complementCompatibleTopClass R f hf
        (complementCompatibleSplittingOutput R f hd hf t b k hm) :=
  (complementCompatible_splitting_reduction R f hd hf s b k hm).symm.trans
    (complementCompatible_splitting_reduction R f hd hf t b k hm)

/-- Existence of an integral splitting supplies compatible exactness for all its numerators. -/
theorem exists_compatible_reduction_of_splitting (f : Coordinates R (n + 1))
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (hs : Nonempty (Koszul.HomogeneousSplitting
      (fun l => pderiv l f) (d - 1) (fun _ => hf.pderiv) m)) :
    ∃ s : Koszul.HomogeneousSplitting
        (fun l => pderiv l f) (d - 1) (fun _ => hf.pderiv) m,
      ∀ (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ))
        (k : ℕ) (hm : m + (n + 2) = (k + 1) * d),
        complementCompatibleDerivative R f hf n
            (complementCompatibleSplittingPrimitive R f hd hf s b k hm) =
          k • complementCompatibleSplittingInput R f hf b k hm -
            complementCompatibleSplittingOutput R f hd hf s b k hm ∧
        k • complementCompatibleTopClass R f hf
            (complementCompatibleSplittingInput R f hf b k hm) =
          complementCompatibleTopClass R f hf
            (complementCompatibleSplittingOutput R f hd hf s b k hm) := by
  obtain ⟨s⟩ := hs
  exact ⟨s, fun b k hm =>
    ⟨complementCompatibleSplittingPrimitive_derivative R f hd hf s b k hm,
      complementCompatible_splitting_reduction R f hd hf s b k hm⟩⟩

theorem degree_pos_of_not_dvd {p d : ℕ} (hd : ¬p ∣ d) : 1 ≤ d := by
  by_contra h
  have : d = 0 := by omega
  exact hd (by simp [this])

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p] [PerfectRing K p]

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1600000 in
-- Smoothness supplies one splitting before the numerator and pole index are quantified.
/-- The geometric Witt smoothness hypothesis supplies exact reduction in compatible cohomology. -/
theorem witt_compatible_reduction_of_smooth
    (f : Coordinates (WittVector p K) (n + 1)) (hf : f.IsHomogeneous d) (h0 : f ≠ 0)
    [Smooth (divisorToBase (WittVector p K) (n + 1) f hf)]
    (hd : ¬p ∣ d) (hcut : (n + 2) * (d - 2) < m) :
    ∃ s : Koszul.HomogeneousSplitting
        (fun l => pderiv l f) (d - 1) (fun _ => hf.pderiv) m,
      ∀ (b : Koszul.coefficientSpace (WittVector p K) (Fin (n + 2)) (m : ℤ))
        (k : ℕ) (hm : m + (n + 2) = (k + 1) * d),
        complementCompatibleDerivative (WittVector p K) f hf n
            (complementCompatibleSplittingPrimitive (WittVector p K) f
              (degree_pos_of_not_dvd hd) hf s b k hm) =
          k • complementCompatibleSplittingInput (WittVector p K) f hf b k hm -
            complementCompatibleSplittingOutput (WittVector p K) f
              (degree_pos_of_not_dvd hd) hf s b k hm ∧
        k • complementCompatibleTopClass (WittVector p K) f hf
            (complementCompatibleSplittingInput (WittVector p K) f hf b k hm) =
          complementCompatibleTopClass (WittVector p K) f hf
            (complementCompatibleSplittingOutput (WittVector p K) f
              (degree_pos_of_not_dvd hd) hf s b k hm) := by
  apply exists_compatible_reduction_of_splitting (WittVector p K) f (degree_pos_of_not_dvd hd) hf
  exact witt_homogeneousSplitting_of_smooth
    (p := p) (K := K) (n := n + 1) (d := d) f hf h0 hd m hcut

end Projective.DifferentialForms
