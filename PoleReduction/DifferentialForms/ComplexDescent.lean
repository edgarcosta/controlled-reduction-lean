import PoleReduction.DifferentialForms.LocalizedDeRhamComplex

/-! # Degreewise descent equivalences give an isomorphism of complexes -/

noncomputable section
open CategoryTheory

namespace Projective.DifferentialForms

universe u v
variable (R : Type u) [CommRing R]
variable (M N : ℕ → Type v) [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
  [∀ q, AddCommGroup (N q)] [∀ q, Module R (N q)]

/-- A sequence of module maps with square zero, bundled as a cochain complex. -/
def linearCochainComplex (dM : ∀ q, M q →ₗ[R] M (q + 1))
    (hM : ∀ q x, dM (q + 1) (dM q x) = 0) : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of R (M q)) (fun q => ModuleCat.ofHom (dM q))
    (fun q => by
      apply ModuleCat.hom_ext
      exact LinearMap.ext (hM q))

theorem linearCochainComplex_d (dM : ∀ q, M q →ₗ[R] M (q + 1))
    (hM : ∀ q x, dM (q + 1) (dM q x) = 0) (q : ℕ) :
    (linearCochainComplex R M dM hM).d q (q + 1) = ModuleCat.ofHom (dM q) := by
  simp only [linearCochainComplex, CochainComplex.of_d]

/-- Degreewise linear equivalences commuting with differentials identify the two complexes. -/
def linearCochainIso (dM : ∀ q, M q →ₗ[R] M (q + 1)) (dN : ∀ q, N q →ₗ[R] N (q + 1))
    (hM : ∀ q x, dM (q + 1) (dM q x) = 0) (hN : ∀ q x, dN (q + 1) (dN q x) = 0)
    (E : ∀ q, M q ≃ₗ[R] N q) (hE : ∀ q x, E (q + 1) (dM q x) = dN q (E q x)) :
    linearCochainComplex R M dM hM ≅ linearCochainComplex R N dN hN where
  hom := CochainComplex.ofHom (fun q => ModuleCat.ofHom (E q).toLinearMap) (fun q => by
    rw [linearCochainComplex_d, linearCochainComplex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun x => (hE q x).symm))
  inv := CochainComplex.ofHom (fun q => ModuleCat.ofHom (E q).symm.toLinearMap) (fun q => by
    rw [linearCochainComplex_d, linearCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    change N q at y
    apply (E (q + 1)).injective
    change E (q + 1) (dM q ((E q).symm y)) = E (q + 1) ((E (q + 1)).symm (dN q y))
    rw [hE, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    exact LinearMap.ext (E q).symm_apply_apply
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    exact LinearMap.ext (E q).apply_symm_apply

end Projective.DifferentialForms
