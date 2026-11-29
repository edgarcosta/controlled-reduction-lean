import PoleReduction.DifferentialForms.LocalizedDeRhamNaturality

/-! # Explicit algebra maps and equivalences of localized de Rham complexes -/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

universe u v
variable (R : Type u) (A B C : Type v) [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- Pullback with its algebra homomorphism supplied explicitly. -/
def formMapOfHom (h : A →ₐ[R] B) (q : ℕ) : Forms R A q →ₗ[R] Forms R B q := by
  let : Algebra A B := h.toRingHom.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun r => (h.commutes r).symm)
  exact formMap R A B q

theorem formMapOfHom_smul (h : A →ₐ[R] B) (q : ℕ) (a : A) (w : Forms R A q) :
    formMapOfHom R A B h q (a • w) = h a • formMapOfHom R A B h q w := by
  let : Algebra A B := h.toRingHom.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun r => (h.commutes r).symm)
  exact formMap_smul R A B q a w

theorem formMapOfHom_exact_wedge (h : A →ₐ[R] B) (q : ℕ) (a : Fin q → A) :
    formMapOfHom R A B h q (exteriorPower.ιMulti A q (fun j => D R A (a j))) =
      exteriorPower.ιMulti B q (fun j => D R B (h (a j))) := by
  simp only [formMapOfHom, formMap_ιMulti, KaehlerDifferential.map_D]
  rfl

section Ext

variable {σ : Type*} [Finite σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]

include f

set_option backward.isDefEq.respectTransparency true in
/-- Equality of R-linear maps from forms can be checked on coefficient-weighted exact wedges. -/
theorem forms_linearMap_ext {M : Type*} [AddCommGroup M] [Module R M] (q : ℕ)
    (F G : Forms R A q →ₗ[R] M)
    (h : ∀ (a : A) (t : Fin q → A),
      F (a • exteriorPower.ιMulti A q (fun j => D R A (t j))) =
        G (a • exteriorPower.ιMulti A q (fun j => D R A (t j)))) : F = G := by
  classical
  let : Fintype σ := Fintype.ofFinite σ
  apply LinearMap.ext
  intro w
  let b := (localizedCoordinateBasis R A f).exteriorPower q
  conv_lhs => rw [← b.sum_repr w]
  conv_rhs => rw [← b.sum_repr w]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hb : b s = exteriorPower.ιMulti A q (fun j =>
      D R A (algebraMap (MvPolynomial σ R) A (X (Set.powersetCard.ofFinEmbEquiv.symm s j)))) := by
    dsimp only [b]
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    congr 1
    funext j
    exact localizedCoordinateBasis_apply R A f _
  rw [hb]
  exact h _ _

theorem formMapOfHom_id (q : ℕ) :
    formMapOfHom R A A (AlgHom.id R A) q = LinearMap.id := by
  apply forms_linearMap_ext R A f q
  intro a t
  simp only [formMapOfHom_smul, formMapOfHom_exact_wedge, AlgHom.id_apply, LinearMap.id_apply]

theorem formMapOfHom_comp (h : A →ₐ[R] B) (g : B →ₐ[R] C) (q : ℕ) :
    (formMapOfHom R B C g q).comp (formMapOfHom R A B h q) =
      formMapOfHom R A C (g.comp h) q := by
  apply forms_linearMap_ext R A f q
  intro a t
  simp only [LinearMap.comp_apply, formMapOfHom_smul, formMapOfHom_exact_wedge, AlgHom.comp_apply]

end Ext

variable {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  {τ : Type*} [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial τ R) B] [IsScalarTower R (MvPolynomial τ R) B]
  (g : MvPolynomial τ R) [IsLocalization.Away g B]

theorem formMapOfHom_exteriorDerivative (h : A →ₐ[R] B) (q : ℕ) (w : Forms R A q) :
    formMapOfHom R A B h (q + 1) (exteriorDerivative R A f q w) =
      exteriorDerivative R B g q (formMapOfHom R A B h q w) := by
  let : Algebra A B := h.toRingHom.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun r => (h.commutes r).symm)
  exact formMap_exteriorDerivative R A B f g q w

/-- The explicit algebra map induces the actual map of cochain complexes. -/
def localizedDeRhamMapOfHom (h : A →ₐ[R] B) :
    localizedDeRhamComplex R A f ⟶ localizedDeRhamComplex R B g := by
  let : Algebra A B := h.toRingHom.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun r => (h.commutes r).symm)
  exact localizedDeRhamMap R A B f g

@[simp]
theorem localizedDeRhamMapOfHom_f (h : A →ₐ[R] B) (q : ℕ) :
    (localizedDeRhamMapOfHom R A B f g h).f q = ModuleCat.ofHom (formMapOfHom R A B h q) := rfl

/-- An algebra equivalence induces an isomorphism of the actual de Rham complexes. -/
def localizedDeRhamIso (e : A ≃ₐ[R] B) :
    localizedDeRhamComplex R A f ≅ localizedDeRhamComplex R B g where
  hom := localizedDeRhamMapOfHom R A B f g e.toAlgHom
  inv := localizedDeRhamMapOfHom R B A g f e.symm.toAlgHom
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    change formMapOfHom R B A e.symm.toAlgHom q (formMapOfHom R A B e.toAlgHom q w) = w
    have h := congrArg (fun F : Forms R A q →ₗ[R] Forms R A q => F w)
      (formMapOfHom_comp R A B A f e.toAlgHom e.symm.toAlgHom q)
    have he : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id R A := by ext; simp
    simpa only [he, formMapOfHom_id R A f, LinearMap.comp_apply, LinearMap.id_apply] using h
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    change formMapOfHom R A B e.toAlgHom q (formMapOfHom R B A e.symm.toAlgHom q w) = w
    have h := congrArg (fun F : Forms R B q →ₗ[R] Forms R B q => F w)
      (formMapOfHom_comp R B A B g e.symm.toAlgHom e.toAlgHom q)
    have he : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id R B := by ext; simp
    simpa only [he, formMapOfHom_id R B g, LinearMap.comp_apply, LinearMap.id_apply] using h

end Projective.DifferentialForms
