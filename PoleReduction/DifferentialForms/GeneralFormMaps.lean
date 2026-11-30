import PoleReduction.DifferentialForms.LocalizedDeRhamEquiv
import PoleReduction.DifferentialForms.LocalizedExteriorPower
import Mathlib.RingTheory.Etale.Kaehler

/-! # Functoriality and localization of relative forms over arbitrary algebras -/

noncomputable section
open KaehlerDifferential

namespace Projective.DifferentialForms

universe u v
variable (R : Type u) (A B C : Type v) [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- Exact wedges span the exterior power over the coefficient algebra. -/
theorem span_exactWedges (q : ℕ) :
    Submodule.span A (Set.range (fun t : Fin q → A =>
      exteriorPower.ιMulti A q (fun i => D R A (t i)))) = ⊤ := by
  classical
  have h := exteriorPower.ιMulti_span_of_span A q Ω[A⁄R]
    (KaehlerDifferential.span_range_derivation R A)
  rw [← h]
  congr 1
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨fun i => D R A (t i), fun _ ⟨i, hi⟩ => ⟨t i, hi⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    choose t ht using fun i => hv (Set.mem_range_self i)
    exact ⟨t, congrArg (exteriorPower.ιMulti A q) (funext ht)⟩

/-- General form extensionality, without a polynomial presentation or smoothness assumption. -/
theorem forms_linearMap_ext_general {M : Type*} [AddCommGroup M] [Module R M] (q : ℕ)
    (F G : Forms R A q →ₗ[R] M)
    (h : ∀ (a : A) (t : Fin q → A),
      F (a • exteriorPower.ιMulti A q (fun j => D R A (t j))) =
        G (a • exteriorPower.ιMulti A q (fun j => D R A (t j)))) : F = G := by
  apply LinearMap.ext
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

/-- Pullback of relative forms respects identities for every commutative algebra. -/
theorem formMapOfHom_id_general (q : ℕ) :
    formMapOfHom R A A (AlgHom.id R A) q = LinearMap.id := by
  apply forms_linearMap_ext_general R A q
  intro a t
  simp only [formMapOfHom_smul, formMapOfHom_exact_wedge, AlgHom.id_apply, LinearMap.id_apply]

/-- Pullback of relative forms respects composition for every commutative algebra. -/
theorem formMapOfHom_comp_general (h : A →ₐ[R] B) (g : B →ₐ[R] C) (q : ℕ) :
    (formMapOfHom R B C g q).comp (formMapOfHom R A B h q) =
      formMapOfHom R A C (g.comp h) q := by
  apply forms_linearMap_ext_general R A q
  intro a t
  simp only [LinearMap.comp_apply, formMapOfHom_smul, formMapOfHom_exact_wedge, AlgHom.comp_apply]

section Localization

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable [Algebra A B] [IsScalarTower R A B]

/-- Form restriction, bundled as a linear map over the source coefficient algebra. -/
def formMapAlgebraLinear (q : ℕ) : Forms R A q →ₗ[A] Forms R B q where
  toFun := formMap R A B q
  map_add' := (formMap R A B q).map_add
  map_smul' := formMap_smul R A B q

@[simp]
theorem formMapAlgebraLinear_apply (q : ℕ) (w : Forms R A q) :
    formMapAlgebraLinear R A B q w = formMap R A B q w := rfl

theorem formMapAlgebraLinear_eq (q : ℕ) :
    formMapAlgebraLinear R A B q =
      localizedExteriorMap A B (KaehlerDifferential.map R R A B) q := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  exact (formMap_ιMulti R A B q v).trans (localizedExteriorMap_ιMulti A B _ q v).symm

/-- Relative differential forms commute with arbitrary localizations, in every degree. -/
theorem formMap_isLocalizedModule (S : Submonoid A) [IsLocalization S B] (q : ℕ) :
    IsLocalizedModule S (formMapAlgebraLinear R A B q) := by
  rw [formMapAlgebraLinear_eq]
  exact localizedExterior_isLocalizedModule A B S (KaehlerDifferential.map R R A B) q

end Localization

end Projective.DifferentialForms
