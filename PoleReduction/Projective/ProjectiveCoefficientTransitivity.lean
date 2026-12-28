import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Detecting coefficient isomorphisms through an integral model

Scalar extension along a composite identifies with iterated scalar extension.
Consequently, if the two maps out of one coefficient model are isomorphisms,
the intervening coefficient map is an isomorphism as soon as its values on
the tensor generators agree.  This is a statement about the actual maps;
no choice of bases or replacement of those maps is involved.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace Projective.GeometricCohomology.ProjectiveCoefficientTransitivity

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]

private def scalarCompIso (a : A →+* R) (b : R →+* S) (c : A →+* S)
    (h : b.comp a = c) (M : ModuleCat A) :
    (ModuleCat.extendScalars c).obj M ≅
      (ModuleCat.extendScalars b).obj ((ModuleCat.extendScalars a).obj M) := by
  subst c
  exact (ModuleCat.extendScalarsComp a b).app M

private theorem scalarCompIso_one (a : A →+* R) (b : R →+* S) (c : A →+* S)
    (h : b.comp a = c) (M : ModuleCat A) (x : M) :
    (scalarCompIso a b c h M).hom ((1 : S) ⊗ₜ[A, c] x) =
      (1 : S) ⊗ₜ[R, b] ((1 : R) ⊗ₜ[A, a] x) := by
  subst c
  exact ModuleCat.extendScalarsComp_hom_app_one_tmul a b M x

/-- Two coefficient isomorphisms out of a common model detect the intervening
coefficient isomorphism, using only its values on tensor generators. -/
theorem isIso_of_composite (a : A →+* R) (b : R →+* S) (c : A →+* S)
    (h : b.comp a = c) (M : ModuleCat A) (N : ModuleCat R) (P : ModuleCat S)
    (f : (ModuleCat.extendScalars a).obj M ⟶ N)
    (g : (ModuleCat.extendScalars b).obj N ⟶ P)
    (k : (ModuleCat.extendScalars c).obj M ⟶ P)
    [IsIso f] [IsIso k]
    (hk : ∀ x : M,
      g ((1 : S) ⊗ₜ[R, b] (f ((1 : R) ⊗ₜ[A, a] x))) =
        k ((1 : S) ⊗ₜ[A, c] x)) : IsIso g := by
  let e := scalarCompIso a b c h M
  have he : e.hom ≫ (ModuleCat.extendScalars b).map f ≫ g = k := by
    apply ((ModuleCat.extendRestrictScalarsAdj c).homEquiv _ _).injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change g ((ModuleCat.extendScalars b).map f
      (e.hom ((1 : S) ⊗ₜ[A, c] x))) = k ((1 : S) ⊗ₜ[A, c] x)
    rw [scalarCompIso_one, ModuleCat.ExtendScalars.map_tmul]
    exact hk x
  exact IsIso.of_isIso_fac_left (f := e.hom ≫ (ModuleCat.extendScalars b).map f)
    (g := g) (by simpa only [Category.assoc] using he)

end Projective.GeometricCohomology.ProjectiveCoefficientTransitivity
