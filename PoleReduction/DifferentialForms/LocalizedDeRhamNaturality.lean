import PoleReduction.DifferentialForms.LocalizedDeRhamComplex
import PoleReduction.DifferentialForms.KaehlerFormMaps

/-! # Functoriality of the localized de Rham differential -/

noncomputable section
open scoped BigOperators
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

universe u v
variable (R : Type u) (A B : Type v) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  {σ τ : Type*} [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  [Algebra (MvPolynomial τ R) B] [IsScalarTower R (MvPolynomial τ R) B]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (g : MvPolynomial τ R) [IsLocalization.Away g B]

/-- Pullback of actual forms commutes with the exterior derivative. -/
theorem formMap_exteriorDerivative (q : ℕ) (w : Forms R A q) :
    formMap R A B (q + 1) (exteriorDerivative R A f q w) =
      exteriorDerivative R B g q (formMap R A B q w) := by
  classical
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
  rw [hb, exteriorDerivative_smul_exact_wedge, formMap_smul]
  simp only [formMap_ιMulti, KaehlerDifferential.map_D]
  rw [exteriorDerivative_smul_exact_wedge]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [KaehlerDifferential.map_D]

/-- The actual pullback maps define a map of de Rham cochain complexes. -/
def localizedDeRhamMap : localizedDeRhamComplex R A f ⟶ localizedDeRhamComplex R B g :=
  CochainComplex.ofHom (fun q => ModuleCat.ofHom (formMap R A B q)) (fun q => by
    rw [localizedDeRhamComplex_d, localizedDeRhamComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    exact (formMap_exteriorDerivative R A B f g q w).symm)

end Projective.DifferentialForms
