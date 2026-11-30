import PoleReduction.DifferentialForms.LocalizedDifferentialBasis
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! # Differentiating exterior-form coefficients in a fixed basis -/

noncomputable section
set_option maxSynthPendingDepth 8
open scoped BigOperators
open KaehlerDifferential

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {σ : Type*} [LinearOrder σ]

/-- Apply a coefficient derivation in the exterior basis induced by b. -/
def exteriorCoefficientDerivative (b : Module.Basis σ A Ω[A⁄R])
    (δ : Derivation R A A) (q : ℕ) : Forms R A q →ₗ[R] Forms R A q where
  toFun w := (b.exteriorPower q).repr.symm
    (Finsupp.mapRange δ (map_zero δ) ((b.exteriorPower q).repr w))
  map_add' w z := by
    apply (b.exteriorPower q).repr.injective
    simp only [map_add, LinearEquiv.apply_symm_apply]
    ext s
    simp
  map_smul' r w := by
    change (b.exteriorPower q).repr.symm
        (Finsupp.mapRange δ (map_zero δ)
          ((b.exteriorPower q).repr ((algebraMap R A r) • w))) =
      (algebraMap R A r) • (b.exteriorPower q).repr.symm
        (Finsupp.mapRange δ (map_zero δ) ((b.exteriorPower q).repr w))
    apply (b.exteriorPower q).repr.injective
    simp only [map_smul, LinearEquiv.apply_symm_apply]
    ext s
    simpa only [Finsupp.mapRange_apply, Finsupp.smul_apply, Algebra.smul_def, smul_eq_mul,
      Algebra.algebraMap_self, RingHom.id_apply]
      using δ.map_smul r (((b.exteriorPower q).repr w) s)

theorem exteriorCoefficientDerivative_smul_basis (b : Module.Basis σ A Ω[A⁄R])
    (δ : Derivation R A A) (q : ℕ) (a : A) (s : Set.powersetCard σ q) :
    exteriorCoefficientDerivative R A b δ q (a • b.exteriorPower q s) =
      δ a • b.exteriorPower q s := by
  classical
  apply (b.exteriorPower q).repr.injective
  simp only [exteriorCoefficientDerivative, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.apply_symm_apply, map_smul, Module.Basis.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.mapRange_single]

theorem exteriorCoefficientDerivative_smul_coordinateWedge
    (b : Module.Basis σ A Ω[A⁄R]) (δ : Derivation R A A)
    (q : ℕ) (a : A) (v : Fin q → σ) :
    exteriorCoefficientDerivative R A b δ q
        (a • exteriorPower.ιMulti A q (b ∘ v)) =
      δ a • exteriorPower.ιMulti A q (b ∘ v) := by
  classical
  by_cases hv : Function.Injective v
  · have hc : (Finset.image v Finset.univ).card = q :=
      (Finset.card_image_of_injective Finset.univ hv).trans (Finset.card_fin q)
    let s : Set.powersetCard σ q := ⟨Finset.image v Finset.univ, hc⟩
    let e : Equiv.Perm (Fin q) :=
      (Finset.orderIsoOfFin (Finset.image v Finset.univ) hc).toEquiv.trans
        ((Set.equivOfEq Fintype.coe_image_univ).trans (Equiv.ofInjective v hv).symm)
    have hs : exteriorPower.ιMulti A q ((b ∘ v) ∘ e) = b.exteriorPower q s := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, Function.comp_assoc]
      congr 1
      ext i
      simp [e, s, Equiv.apply_ofInjective_symm]
      rfl
    have h := (exteriorPower.ιMulti A q).map_congr_perm (b ∘ v) e
    rw [hs] at h
    rw [h, smul_comm a (Equiv.Perm.sign e), map_zsmul_unit,
      exteriorCoefficientDerivative_smul_basis, smul_comm]
  · have hz : exteriorPower.ιMulti A q (b ∘ v) = 0 :=
      AlternatingMap.map_eq_zero_of_not_injective _ _
        (fun h => hv (Function.Injective.of_comp h))
    simp [hz]

theorem exteriorCoefficientDerivative_smul [Finite σ]
    (b : Module.Basis σ A Ω[A⁄R]) (δ : Derivation R A A)
    (q : ℕ) (a : A) (w : Forms R A q) :
    exteriorCoefficientDerivative R A b δ q (a • w) =
      δ a • w + a • exteriorCoefficientDerivative R A b δ q w := by
  classical
  let := Fintype.ofFinite σ
  conv_lhs => rw [← (b.exteriorPower q).sum_repr w]
  conv_rhs => rw [← (b.exteriorPower q).sum_repr w]
  simp only [Finset.smul_sum, map_sum, smul_smul, exteriorCoefficientDerivative_smul_basis,
    Derivation.leibniz, smul_eq_mul, add_smul, Finset.sum_add_distrib]
  simp only [mul_comm]
  exact add_comm _ _

end Projective.DifferentialForms
