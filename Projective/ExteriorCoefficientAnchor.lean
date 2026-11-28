import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Exterior coefficients away from an anchor coordinate

Subtracting an anchor-basis component from each factor leaves every exterior
coefficient not containing that anchor unchanged. This is the coefficient
identity for actual projective chart coordinate differentials on a torus.
-/

noncomputable section
open scoped BigOperators

namespace Projective.DifferentialForms

universe u v w
variable (A : Type u) [CommRing A] (M : Type v) [AddCommGroup M] [Module A M]
  {ι : Type w} [LinearOrder ι]

/-- Coefficients of wedges avoiding an anchor ignore every anchor-column correction. -/
theorem exteriorCoefficient_sub_anchor (b : Module.Basis ι A M) (q : Nat)
    (i : ι) (s : Set.powersetCard ι q) (hi : i ∉ s.val)
    (v : Fin q → M) (c : Fin q → A) :
    (b.exteriorPower q).repr
        (exteriorPower.ιMulti A q (fun k => v k - c k • b i)) s =
      (b.exteriorPower q).repr (exteriorPower.ιMulti A q v) s := by
  rw [exteriorPower.basis_repr_apply, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti]
  congr 1
  ext k l
  have hl : Set.powersetCard.ofFinEmbEquiv.symm s l ∈ s.val :=
    Finset.orderEmbOfFin_mem s.val s.property l
  have hne : Set.powersetCard.ofFinEmbEquiv.symm s l ≠ i :=
    fun he => hi (he ▸ hl)
  simp [Module.Basis.coord_apply, hne]

/-- Scalar chart ratios factor out of the same actual exterior coefficient. -/
theorem exteriorCoefficient_smul_sub_anchor (b : Module.Basis ι A M) (q : Nat)
    (i : ι) (s : Set.powersetCard ι q) (hi : i ∉ s.val)
    (v : Fin q → M) (c t : Fin q → A) :
    (b.exteriorPower q).repr
        (exteriorPower.ιMulti A q (fun k => t k • (v k - c k • b i))) s =
      (∏ k, t k) * (b.exteriorPower q).repr (exteriorPower.ιMulti A q v) s := by
  rw [AlternatingMap.map_smul_univ, map_smul, Finsupp.smul_apply]
  change (∏ k, t k) * _ = _
  rw [exteriorCoefficient_sub_anchor A M b q i s hi v c]

end Projective.DifferentialForms
