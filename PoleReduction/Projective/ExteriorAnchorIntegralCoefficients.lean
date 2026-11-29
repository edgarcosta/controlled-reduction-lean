import PoleReduction.Projective.ExteriorCoefficientAnchor

/-!
# Integral coefficients of wedges of differences of basis vectors

All coefficients are actual determinants over the original base ring.
Their coefficient-algebra images are exactly the exterior coefficients.
-/

noncomputable section
open scoped BigOperators

namespace Projective.DifferentialForms

universe u v w z
variable (R : Type u) (A : Type v) (M : Type w)
  [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]
  {sigma : Type z} [LinearOrder sigma]

/-- Every exterior coefficient of a wedge of basis differences comes from the base ring. -/
theorem exteriorCoefficient_sub_anchor_integral
    (b : Module.Basis sigma A M) (q : Nat) (i : sigma) (v : Fin q → sigma)
    (s : Set.powersetCard sigma q) :
    ∃ c : R, (b.exteriorPower q).repr
      (exteriorPower.ιMulti A q (fun k => b (v k) - b i)) s = algebraMap R A c := by
  classical
  let m : Matrix (Fin q) (Fin q) R := fun k l =>
    (if Set.powersetCard.ofFinEmbEquiv.symm s l = v k then 1 else 0) -
    (if Set.powersetCard.ofFinEmbEquiv.symm s l = i then 1 else 0)
  refine ⟨m.det, ?_⟩
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    RingHom.map_det]
  congr 1
  ext k l
  change b.coord (Set.powersetCard.ofFinEmbEquiv.symm s l) (b (v k) - b i) =
    algebraMap R A (m k l)
  simp [m, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]

end Projective.DifferentialForms
