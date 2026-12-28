import Mathlib.AlgebraicGeometry.Modules.Tilde
import PoleReduction.DifferentialForms.CommonResidue.LogCotangent

/-!
# Transport of the top-section presentation

Equal module objects give heterogeneously equal evaluations of their
top-section presentations, before those presentations are unfolded.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

namespace Projective.ToricLogModuleIsoTransport

universe u

/-- Evaluate the top-section isomorphism after identifying its source module. -/
theorem tilde_isoTop_hom_apply_heq {R : CommRingCat.{u}}
    (M M' : ModuleCat.{u} R) (hM : M = M')
    (z : M) (z' : M') (hz : HEq z z') :
    HEq ((tilde.isoTop (R := R) M).hom z)
      ((tilde.isoTop (R := R) M').hom z') := by
  cases hM
  cases hz
  rfl

/-- Compare a native presentation with the common logarithmic module, keeping
its scalar and module instances abstract until specialization. -/
theorem tilde_isoTop_logCotangent_hom_apply_heq
    (R A : Type u) [rR : CommRing R] [rA : CommRing A] [alg : Algebra R A]
    {I : Type u} (y : I → A) (M : ModuleCat.{u} A)
    (hM : M = ModuleCat.of A (Projective.CommonResidue.LogCotangent R A y))
    (z : M) (z' : Projective.CommonResidue.LogCotangent R A y) (hz : HEq z z') :
    HEq ((tilde.isoTop (R := CommRingCat.of A) M).hom z)
      ((tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (Projective.CommonResidue.LogCotangent R A y))).hom z') := by
  cases hM
  cases hz
  rfl

/-- Transport a logarithmic generator with its canonical module instances
and its constructor formed before specialization. -/
theorem tilde_isoTop_logCotangent_dlog_hom_apply_heq
    (R A : Type u) [rR : CommRing R] [rA : CommRing A] [alg : Algebra R A]
    {I : Type u} (y : I → A) (M : ModuleCat.{u} A)
    (hM : M = ModuleCat.of A (Projective.CommonResidue.LogCotangent R A y))
    (z : M) (a : I) (hz : HEq z (Projective.CommonResidue.LogCotangent.dlog R A y a)) :
    HEq ((tilde.isoTop (R := CommRingCat.of A) M).hom z)
      ((tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (Projective.CommonResidue.LogCotangent R A y))).hom
          (Projective.CommonResidue.LogCotangent.dlog R A y a)) := by
  cases hM
  cases hz
  rfl

#print axioms tilde_isoTop_hom_apply_heq
#print axioms tilde_isoTop_logCotangent_hom_apply_heq
#print axioms tilde_isoTop_logCotangent_dlog_hom_apply_heq

end Projective.ToricLogModuleIsoTransport
