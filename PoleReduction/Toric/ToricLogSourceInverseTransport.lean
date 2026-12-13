import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.ExteriorPower

/-!
# Evaluation of the character source presentation

Inverse isomorphisms are compared before their section maps are formed.
The tensor generator is constructed while its scalar instances are abstract.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

namespace Projective.ToricLogSourceInverseTransport

/-- Corresponding inverse isomorphisms have corresponding section evaluations. -/
theorem iso_inv_app_apply_heq_scheme {X X' : Scheme}
    {M N : X.Modules} {M' N' : X'.Modules}
    (e : M ≅ N) (e' : M' ≅ N') (hX : X = X')
    (hM : HEq M M') (hN : HEq N N') (he : HEq e e')
    (U : X.Opensᵒᵖ) (U' : X'.Opensᵒᵖ) (hU : HEq U U')
    (z : N.val.obj U) (z' : N'.val.obj U') (hz : HEq z z') :
    HEq (e.inv.val.app U z) (e'.inv.val.app U' z') := by
  cases hX
  cases hM
  cases hN
  cases he
  cases hU
  cases hz
  rfl

/-- The top-section presentation respects the canonical tensor generator of
the unchanged exterior character module. -/
theorem tilde_isoTop_character_generator_hom_apply_heq
    (R A : Type) [rR : CommRing R] [rA : CommRing A] [alg : Algebra R A]
    {s : Type} (q : Nat) (M : ModuleCat A)
    (hM : M = ModuleCat.of A (A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))
    (z : M) (u : Fin q → s → ℤ)
    (hz : HEq z ((1 : A) ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u))) :
    HEq ((tilde.isoTop (R := CommRingCat.of A) M).hom z)
      ((tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))).hom
          ((1 : A) ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u))) := by
  cases hM
  cases hz
  rfl

#print axioms iso_inv_app_apply_heq_scheme
#print axioms tilde_isoTop_character_generator_hom_apply_heq

end Projective.ToricLogSourceInverseTransport
