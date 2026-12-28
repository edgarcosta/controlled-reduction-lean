import Mathlib.Algebra.Category.ModuleCat.Basic

/-! # Evaluation in equal module categories

The coefficient type, ring structure, and module objects are identified before
evaluating a module morphism.
-/

set_option autoImplicit false

open CategoryTheory

universe u v

namespace Projective.ToricLogModuleEvaluationTransport

/-- Module morphism evaluation respects heterogeneous equality of the
coefficient rings, module objects, morphisms, and input elements. -/
theorem hom_apply_heq
    {R R' : Type u} [rR : Ring R] [rR' : Ring R']
    {M N : ModuleCat.{v} R} {M' N' : ModuleCat.{v} R'}
    (f : M ⟶ N) (f' : M' ⟶ N')
    (hR : R = R') (hr : HEq rR rR')
    (hM : HEq M M') (hN : HEq N N') (hf : HEq f f')
    (z : M) (z' : M') (hz : HEq z z') :
    HEq (f z) (f' z') := by
  cases hR
  cases hr
  cases hM
  cases hN
  cases hf
  cases hz
  rfl

#print axioms hom_apply_heq

end Projective.ToricLogModuleEvaluationTransport
