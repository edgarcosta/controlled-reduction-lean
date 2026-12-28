import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Transport of sheaf morphism evaluations between equal endpoints

The evaluations retain their original source and target objects while the
equalities of those objects are eliminated in an abstract setting.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite

namespace Projective.ToricLogSectionEndpointTransport

/-- Evaluating corresponding sheaf morphisms at corresponding sections preserves
heterogeneous equality. -/
theorem hom_app_apply_heq {X : Scheme} {M N M' N' : X.Modules}
    (f : M ⟶ N) (f' : M' ⟶ N') (hM : M = M') (hN : N = N')
    (hf : HEq f f') (U : X.Opensᵒᵖ)
    (z : M.val.obj U) (z' : M'.val.obj U) (hz : HEq z z') :
    HEq (f.val.app U z) (f'.val.app U z') := by
  cases hM
  cases hN
  cases hf
  cases hz
  rfl

#print axioms hom_app_apply_heq

/-- Evaluation of a composite, allowing both factors and all three module
objects to retain their original presentations. -/
theorem comp_app_apply_heq {X : Scheme} {M N P M' N' P' : X.Modules}
    (f : M ⟶ N) (g : N ⟶ P) (f' : M' ⟶ N') (g' : N' ⟶ P')
    (hM : M = M') (hN : N = N') (hP : P = P')
    (hf : HEq f f') (hg : HEq g g') (U : X.Opensᵒᵖ)
    (z : M.val.obj U) (z' : M'.val.obj U) (hz : HEq z z') :
    HEq ((f ≫ g).val.app U z) (g'.val.app U (f'.val.app U z')) := by
  cases hM
  cases hN
  cases hP
  cases hf
  cases hg
  cases hz
  rfl

#print axioms comp_app_apply_heq

/-- Evaluation also respects an equality of the underlying schemes. -/
theorem hom_app_apply_heq_scheme {X X' : Scheme}
    {M N : X.Modules} {M' N' : X'.Modules}
    (f : M ⟶ N) (f' : M' ⟶ N') (hX : X = X')
    (hM : HEq M M') (hN : HEq N N') (hf : HEq f f')
    (U : X.Opensᵒᵖ) (U' : X'.Opensᵒᵖ) (hU : HEq U U')
    (z : M.val.obj U) (z' : M'.val.obj U') (hz : HEq z z') :
    HEq (f.val.app U z) (f'.val.app U' z') := by
  cases hX
  cases hM
  cases hN
  cases hf
  cases hU
  cases hz
  rfl

#print axioms hom_app_apply_heq_scheme

end Projective.ToricLogSectionEndpointTransport
