import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Evaluation of corresponding sheaf isomorphisms

The hom projection and its section evaluation are formed only after the
underlying schemes, module objects, and isomorphisms have been identified.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite

namespace Projective.ToricLogIsoSectionTransport

/-- Corresponding sheaf isomorphisms have corresponding evaluations on sections. -/
theorem iso_hom_app_apply_heq_scheme {X X' : Scheme}
    {M N : X.Modules} {M' N' : X'.Modules}
    (e : M ≅ N) (e' : M' ≅ N') (hX : X = X')
    (hM : HEq M M') (hN : HEq N N') (he : HEq e e')
    (U : X.Opensᵒᵖ) (U' : X'.Opensᵒᵖ) (hU : HEq U U')
    (z : M.val.obj U) (z' : M'.val.obj U') (hz : HEq z z') :
    HEq (e.hom.val.app U z) (e'.hom.val.app U' z') := by
  cases hX
  cases hM
  cases hN
  cases he
  cases hU
  cases hz
  rfl

#print axioms iso_hom_app_apply_heq_scheme

end Projective.ToricLogIsoSectionTransport
