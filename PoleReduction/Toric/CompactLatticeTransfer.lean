import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Algebra.Basic

/-! # Transfer of a clearing exponent through a lattice comparison -/

set_option autoImplicit false

namespace Submodule
theorem pow_smul_mem_of_lattice_comparison {R K H : Type*} [CommRing R] [Field K]
    [Algebra R K] [AddCommGroup H] [Module K H] [Module R H] [IsScalarTower R K H]
    (L LV : Submodule R H) (V : Submodule K H) (p e b : Nat)
    (hcomp : ∀ x ∈ L, x ∈ V -> (p : R)^b • x ∈ LV)
    (x : H) (hx : x ∈ V) (hclear : (p : R)^e • x ∈ L) :
    (p : R)^(e+b) • x ∈ LV := by
  have hV : (p : R)^e • x ∈ V := V.smul_of_tower_mem ((p : R)^e) hx
  have h := hcomp _ hclear hV
  simpa only [pow_add, mul_smul, Nat.add_comm e b] using h

end Submodule
