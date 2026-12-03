import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Int.ModEq
import Lean.Elab.Tactic.Omega

/-!
# Integer reconstruction from a residue

The centered representative recovers an integer `x` from its residue modulo `m`
when `|x| <= c` and `2 * c < m`. This is the uniqueness step in coefficient recovery.
-/

noncomputable section
set_option autoImplicit false

namespace Projective.FrobeniusPrecision

def centeredRepresentative (m : Nat) (a : Int) : Int := (a + (m : Int)/2) % m - (m : Int)/2

theorem centeredRepresentative_eq_of_congr_of_abs_le (m : Nat) (hm : 0 < m) (a x c : Int)
    (hc : 0 <= c) (hx : |x| <= c) (hsize : 2*c < m)
    (hcong : (m : Int) ∣ a-x) : centeredRepresentative m a = x := by
  have hres : a % (m : Int) = x % (m : Int) := by
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hcong)
  have hshift : (a + (m : Int) / 2) % m = (x + (m : Int) / 2) % m := by
    exact (show Int.ModEq (m : Int) a x from hres).add_right _
  have hx' := abs_le.mp hx
  have hrange : 0 <= x + (m : Int) / 2 ∧ x + (m : Int) / 2 < m := by omega
  rw [centeredRepresentative, hshift, Int.emod_eq_of_lt hrange.1 hrange.2]
  omega

end Projective.FrobeniusPrecision
