import PoleReduction.DifferentialForms.JacobianIdeal
import PoleReduction.DifferentialForms.WittChartReduction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Integral homogeneous splittings from projective smoothness -/

noncomputable section
open MvPolynomial AlgebraicGeometry

namespace Projective.Hypersurface

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
  {n d : ℕ}

omit [PerfectRing K p] in
/-- Smoothness of the actual projective divisor supplies positive coordinate
powers in the residue Jacobian ideal, provided p does not divide the degree. -/
theorem witt_coordinate_powers_of_smooth
    (f : Coordinates (WittVector p K) n) (hf : f.IsHomogeneous d) (h0 : f ≠ 0)
    [Smooth (divisorToBase (WittVector p K) n f hf)] (hd : ¬p ∣ d)
    (i : Fin (n + 1)) :
    ∃ e : ℕ, 0 < e ∧ X i ^ e ∈ jacobianIdeal K n (map WittVector.constantCoeff f) :=
  coordinate_powers_mem_jacobian_of_smooth (WittVector p K) n f hf h0
    (L := AlgebraicClosure K) WittVector.constantCoeff
    ((CharP.cast_eq_zero_iff (AlgebraicClosure K) p d).not.mpr hd) i

/-- The numerator map has a fixed integral linear right inverse above the
Jacobian cutoff, with residue-field containment now derived from smoothness. -/
theorem witt_homogeneousSplitting_of_smooth
    (f : Coordinates (WittVector p K) n) (hf : f.IsHomogeneous d) (h0 : f ≠ 0)
    [Smooth (divisorToBase (WittVector p K) n f hf)] (hd : ¬p ∣ d)
    (m : ℕ) (hm : (n + 1) * (d - 2) < m) :
    Nonempty (Koszul.HomogeneousSplitting
      (fun i => pderiv i f) (d - 1) (fun _ => hf.pderiv) m) := by
  apply Koszul.witt_homogeneousSplitting_nonempty f hf _ m hm
  intro i
  obtain ⟨e, _, he⟩ := witt_coordinate_powers_of_smooth f hf h0 hd i
  exact ⟨e, he⟩

end Projective.Hypersurface
