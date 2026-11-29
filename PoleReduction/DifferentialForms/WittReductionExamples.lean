import PoleReduction.DifferentialForms.IntegralReductionSplitting
import PoleReduction.DifferentialForms.KoszulHilbertExamples

/-! # A Witt-vector pole step with a nonunit pole index -/

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace Projective.DifferentialForms.Examples

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev W3 := WittVector 3 (ZMod 3)
abbrev P3 := MvPolynomial (Fin 3) W3

def quartic : P3 := Koszul.Examples.fermatPolynomial W3 3 4

theorem quartic_homogeneous : quartic.IsHomogeneous 4 :=
  Koszul.Examples.fermatPolynomial_homogeneous W3 3 4

theorem quartic_residue_coordinate_powers (i : Fin 3) :
    ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range fun j =>
      pderiv j (map WittVector.constantCoeff quartic)) := by
  have he : map WittVector.constantCoeff quartic =
      Koszul.Examples.fermatPolynomial (ZMod 3) 3 4 := by
    simp [quartic, Koszul.Examples.fermatPolynomial]
  rw [he]
  exact Koszul.Examples.fermat_coordinate_powers (ZMod 3) 3 4 (by decide) i

theorem quartic_integral_linear_splitting :
    Nonempty (Koszul.HomogeneousSplitting (fun i => pderiv i quartic)
      3 (fun _ => quartic_homogeneous.pderiv) 13) := by
  exact Koszul.witt_homogeneousSplitting_nonempty quartic quartic_homogeneous
    quartic_residue_coordinate_powers 13 (by decide)

theorem four_isUnit : IsUnit (4 : W3) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h : (4 : W3).coeff 0 = (4 : ZMod 3) :=
    map_ofNat (WittVector.constantCoeff : W3 →+* ZMod 3) 4
  rw [h]
  decide

theorem pole_index_three_not_isUnit : ¬IsUnit (3 : W3) :=
  (WittVector.irreducible 3).not_isUnit

theorem exists_inverse_four : ∃ c : W3, 4 * c = 1 := by
  obtain ⟨u, hu⟩ := four_isUnit
  refine ⟨↑u⁻¹, ?_⟩
  rw [← hu, Units.mul_inv]

def quarticCoefficients (c : W3) : Fin 3 → P3 :=
  Pi.single 0 (C c * X 0 ^ 10)

theorem quartic_decomposition (c : W3) (hc : 4 * c = 1) :
    ∑ i, quarticCoefficients c i * pderiv i quartic = X 0 ^ 13 := by
  have hcP : (C (4 : W3) : P3) * C c = 1 := by
    simpa only [map_mul, map_one] using congrArg (C (σ := Fin 3)) hc
  suffices he : (C c : P3) * X 0 ^ 10 * (C (4 : W3) * X 0 ^ 3) = X 0 ^ 13 by
    simpa [quartic, Koszul.Examples.pderiv_fermatPolynomial,
      quarticCoefficients, Fin.sum_univ_succ] using he
  calc
    (C c : P3) * X 0 ^ 10 * (C (4 : W3) * X 0 ^ 3) =
        (C (4 : W3) * C c) * X 0 ^ 13 := by ring
    _ = X 0 ^ 13 := by rw [hcP, one_mul]

theorem quartic_divergence (c : W3) :
    numeratorDivergence W3 (quarticCoefficients c) = C (10 * c) * X 0 ^ 9 := by
  simp [numeratorDivergence, quarticCoefficients, Fin.sum_univ_succ, map_ofNat]
  ring

/-- The factor 3 remains visible over W(F_3), while the coefficient 10/4
of the new numerator is integral. -/
theorem quartic_nonunit_pole_step (A : Type*) [CommRing A] [Algebra W3 A]
    [Algebra P3 A] [IsScalarTower W3 P3 A] [IsLocalization.Away quartic A]
    (c : W3) (hc : 4 * c = 1) :
    3 • (exactDifferentialSpan W3 A 2).mkQ
        (poleForm W3 A (IsLocalization.Away.invSelf (S := A) quartic) (X 0 ^ 13) 4) =
      (exactDifferentialSpan W3 A 2).mkQ
        (poleForm W3 A (IsLocalization.Away.invSelf (S := A) quartic)
          (C (10 * c) * X 0 ^ 9) 3) := by
  simpa only [quartic_divergence] using
    localized_polynomial_pole_reduction W3 A quartic (X 0 ^ 13)
      (quarticCoefficients c) (quartic_decomposition c hc) 3

end Projective.DifferentialForms.Examples
