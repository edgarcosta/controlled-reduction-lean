import PoleReduction.DifferentialForms.ChartGeometry
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! # Coordinate charts on the projective complement -/

noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

namespace Projective.Hypersurface
universe u
variable (R : Type u) [CommRing R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
theorem charts_cover : (⨆ i, chart R n i) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top' (grading R n) (X : Fin (n + 1) → Coordinates R n)
    (fun i => ⟨1, isHomogeneous_X R i⟩)
  apply top_unique
  intro f _
  induction f using MvPolynomial.induction_on with
  | C r =>
    exact (Algebra.adjoin (grading R n 0)
      (Set.range (X : Fin (n + 1) → Coordinates R n))).algebraMap_mem (constants R n r)
  | add f g hf hg => exact Subalgebra.add_mem _ (hf (by trivial)) (hg (by trivial))
  | mul_X f i hf => exact Subalgebra.mul_mem _ (hf (by trivial)) (Algebra.subset_adjoin ⟨i, rfl⟩)

set_option backward.isDefEq.respectTransparency false in
theorem chart_preimage_complement {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (hd : 0 < d) (i : Fin (n + 1)) :
    Proj.awayι (grading R n) (X i) (isHomogeneous_X R i) (by decide) ⁻¹ᵁ
      complementOpen R n f = PrimeSpectrum.basicOpen (chartEquation R n f hf i) := by
  simpa only [complementOpen, Away.isLocalizationElem, pow_one, chartEquation] using
    Proj.awayι_preimage_basicOpen (𝒜 := grading R n) (isHomogeneous_X R i)
      (by decide : 0 < (1 : ℕ)) hf hd

instance chartZeroMap_quasiCompact {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) : QuasiCompact (chartZeroMap R n f hf i) := by
  dsimp [chartZeroMap]
  infer_instance

end Projective.Hypersurface
