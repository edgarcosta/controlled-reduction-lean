import PoleReduction.Projective.AmbientTotalComparison

/-! # Integral projective de Rham cohomology
Weight-zero reduction splits total cohomology into the computed Hodge rows.
For every commutative ring, one generator survives in even degrees from zero to twice the dimension.
-/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.Hypersurface.AmbientCechTotal

open AmbientCechHodge
universe u
variable (R : Type u) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

theorem point_total_eq_zero (a q : Nat) (h : 0 < a + q)
    (x : AmbientStandardCechTotalForms R 0 a q) : x = 0 := by
  induction q generalizing a with
  | zero => exact ambientStandardCechForms_eq_zero_of_dimension_lt R 0 a 0 (by omega) x
  | succ q ih =>
      apply Prod.ext
      · funext I
        exact standardIntersectionForm_eq_zero_of_dim_lt R 0 I.val (q + 1) (by omega) (x.1 I)
      · exact ih (a + 1) (by omega) x.2

def pointTotalHomologyEquiv : R ≃ₗ[R] (ambientStandardCechTotalComplex R 0 0).homology 0 := by
  let C := ambientStandardCechTotalComplex R 0 0
  have hd : C.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact point_total_eq_zero R 0 1 (by omega) _
  let e : LinearMap.ker (C.d 0 1).hom ≃ₗ[R] C.X 0 :=
    LinearEquiv.ofBijective (LinearMap.ker (C.d 0 1).hom).subtype
      ⟨Subtype.val_injective, fun x => ⟨⟨x, by rw [hd]; rfl⟩, rfl⟩⟩
  exact (LinearEquiv.ofBijective (pointConstantRow R) (pointConstantRow_bijective R)).trans
    (e.symm.trans (zeroHomologyIso R C).toLinearEquiv.symm)

end Projective.Hypersurface.AmbientCechTotal

namespace Projective.Hypersurface
open Module AmbientCechHodge AmbientCechTotal

theorem exists_basis_ambientStandardCechTotal_homology (R : Type*) [CommRing R] (N r : Nat) :
    Nonempty (Basis (Fin (if Even r ∧ r<=2*N then 1 else 0)) R
      ((ambientStandardCechTotalComplex R N 0).homology r)) := by
  classical
  cases N with
  | zero =>
      cases r with
      | zero =>
          exact ⟨by simpa using (Basis.singleton (Fin 1) R).map (pointTotalHomologyEquiv R)⟩
      | succ r =>
          have hx : IsZero ((ambientStandardCechTotalComplex R 0 0).X (r + 1)) := by
            apply ModuleCat.isZero_iff_subsingleton.mpr
            apply subsingleton_of_forall_eq 0
            exact point_total_eq_zero R 0 (r + 1) (by omega)
          exact ⟨by simpa using (emptyBasis_of_isZero R _
            (HomologicalComplex.ExactAt.of_isZero hx).isZero_homology)⟩
  | succ n =>
      obtain ⟨B⟩ := diagonalBasis R n 0 r
      exact ⟨by simpa only [horizontalDiagonalRank_zero] using B.map (totalHomologyEquiv R n r)⟩

end Projective.Hypersurface
