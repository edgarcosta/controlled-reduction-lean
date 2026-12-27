import PoleReduction.Projective.AmbientHodgeComparison
import PoleReduction.Projective.StandardIntersectionFunctionWeights

/-! # Integral projective Hodge rows
Over every commutative ring, the rows have rank one when a = b <= N and rank zero otherwise.
Euler connecting maps give the induction; projective dimension zero is computed directly.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators
open CategoryTheory CategoryTheory.Limits
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.Hypersurface.AmbientCechHodge

universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

def emptyBasis_of_isZero (M : ModuleCat R) (h : IsZero M) : Module.Basis (Fin 0) R M := by
  letI := ModuleCat.subsingleton_of_isZero h
  exact Module.Basis.empty _

theorem horizontalBasis (b : Nat) (hb : b ≤ n) (a : Nat) :
    Nonempty (Module.Basis (Fin (if a = b then 1 else 0)) R
      ((horizontalZeroWeightComplex R n b).homology a)) := by
  induction b generalizing a with
  | zero =>
      cases a with
      | zero =>
          exact ⟨by
            simpa using
              (Module.Basis.singleton (Fin 1) R).map
                (horizontalZeroWeightHomology_zero_zero_equiv R n)⟩
      | succ a =>
          have he : (horizontalZeroWeightComplex R n 0).ExactAt (a + 1) := by
            rw [HomologicalComplex.exactAt_iff' _ a (a + 1) (a + 2) (by simp) (by simp)]
            apply (ShortComplex.moduleCat_exact_iff _).mpr
            intro x hx
            change (horizontalZeroWeightComplex R n 0).d (a + 1) (a + 2) x = 0 at hx
            rw [submoduleCechComplex_d] at hx
            obtain ⟨y, hy⟩ := standardLaurentSupportedCech_exact R n 0 (Nat.zero_le _) a x hx
            refine ⟨y, ?_⟩
            change (horizontalZeroWeightComplex R n 0).d a (a + 1) y = x
            rw [submoduleCechComplex_d]
            exact hy
          exact ⟨by simpa using emptyBasis_of_isZero R _ he.isZero_homology⟩
  | succ b ih =>
      cases a with
      | zero =>
          exact ⟨by simpa using (emptyBasis_of_isZero R _
            (horizontalZeroWeightComplex_exactAt_zero R n (b + 1) (by omega) hb).isZero_homology)⟩
      | succ a =>
          obtain ⟨B⟩ := ih (by omega) a
          exact ⟨by simpa only [Nat.succ.injEq] using
            (B.map (horizontalHomologyShiftIso R n b hb a).toLinearEquiv)⟩

set_option backward.isDefEq.respectTransparency false in
-- The constant zero-form map must unfold the induced scalar actions.
def pointConstant (I : StandardIntersectionIndex 0) :
    R →ₗ[R] Forms R (StandardIntersectionRing R 0 I.val) 0 :=
  (LinearMap.restrictScalars R
    (exteriorPower.zeroEquiv (StandardIntersectionRing R 0 I.val)
      (KaehlerDifferential R (StandardIntersectionRing R 0 I.val))).symm.toLinearMap).comp
        (Algebra.linearMap R (StandardIntersectionRing R 0 I.val))

theorem pointConstant_laurent (I : StandardIntersectionIndex 0) (c : R) :
    standardIntersectionZeroFormToLaurent R 0 I (pointConstant R I c) =
      algebraMap R (CHK.LaurentRing (ι := Fin 1) R) c := by
  change standardIntersectionToLaurent R 0 I.val
    (exteriorPower.zeroEquiv _ _ ((exteriorPower.zeroEquiv _ _).symm (algebraMap R _ c))) = _
  rw [LinearEquiv.apply_symm_apply, AlgHom.commutes]

theorem pointConstant_bijective (I : StandardIntersectionIndex 0) :
    Function.Bijective (pointConstant R I) := by
  constructor
  · intro c d h
    have he := congrArg (fun w => (standardIntersectionZeroFormToLaurent R 0 I w).coeff 0) h
    rw [pointConstant_laurent, pointConstant_laurent] at he
    simpa using he
  · intro w
    let f := standardIntersectionZeroFormToLaurent R 0 I w
    have hf : LaurentHomogeneous R f 0 :=
      ((mem_range_standardIntersectionZeroFormToLaurent_iff R 0 I f).mp ⟨w, rfl⟩).1
    have hc : f = algebraMap R (CHK.LaurentRing (ι := Fin 1) R) (f.coeff 0) := by
      apply AddMonoidAlgebra.coeff_injective
      apply Finsupp.ext
      intro alpha
      by_cases ha : alpha = 0
      · subst alpha
        simp
      · have hz : f.coeff alpha = 0 := by
          by_contra hz
          have hs := hf alpha hz
          have h0 : alpha 0 = 0 := by simpa using hs
          apply ha
          funext i
          simpa only [show i = 0 from Fin.ext (by omega), Pi.zero_apply] using h0
        simpa [AddMonoidAlgebra.coeff_single, ha] using hz
    refine ⟨f.coeff 0, ?_⟩
    apply standardIntersectionZeroFormToLaurent_injective R 0 I
    rw [pointConstant_laurent]
    exact hc.symm

def pointConstantRow : R →ₗ[R] AmbientStandardCechForms R 0 0 0 :=
  LinearMap.pi (fun I => pointConstant R I.val)

theorem pointConstantRow_bijective : Function.Bijective (pointConstantRow R) := by
  constructor
  · intro c d h
    exact (pointConstant_bijective R (FiniteOrderedCech.Index.singleton 0).val).1
      (congrFun h (FiniteOrderedCech.Index.singleton 0))
  · intro x
    let I : StandardCechIndex 0 0 := FiniteOrderedCech.Index.singleton 0
    obtain ⟨c, hc⟩ := (pointConstant_bijective R I.val).2 (x I)
    refine ⟨c, ?_⟩
    funext J
    have hJ : J = I := by
      obtain ⟨j, hj⟩ := J.val.property
      rw [FiniteOrderedCech.Index.eq_singleton_of_mem J j hj]
      have hj0 : j = 0 := Fin.ext (by omega)
      rw [hj0]
    subst J
    exact hc

def pointHomologyEquiv : R ≃ₗ[R] (ambientStandardCechComplex R 0 0).homology 0 := by
  let C := ambientStandardCechComplex R 0 0
  have hd : C.d 0 1 = 0 := by
    rw [ambientStandardCechComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ambientStandardCechForms_eq_zero_of_dimension_lt R 0 1 0 (by omega) _
  let e : LinearMap.ker (C.d 0 1).hom ≃ₗ[R] C.X 0 :=
    LinearEquiv.ofBijective (LinearMap.ker (C.d 0 1).hom).subtype
      ⟨Subtype.val_injective, fun x => ⟨⟨x, by rw [hd]; rfl⟩, rfl⟩⟩
  exact (LinearEquiv.ofBijective (pointConstantRow R) (pointConstantRow_bijective R)).trans
    (e.symm.trans (zeroHomologyIso R C).toLinearEquiv.symm)

end Projective.Hypersurface.AmbientCechHodge

namespace Projective.Hypersurface
open Module AmbientCechHodge

theorem exists_basis_ambientStandardCech_homology (R : Type*) [CommRing R] (N a b : Nat) :
    Nonempty (Basis (Fin (if a=b ∧ b<=N then 1 else 0)) R
      ((ambientStandardCechComplex R N b).homology a)) := by
  classical
  by_cases hb : b ≤ N
  · cases N with
    | zero =>
        have hb0 : b = 0 := by omega
        subst b
        cases a with
        | zero =>
            exact ⟨by simpa using (Basis.singleton (Fin 1) R).map (pointHomologyEquiv R)⟩
        | succ a =>
            have hx : IsZero ((ambientStandardCechComplex R 0 0).X (a + 1)) := by
              apply ModuleCat.isZero_iff_subsingleton.mpr
              apply subsingleton_of_forall_eq 0
              exact ambientStandardCechForms_eq_zero_of_dimension_lt R 0 (a + 1) 0 (by omega)
            exact ⟨by simpa using (emptyBasis_of_isZero R _
              (HomologicalComplex.ExactAt.of_isZero hx).isZero_homology)⟩
    | succ n =>
        obtain ⟨B⟩ := horizontalBasis R (n + 1) b hb a
        exact ⟨by simpa only [hb, and_true] using B.map (horizontalAmbientHomologyEquiv R n a b)⟩
  · have hx : IsZero ((ambientStandardCechComplex R N b).X a) := by
      apply ModuleCat.isZero_iff_subsingleton.mpr
      apply subsingleton_of_forall_eq 0
      intro x
      change AmbientStandardCechForms R N a b at x
      funext I
      exact standardIntersectionForm_eq_zero_of_dim_lt R N I.val b (by omega) (x I)
    exact ⟨by simpa only [hb, and_false, ite_false] using
      (emptyBasis_of_isZero R _ (HomologicalComplex.ExactAt.of_isZero hx).isZero_homology)⟩

end Projective.Hypersurface
