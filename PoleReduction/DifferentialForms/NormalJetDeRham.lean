import PoleReduction.DifferentialForms.NormalJetExterior
import PoleReduction.DifferentialForms.ScalarJetExteriorDerivative
import PoleReduction.DifferentialForms.NormalJetCompatibility

/-!
# The intrinsic shifted differential in normal form coordinates

Normal coordinates transport the existing exterior differential to the
original polynomial normal-form modules modulo successive powers. The
standard formula on weighted exact wedges proves that this transported map
is the intrinsic relative differential on these jets. Its definition is
well-defined in every degree, its finite maps are compatible, and two
successive differentials vanish with the required two-order source shift.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- The coefficient towers of the nested scalar quotients require deeper normalization.
set_option maxRecDepth 2048

namespace Projective.NormalJetDeRham

open KaehlerDifferential DifferentialForms FiniteJetExterior
open scoped Pointwise

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower

private theorem exists_normal_lift (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (t : A) [Algebra.FormallySmooth R (A ⧸ Ideal.span {t})]
    (ht : Function.Injective (t * ·)) (m : ℕ)
    (u : Polynomial (A ⧸ Ideal.span {t})) :
    ∃ a : A, NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ u) =
      Ideal.Quotient.mk _ a := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    (NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ u))
  exact ⟨a, ha.symm⟩

universe u v
variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]
  {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (t : A) [Algebra.FormallySmooth R (A ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))

/-- The original normal polynomial form module at a finite order. -/
abbrev NormalJet (q m : ℕ) :=
  RegularJet R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X q m

/-- The shifted normal differential, constructed from the actual original
exterior derivative. Its intrinsic representative formula is proved below. -/
def differential (q m : ℕ) :
    NormalJet R A t q (m + 1) →ₗ[R] NormalJet R A t (q + 1) m :=
  (NormalJetExterior.normalExteriorEquiv R A t ht (q + 1) m).toLinearMap.comp
    ((scalarJetExteriorDerivative R A f t q m).comp
      (NormalJetExterior.normalExteriorEquiv R A t ht q (m + 1)).symm.toLinearMap)

/-- The finite form-coordinate maps intertwine the actual source differential
with the normal differential. -/
theorem differential_coordinate (q m : ℕ) (x : RegularJet R A t q (m + 1)) :
    differential R A f t ht q m
        (NormalJetExterior.normalExteriorEquiv R A t ht q (m + 1) x) =
      NormalJetExterior.normalExteriorEquiv R A t ht (q + 1) m
        (scalarJetExteriorDerivative R A f t q m x) := by
  simp only [differential, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
-- The weighted lift identity normalizes several nested original-form quotient structures.
/-- The standard relative differential formula on every original weighted
exact wedge. This retains coefficient differentials over `R`. -/
theorem differential_weighted_exact_wedge (q m : ℕ)
    (u : Polynomial (A ⧸ Ideal.span {t}))
    (w : Fin q → Polynomial (A ⧸ Ideal.span {t})) :
    differential R A f t ht q m
        (Submodule.Quotient.mk
          (u • exteriorPower.ιMulti (Polynomial (A ⧸ Ideal.span {t})) q
            (fun i => D R (Polynomial (A ⧸ Ideal.span {t})) (w i)))) =
      Submodule.Quotient.mk
        (exteriorPower.ιMulti (Polynomial (A ⧸ Ideal.span {t})) (q + 1)
          (Fin.cons (D R (Polynomial (A ⧸ Ideal.span {t})) u)
            (fun i => D R (Polynomial (A ⧸ Ideal.span {t})) (w i)))) := by
  classical
  obtain ⟨a, ha⟩ := exists_normal_lift R A t ht (m + 1) u
  choose v hv using fun i => exists_normal_lift R A t ht (m + 1) (w i)
  have hpre := NormalJetExterior.normalExteriorEquiv_weighted_exact_wedge_of_lifts
    R A t ht q (m + 1) a v u w ha hv
  rw [← hpre, differential_coordinate, scalarJetExteriorDerivative_weighted_exact_wedge]
  have hlow (i : Fin (q + 1)) :
      NormalJets.normalCoordinateEquiv R t ht m
          (Ideal.Quotient.mk _
            ((Fin.cons u w : Fin (q + 1) → Polynomial (A ⧸ Ideal.span {t})) i)) =
        Ideal.Quotient.mk ((Ideal.span {t}) ^ (m + 1))
          ((Fin.cons a v : Fin (q + 1) → A) i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact NormalJetDifferentials.normalCoordinateEquiv_lift_truncate
        R A t ht (Nat.le_succ m) a u ha
    · exact NormalJetDifferentials.normalCoordinateEquiv_lift_truncate
        R A t ht (Nat.le_succ m) (v j) (w j) (hv j)
  have h := NormalJetExterior.normalExteriorEquiv_weighted_exact_wedge_of_lifts
    R A t ht (q + 1) m 1 (Fin.cons a v) 1 (Fin.cons u w) (by simp) hlow
  have hA : (fun i : Fin (q + 1) => D R A ((Fin.cons a v : Fin (q + 1) → A) i)) =
      Fin.cons (D R A a) (fun i => D R A (v i)) := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  have hP : (fun i : Fin (q + 1) => D R (Polynomial (A ⧸ Ideal.span {t}))
      ((Fin.cons u w : Fin (q + 1) → Polynomial (A ⧸ Ideal.span {t})) i)) =
      Fin.cons (D R (Polynomial (A ⧸ Ideal.span {t})) u)
        (fun i => D R (Polynomial (A ⧸ Ideal.span {t})) (w i)) := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  simpa only [hA, hP, one_smul] using h

/-- The representative formula uniquely determines the relative differential
on the original polynomial normal-form jets. -/
theorem differential_unique (q m : ℕ)
    (g : NormalJet R A t q (m + 1) →ₗ[R] NormalJet R A t (q + 1) m)
    (hg : ∀ (u : Polynomial (A ⧸ Ideal.span {t}))
      (w : Fin q → Polynomial (A ⧸ Ideal.span {t})),
      g (Submodule.Quotient.mk
          (u • exteriorPower.ιMulti (Polynomial (A ⧸ Ideal.span {t})) q
            (fun i => D R (Polynomial (A ⧸ Ideal.span {t})) (w i)))) =
        Submodule.Quotient.mk
          (exteriorPower.ιMulti (Polynomial (A ⧸ Ideal.span {t})) (q + 1)
            (Fin.cons (D R (Polynomial (A ⧸ Ideal.span {t})) u)
              (fun i => D R (Polynomial (A ⧸ Ideal.span {t})) (w i))))) :
    g = differential R A f t ht q m := by
  apply NormalJetExterior.linearMap_ext R (Polynomial (A ⧸ Ideal.span {t}))
    Polynomial.X q (m + 1)
  intro u w
  exact (hg u w).trans (differential_weighted_exact_wedge R A f t ht q m u w).symm

/-- Two successive normal differentials vanish with the two required source orders. -/
theorem differential_sq (q m : ℕ) (x : NormalJet R A t q (m + 2)) :
    differential R A f t ht (q + 1) m
      (differential R A f t ht q (m + 1) x) = 0 := by
  simp only [differential, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, scalarJetExteriorDerivative_sq, map_zero]

/-- Every further truncation commutes with the intrinsic shifted normal differential. -/
theorem differential_truncate (q : ℕ) {m n : ℕ} (h : m ≤ n) :
    (NormalJetExterior.truncate R (Polynomial (A ⧸ Ideal.span {t}))
      Polynomial.X (q + 1) h).comp (differential R A f t ht q n) =
      (differential R A f t ht q m).comp
        (NormalJetExterior.truncate R (Polynomial (A ⧸ Ideal.span {t}))
          Polynomial.X q (Nat.add_le_add_right h 1)) := by
  apply NormalJetExterior.linearMap_ext R (Polynomial (A ⧸ Ideal.span {t}))
    Polynomial.X q (n + 1)
  intro u w
  simp only [LinearMap.comp_apply, differential_weighted_exact_wedge,
    NormalJetExterior.truncate_mk]

end Projective.NormalJetDeRham
