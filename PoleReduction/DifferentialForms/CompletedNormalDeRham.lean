import PoleReduction.DifferentialForms.NormalJetDeRham
import PoleReduction.DifferentialForms.CompletedNormalExterior
import PoleReduction.DifferentialForms.CompletedExteriorDerivative

/-!
# The completed de Rham complex in normal coordinates

The intrinsic shifted normal differential extends to the completion of the
original polynomial normal-form modules. Its standard formula on weighted
exact wedges is retained, as are square zero and loss of one adic order.
The compatible exterior normal coordinates form an actual isomorphism from
the completed original de Rham complex to this normal-coordinate complex.

The modules here are completions of original relative forms. They are not
replaced by algebraic differential modules of the completed rings. All
coefficient differentials remain relative to the original base ring.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- The original-form quotients require normalization through several coefficient towers.
set_option maxRecDepth 2048

namespace Projective.NormalJetDeRham

open CategoryTheory KaehlerDifferential DifferentialForms FiniteJetExterior
open NormalJetExterior
open scoped Pointwise

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower

universe u v
variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]
  {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (t : A) [Algebra.FormallySmooth R (A ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))

local notation "P" => Polynomial (A ⧸ Ideal.span (Singleton.singleton t))
local notation "J" => Ideal.span (Singleton.singleton (Polynomial.X : P))

/-- The completion of the original relative normal polynomial forms. -/
abbrev CompletedNormalForms (q : ℕ) := AdicCompletion J (Forms R P q)

/-- The intrinsic shifted normal differential on standard adic quotients. -/
def finiteAdicDifferential (q m : ℕ) :
    (Forms R P q ⧸ (J ^ (m + 1) • (⊤ : Submodule P (Forms R P q)))) →ₗ[R]
      Forms R P (q + 1) ⧸ (J ^ m • (⊤ : Submodule P (Forms R P (q + 1)))) :=
  (formAdicQuotientEquiv R P Polynomial.X (q + 1) m).toLinearMap.comp
    ((differential R A f t ht q m).comp
      (formAdicQuotientEquiv R P Polynomial.X q (m + 1)).symm.toLinearMap)

@[simp]
theorem finiteAdicDifferential_mk (q m : ℕ) (w : Forms R P q) :
    finiteAdicDifferential R A f t ht q m (Submodule.Quotient.mk w) =
      formAdicQuotientEquiv R P Polynomial.X (q + 1) m
        (differential R A f t ht q m (Submodule.Quotient.mk w)) := rfl

/-- The normal adic map has the standard relative exterior-derivative formula,
including the differential of its coefficient. -/
theorem finiteAdicDifferential_weighted_exact_wedge (q m : ℕ)
    (u : P) (w : Fin q → P) :
    finiteAdicDifferential R A f t ht q m
        (Submodule.Quotient.mk
          (u • exteriorPower.ιMulti P q (fun i => D R P (w i)))) =
      Submodule.Quotient.mk
        (exteriorPower.ιMulti P (q + 1)
          (Fin.cons (D R P u) (fun i => D R P (w i)))) := by
  exact congrArg (formAdicQuotientEquiv R P Polynomial.X (q + 1) m)
    (differential_weighted_exact_wedge R A f t ht q m u w)

/-- Further finite truncation commutes with the shifted normal differential. -/
theorem finiteAdicDifferential_compatible (q : ℕ) {m n : ℕ} (h : m ≤ n) :
    ((AdicCompletion.transitionMap J (Forms R P (q + 1)) h).restrictScalars R).comp
        (finiteAdicDifferential R A f t ht q n) =
      (finiteAdicDifferential R A f t ht q m).comp
        ((AdicCompletion.transitionMap J (Forms R P q)
          (Nat.add_le_add_right h 1)).restrictScalars R) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    finiteAdicDifferential, LinearEquiv.coe_coe, formAdicQuotientEquiv_truncate,
    formAdicQuotientEquiv_symm_truncate]
  exact congrArg (formAdicQuotientEquiv R P Polynomial.X (q + 1) m)
    (LinearMap.congr_fun (differential_truncate R A f t ht q h)
      ((formAdicQuotientEquiv R P Polynomial.X q (n + 1)).symm x))

/-- Two successive finite normal maps vanish, using two extra source orders. -/
theorem finiteAdicDifferential_sq (q m : ℕ)
    (x : Forms R P q ⧸ (J ^ (m + 2) • (⊤ : Submodule P (Forms R P q)))) :
    finiteAdicDifferential R A f t ht (q + 1) m
      (finiteAdicDifferential R A f t ht q (m + 1) x) = 0 := by
  simp only [finiteAdicDifferential, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, differential_sq, map_zero]

/-- The normal differential on completed original relative polynomial forms. -/
def completedDifferential (q : ℕ) :
    CompletedNormalForms R A t q →ₗ[R] CompletedNormalForms R A t (q + 1) :=
  AdicMaps.completedMapOfFinite R P J (Forms R P q) (Forms R P (q + 1)) 1
    (finiteAdicDifferential R A f t ht q)
    (finiteAdicDifferential_compatible R A f t ht q)

/-- The output at order `m` uses exactly the input at order `m+1`. -/
@[simp]
theorem completedDifferential_eval (q m : ℕ) (x : CompletedNormalForms R A t q) :
    AdicCompletion.eval J (Forms R P (q + 1)) m
        (completedDifferential R A f t ht q x) =
      finiteAdicDifferential R A f t ht q m
        (AdicCompletion.eval J (Forms R P q) (m + 1) x) := rfl

/-- On every original weighted exact wedge the completed differential has
the standard relative formula. No coefficient differential is discarded. -/
theorem completedDifferential_weighted_exact_wedge (q : ℕ)
    (u : P) (w : Fin q → P) :
    completedDifferential R A f t ht q
        (AdicCompletion.of J (Forms R P q)
          (u • exteriorPower.ιMulti P q (fun i => D R P (w i)))) =
      AdicCompletion.of J (Forms R P (q + 1))
        (exteriorPower.ιMulti P (q + 1)
          (Fin.cons (D R P u) (fun i => D R P (w i)))) := by
  apply AdicCompletion.ext
  intro m
  exact finiteAdicDifferential_weighted_exact_wedge R A f t ht q m u w

/-- The normal completed differential retains the one-order estimate. -/
theorem completedDifferential_maps_idealPower (q m : ℕ)
    (x : CompletedNormalForms R A t q)
    (hx : x ∈ J ^ (m + 1) • (⊤ : Submodule P (CompletedNormalForms R A t q))) :
    completedDifferential R A f t ht q x ∈
      J ^ m • (⊤ : Submodule P (CompletedNormalForms R A t (q + 1))) := by
  exact AdicMaps.completedMapOfFinite_maps_idealPower 1
    (finiteAdicDifferential R A f t ht q)
    (finiteAdicDifferential_compatible R A f t ht q)
    (Submodule.fg_span_singleton (Polynomial.X : P)) m x hx

/-- The completed normal differential squares to zero. -/
theorem completedDifferential_sq (q : ℕ) (x : CompletedNormalForms R A t q) :
    completedDifferential R A f t ht (q + 1)
      (completedDifferential R A f t ht q x) = 0 := by
  apply AdicCompletion.ext
  intro m
  exact finiteAdicDifferential_sq R A f t ht q m
    (AdicCompletion.eval J (Forms R P q) (m + 2) x)

/-- The actual cochain complex of completed original normal-coordinate forms. -/
def completedComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of R (CompletedNormalForms R A t q))
    (fun q => ModuleCat.ofHom (completedDifferential R A f t ht q))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact completedDifferential_sq R A f t ht q x)

theorem completedComplex_d (q : ℕ) :
    (completedComplex R A f t ht).d q (q + 1) =
      ModuleCat.ofHom (completedDifferential R A f t ht q) := by
  simp only [completedComplex, CochainComplex.of_d]

omit [Algebra.FormallySmooth R (A ⧸ Ideal.span {t})] in
private theorem sourceAdicDifferential (q m : ℕ)
    (x : Forms R A q ⧸
      ((Ideal.span {t}) ^ (m + 1) • (⊤ : Submodule A (Forms R A q)))) :
    formAdicQuotientEquiv R A t (q + 1) m
        (scalarJetExteriorDerivative R A f t q m
          ((formAdicQuotientEquiv R A t q (m + 1)).symm x)) =
      finiteAdicExteriorDerivative R A f t q m x := by
  obtain ⟨w, rfl⟩ :=
    ((Ideal.span {t}) ^ (m + 1) • (⊤ : Submodule A (Forms R A q))).mkQ_surjective x
  rfl

/-- The finite coordinate maps intertwine the two actual adic differentials. -/
theorem finiteAdicDifferential_coordinate (q m : ℕ)
    (x : Forms R A q ⧸
      ((Ideal.span {t}) ^ (m + 1) • (⊤ : Submodule A (Forms R A q)))) :
    finiteAdicDifferential R A f t ht q m
        (adicNormalExteriorEquiv R A t ht q (m + 1) x) =
      adicNormalExteriorEquiv R A t ht (q + 1) m
        (finiteAdicExteriorDerivative R A f t q m x) := by
  simp only [finiteAdicDifferential, adicNormalExteriorEquiv,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  apply congrArg (formAdicQuotientEquiv R P Polynomial.X (q + 1) m)
  refine (differential_coordinate R A f t ht q m
    ((formAdicQuotientEquiv R A t q (m + 1)).symm x)).trans ?_
  exact congrArg (normalExteriorEquiv R A t ht (q + 1) m)
    ((formAdicQuotientEquiv R A t (q + 1) m).eq_symm_apply.mpr
      (sourceAdicDifferential R A f t q m x))

/-- Normal coordinates commute with the completed relative exterior differential. -/
theorem completedDifferential_coordinate (q : ℕ)
    (x : CompletedForms R A t q) :
    completedDifferential R A f t ht q
        (completedNormalExteriorEquiv R A t ht q x) =
      completedNormalExteriorEquiv R A t ht (q + 1)
        (completedExteriorDerivative R A f t q x) := by
  apply AdicCompletion.ext
  intro m
  exact finiteAdicDifferential_coordinate R A f t ht q m
    (AdicCompletion.eval (Ideal.span {t}) (Forms R A q) (m + 1) x)

/-- The completed coordinate maps give an isomorphism of actual de Rham
cochain complexes in every degree. -/
def completedCoordinateIso :
    completedDeRhamComplex R A f t ≅ completedComplex R A f t ht :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (completedNormalExteriorEquiv R A t ht q).toModuleIso)
    (fun q j h => by
      simp only [ComplexShape.up_Rel] at h
      subst j
      rw [completedComplex_d, completedDeRhamComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact completedDifferential_coordinate R A f t ht q x)

/-- The isomorphism's component is the selected compatible completed exterior
normal-coordinate map, rather than an unrelated abstract equivalence. -/
@[simp]
theorem completedCoordinateIso_hom_f (q : ℕ) :
    (completedCoordinateIso R A f t ht).hom.f q =
      ModuleCat.ofHom (completedNormalExteriorEquiv R A t ht q).toLinearMap := rfl

@[simp]
theorem completedCoordinateIso_inv_f (q : ℕ) :
    (completedCoordinateIso R A f t ht).inv.f q =
      ModuleCat.ofHom (completedNormalExteriorEquiv R A t ht q).symm.toLinearMap := rfl

/-- The normal completed complex for a regular polynomial chart. The adic
parameter is not inverted in this specialization. -/
def polynomialCompletedComplex (t : MvPolynomial σ R)
    [Algebra.FormallySmooth R (MvPolynomial σ R ⧸ Ideal.span {t})]
    (ht : Function.Injective (t * ·)) : CochainComplex (ModuleCat R) ℕ := by
  letI : IsLocalization.Away (1 : MvPolynomial σ R) (MvPolynomial σ R) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id
  exact completedComplex R (MvPolynomial σ R) (1 : MvPolynomial σ R) t ht

/-- Regular polynomial charts have the same actual completed cochain
isomorphism in normal coordinates, before the parameter is inverted. -/
def polynomialCompletedCoordinateIso (t : MvPolynomial σ R)
    [Algebra.FormallySmooth R (MvPolynomial σ R ⧸ Ideal.span {t})]
    (ht : Function.Injective (t * ·)) :
    polynomialCompletedDeRhamComplex R t ≅ polynomialCompletedComplex R t ht := by
  letI : IsLocalization.Away (1 : MvPolynomial σ R) (MvPolynomial σ R) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id
  exact completedCoordinateIso R (MvPolynomial σ R) (1 : MvPolynomial σ R) t ht

end Projective.NormalJetDeRham
