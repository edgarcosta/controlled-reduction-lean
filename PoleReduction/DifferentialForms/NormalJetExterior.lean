import PoleReduction.DifferentialForms.FiniteJetExterior
import PoleReduction.DifferentialForms.NormalJetCompatibility

/-!
# Finite normal coordinates for actual exterior forms

The normal function coordinates one order above the requested module
truncation transport every actual exterior-form module.  All coefficient
differentials are retained, and degree zero is included.
-/

noncomputable section

namespace Projective.NormalJetExterior

open scoped Pointwise
open DifferentialForms FiniteJetExterior

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

universe u v
variable (R : Type u) [CommRing R]
variable {A B : Type v} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

local instance (priority := 2100) formCoefficientTower (C : Type v) [CommRing C] [Algebra R C]
    (q : Nat) :
    @IsScalarTower R C (Forms R C q) _
      (inferInstance :
        Module C (Forms R C q)).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul
      (coefficientModule R C q).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul :=
  coefficientScalarTower R C q

local instance (priority := 2100) formIntermediateTower (C D : Type v)
    [CommRing C] [CommRing D] [Algebra R C] [Algebra R D] [Algebra C D]
    [IsScalarTower R C D] (q : Nat) :
    @IsScalarTower R C (Forms R D q) _
      (inferInstance :
        Module C (Forms R D q)).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul
      (coefficientModule R D q).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul := by
  apply IsScalarTower.of_algebraMap_smul
  intro r w
  change (algebraMap C D (algebraMap R C r)) • w = (algebraMap R D r) • w
  rw [← IsScalarTower.algebraMap_apply R C D]

/-- Pullback of actual finite form jets along a parameter-preserving algebra map. -/
def mapJet (h : A →ₐ[R] B) (t : A) (s : B) (hs : h t = s) (q m : Nat) :
    RegularJet R A t q m →ₗ[R] RegularJet R B s q m := by
  let P : Submodule A (Forms R A q) := t ^ m • ⊤
  let Q : Submodule B (Forms R B q) := s ^ m • ⊤
  let F : (Forms R A q ⧸ P.restrictScalars R) →ₗ[R]
      Forms R B q ⧸ Q.restrictScalars R :=
    (P.restrictScalars R).mapQ (Q.restrictScalars R) (formMapOfHom R A B h q) (by
      intro w hw
      change w ∈ t ^ m • (⊤ : Submodule A (Forms R A q)) at hw
      rw [Submodule.mem_smul_pointwise_iff_exists] at hw
      obtain ⟨v, _, rfl⟩ := hw
      change formMapOfHom R A B h q (t ^ m • v) ∈
        s ^ m • (⊤ : Submodule B (Forms R B q))
      rw [formMapOfHom_smul, map_pow, hs]
      exact Submodule.smul_mem_pointwise_smul _ _ ⊤ trivial)
  exact (Submodule.Quotient.restrictScalarsEquiv R Q).toLinearMap.comp
    (F.comp (Submodule.Quotient.restrictScalarsEquiv R P).symm.toLinearMap)

@[simp]
theorem mapJet_mk (h : A →ₐ[R] B) (t : A) (s : B) (hs : h t = s) (q m : Nat)
    (w : Forms R A q) :
    mapJet R h t s hs q m (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (formMapOfHom R A B h q w) := rfl

/-- A parameter-preserving algebra equivalence transports all finite form jets. -/
def jetEquivOfAlgEquiv (e : A ≃ₐ[R] B) (t : A) (s : B) (hs : e t = s) (q m : Nat) :
    RegularJet R A t q m ≃ₗ[R] RegularJet R B s q m :=
  LinearEquiv.ofLinearMap
    (mapJet R e.toAlgHom t s hs q m)
    (mapJet R e.symm.toAlgHom s t (by rw [← hs]; exact e.symm_apply_apply t) q m)
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk (formMapOfHom R A B e.toAlgHom q
        (formMapOfHom R B A e.symm.toAlgHom q w)) = Submodule.Quotient.mk w
      have he : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id R B := by ext; simp
      have h := LinearMap.congr_fun
        (formMapOfHom_comp_general R B A B e.symm.toAlgHom e.toAlgHom q) w
      rw [he, formMapOfHom_id_general] at h
      exact congrArg Submodule.Quotient.mk h)
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk (formMapOfHom R B A e.symm.toAlgHom q
        (formMapOfHom R A B e.toAlgHom q w)) = Submodule.Quotient.mk w
      have he : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id R A := by ext; simp
      have h := LinearMap.congr_fun
        (formMapOfHom_comp_general R A B A e.toAlgHom e.symm.toAlgHom q) w
      rw [he, formMapOfHom_id_general] at h
      exact congrArg Submodule.Quotient.mk h)

theorem jetEquivOfAlgEquiv_weighted_exact_wedge (e : A ≃ₐ[R] B) (t : A) (s : B)
    (hs : e t = s) (q m : Nat) (a : A) (v : Fin q → A) :
    jetEquivOfAlgEquiv R e t s hs q m
      (Submodule.Quotient.mk
        (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (v i)))) =
      Submodule.Quotient.mk
        (e a • exteriorPower.ιMulti B q (fun i => KaehlerDifferential.D R B (e (v i)))) := by
  change Submodule.Quotient.mk (formMapOfHom R A B e.toAlgHom q
    (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (v i)))) = _
  rw [formMapOfHom_smul, formMapOfHom_exact_wedge]
  rfl

section ScalarChange

variable (A B) [Algebra A B] [IsScalarTower R A B]

/-- Scalar reduction agrees with reduction by its image in the receiving algebra. -/
def scalarJetEquiv (t : A) (q m : Nat) :
    QuotSMulTop (t ^ m) (Forms R B q) ≃ₗ[R]
      RegularJet R B (algebraMap A B t) q m := by
  let P : Submodule A (Forms R B q) := t ^ m • ⊤
  let Q : Submodule B (Forms R B q) := (algebraMap A B t) ^ m • ⊤
  have hPQ : P.restrictScalars R = Q.restrictScalars R := by
    ext w
    change w ∈ t ^ m • (⊤ : Submodule A (Forms R B q)) ↔
      w ∈ (algebraMap A B t) ^ m • (⊤ : Submodule B (Forms R B q))
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
    apply exists_congr
    intro v
    rw [← map_pow (algebraMap A B), IsScalarTower.algebraMap_smul]
  exact (Submodule.Quotient.restrictScalarsEquiv R P).symm.trans
    ((Submodule.quotEquivOfEq _ _ hPQ).trans (Submodule.Quotient.restrictScalarsEquiv R Q))

@[simp]
theorem scalarJetEquiv_mk (t : A) (q m : Nat) (w : Forms R B q) :
    scalarJetEquiv R A B t q m (Submodule.Quotient.mk w) = Submodule.Quotient.mk w := rfl

end ScalarChange

variable (A)

/-- Finite comparison with the receiving module expressed over its own coefficient ring. -/
def finiteComparison (t : A) (q m : Nat) :
    RegularJet R A t q m ≃ₗ[R]
      RegularJet R (FiniteJetCotangent.Thickening A t m) (NormalJets.normalParameter t m) q m :=
  ((FiniteJetExterior.equiv R A t q m).restrictScalars R).trans
    (scalarJetEquiv R A (FiniteJetCotangent.Thickening A t m) t q m)

theorem finiteComparison_weighted_exact_wedge (t : A) (q m : Nat) (a : A) (v : Fin q → A) :
    finiteComparison R A t q m
      (Submodule.Quotient.mk
        (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (v i)))) =
      Submodule.Quotient.mk
        ((Ideal.Quotient.mk _ a : FiniteJetCotangent.Thickening A t m) •
          exteriorPower.ιMulti (FiniteJetCotangent.Thickening A t m) q
            (fun i => KaehlerDifferential.D R (FiniteJetCotangent.Thickening A t m)
              (Ideal.Quotient.mk _ (v i)))) := by
  exact congrArg (scalarJetEquiv R A (FiniteJetCotangent.Thickening A t m) t q m)
    (FiniteJetExterior.equiv_weighted_exact_wedge R A t q m a v)

theorem finiteComparison_symm_weighted_exact_wedge (t : A) (q m : Nat) (a : A)
    (v : Fin q → A) :
    (finiteComparison R A t q m).symm
      (Submodule.Quotient.mk
        ((Ideal.Quotient.mk _ a : FiniteJetCotangent.Thickening A t m) •
          exteriorPower.ιMulti (FiniteJetCotangent.Thickening A t m) q
            (fun i => KaehlerDifferential.D R (FiniteJetCotangent.Thickening A t m)
              (Ideal.Quotient.mk _ (v i))))) =
      Submodule.Quotient.mk
        (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (v i))) :=
  (finiteComparison R A t q m).symm_apply_eq.mpr
    (finiteComparison_weighted_exact_wedge R A t q m a v).symm

/-- Truncation of the actual scalar-quotient form modules. -/
def truncate (t : A) (q : Nat) {m n : Nat} (h : m ≤ n) :
    RegularJet R A t q n →ₗ[R] RegularJet R A t q m :=
  ((t ^ n • (⊤ : Submodule A (Forms R A q))).mapQ
    (t ^ m • (⊤ : Submodule A (Forms R A q))) LinearMap.id (by
      change t ^ n • (⊤ : Submodule A (Forms R A q)) ≤
        t ^ m • (⊤ : Submodule A (Forms R A q))
      rw [← Submodule.ideal_span_singleton_smul, ← Submodule.ideal_span_singleton_smul,
        ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
      exact Submodule.smul_mono_left (Ideal.pow_le_pow_right h))).restrictScalars R

@[simp]
theorem truncate_mk (t : A) (q : Nat) {m n : Nat} (h : m ≤ n) (w : Forms R A q) :
    truncate R A t q h (Submodule.Quotient.mk w) = Submodule.Quotient.mk w := rfl

/-- Weighted exact wedges detect relative-linear maps out of every finite form jet. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module R M]
    (t : A) (q m : Nat) (F G : RegularJet R A t q m →ₗ[R] M)
    (h : ∀ (a : A) (v : Fin q → A),
      F (Submodule.Quotient.mk
        (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (v i)))) =
      G (Submodule.Quotient.mk
        (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (v i))))) : F = G := by
  let p : Forms R A q →ₗ[R] RegularJet R A t q m :=
    (t ^ m • (⊤ : Submodule A (Forms R A q))).mkQ.restrictScalars R
  have hp : F.comp p = G.comp p := by
    apply forms_linearMap_ext_general R A q
    exact h
  apply LinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact LinearMap.congr_fun hp w

variable (t : A) [Algebra.FormallySmooth R (A ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))

/-- Actual finite exterior-form normal coordinates in every degree. -/
def normalExteriorEquiv (q m : Nat) :
    RegularJet R A t q m ≃ₗ[R]
      RegularJet R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X q m :=
  (finiteComparison R A t q m).trans
    ((jetEquivOfAlgEquiv R (NormalJets.normalCoordinateEquiv R t ht m).symm
      (NormalJets.normalParameter t m)
      (NormalJets.normalParameter (Polynomial.X : Polynomial (A ⧸ Ideal.span {t})) m)
      (NormalJetDifferentials.normalCoordinateEquiv_symm_parameter R A t ht m) q m).trans
      (finiteComparison R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X q m).symm)

/-- The chosen function lifts determine the actual weighted exact-wedge representative.
The lifts are taken at function order `m+1`, one above the module order. -/
theorem normalExteriorEquiv_weighted_exact_wedge_of_lifts (q m : Nat)
    (a : A) (v : Fin q → A) (u : Polynomial (A ⧸ Ideal.span {t}))
    (w : Fin q → Polynomial (A ⧸ Ideal.span {t}))
    (ha : NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ u) =
      Ideal.Quotient.mk _ a)
    (hv : ∀ i, NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ (w i)) =
      Ideal.Quotient.mk _ (v i)) :
    normalExteriorEquiv R A t ht q m
      (Submodule.Quotient.mk
        (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (v i)))) =
      Submodule.Quotient.mk
        (u • exteriorPower.ιMulti (Polynomial (A ⧸ Ideal.span {t})) q
          (fun i => KaehlerDifferential.D R (Polynomial (A ⧸ Ideal.span {t})) (w i))) := by
  let P := Polynomial (A ⧸ Ideal.span {t})
  let Q := FiniteJetCotangent.Thickening P Polynomial.X m
  let F := finiteComparison R A t q m
  let G := finiteComparison R P Polynomial.X q m
  let H := jetEquivOfAlgEquiv R (NormalJets.normalCoordinateEquiv R t ht m).symm
    (NormalJets.normalParameter t m)
    (NormalJets.normalParameter (Polynomial.X : P) m)
    (NormalJetDifferentials.normalCoordinateEquiv_symm_parameter R A t ht m) q m
  have ha' := (NormalJets.normalCoordinateEquiv R t ht m).symm_apply_eq.mpr ha.symm
  have hv' (i) := (NormalJets.normalCoordinateEquiv R t ht m).symm_apply_eq.mpr (hv i).symm
  change G.symm (H (F (Submodule.Quotient.mk
    (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (v i)))))) = _
  apply G.symm_apply_eq.mpr
  have h₁ := finiteComparison_weighted_exact_wedge R A t q m a v
  have h₂ := jetEquivOfAlgEquiv_weighted_exact_wedge R
    (NormalJets.normalCoordinateEquiv R t ht m).symm
    (NormalJets.normalParameter t m) (NormalJets.normalParameter (Polynomial.X : P) m)
    (NormalJetDifferentials.normalCoordinateEquiv_symm_parameter R A t ht m) q m
    (Ideal.Quotient.mk _ a) (fun i => Ideal.Quotient.mk _ (v i))
  have h₃ := finiteComparison_weighted_exact_wedge R P Polynomial.X q m u w
  refine (congrArg H h₁).trans (h₂.trans ?_)
  refine Eq.trans ?_ h₃.symm
  exact congrArg Submodule.Quotient.mk
    (congrArg₂ (fun (c : Q) (z : Fin q → Q) =>
      c • exteriorPower.ιMulti Q q (fun i => KaehlerDifferential.D R Q (z i))) ha' (funext hv'))

/-- The inverse uses the same original-function and polynomial lift data. -/
theorem normalExteriorEquiv_symm_weighted_exact_wedge_of_lifts (q m : Nat)
    (a : A) (v : Fin q → A) (u : Polynomial (A ⧸ Ideal.span {t}))
    (w : Fin q → Polynomial (A ⧸ Ideal.span {t}))
    (ha : NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ u) =
      Ideal.Quotient.mk _ a)
    (hv : ∀ i, NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ (w i)) =
      Ideal.Quotient.mk _ (v i)) :
    (normalExteriorEquiv R A t ht q m).symm
      (Submodule.Quotient.mk
        (u • exteriorPower.ιMulti (Polynomial (A ⧸ Ideal.span {t})) q
          (fun i => KaehlerDifferential.D R (Polynomial (A ⧸ Ideal.span {t})) (w i)))) =
      Submodule.Quotient.mk
        (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (v i))) :=
  (normalExteriorEquiv R A t ht q m).symm_apply_eq.mpr
    (normalExteriorEquiv_weighted_exact_wedge_of_lifts R A t ht q m a v u w ha hv).symm

/-- Every original function has a polynomial normal-coordinate lift at each finite order. -/
theorem exists_normalCoordinateLift (m : Nat) (a : A) :
    ∃ u : Polynomial (A ⧸ Ideal.span {t}),
      NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ u) =
        Ideal.Quotient.mk _ a := by
  obtain ⟨x, hx⟩ := (NormalJets.normalCoordinateEquiv R t ht m).surjective (Ideal.Quotient.mk _ a)
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨u, hx⟩

set_option maxHeartbeats 800000 in
-- Normalizing the nested scalar-quotient structures in the truncation square exceeds the default.
/-- The actual exterior normal coordinates commute with every truncation order. -/
theorem normalExteriorEquiv_truncate (q : Nat) {m n : Nat} (h : m ≤ n) :
    (truncate R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X q h).comp
        (normalExteriorEquiv R A t ht q n).toLinearMap =
      (normalExteriorEquiv R A t ht q m).toLinearMap.comp (truncate R A t q h) := by
  classical
  apply linearMap_ext R A t q n
  intro a v
  obtain ⟨u, ha⟩ := exists_normalCoordinateLift R A t ht n a
  choose w hv using fun i => exists_normalCoordinateLift R A t ht n (v i)
  have hhigh := normalExteriorEquiv_weighted_exact_wedge_of_lifts R A t ht q n a v u w ha hv
  have hlow := normalExteriorEquiv_weighted_exact_wedge_of_lifts R A t ht q m a v u w
    (NormalJetDifferentials.normalCoordinateEquiv_lift_truncate R A t ht h a u ha)
    (fun i => NormalJetDifferentials.normalCoordinateEquiv_lift_truncate
      R A t ht h (v i) (w i) (hv i))
  exact (congrArg (truncate R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X q h) hhigh).trans
    hlow.symm

/-- Pointwise truncation compatibility of the actual exterior normal coordinates. -/
theorem normalExteriorEquiv_truncate_apply (q : Nat) {m n : Nat} (h : m ≤ n)
    (x : RegularJet R A t q n) :
    truncate R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X q h
        (normalExteriorEquiv R A t ht q n x) =
      normalExteriorEquiv R A t ht q m (truncate R A t q h x) :=
  LinearMap.congr_fun (normalExteriorEquiv_truncate R A t ht q h) x

/-- The inverse normal coordinates have the same pointwise truncation compatibility. -/
theorem normalExteriorEquiv_symm_truncate_apply (q : Nat) {m n : Nat} (h : m ≤ n)
    (x : RegularJet R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X q n) :
    truncate R A t q h ((normalExteriorEquiv R A t ht q n).symm x) =
      (normalExteriorEquiv R A t ht q m).symm
        (truncate R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X q h x) := by
  have hcompat := normalExteriorEquiv_truncate_apply R A t ht q h
    ((normalExteriorEquiv R A t ht q n).symm x)
  have hinverse := congrArg (truncate R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X q h)
    ((normalExteriorEquiv R A t ht q n).apply_symm_apply x)
  exact ((normalExteriorEquiv R A t ht q m).symm_apply_eq.mpr
    (hinverse.symm.trans hcompat)).symm

end Projective.NormalJetExterior
