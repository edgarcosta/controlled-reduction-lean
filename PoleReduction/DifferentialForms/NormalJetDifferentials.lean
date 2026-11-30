import PoleReduction.DifferentialForms.FiniteJetCotangent
import PoleReduction.DifferentialForms.NormalJetCoordinates

/-!
# Finite differential normal coordinates

Normal coordinates on one additional function-jet order transport actual
cotangent modules modulo the requested power.  The coefficient differential
module is retained; no splitting of polynomial differentials is assumed.
-/

noncomputable section

namespace Projective.NormalJetDifferentials

open scoped Pointwise
open FiniteJetCotangent

variable (R : Type*) [CommRing R]
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- The actual relative Kaehler map with its algebra homomorphism explicit. -/
def mapOfHom (h : A →ₐ[R] B) : KaehlerDifferential R A →ₗ[R] KaehlerDifferential R B := by
  letI : Algebra A B := h.toRingHom.toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun r => (h.commutes r).symm)
  exact (KaehlerDifferential.map R R A B).restrictScalars R

@[simp]
theorem mapOfHom_D (h : A →ₐ[R] B) (a : A) :
    mapOfHom R h (KaehlerDifferential.D R A a) = KaehlerDifferential.D R B (h a) := by
  let : Algebra A B := h.toRingHom.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun r => (h.commutes r).symm)
  exact KaehlerDifferential.map_D R R A B a

theorem mapOfHom_smul (h : A →ₐ[R] B) (a : A) (w : KaehlerDifferential R A) :
    mapOfHom R h (a • w) = h a • mapOfHom R h w := by
  let : Algebra A B := h.toRingHom.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun r => (h.commutes r).symm)
  exact (KaehlerDifferential.map R R A B).map_smul a w

/-- Weighted exact differentials detect relative-linear maps from cotangent modules. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module R M]
    (F G : KaehlerDifferential R A →ₗ[R] M)
    (h : ∀ a b : A, F (a • KaehlerDifferential.D R A b) =
      G (a • KaehlerDifferential.D R A b)) : F = G := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := KaehlerDifferential.linearCombination_surjective R A w
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl (fun b _ => h (v b) b)

theorem mapOfHom_id : mapOfHom R (AlgHom.id R A) = LinearMap.id := by
  apply linearMap_ext R
  intro a b
  simp only [mapOfHom_smul, mapOfHom_D, AlgHom.id_apply, LinearMap.id_apply]

theorem mapOfHom_comp (h : A →ₐ[R] B) (g : B →ₐ[R] C) :
    (mapOfHom R g).comp (mapOfHom R h) = mapOfHom R (g.comp h) := by
  apply linearMap_ext R
  intro a b
  simp only [LinearMap.comp_apply, mapOfHom_smul, mapOfHom_D, AlgHom.comp_apply]

/-- Pullback on finite cotangent jets when the parameters are identified. -/
def mapJet (h : A →ₐ[R] B) (t : A) (u : B) (hu : h t = u) (m : Nat) :
    RegularJet R A t m →ₗ[R] RegularJet R B u m := by
  let P : Submodule A (KaehlerDifferential R A) := t ^ m • ⊤
  let Q : Submodule B (KaehlerDifferential R B) := u ^ m • ⊤
  let F : (KaehlerDifferential R A ⧸ P.restrictScalars R) →ₗ[R]
      KaehlerDifferential R B ⧸ Q.restrictScalars R :=
    (P.restrictScalars R).mapQ (Q.restrictScalars R) (mapOfHom R h) (by
      intro w hw
      change w ∈ t ^ m • (⊤ : Submodule A (KaehlerDifferential R A)) at hw
      rw [Submodule.mem_smul_pointwise_iff_exists] at hw
      obtain ⟨v, _, rfl⟩ := hw
      change mapOfHom R h (t ^ m • v) ∈ u ^ m • (⊤ : Submodule B (KaehlerDifferential R B))
      rw [mapOfHom_smul, map_pow, hu]
      exact Submodule.smul_mem_pointwise_smul _ _ ⊤ trivial)
  exact (Submodule.Quotient.restrictScalarsEquiv R Q).toLinearMap.comp
    (F.comp (Submodule.Quotient.restrictScalarsEquiv R P).symm.toLinearMap)

@[simp]
theorem mapJet_mk (h : A →ₐ[R] B) (t : A) (u : B) (hu : h t = u) (m : Nat)
    (w : KaehlerDifferential R A) :
    mapJet R h t u hu m (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (mapOfHom R h w) := rfl

/-- Algebra equivalences preserving a parameter preserve every cotangent jet. -/
def jetEquivOfAlgEquiv (e : A ≃ₐ[R] B) (t : A) (u : B) (hu : e t = u) (m : Nat) :
    RegularJet R A t m ≃ₗ[R] RegularJet R B u m :=
  LinearEquiv.ofLinearMap
    (mapJet R e.toAlgHom t u hu m)
    (mapJet R e.symm.toAlgHom u t (by rw [← hu]; exact e.symm_apply_apply t) m)
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk (mapOfHom R e.toAlgHom
        (mapOfHom R e.symm.toAlgHom w)) = Submodule.Quotient.mk w
      have he : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id R B := by ext; simp
      have h := LinearMap.congr_fun (mapOfHom_comp R e.symm.toAlgHom e.toAlgHom) w
      rw [he, mapOfHom_id] at h
      exact congrArg Submodule.Quotient.mk h)
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk (mapOfHom R e.symm.toAlgHom
        (mapOfHom R e.toAlgHom w)) = Submodule.Quotient.mk w
      have he : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id R A := by ext; simp
      have h := LinearMap.congr_fun (mapOfHom_comp R e.toAlgHom e.symm.toAlgHom) w
      rw [he, mapOfHom_id] at h
      exact congrArg Submodule.Quotient.mk h)

@[simp]
theorem jetEquivOfAlgEquiv_mk_D (e : A ≃ₐ[R] B) (t : A) (u : B) (hu : e t = u)
    (m : Nat) (a : A) :
    jetEquivOfAlgEquiv R e t u hu m (Submodule.Quotient.mk (KaehlerDifferential.D R A a)) =
      Submodule.Quotient.mk (KaehlerDifferential.D R B (e a)) := by
  change Submodule.Quotient.mk (mapOfHom R e.toAlgHom (KaehlerDifferential.D R A a)) = _
  exact congrArg Submodule.Quotient.mk (mapOfHom_D R e.toAlgHom a)

section ScalarChange

variable (A B) [Algebra A B] [IsScalarTower R A B]

/-- Quotienting by a scalar or its image in the receiving algebra gives the
same relative-linear cotangent jet. -/
def scalarJetEquiv (t : A) (m : Nat) :
    QuotSMulTop (t ^ m) (KaehlerDifferential R B) ≃ₗ[R]
      RegularJet R B (algebraMap A B t) m := by
  let P : Submodule A (KaehlerDifferential R B) := t ^ m • ⊤
  let Q : Submodule B (KaehlerDifferential R B) := (algebraMap A B t) ^ m • ⊤
  have hPQ : P.restrictScalars R = Q.restrictScalars R := by
    ext w
    change w ∈ t ^ m • (⊤ : Submodule A (KaehlerDifferential R B)) ↔
      w ∈ (algebraMap A B t) ^ m • (⊤ : Submodule B (KaehlerDifferential R B))
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
    apply exists_congr
    intro v
    rw [← map_pow (algebraMap A B), IsScalarTower.algebraMap_smul]
  exact (Submodule.Quotient.restrictScalarsEquiv R P).symm.trans
    ((Submodule.quotEquivOfEq _ _ hPQ).trans (Submodule.Quotient.restrictScalarsEquiv R Q))

@[simp]
theorem scalarJetEquiv_mk (t : A) (m : Nat) (w : KaehlerDifferential R B) :
    scalarJetEquiv R A B t m (Submodule.Quotient.mk w) = Submodule.Quotient.mk w := rfl

end ScalarChange

variable (A)

/-- The finite cotangent comparison with the target expressed over the jet ring. -/
def finiteComparison (t : A) (m : Nat) :
    RegularJet R A t m ≃ₗ[R]
      RegularJet R (Thickening A t m) (NormalJets.normalParameter t m) m :=
  ((FiniteJetCotangent.equiv R A t m).restrictScalars R).trans
    (scalarJetEquiv R A (Thickening A t m) t m)

@[simp]
theorem finiteComparison_mk_D (t : A) (m : Nat) (a : A) :
    finiteComparison R A t m (Submodule.Quotient.mk (KaehlerDifferential.D R A a)) =
      Submodule.Quotient.mk
        (KaehlerDifferential.D R (Thickening A t m) (Ideal.Quotient.mk _ a)) := by
  change scalarJetEquiv R A (Thickening A t m) t m
    (FiniteJetCotangent.equiv R A t m
      (Submodule.Quotient.mk (KaehlerDifferential.D R A a))) = _
  rw [FiniteJetCotangent.equiv_mk_D, scalarJetEquiv_mk]
  rfl

@[simp]
theorem finiteComparison_symm_mk_D (t : A) (m : Nat) (a : A) :
    (finiteComparison R A t m).symm (Submodule.Quotient.mk
      (KaehlerDifferential.D R (Thickening A t m) (Ideal.Quotient.mk _ a))) =
      Submodule.Quotient.mk (KaehlerDifferential.D R A a) :=
  (finiteComparison R A t m).symm_apply_eq.mpr (finiteComparison_mk_D R A t m a).symm

variable (t : A) [Algebra.FormallySmooth R (A ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))

theorem normalCoordinateEquiv_symm_parameter (m : Nat) :
    (NormalJets.normalCoordinateEquiv R t ht m).symm (NormalJets.normalParameter t m) =
      NormalJets.normalParameter (Polynomial.X : Polynomial (A ⧸ Ideal.span {t})) m := by
  apply (NormalJets.normalCoordinateEquiv R t ht m).symm_apply_eq.mpr
  symm
  change NormalJets.normalCoordinateEquiv R t ht m
    (Ideal.Quotient.mk _ Polynomial.X) = _
  rw [NormalJets.normalCoordinateEquiv_mk, NormalCoordinates.evaluation_X]

/-- Actual finite cotangent normal coordinates, using the section one function
order higher than the cotangent truncation. -/
def normalCotangentEquiv (m : Nat) :
    RegularJet R A t m ≃ₗ[R]
      RegularJet R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X m :=
  (finiteComparison R A t m).trans
    ((jetEquivOfAlgEquiv R (NormalJets.normalCoordinateEquiv R t ht m).symm
      (NormalJets.normalParameter t m)
      (NormalJets.normalParameter (Polynomial.X : Polynomial (A ⧸ Ideal.span {t})) m)
      (normalCoordinateEquiv_symm_parameter R A t ht m) m).trans
      (finiteComparison R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X m).symm)

/-- The original normal differential is sent to the polynomial normal differential. -/
theorem normalCotangentEquiv_D_parameter (m : Nat) :
    normalCotangentEquiv R A t ht m
      (Submodule.Quotient.mk (KaehlerDifferential.D R A t)) =
      Submodule.Quotient.mk
        (KaehlerDifferential.D R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X) := by
  simp only [normalCotangentEquiv, LinearEquiv.trans_apply, finiteComparison_mk_D,
    jetEquivOfAlgEquiv_mk_D]
  change (finiteComparison R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X m).symm
    (Submodule.Quotient.mk
      (KaehlerDifferential.D R (Thickening (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X m)
        ((NormalJets.normalCoordinateEquiv R t ht m).symm
          (NormalJets.normalParameter t m)))) = _
  rw [normalCoordinateEquiv_symm_parameter]
  exact finiteComparison_symm_mk_D R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X m
    Polynomial.X

/-- The inverse normal-coordinate map preserves the same normal differential. -/
theorem normalCotangentEquiv_symm_D_X (m : Nat) :
    (normalCotangentEquiv R A t ht m).symm
      (Submodule.Quotient.mk
        (KaehlerDifferential.D R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X)) =
      Submodule.Quotient.mk (KaehlerDifferential.D R A t) :=
  (normalCotangentEquiv R A t ht m).symm_apply_eq.mpr
    (normalCotangentEquiv_D_parameter R A t ht m).symm

end Projective.NormalJetDifferentials
