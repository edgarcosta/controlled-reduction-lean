import PoleReduction.DifferentialForms.NormalPolarPrincipalPartCoordinates
import PoleReduction.DifferentialForms.FinitePolarLogReduction

/-! # The selected logarithmic projection on actual principal parts

The zero normal Laurent coefficient defines a split projection on each actual
positive-pole principal-part module. The section and projection retain the
selected compatible normal coordinates and commute with pole inclusions.
Identifying their image with geometric logarithmic forms is a separate result.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

namespace Projective.PrincipalPartPolarCalculus

open DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
attribute [local instance 2100] NormalJetExterior.formIntermediateTower

universe u v
variable (R : Type u) (P A : Type v) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  (t : P) [IsLocalization.Away t A]
  [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))
  (hinj : ∀ q, Function.Injective (formMapAlgebraLinear R P A q))

local notation "B" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "G" => fun q : ℕ => (Forms R B q : Type _)
local notation "coord" => NormalPolarPrincipalPartCoordinates.finitePrincipalPartCoordinates
  R P t ht A
local notation "residue" => NormalPolarPrincipalPartCoordinates.residueCandidate R P t ht A

/-- Include a coefficient form as pure normal weight zero in the original
bounded principal-part module, using the selected normal splitting. -/
def residueSection (q m : ℕ) :
    Forms R B q →ₗ[R] polePrincipalParts R P A t (q + 1) (m + 1) :=
  (coord q (m + 1) (hinj (q + 1))).symm.toLinearMap.comp
    (FinitePolarLogReduction.residueSection R G m q)

@[simp]
theorem residueSection_coordinates (q m : ℕ) (b : Forms R B q) :
    coord q (m + 1) (hinj (q + 1)) (residueSection R P A t ht hinj q m b) =
      FinitePolarLogReduction.residueSection R G m q b := by
  simp only [residueSection, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

/-- The actual zero normal coefficient is a retraction of the selected section. -/
theorem residue_residueSection (q m : ℕ) (b : Forms R B q) :
    residue q m (hinj (q + 1)) (residueSection R P A t ht hinj q m b) = b := by
  change PolarCoefficientComplex.residue R G m q
    (coord q (m + 1) (hinj (q + 1)) (residueSection R P A t ht hinj q m b)) = b
  rw [residueSection_coordinates, FinitePolarLogReduction.residue_residueSection]

/-- The selected logarithmic projection on the original bounded principal parts. -/
def logarithmicPart (q m : ℕ) :
    polePrincipalParts R P A t (q + 1) (m + 1) →ₗ[R]
      polePrincipalParts R P A t (q + 1) (m + 1) :=
  (residueSection R P A t ht hinj q m).comp (residue q m (hinj (q + 1)))

@[simp]
theorem logarithmicPart_coordinates (q m : ℕ)
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    coord q (m + 1) (hinj (q + 1)) (logarithmicPart R P A t ht hinj q m x) =
      FinitePolarLogReduction.logarithmicPart R G m q
        (coord q (m + 1) (hinj (q + 1)) x) := by
  change coord q (m + 1) (hinj (q + 1))
      (residueSection R P A t ht hinj q m (residue q m (hinj (q + 1)) x)) = _
  rw [residueSection_coordinates]
  rfl

/-- The selected actual logarithmic map is idempotent. -/
theorem logarithmicPart_idem (q m : ℕ)
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    logarithmicPart R P A t ht hinj q m (logarithmicPart R P A t ht hinj q m x) =
      logarithmicPart R P A t ht hinj q m x := by
  change residueSection R P A t ht hinj q m
      (residue q m (hinj (q + 1))
        (residueSection R P A t ht hinj q m (residue q m (hinj (q + 1)) x))) = _
  rw [residue_residueSection]
  rfl

/-- A selected logarithmic section is fixed by the selected projection. -/
theorem logarithmicPart_residueSection (q m : ℕ) (b : Forms R B q) :
    logarithmicPart R P A t ht hinj q m (residueSection R P A t ht hinj q m b) =
      residueSection R P A t ht hinj q m b := by
  change residueSection R P A t ht hinj q m
      (residue q m (hinj (q + 1)) (residueSection R P A t ht hinj q m b)) = _
  rw [residue_residueSection]

/-- The image of the selected section is exactly the fixed module of its projection. -/
theorem mem_range_residueSection_iff (q m : ℕ)
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    x ∈ LinearMap.range (residueSection R P A t ht hinj q m) ↔
      x = logarithmicPart R P A t ht hinj q m x := by
  constructor
  · rintro ⟨b, rfl⟩
    exact (logarithmicPart_residueSection R P A t ht hinj q m b).symm
  · intro hx
    exact ⟨residue q m (hinj (q + 1)) x, hx.symm⟩

/-- The selected section represents the same actual principal part at the next pole bound. -/
theorem residueSection_inclusion (q m : ℕ) (b : Forms R B q) :
    polePrincipalPartsInclusion R P A t (q + 1) (Nat.le_succ (m + 1))
        (residueSection R P A t ht hinj q m b) =
      residueSection R P A t ht hinj q (m + 1) b := by
  apply (coord q (m + 2) (hinj (q + 1))).injective
  rw [NormalPolarPrincipalPartCoordinates.finitePrincipalPartCoordinates_inclusion,
    residueSection_coordinates, residueSection_coordinates]
  change (PolarCoefficientComplex.extend R (Forms R B (q + 1)) (m + 1) 0,
    Fin.snoc (Fin.cons (α := fun _ => Forms R B q) b
      (fun _ : Fin m => (0 : Forms R B q))) 0) =
      (0, Fin.cons (α := fun _ => Forms R B q) b
        (fun _ : Fin (m + 1) => (0 : Forms R B q)))
  rw [map_zero, ← Fin.cons_snoc_eq_snoc_cons]
  congr 2
  funext i
  cases i using Fin.lastCases <;> simp

/-- Actual pole inclusion commutes with the selected logarithmic projection. -/
theorem logarithmicPart_inclusion (q m : ℕ)
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    logarithmicPart R P A t ht hinj q (m + 1)
        (polePrincipalPartsInclusion R P A t (q + 1) (Nat.le_succ (m + 1)) x) =
      polePrincipalPartsInclusion R P A t (q + 1) (Nat.le_succ (m + 1))
        (logarithmicPart R P A t ht hinj q m x) := by
  change residueSection R P A t ht hinj q (m + 1)
      (residue q (m + 1) (hinj (q + 1))
        (polePrincipalPartsInclusion R P A t (q + 1) (Nat.le_succ (m + 1)) x)) = _
  rw [NormalPolarPrincipalPartCoordinates.residueCandidate_inclusion]
  exact (residueSection_inclusion R P A t ht hinj q m
    (residue q m (hinj (q + 1)) x)).symm

end Projective.PrincipalPartPolarCalculus
