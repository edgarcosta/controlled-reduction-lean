import PoleReduction.DifferentialForms.LogarithmicPrincipalParts
import PoleReduction.DifferentialForms.PrincipalPartPolarCalculus

/-!
# Actual local logarithmic reduction with explicit integer multipliers

If the actual differential of a bounded principal part is geometrically
logarithmic, its positive polar weights admit the explicit lower-pole
correction. A common scalar multiple of the integer weights gives an
integral correction. The sharper version uses only the weights which enter
the primitive and retains a separate top-tangential torsion condition.

The logarithmic submodule is independently defined by actual forms
`(dt/t) wedge w`, with `w` regular. Closedness of the input is not assumed.
These are finite local statements; no global descent or rationalization
of an infinite sequence product is used.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- The finite coordinate maps keep the original form-module scalar actions.
set_option maxRecDepth 2048

namespace Projective.GeometricLogarithmicReduction

open DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
attribute [local instance 2100] NormalJetExterior.formIntermediateTower

universe u v
variable (R : Type u) (P A : Type v) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {σ τ : Type*} [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ R) A] [IsScalarTower R (MvPolynomial τ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ R) [IsLocalization.Away g A]
  (t : P) [IsLocalization.Away t A]
  [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))
  (hinj : ∀ q, Function.Injective (formMapAlgebraLinear R P A q))

local notation "D" => boundedPrincipalPartDifferential R P A f g t
local notation "L" => PrincipalPartPolarCalculus.logarithmicPart R P A t ht hinj
local notation "Log" => LogarithmicPrincipalParts.logarithmicPrincipalParts R P A t

/-- The explicit actual correction lowers ordinary pole order in every positive form degree. -/
def primitive (q m : ℕ) (c : Fin (m + 1) → R) :
    polePrincipalParts R P A t (q + 1) (m + 1) →ₗ[R] polePrincipalParts R P A t q m :=
  match q with
  | 0 => PrincipalPartPolarCalculus.primitiveDegreeOne R P A t ht hinj m c
  | q + 1 => PrincipalPartPolarCalculus.primitivePositive R P A t ht hinj q m c

/-- The selected projection takes values in the independently defined geometric log submodule. -/
theorem logarithmicPart_mem (q m : ℕ)
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    (L q m x : LocalizedPrincipalParts R P A (q + 1)) ∈ Log (q + 1) :=
  (LogarithmicPrincipalParts.mem_logarithmic_iff_eq_logarithmicPart
    R P A t ht hinj q m (L q m x)).mpr
      (PrincipalPartPolarCalculus.logarithmicPart_idem R P A t ht hinj q m x).symm

set_option maxHeartbeats 1000000 in
-- Degree cases normalize the selected principal-part coordinates and primitive projections.
/-- Clearing the used weights gives the actual primitive identity with its precise top condition. -/
theorem scaled_primitive_of_top (q m : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin m, c i.castSucc * ((i.val + 1 : ℕ) : R) = C)
    (x : polePrincipalParts R P A t (q + 1) (m + 1))
    (hx : (D (q + 1) (m + 1) x : LocalizedPrincipalParts R P A (q + 2)) ∈ Log (q + 2))
    (htop : C • (NormalPolarPrincipalPartCoordinates.finitePrincipalPartCoordinates
      R P t ht A q (m + 1) (hinj (q + 1)) x).1 (Fin.last m) = 0) :
    D q m (primitive R P A t ht hinj q m c x) = C • (x - L q m x) := by
  have hx' := (LogarithmicPrincipalParts.mem_logarithmic_iff_eq_logarithmicPart
    R P A t ht hinj (q + 1) (m + 1) (D (q + 1) (m + 1) x)).mp hx
  cases q with
  | zero =>
    exact PrincipalPartPolarCalculus.scaled_reductionDegreeOne_of_top
      R P A f g t ht hinj m C c hc x hx' htop
  | succ q =>
    exact PrincipalPartPolarCalculus.scaled_reductionPositive_of_top
      R P A f g t ht hinj q m C c hc x hx' htop

set_option maxHeartbeats 1000000 in
-- The common-multiplier case uses the same actual degree-dependent primitive projections.
/-- A common multiple of all positive weights automatically accounts for the top torsion. -/
theorem scaled_primitive (q m : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin (m + 1), c i * ((i.val + 1 : ℕ) : R) = C)
    (x : polePrincipalParts R P A t (q + 1) (m + 1))
    (hx : (D (q + 1) (m + 1) x : LocalizedPrincipalParts R P A (q + 2)) ∈ Log (q + 2)) :
    D q m (primitive R P A t ht hinj q m c x) = C • (x - L q m x) := by
  have hx' := (LogarithmicPrincipalParts.mem_logarithmic_iff_eq_logarithmicPart
    R P A t ht hinj (q + 1) (m + 1) (D (q + 1) (m + 1) x)).mp hx
  cases q with
  | zero =>
    exact PrincipalPartPolarCalculus.scaled_reductionDegreeOne
      R P A f g t ht hinj m C c hc x hx'
  | succ q =>
    exact PrincipalPartPolarCalculus.scaled_reductionPositive
      R P A f g t ht hinj q m C c hc x hx'

/-- The actual primitive identity leaves a geometric logarithmic remainder. -/
theorem remainder_mem_of_primitive_identity (q m : ℕ) (C : R)
    (x : polePrincipalParts R P A t (q + 1) (m + 1))
    (b : polePrincipalParts R P A t q m) (hb : D q m b = C • (x - L q m x)) :
    (C • (x : LocalizedPrincipalParts R P A (q + 1)) -
      (D q m b : LocalizedPrincipalParts R P A (q + 1))) ∈ Log (q + 1) := by
  have he : C • x - D q m b = C • L q m x := by
    have hs : C • (x - L q m x) = C • x - C • L q m x := smul_sub C x (L q m x)
    rw [hb, hs]
    abel
  change ((C • x - D q m b : polePrincipalParts R P A t (q + 1) (m + 1)) :
    LocalizedPrincipalParts R P A (q + 1)) ∈ Log (q + 1)
  rw [he]
  exact ((Log (q + 1)).restrictScalars R).smul_mem C
    (logarithmicPart_mem R P A t ht hinj q m x)

/-- Actual geometric local reduction, using only the lower weights and the
explicit top condition. -/
theorem scaled_reduction_of_top (q m : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin m, c i.castSucc * ((i.val + 1 : ℕ) : R) = C)
    (x : polePrincipalParts R P A t (q + 1) (m + 1))
    (hx : (D (q + 1) (m + 1) x : LocalizedPrincipalParts R P A (q + 2)) ∈ Log (q + 2))
    (htop : C • (NormalPolarPrincipalPartCoordinates.finitePrincipalPartCoordinates
      R P t ht A q (m + 1) (hinj (q + 1)) x).1 (Fin.last m) = 0) :
    (C • (x : LocalizedPrincipalParts R P A (q + 1)) -
      (D q m (primitive R P A t ht hinj q m c x) : LocalizedPrincipalParts R P A (q + 1))) ∈
      Log (q + 1) :=
  remainder_mem_of_primitive_identity R P A f g t ht hinj q m C x _
    (scaled_primitive_of_top R P A f g t ht hinj q m C c hc x hx htop)

/-- Clearing all positive integer weights yields an actual lower-pole logarithmic reduction. -/
theorem scaled_reduction (q m : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin (m + 1), c i * ((i.val + 1 : ℕ) : R) = C)
    (x : polePrincipalParts R P A t (q + 1) (m + 1))
    (hx : (D (q + 1) (m + 1) x : LocalizedPrincipalParts R P A (q + 2)) ∈ Log (q + 2)) :
    (C • (x : LocalizedPrincipalParts R P A (q + 1)) -
      (D q m (primitive R P A t ht hinj q m c x) : LocalizedPrincipalParts R P A (q + 1))) ∈
      Log (q + 1) :=
  remainder_mem_of_primitive_identity R P A f g t ht hinj q m C x _
    (scaled_primitive R P A f g t ht hinj q m C c hc x hx)

/-- Unit positive weights give exact local reduction modulo actual geometric logarithmic forms. -/
theorem unit_reduction (q m : ℕ) (u : Fin (m + 1) → Rˣ)
    (hu : ∀ i : Fin (m + 1), (u i : R) = ((i.val + 1 : ℕ) : R))
    (x : polePrincipalParts R P A t (q + 1) (m + 1))
    (hx : (D (q + 1) (m + 1) x : LocalizedPrincipalParts R P A (q + 2)) ∈ Log (q + 2)) :
    ((x : LocalizedPrincipalParts R P A (q + 1)) -
      (D q m (primitive R P A t ht hinj q m (fun i => ↑((u i)⁻¹)) x) :
        LocalizedPrincipalParts R P A (q + 1))) ∈ Log (q + 1) := by
  have hc (i : Fin (m + 1)) : (↑((u i)⁻¹) : R) * ((i.val + 1 : ℕ) : R) = 1 := by
    rw [← hu]
    simp
  have h := scaled_reduction R P A f g t ht hinj q m 1 _ hc x hx
  have he := congrArg
    (fun z : LocalizedPrincipalParts R P A (q + 1) => z -
      (D q m (primitive R P A t ht hinj q m (fun i => ↑((u i)⁻¹)) x) :
        LocalizedPrincipalParts R P A (q + 1)))
    (one_smul R (x : LocalizedPrincipalParts R P A (q + 1)))
  exact he ▸ h

end Projective.GeometricLogarithmicReduction
