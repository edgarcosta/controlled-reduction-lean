import PoleReduction.Projective.FinitePrincipalPartBaseChange
import PoleReduction.DifferentialForms.FinitePolarScalarExtension

/-!
# The selected integral normal coordinates after finite scalar extension

These equivalences on the actual target principal-part modules extend the
original integral coordinates. No new target normal splitting is selected.
Every scalar extension is taken at a fixed finite pole bound.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped TensorProduct

namespace Projective.ScalarExtendedPrincipalPartCoordinates

open DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower

universe u
variable (R S P A PS AS : Type u)
  [CommRing R] [CommRing S] [CommRing P] [CommRing A] [CommRing PS] [CommRing AS]
  [Algebra R S] [Algebra R P] [Algebra R A] [Algebra R PS] [Algebra R AS]
  [Algebra P A] [Algebra P PS] [Algebra A AS] [Algebra S PS] [Algebra S AS]
  [Algebra PS AS]
  [IsScalarTower R P A] [IsScalarTower R P PS] [IsScalarTower R A AS]
  [IsScalarTower R S PS] [IsScalarTower R S AS] [IsScalarTower S PS AS]
  [IsScalarTower R PS AS]
  [SMulCommClass S P PS] [SMulCommClass S A AS]
  [Algebra.IsPushout R S P PS] [Algebra.IsPushout R S A AS]
  [Module.Flat R S]
  (hcomm : ∀ p : P, algebraMap PS AS (algebraMap P PS p) =
    algebraMap A AS (algebraMap P A p))
  (t : P) [IsLocalization.Away t A]
  [IsLocalization.Away (algebraMap P PS t) AS]
  [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))
  (hinj : ∀ q, Function.Injective (formMapAlgebraLinear R P A q))

local notation "B" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "G" => fun q : ℕ => (Forms R B q : Type _)
local notation "E" => finitePrincipalPartsBaseChangeEquiv R S P A PS AS hcomm t
local notation "coord" => NormalPolarPrincipalPartCoordinates.finitePrincipalPartCoordinates
  R P t ht A
local notation "coordZero" => NormalPolarPrincipalPartCoordinates.finiteZeroPrincipalPartCoordinates
  R P t ht A

/-- Actual positive-degree coordinates obtained by extending the selected integral splitting. -/
def positive (q m : ℕ) :
    polePrincipalParts S PS AS (algebraMap P PS t) (q + 1) m ≃ₗ[S]
      (Fin m → S ⊗[R] G (q + 1)) × (Fin m → S ⊗[R] G q) :=
  (E (q + 1) m).symm.trans
    (((coord q m (hinj (q + 1))).baseChange R S _ _).trans
      (FinitePolarScalarExtension.positiveEquiv R S G q m))

/-- The function boundary uses the same selected integral finite coordinates. -/
def degreeZero (m : ℕ) :
    polePrincipalParts S PS AS (algebraMap P PS t) 0 m ≃ₗ[S]
      (Fin m → S ⊗[R] G 0) :=
  (E 0 m).symm.trans
    (((coordZero m (hinj 0)).baseChange R S _ _).trans
      (FinitePolarScalarExtension.arrayEquiv R S (G 0) m))

/-- Pure tensors retain every original tangential and normal Laurent coefficient. -/
@[simp]
theorem positive_tmul (q m : ℕ) (s : S)
    (x : polePrincipalParts R P A t (q + 1) m) :
    positive R S P A PS AS hcomm t ht hinj q m (E (q + 1) m (s ⊗ₜ[R] x)) =
      ((fun i => s ⊗ₜ[R] (coord q m (hinj (q + 1)) x).1 i),
        fun i => s ⊗ₜ[R] (coord q m (hinj (q + 1)) x).2 i) := by
  simp only [positive, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.baseChange_tmul, FinitePolarScalarExtension.positiveEquiv_tmul]

/-- Pure tensors of functions retain the original finite negative-power array. -/
@[simp]
theorem degreeZero_tmul (m : ℕ) (s : S) (x : polePrincipalParts R P A t 0 m) :
    degreeZero R S P A PS AS hcomm t ht hinj m (E 0 m (s ⊗ₜ[R] x)) =
      fun i => s ⊗ₜ[R] coordZero m (hinj 0) x i := by
  simp only [degreeZero, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.baseChange_tmul, FinitePolarScalarExtension.arrayEquiv_tmul]

set_option maxHeartbeats 1000000 in
-- The comparison retains the nested actual pole-module scalar structures.
/-- The actual target increasing-pole map appends zero to the transported coordinates. -/
theorem positive_inclusion (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (x : polePrincipalParts S PS AS (algebraMap P PS t) (q + 1) m) :
    positive R S P A PS AS hcomm t ht hinj q n
        (polePrincipalPartsInclusion S PS AS (algebraMap P PS t) (q + 1) h x) =
      PolarStageInclusions.includePositiveLE S (fun j => S ⊗[R] G j) h q
        (positive R S P A PS AS hcomm t ht hinj q m x) := by
  obtain ⟨z, rfl⟩ := (E (q + 1) m).surjective x
  induction z using TensorProduct.inductionOn with
  | tmul s y =>
    rw [← finitePrincipalPartsBaseChangeEquiv_inclusion R S P A PS AS hcomm t (q + 1) h,
      LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
      positive_tmul, positive_tmul,
      PolarStageInclusions.finitePrincipalPartCoordinates_inclusion_le]
    exact (FinitePolarScalarExtension.includePositiveLE_tmul R S G q h s _).symm
  | add x y hx hy => simp only [map_add, hx, hy]

set_option maxHeartbeats 1000000 in
-- The function boundary retains the same actual finite tensor-module structures.
/-- The function coordinate comparison also keeps every larger ordinary pole bound. -/
theorem degreeZero_inclusion {m n : ℕ} (h : m ≤ n)
    (x : polePrincipalParts S PS AS (algebraMap P PS t) 0 m) :
    degreeZero R S P A PS AS hcomm t ht hinj n
        (polePrincipalPartsInclusion S PS AS (algebraMap P PS t) 0 h x) =
      PolarStageInclusions.extendLE S (S ⊗[R] G 0) h
        (degreeZero R S P A PS AS hcomm t ht hinj m x) := by
  obtain ⟨z, rfl⟩ := (E 0 m).surjective x
  induction z using TensorProduct.inductionOn with
  | tmul s y =>
    rw [← finitePrincipalPartsBaseChangeEquiv_inclusion R S P A PS AS hcomm t 0 h,
      LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
      degreeZero_tmul, degreeZero_tmul,
      PolarStageInclusions.finiteZeroPrincipalPartCoordinates_inclusion_le]
    exact (FinitePolarScalarExtension.extendLE_tmul R S (G 0) h s _).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The target logarithmic projection is the scalar extension of the original selected one. -/
def logarithmicPart (q m : ℕ) :
    polePrincipalParts S PS AS (algebraMap P PS t) (q + 1) (m + 1) →ₗ[S]
      polePrincipalParts S PS AS (algebraMap P PS t) (q + 1) (m + 1) :=
  (E (q + 1) (m + 1)).toLinearMap.comp
    (((PrincipalPartPolarCalculus.logarithmicPart R P A t ht hinj q m).baseChange S).comp
      (E (q + 1) (m + 1)).symm.toLinearMap)

/-- The transported projection preserves the original tensor representative. -/
@[simp]
theorem logarithmicPart_tmul (q m : ℕ) (s : S)
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    logarithmicPart R S P A PS AS hcomm t ht hinj q m
        (E (q + 1) (m + 1) (s ⊗ₜ[R] x)) =
      E (q + 1) (m + 1)
        (s ⊗ₜ[R] PrincipalPartPolarCalculus.logarithmicPart R P A t ht hinj q m x) := by
  simp only [logarithmicPart, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]

set_option maxHeartbeats 1000000 in
-- The tensor comparison keeps the source normal-coordinate module towers unchanged.
/-- In the transported coordinates, the selected projection retains precisely normal weight zero. -/
theorem logarithmicPart_coordinates (q m : ℕ)
    (x : polePrincipalParts S PS AS (algebraMap P PS t) (q + 1) (m + 1)) :
    positive R S P A PS AS hcomm t ht hinj q (m + 1)
        (logarithmicPart R S P A PS AS hcomm t ht hinj q m x) =
      FinitePolarLogReduction.logarithmicPart S (fun j => S ⊗[R] G j) m q
        (positive R S P A PS AS hcomm t ht hinj q (m + 1) x) := by
  obtain ⟨z, rfl⟩ := (E (q + 1) (m + 1)).surjective x
  induction z using TensorProduct.inductionOn with
  | tmul s y =>
    rw [logarithmicPart_tmul, positive_tmul, positive_tmul,
      PrincipalPartPolarCalculus.logarithmicPart_coordinates R P A t ht hinj q m]
    exact FinitePolarScalarExtension.logarithmicPart_natural R S G q m
      (s ⊗ₜ[R] coord q (m + 1) (hinj (q + 1)) y)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The transported logarithmic projection is idempotent on actual target principal parts. -/
theorem logarithmicPart_idem (q m : ℕ)
    (x : polePrincipalParts S PS AS (algebraMap P PS t) (q + 1) (m + 1)) :
    logarithmicPart R S P A PS AS hcomm t ht hinj q m
        (logarithmicPart R S P A PS AS hcomm t ht hinj q m x) =
      logarithmicPart R S P A PS AS hcomm t ht hinj q m x := by
  apply (positive R S P A PS AS hcomm t ht hinj q (m + 1)).injective
  rw [logarithmicPart_coordinates, logarithmicPart_coordinates,
    FinitePolarLogReduction.logarithmicPart_idem]

end Projective.ScalarExtendedPrincipalPartCoordinates
