import PoleReduction.Projective.ScalarExtendedPrincipalPartCoordinates

/-!
# Geometric logarithmic membership in the transported integral coordinates

The independently defined target logarithmic image is fixed by the projection
obtained from the selected integral normal coordinates. The proof transports
actual regular wedge generators and uses tensor induction; it does not choose
a new normal splitting after changing the coefficient ring.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

open scoped TensorProduct

namespace Projective.ScalarExtendedLogarithmicCoordinates

open DifferentialForms LogarithmicPrincipalParts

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
  (hcomm : ∀ p : P, algebraMap PS AS (algebraMap P PS p) =
    algebraMap A AS (algebraMap P A p))
  (t : P) [IsLocalization.Away t A]
  [IsLocalization.Away (algebraMap P PS t) AS]

/-- The bounded relative map retains an actual logarithmic wedge in the same stage. -/
theorem relativeBoundedPrincipalPartMap_logarithmicStageMap (q m : ℕ)
    (w : Forms R P q) :
    relativeBoundedPrincipalPartMap R S P A PS AS hcomm t (q + 1) (m + 1)
        (logarithmicStageMap R P A t q m w) =
      logarithmicStageMap S PS AS (algebraMap P PS t) q m
        (relativeFormMap R S P PS q w) := by
  apply Subtype.ext
  exact relativePrincipalPartMap_logarithmicMap R S P A PS AS hcomm t q w

variable [Algebra.IsPushout R S P PS] [Algebra.IsPushout R S A AS]
  [Module.Flat R S]

local notation "E" => finitePrincipalPartsBaseChangeEquiv R S P A PS AS hcomm t

/-- Pure tensors retain the regular numerator of each geometric logarithmic generator. -/
theorem finitePrincipalPartsBaseChangeEquiv_tmul_logarithmicStageMap
    (q m : ℕ) (s : S) (w : Forms R P q) :
    E (q + 1) (m + 1) (s ⊗ₜ[R] logarithmicStageMap R P A t q m w) =
      logarithmicStageMap S PS AS (algebraMap P PS t) q m
        (formsBaseChangeEquiv R S P PS q (s ⊗ₜ[R] w)) := by
  rw [finitePrincipalPartsBaseChangeEquiv_tmul,
    relativeBoundedPrincipalPartMap_logarithmicStageMap,
    formsBaseChangeEquiv_tmul]
  exact (((logarithmicStageMap S PS AS (algebraMap P PS t) q m).restrictScalars S).map_smul
    s (relativeFormMap R S P PS q w)).symm

/-- The actual finite-stage logarithmic generator map commutes with scalar extension. -/
theorem finitePrincipalPartsBaseChangeEquiv_logarithmicStageMap
    (q m : ℕ) (z : S ⊗[R] Forms R P q) :
    E (q + 1) (m + 1)
        (((logarithmicStageMap R P A t q m).restrictScalars R).baseChange S z) =
      logarithmicStageMap S PS AS (algebraMap P PS t) q m
        (formsBaseChangeEquiv R S P PS q z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s w =>
    rw [LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply]
    exact finitePrincipalPartsBaseChangeEquiv_tmul_logarithmicStageMap
      R S P A PS AS hcomm t q m s w
  | add x y hx hy => simp only [map_add, hx, hy]

variable [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))
  (hinj : ∀ q, Function.Injective (formMapAlgebraLinear R P A q))

local notation "L" => ScalarExtendedPrincipalPartCoordinates.logarithmicPart
  R S P A PS AS hcomm t ht hinj
local notation "LR" => PrincipalPartPolarCalculus.logarithmicPart R P A t ht hinj
local notation "B" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "G" => fun q : ℕ => (Forms R B q : Type _)
local notation "coord" => ScalarExtendedPrincipalPartCoordinates.positive
  R S P A PS AS hcomm t ht hinj

/-- Every actual target logarithmic generator is fixed by the transported projection. -/
theorem logarithmicPart_logarithmicStageMap (q m : ℕ) (w : Forms S PS q) :
    L q m (logarithmicStageMap S PS AS (algebraMap P PS t) q m w) =
      logarithmicStageMap S PS AS (algebraMap P PS t) q m w := by
  obtain ⟨z, rfl⟩ := (formsBaseChangeEquiv R S P PS q).surjective w
  induction z using TensorProduct.inductionOn with
  | tmul s w =>
    have hw : logarithmicStageMap R P A t q m w =
        LR q m (logarithmicStageMap R P A t q m w) :=
      (LogarithmicPrincipalParts.mem_logarithmic_iff_eq_logarithmicPart
        R P A t ht hinj q m (logarithmicStageMap R P A t q m w)).mp ⟨w, rfl⟩
    rw [← finitePrincipalPartsBaseChangeEquiv_tmul_logarithmicStageMap
      R S P A PS AS hcomm t q m s w,
      ScalarExtendedPrincipalPartCoordinates.logarithmicPart_tmul, ← hw]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The transported projection takes values in the independently defined geometric Log image. -/
theorem logarithmicPart_mem_logarithmic (q m : ℕ)
    (x : polePrincipalParts S PS AS (algebraMap P PS t) (q + 1) (m + 1)) :
    (L q m x : LocalizedPrincipalParts S PS AS (q + 1)) ∈
      logarithmicPrincipalParts S PS AS (algebraMap P PS t) (q + 1) := by
  obtain ⟨z, rfl⟩ := (E (q + 1) (m + 1)).surjective x
  induction z using TensorProduct.inductionOn with
  | tmul s y =>
    have hy : (LR q m y : LocalizedPrincipalParts R P A (q + 1)) ∈
        logarithmicPrincipalParts R P A t (q + 1) :=
      (LogarithmicPrincipalParts.mem_logarithmic_iff_eq_logarithmicPart
        R P A t ht hinj q m (LR q m y)).mpr
          (PrincipalPartPolarCalculus.logarithmicPart_idem R P A t ht hinj q m y).symm
    rw [ScalarExtendedPrincipalPartCoordinates.logarithmicPart_tmul,
      finitePrincipalPartsBaseChangeEquiv_tmul_coe, principalPartsBaseChangeEquiv_tmul]
    exact ((logarithmicPrincipalParts S PS AS (algebraMap P PS t) (q + 1)).restrictScalars
      S).smul_mem s (relativePrincipalPartMap_mem_logarithmic
        R S P A PS AS hcomm t (q + 1) (LR q m y) hy)
  | add x y hx hy =>
    simp only [map_add, Submodule.coe_add]
    exact Submodule.add_mem _ hx hy

/-- The selected integral projection detects geometric logarithmic membership after base change. -/
theorem mem_logarithmic_iff_eq_logarithmicPart (q m : ℕ)
    (x : polePrincipalParts S PS AS (algebraMap P PS t) (q + 1) (m + 1)) :
    (x : LocalizedPrincipalParts S PS AS (q + 1)) ∈
        logarithmicPrincipalParts S PS AS (algebraMap P PS t) (q + 1) ↔
      x = L q m x := by
  constructor
  · rintro ⟨w, hw⟩
    have hx : logarithmicStageMap S PS AS (algebraMap P PS t) q m w = x :=
      Subtype.ext hw
    rw [← hx]
    exact (logarithmicPart_logarithmicStageMap R S P A PS AS hcomm t ht hinj q m w).symm
  · intro hx
    rw [hx]
    exact logarithmicPart_mem_logarithmic R S P A PS AS hcomm t ht hinj q m x

/-- The transported finite coefficients recognize the same geometric logarithmic image. -/
theorem mem_logarithmic_iff_coordinates (q m : ℕ)
    (x : polePrincipalParts S PS AS (algebraMap P PS t) (q + 1) (m + 1)) :
    (x : LocalizedPrincipalParts S PS AS (q + 1)) ∈
        logarithmicPrincipalParts S PS AS (algebraMap P PS t) (q + 1) ↔
      coord q (m + 1) x =
        FinitePolarLogReduction.logarithmicPart S (fun j => S ⊗[R] G j) m q
          (coord q (m + 1) x) := by
  rw [mem_logarithmic_iff_eq_logarithmicPart R S P A PS AS hcomm t ht hinj q m x]
  constructor
  · intro hx
    calc
      _ = coord q (m + 1) (L q m x) := congrArg _ hx
      _ = _ := ScalarExtendedPrincipalPartCoordinates.logarithmicPart_coordinates
        R S P A PS AS hcomm t ht hinj q m x
  · intro hx
    apply (coord q (m + 1)).injective
    rw [ScalarExtendedPrincipalPartCoordinates.logarithmicPart_coordinates]
    exact hx

/-- Every positive Laurent-weight pair vanishes exactly for geometric logarithmic forms. -/
theorem mem_logarithmic_iff_weights (q m : ℕ)
    (x : polePrincipalParts S PS AS (algebraMap P PS t) (q + 1) (m + 1)) :
    (x : LocalizedPrincipalParts S PS AS (q + 1)) ∈
        logarithmicPrincipalParts S PS AS (algebraMap P PS t) (q + 1) ↔
      ∀ i, PolarCoefficientComplex.weightComponent S (fun j => S ⊗[R] G j) (m + 1) q i
        (coord q (m + 1) x) = 0 := by
  rw [mem_logarithmic_iff_coordinates R S P A PS AS hcomm t ht hinj q m x]
  exact FinitePolarLogReduction.eq_logarithmicPart_iff S (fun j => S ⊗[R] G j) m q
    (coord q (m + 1) x)

end Projective.ScalarExtendedLogarithmicCoordinates
