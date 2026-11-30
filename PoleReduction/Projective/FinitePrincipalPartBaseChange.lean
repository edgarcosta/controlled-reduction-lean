import PoleReduction.Projective.PrincipalPartBaseChange
import PoleReduction.DifferentialForms.LogarithmicPrincipalParts

/-!
# Scalar extension of the original bounded principal-part stages

The direct maps preserve the actual ordinary pole bound without a flatness
hypothesis. Their scalar extensions are equivalences under flatness, using
the actual pole-map ranges and the principal-part quotient comparison.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 8

open scoped TensorProduct

namespace Projective.DifferentialForms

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

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower

/-- The actual coefficient-extension map preserves each bounded pole stage. -/
def relativeBoundedPrincipalPartMap (q m : ℕ) :
    polePrincipalParts R P A t q m →ₗ[R]
      polePrincipalParts S PS AS (algebraMap P PS t) q m where
  toFun x := ⟨relativePrincipalPartMap R S P A PS AS hcomm q x.1, by
    obtain ⟨w, hw⟩ := x.2
    refine ⟨relativeFormMap R S P PS q w, ?_⟩
    rw [← relativePrincipalPartMap_polePrincipalPartMap R S P A PS AS hcomm t q m w,
      hw]⟩
  map_add' x y := Subtype.ext ((relativePrincipalPartMap R S P A PS AS hcomm q).map_add x y)
  map_smul' r x :=
    Subtype.ext ((relativePrincipalPartMap R S P A PS AS hcomm q).map_smul r x)

/-- The bounded map retains the actual ambient principal-part class. -/
@[simp]
theorem relativeBoundedPrincipalPartMap_coe (q m : ℕ)
    (x : polePrincipalParts R P A t q m) :
    (relativeBoundedPrincipalPartMap R S P A PS AS hcomm t q m x :
      LocalizedPrincipalParts S PS AS q) =
      relativePrincipalPartMap R S P A PS AS hcomm q x.1 := rfl

/-- The bounded map retains the original regular numerator at the same pole bound. -/
@[simp]
theorem relativeBoundedPrincipalPartMap_rangeRestrict (q m : ℕ) (w : Forms R P q) :
    relativeBoundedPrincipalPartMap R S P A PS AS hcomm t q m
        ((polePrincipalPartMap R P A t q m).rangeRestrict w) =
      (polePrincipalPartMap S PS AS (algebraMap P PS t) q m).rangeRestrict
        (relativeFormMap R S P PS q w) := by
  apply Subtype.ext
  exact relativePrincipalPartMap_polePrincipalPartMap R S P A PS AS hcomm t q m w

/-- Changing coefficients commutes with every actual increasing pole-stage map. -/
theorem relativeBoundedPrincipalPartMap_inclusion (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (x : polePrincipalParts R P A t q m) :
    relativeBoundedPrincipalPartMap R S P A PS AS hcomm t q n
        (polePrincipalPartsInclusion R P A t q h x) =
      polePrincipalPartsInclusion S PS AS (algebraMap P PS t) q h
        (relativeBoundedPrincipalPartMap R S P A PS AS hcomm t q m x) := by
  apply Subtype.ext
  rfl

section Equivalence

variable [Algebra.IsPushout R S P PS] [Algebra.IsPushout R S A AS]

/-- The quotient and regular-form equivalences commute with the original pole map. -/
theorem principalPartsBaseChangeEquiv_poleMap (q m : ℕ) :
    (principalPartsBaseChangeEquiv R S P A PS AS hcomm q).toLinearMap.comp
        (((polePrincipalPartMap R P A t q m).restrictScalars R).baseChange S) =
      ((polePrincipalPartMap S PS AS (algebraMap P PS t) q m).restrictScalars S).comp
        (formsBaseChangeEquiv R S P PS q).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s w
  change principalPartsBaseChangeEquiv R S P A PS AS hcomm q
      (s ⊗ₜ[R] polePrincipalPartMap R P A t q m w) =
    ((polePrincipalPartMap S PS AS (algebraMap P PS t) q m).restrictScalars S)
      (formsBaseChangeEquiv R S P PS q (s ⊗ₜ[R] w))
  rw [principalPartsBaseChangeEquiv_tmul_polePrincipalPartMap,
    formsBaseChangeEquiv_tmul, map_smul]
  rfl

variable [Module.Flat R S]

/-- Flat scalar extension preserves each actual bounded principal-part module. -/
def finitePrincipalPartsBaseChangeEquiv (q m : ℕ) :
    S ⊗[R] polePrincipalParts R P A t q m ≃ₗ[S]
      polePrincipalParts S PS AS (algebraMap P PS t) q m :=
  TensorImageBaseChange.rangeEquiv R S
    ((polePrincipalPartMap R P A t q m).restrictScalars R)
    ((polePrincipalPartMap S PS AS (algebraMap P PS t) q m).restrictScalars S)
    (formsBaseChangeEquiv R S P PS q)
    (principalPartsBaseChangeEquiv R S P A PS AS hcomm q)
    (principalPartsBaseChangeEquiv_poleMap R S P A PS AS hcomm t q m)

/-- The finite equivalence retains the original ambient tensor class. -/
@[simp]
theorem finitePrincipalPartsBaseChangeEquiv_tmul_coe (q m : ℕ) (s : S)
    (x : polePrincipalParts R P A t q m) :
    (finitePrincipalPartsBaseChangeEquiv R S P A PS AS hcomm t q m (s ⊗ₜ[R] x) :
      LocalizedPrincipalParts S PS AS q) =
      principalPartsBaseChangeEquiv R S P A PS AS hcomm q (s ⊗ₜ[R] x.1) := rfl

/-- The finite equivalence extends the original bounded coefficient-extension map. -/
@[simp]
theorem finitePrincipalPartsBaseChangeEquiv_tmul (q m : ℕ) (s : S)
    (x : polePrincipalParts R P A t q m) :
    finitePrincipalPartsBaseChangeEquiv R S P A PS AS hcomm t q m (s ⊗ₜ[R] x) =
      s • relativeBoundedPrincipalPartMap R S P A PS AS hcomm t q m x := by
  apply Subtype.ext
  rw [finitePrincipalPartsBaseChangeEquiv_tmul_coe, principalPartsBaseChangeEquiv_tmul]
  rfl

/-- The finite comparison sends an original pole numerator to its actual extended numerator. -/
@[simp]
theorem finitePrincipalPartsBaseChangeEquiv_tmul_rangeRestrict
    (q m : ℕ) (s : S) (w : Forms R P q) :
    finitePrincipalPartsBaseChangeEquiv R S P A PS AS hcomm t q m
        (s ⊗ₜ[R] (polePrincipalPartMap R P A t q m).rangeRestrict w) =
      s • (polePrincipalPartMap S PS AS (algebraMap P PS t) q m).rangeRestrict
        (relativeFormMap R S P PS q w) := by
  apply Subtype.ext
  change principalPartsBaseChangeEquiv R S P A PS AS hcomm q
      (s ⊗ₜ[R] polePrincipalPartMap R P A t q m w) =
    s • polePrincipalPartMap S PS AS (algebraMap P PS t) q m
      (relativeFormMap R S P PS q w)
  exact principalPartsBaseChangeEquiv_tmul_polePrincipalPartMap
    R S P A PS AS hcomm t q m s w

/-- Finite scalar extension commutes with the actual inclusion at any larger pole bound. -/
theorem finitePrincipalPartsBaseChangeEquiv_inclusion (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (x : S ⊗[R] polePrincipalParts R P A t q m) :
    finitePrincipalPartsBaseChangeEquiv R S P A PS AS hcomm t q n
        (((polePrincipalPartsInclusion R P A t q h).restrictScalars R).baseChange S x) =
      polePrincipalPartsInclusion S PS AS (algebraMap P PS t) q h
        (finitePrincipalPartsBaseChangeEquiv R S P A PS AS hcomm t q m x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s y =>
    rw [LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
      finitePrincipalPartsBaseChangeEquiv_tmul,
      finitePrincipalPartsBaseChangeEquiv_tmul]
    change s • relativeBoundedPrincipalPartMap R S P A PS AS hcomm t q n
        (polePrincipalPartsInclusion R P A t q h y) =
      ((polePrincipalPartsInclusion S PS AS (algebraMap P PS t) q h).restrictScalars S)
        (s • relativeBoundedPrincipalPartMap R S P A PS AS hcomm t q m y)
    rw [map_smul, relativeBoundedPrincipalPartMap_inclusion]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Equivalence

section Logarithmic

open LogarithmicPrincipalParts

/-- Coefficient extension retains the actual logarithmic wedge representative. -/
theorem relativePrincipalPartMap_logarithmicMap (q : ℕ) (w : Forms R P q) :
    relativePrincipalPartMap R S P A PS AS hcomm (q + 1)
        (logarithmicMap R P A t q w) =
      logarithmicMap S PS AS (algebraMap P PS t) q
        (relativeFormMap R S P PS q w) := by
  rw [logarithmicMap_apply, relativePrincipalPartMap_polePrincipalPartMap,
    relativeFormMap_wedge_D, logarithmicMap_apply]

/-- The original geometric logarithmic image maps into the target geometric image. -/
theorem relativePrincipalPartMap_mem_logarithmic (q : ℕ)
    (x : LocalizedPrincipalParts R P A q)
    (hx : x ∈ logarithmicPrincipalParts R P A t q) :
    relativePrincipalPartMap R S P A PS AS hcomm q x ∈
      logarithmicPrincipalParts S PS AS (algebraMap P PS t) q := by
  cases q with
  | zero =>
    have hx0 : x = 0 := hx
    rw [hx0, map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨w, rfl⟩ := hx
    exact ⟨relativeFormMap R S P PS q w,
      (relativePrincipalPartMap_logarithmicMap R S P A PS AS hcomm t q w).symm⟩

/-- The actual coefficient-extension map on geometric logarithmic principal parts. -/
def relativeLogarithmicPrincipalPartMap (q : ℕ) :
    logarithmicPrincipalParts R P A t q →ₗ[R]
      logarithmicPrincipalParts S PS AS (algebraMap P PS t) q where
  toFun x := ⟨relativePrincipalPartMap R S P A PS AS hcomm q x.1,
    relativePrincipalPartMap_mem_logarithmic R S P A PS AS hcomm t q x.1 x.2⟩
  map_add' x y := Subtype.ext ((relativePrincipalPartMap R S P A PS AS hcomm q).map_add x y)
  map_smul' r x :=
    Subtype.ext ((relativePrincipalPartMap R S P A PS AS hcomm q).map_smul r x)

/-- The logarithmic map retains the actual ambient principal-part class. -/
@[simp]
theorem relativeLogarithmicPrincipalPartMap_coe (q : ℕ)
    (x : logarithmicPrincipalParts R P A t q) :
    (relativeLogarithmicPrincipalPartMap R S P A PS AS hcomm t q x :
      LocalizedPrincipalParts S PS AS q) =
      relativePrincipalPartMap R S P A PS AS hcomm q x.1 := rfl

variable [Algebra.IsPushout R S P PS] [Algebra.IsPushout R S A AS]

/-- The actual scalar-extension square for the geometric logarithmic generator map. -/
theorem principalPartsBaseChangeEquiv_logarithmicMap (q : ℕ) :
    (principalPartsBaseChangeEquiv R S P A PS AS hcomm (q + 1)).toLinearMap.comp
        (((logarithmicMap R P A t q).restrictScalars R).baseChange S) =
      ((logarithmicMap S PS AS (algebraMap P PS t) q).restrictScalars S).comp
        (formsBaseChangeEquiv R S P PS q).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s w
  change principalPartsBaseChangeEquiv R S P A PS AS hcomm (q + 1)
      (s ⊗ₜ[R] logarithmicMap R P A t q w) =
    ((logarithmicMap S PS AS (algebraMap P PS t) q).restrictScalars S)
      (formsBaseChangeEquiv R S P PS q (s ⊗ₜ[R] w))
  rw [principalPartsBaseChangeEquiv_tmul, formsBaseChangeEquiv_tmul, map_smul,
    relativePrincipalPartMap_logarithmicMap]
  rfl

/-- The extended logarithmic image is exactly the actual target logarithmic image. -/
theorem map_logarithmicPrincipalParts_baseChange (q : ℕ) :
    (((logarithmicPrincipalParts R P A t q).restrictScalars R).baseChange S).map
        (principalPartsBaseChangeEquiv R S P A PS AS hcomm q).toLinearMap =
      (logarithmicPrincipalParts S PS AS (algebraMap P PS t) q).restrictScalars S := by
  cases q with
  | zero =>
    simp only [logarithmicPrincipalParts_zero, Submodule.restrictScalars_bot,
      Submodule.baseChange_bot, Submodule.map_bot]
  | succ q =>
    exact TensorImageBaseChange.map_range_baseChange R S
      ((logarithmicMap R P A t q).restrictScalars R)
      ((logarithmicMap S PS AS (algebraMap P PS t) q).restrictScalars S)
      (formsBaseChangeEquiv R S P PS q)
      (principalPartsBaseChangeEquiv R S P A PS AS hcomm (q + 1))
      (principalPartsBaseChangeEquiv_logarithmicMap R S P A PS AS hcomm t q)

/-- The actual quotient equivalence detects the extended geometric logarithmic image. -/
theorem principalPartsBaseChangeEquiv_mem_logarithmic_iff (q : ℕ)
    (x : S ⊗[R] LocalizedPrincipalParts R P A q) :
    principalPartsBaseChangeEquiv R S P A PS AS hcomm q x ∈
        logarithmicPrincipalParts S PS AS (algebraMap P PS t) q ↔
      x ∈ ((logarithmicPrincipalParts R P A t q).restrictScalars R).baseChange S := by
  change principalPartsBaseChangeEquiv R S P A PS AS hcomm q x ∈
      (logarithmicPrincipalParts S PS AS (algebraMap P PS t) q).restrictScalars S ↔ _
  rw [← map_logarithmicPrincipalParts_baseChange R S P A PS AS hcomm t q]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hyx := (principalPartsBaseChangeEquiv R S P A PS AS hcomm q).injective hxy
    change y ∈ ((logarithmicPrincipalParts R P A t q).restrictScalars R).baseChange S at hy
    exact hyx ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

variable [Module.Flat R S]

/-- Flat extension identifies the tensor of the original geometric logarithmic submodule. -/
def logarithmicPrincipalPartsBaseChangeEquiv (q : ℕ) :
    S ⊗[R] logarithmicPrincipalParts R P A t q ≃ₗ[S]
      logarithmicPrincipalParts S PS AS (algebraMap P PS t) q :=
  (Submodule.toBaseChange.toLinearEquiv S
    ((logarithmicPrincipalParts R P A t q).restrictScalars R)).trans
      ((principalPartsBaseChangeEquiv R S P A PS AS hcomm q).ofSubmodules _ _
        (map_logarithmicPrincipalParts_baseChange R S P A PS AS hcomm t q))

/-- The logarithmic equivalence preserves the original ambient tensor class. -/
@[simp]
theorem logarithmicPrincipalPartsBaseChangeEquiv_tmul_coe (q : ℕ) (s : S)
    (x : logarithmicPrincipalParts R P A t q) :
    (logarithmicPrincipalPartsBaseChangeEquiv R S P A PS AS hcomm t q (s ⊗ₜ[R] x) :
      LocalizedPrincipalParts S PS AS q) =
      principalPartsBaseChangeEquiv R S P A PS AS hcomm q (s ⊗ₜ[R] x.1) := rfl

/-- The logarithmic equivalence extends the actual geometric coefficient-extension map. -/
@[simp]
theorem logarithmicPrincipalPartsBaseChangeEquiv_tmul (q : ℕ) (s : S)
    (x : logarithmicPrincipalParts R P A t q) :
    logarithmicPrincipalPartsBaseChangeEquiv R S P A PS AS hcomm t q (s ⊗ₜ[R] x) =
      s • relativeLogarithmicPrincipalPartMap R S P A PS AS hcomm t q x := by
  apply Subtype.ext
  rw [logarithmicPrincipalPartsBaseChangeEquiv_tmul_coe, principalPartsBaseChangeEquiv_tmul]
  rfl

end Logarithmic

section Differential

open LogarithmicPrincipalParts

variable {σ τ σS τS : Type*}
  [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  [Fintype σS] [LinearOrder σS] [Fintype τS] [LinearOrder τS]
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ R) A] [IsScalarTower R (MvPolynomial τ R) A]
  [Algebra (MvPolynomial σS S) PS] [IsScalarTower S (MvPolynomial σS S) PS]
  [Algebra (MvPolynomial τS S) AS] [IsScalarTower S (MvPolynomial τS S) AS]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ R) [IsLocalization.Away g A]
  (fS : MvPolynomial σS S) [IsLocalization.Away fS PS]
  (gS : MvPolynomial τS S) [IsLocalization.Away gS AS]

/-- The direct bounded comparison intertwines the actual differential and its pole shift. -/
theorem relativeBoundedPrincipalPartMap_differential (q m : ℕ)
    (x : polePrincipalParts R P A t q m) :
    relativeBoundedPrincipalPartMap R S P A PS AS hcomm t (q + 1) (m + 1)
        (boundedPrincipalPartDifferential R P A f g t q m x) =
      boundedPrincipalPartDifferential S PS AS fS gS (algebraMap P PS t) q m
        (relativeBoundedPrincipalPartMap R S P A PS AS hcomm t q m x) := by
  apply Subtype.ext
  exact relativePrincipalPartMap_differential R S P A PS AS hcomm f g fS gS q x.1

/-- The direct geometric logarithmic comparison intertwines its actual differential. -/
theorem relativeLogarithmicPrincipalPartMap_differential (q : ℕ)
    (x : logarithmicPrincipalParts R P A t q) :
    relativeLogarithmicPrincipalPartMap R S P A PS AS hcomm t (q + 1)
        (logarithmicDifferential R P A t f g q x) =
      logarithmicDifferential S PS AS (algebraMap P PS t) fS gS q
        (relativeLogarithmicPrincipalPartMap R S P A PS AS hcomm t q x) := by
  apply Subtype.ext
  exact relativePrincipalPartMap_differential R S P A PS AS hcomm f g fS gS q x.1

variable [Algebra.IsPushout R S P PS] [Algebra.IsPushout R S A AS] [Module.Flat R S]

/-- Finite scalar extension intertwines the actual bounded differential, including degree zero. -/
theorem finitePrincipalPartsBaseChangeEquiv_differential (q m : ℕ)
    (x : S ⊗[R] polePrincipalParts R P A t q m) :
    finitePrincipalPartsBaseChangeEquiv R S P A PS AS hcomm t (q + 1) (m + 1)
        ((boundedPrincipalPartDifferential R P A f g t q m).baseChange S x) =
      boundedPrincipalPartDifferential S PS AS fS gS (algebraMap P PS t) q m
        (finitePrincipalPartsBaseChangeEquiv R S P A PS AS hcomm t q m x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s w =>
    rw [LinearMap.baseChange_tmul, finitePrincipalPartsBaseChangeEquiv_tmul,
      finitePrincipalPartsBaseChangeEquiv_tmul, map_smul,
      relativeBoundedPrincipalPartMap_differential R S P A PS AS hcomm t f g fS gS]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The geometric logarithmic subcomplex comparison preserves its actual differential. -/
theorem logarithmicPrincipalPartsBaseChangeEquiv_differential (q : ℕ)
    (x : S ⊗[R] logarithmicPrincipalParts R P A t q) :
    logarithmicPrincipalPartsBaseChangeEquiv R S P A PS AS hcomm t (q + 1)
        ((logarithmicDifferential R P A t f g q).baseChange S x) =
      logarithmicDifferential S PS AS (algebraMap P PS t) fS gS q
        (logarithmicPrincipalPartsBaseChangeEquiv R S P A PS AS hcomm t q x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s w =>
    rw [LinearMap.baseChange_tmul, logarithmicPrincipalPartsBaseChangeEquiv_tmul,
      logarithmicPrincipalPartsBaseChangeEquiv_tmul, map_smul,
      relativeLogarithmicPrincipalPartMap_differential R S P A PS AS hcomm t f g fS gS]
  | add x y hx hy => simp only [map_add, hx, hy]

end Differential

end Projective.DifferentialForms
