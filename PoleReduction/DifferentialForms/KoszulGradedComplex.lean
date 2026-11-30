import PoleReduction.DifferentialForms.KoszulGradedPieces
import PoleReduction.DifferentialForms.KoszulAugmentation

/-! # Exact Koszul complexes at a fixed total polynomial degree -/

noncomputable section
open MvPolynomial
open scoped Pointwise

namespace Projective.Koszul

variable {R σ : Type*} [CommRing R]

theorem differential_coefficientsHomogeneous (xs : List (MvPolynomial σ R)) (d q : ℤ)
    (hxs : ∀ f ∈ xs, f.IsWeightedHomogeneous (1 : σ → ℤ) d)
    (z : term (polynomialModule R σ) xs.length) (hz : coefficientsHomogeneous xs.length q z) :
    coefficientsHomogeneous xs.length (q + d) (differential (polynomialModule R σ) xs z) := by
  apply (coefficientsHomogeneous_iff_project _ _ _).mpr
  rw [projectCoefficients_differential xs d hxs, projectCoefficients_eq_self _ _ _ hz]

/-- The degree-m piece of the degree-k Koszul module; generators have degree d. -/
abbrev weightedTerm (xs : List (MvPolynomial σ R)) (d m : ℤ) (k : ℕ) :=
  gradedPiece (R := R) (σ := σ) xs.length (k : ℤ) (m - (k : ℤ) * d)

def weightedDifferential (xs : List (MvPolynomial σ R)) (d : ℤ)
    (hxs : ∀ f ∈ xs, f.IsWeightedHomogeneous (1 : σ → ℤ) d) (m : ℤ) (k : ℕ) :
    weightedTerm xs d m (k + 1) →ₗ[R] weightedTerm xs d m k where
  toFun z := ⟨differential (polynomialModule R σ) xs z, ⟨by
    change differential (polynomialModule R σ) xs z ∈
      degree (polynomialModule R σ) xs.length (k : ℤ)
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
      differential_mem (polynomialModule R σ) xs ((k + 1 : ℕ) : ℤ) z z.property.1, by
    have h := differential_coefficientsHomogeneous xs d
      (m - ((k + 1 : ℕ) : ℤ) * d) hxs z z.property.2
    have he : m - ((k + 1 : ℕ) : ℤ) * d + d = m - (k : ℤ) * d := by push_cast; ring
    exact he ▸ h⟩⟩
  map_add' a b := Subtype.ext (map_add (differential (polynomialModule R σ) xs) a.val b.val)
  map_smul' a b := Subtype.ext
    (map_smul ((differential (polynomialModule R σ) xs).restrictScalars R) a b.val)

@[simp]
theorem weightedDifferential_sq (xs : List (MvPolynomial σ R)) (d : ℤ)
    (hxs : ∀ f ∈ xs, f.IsWeightedHomogeneous (1 : σ → ℤ) d) (m : ℤ) (k : ℕ)
    (z : weightedTerm xs d m (k + 1 + 1)) :
    weightedDifferential xs d hxs m k (weightedDifferential xs d hxs m (k + 1) z) = 0 :=
  Subtype.ext (differential_sq (polynomialModule R σ) xs z)

/-- An actual chain complex of modules over the coefficient ring at total degree m. -/
abbrev weightedComplex (xs : List (MvPolynomial σ R)) (d : ℤ)
    (hxs : ∀ f ∈ xs, f.IsWeightedHomogeneous (1 : σ → ℤ) d) (m : ℤ) :
    ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of R (weightedTerm xs d m k))
    (fun k => ModuleCat.ofHom (weightedDifferential xs d hxs m k)) (fun k => by
      ext z
      exact differential_sq (polynomialModule R σ) xs z)

/-- Exactness survives passage to each fixed total polynomial degree. -/
theorem weighted_exact_above_of_regular_in_ideal (xs us : List (MvPolynomial σ R))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ R) us)
    (hmem : ∀ u ∈ us, u ∈ Ideal.ofList xs) (d : ℤ)
    (hxs : ∀ f ∈ xs, f.IsWeightedHomogeneous (1 : σ → ℤ) d) (m : ℤ) (k : ℕ)
    (hk : (xs.length : ℤ) - (us.length : ℤ) < ((k + 1 : ℕ) : ℤ)) :
    Function.Exact (weightedDifferential xs d hxs m (k + 1))
      (weightedDifferential xs d hxs m k) := by
  intro z
  constructor
  · intro hz
    have hcycle : differential (polynomialModule R σ) xs z = 0 := congrArg Subtype.val hz
    obtain ⟨y, hy, hhom, hdy⟩ := homogeneous_primitive_of_regular_in_ideal xs us hreg hmem
      d hxs ((k + 1 : ℕ) : ℤ) (m - ((k + 1 : ℕ) : ℤ) * d) hk z z.property.1 z.property.2 hcycle
    refine ⟨⟨y, ⟨?_, ?_⟩⟩, Subtype.ext hdy⟩
    · change y ∈ degree (polynomialModule R σ) xs.length ((k + 1 + 1 : ℕ) : ℤ)
      simpa only [Nat.cast_add, Nat.cast_one] using hy
    · have he : m - ((k + 1 : ℕ) : ℤ) * d - d = m - ((k + 1 + 1 : ℕ) : ℤ) * d := by
        push_cast; ring
      exact he ▸ hhom
  · rintro ⟨y, rfl⟩
    exact weightedDifferential_sq xs d hxs m k y

theorem projectZero_coefficientsHomogeneous (s : ℕ) (q : ℤ)
    (z : term (polynomialModule R σ) s) (hz : coefficientsHomogeneous s q z) :
    (projectZero (polynomialModule R σ) s z).IsWeightedHomogeneous (1 : σ → ℤ) q := by
  induction s with
  | zero => exact hz
  | succ s ih => exact ih z.1 hz.1

theorem includeZero_coefficientsHomogeneous (s : ℕ) (q : ℤ) (f : MvPolynomial σ R)
    (hf : f.IsWeightedHomogeneous (1 : σ → ℤ) q) :
    coefficientsHomogeneous s q (includeZero (polynomialModule R σ) s f) := by
  induction s with
  | zero => exact hf
  | succ s ih =>
    exact ⟨ih, (coefficientsHomogeneous_iff_project s q 0).mpr (projectCoefficients_zero s q)⟩

def gradedZeroEquiv (s : ℕ) (q : ℤ) :
    gradedPiece (R := R) (σ := σ) s 0 q ≃ₗ[R] coefficientSpace R σ q where
  toFun z := ⟨projectZero (polynomialModule R σ) s z,
    projectZero_coefficientsHomogeneous (R := R) (σ := σ) s q z.val z.property.2⟩
  invFun f := ⟨includeZero (polynomialModule R σ) s f,
    ⟨includeZero_mem (polynomialModule R σ) s f.val,
      includeZero_coefficientsHomogeneous (R := R) (σ := σ) s q f.val f.property⟩⟩
  left_inv z := Subtype.ext
    (includeZero_projectZero (polynomialModule R σ) s z.val z.property.1)
  right_inv f := Subtype.ext (projectZero_includeZero (polynomialModule R σ) s f.val)
  map_add' a b := Subtype.ext (map_add (projectZero (polynomialModule R σ) s) a.val b.val)
  map_smul' a b := Subtype.ext
    (map_smul ((projectZero (polynomialModule R σ) s).restrictScalars R) a b.val)

/-- Map homogeneous polynomials into the actual quotient by I. -/
def quotientProjection (I : Ideal (MvPolynomial σ R)) (q : ℤ) :
    coefficientSpace R σ q →ₗ[R] MvPolynomial σ R ⧸ I :=
  (I.mkQ.restrictScalars R).comp (coefficientSpace R σ q).subtype

/-- The degree-q image in the polynomial quotient. -/
def quotientPiece (I : Ideal (MvPolynomial σ R)) (q : ℤ) :
    Submodule R (MvPolynomial σ R ⧸ I) := LinearMap.range (quotientProjection I q)

instance quotientPiece_finite [Finite σ] (I : Ideal (MvPolynomial σ R)) (q : ℤ) :
    Module.Finite R (quotientPiece I q) := by
  unfold quotientPiece
  infer_instance

def weightedAugmentation (xs : List (MvPolynomial σ R)) (d m : ℤ) :
    weightedTerm xs d m 0 →ₗ[R] quotientPiece (Ideal.ofList xs) m where
  toFun z := ⟨(Ideal.ofList xs).mkQ (projectZero (polynomialModule R σ) xs.length z),
    ⟨⟨projectZero (polynomialModule R σ) xs.length z, by
      apply projectZero_coefficientsHomogeneous (R := R) (σ := σ)
      have hz : coefficientsHomogeneous (R := R) (σ := σ) xs.length
          (m - ((0 : ℕ) : ℤ) * d) z.val := z.property.2
      simpa only [Nat.cast_zero, zero_mul, sub_zero] using hz⟩, rfl⟩⟩
  map_add' a b := Subtype.ext (map_add
    (((Ideal.ofList xs).mkQ.restrictScalars R).comp
      ((projectZero (polynomialModule R σ) xs.length).restrictScalars R)) a.val b.val)
  map_smul' a b := Subtype.ext (map_smul
    (((Ideal.ofList xs).mkQ.restrictScalars R).comp
      ((projectZero (polynomialModule R σ) xs.length).restrictScalars R)) a b.val)

theorem weightedAugmentation_surjective (xs : List (MvPolynomial σ R)) (d m : ℤ) :
    Function.Surjective (weightedAugmentation xs d m) := by
  intro z
  obtain ⟨f, hf⟩ := z.property
  refine ⟨⟨includeZero (polynomialModule R σ) xs.length f, ⟨?_, ?_⟩⟩, Subtype.ext ?_⟩
  · exact includeZero_mem _ _ _
  · change coefficientsHomogeneous xs.length (m - (0 : ℕ) * d)
      (includeZero (polynomialModule R σ) xs.length f)
    simpa only [Nat.cast_zero, zero_mul, sub_zero] using
      includeZero_coefficientsHomogeneous (R := R) (σ := σ) xs.length m f.val f.property
  · change (Ideal.ofList xs).mkQ
      (projectZero (polynomialModule R σ) xs.length
        (includeZero (polynomialModule R σ) xs.length f)) = z.val
    rw [projectZero_includeZero]
    exact hf

/-- The augmentation is exact in each polynomial degree. -/
theorem weightedAugmentation_exact (xs : List (MvPolynomial σ R)) (d : ℤ)
    (hxs : ∀ f ∈ xs, f.IsWeightedHomogeneous (1 : σ → ℤ) d) (m : ℤ) :
    Function.Exact (weightedDifferential xs d hxs m 0) (weightedAugmentation xs d m) := by
  intro z
  constructor
  · intro hz
    have hzero := congrArg Subtype.val hz
    change (Ideal.ofList xs).mkQ (projectZero (polynomialModule R σ) xs.length z) = 0 at hzero
    have hmem := (Submodule.Quotient.mk_eq_zero _).mp hzero
    have hm : projectZero (polynomialModule R σ) xs.length z ∈
        Ideal.ofList xs • (⊤ : Submodule (MvPolynomial σ R) (MvPolynomial σ R)) := by
      simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using hmem
    rw [← range_degreeZero_dAt (polynomialModule R σ) xs] at hm
    obtain ⟨y, hy⟩ := hm
    have hdy : differential (polynomialModule R σ) xs y = z := by
      have he : dAt (polynomialModule R σ) xs 0 y = ⟨z, z.property.1⟩ :=
        (degreeZeroEquiv (polynomialModule R σ) xs.length).injective hy
      exact congrArg Subtype.val he
    have hzHom : coefficientsHomogeneous (R := R) (σ := σ) xs.length m z.val := by
      have hh : coefficientsHomogeneous (R := R) (σ := σ) xs.length
          (m - ((0 : ℕ) : ℤ) * d) z.val := z.property.2
      simpa using hh
    refine ⟨⟨projectCoefficients xs.length (m - d) y, ⟨?_, ?_⟩⟩, Subtype.ext ?_⟩
    · exact projectCoefficients_mem (R := R) (σ := σ) xs.length (m - d) 1 y.val
        (by simpa only [zero_add] using y.property)
    · change coefficientsHomogeneous (R := R) (σ := σ) xs.length
        (m - ((0 + 1 : ℕ) : ℤ) * d)
        (projectCoefficients xs.length (m - d) y.val)
      simpa using projectCoefficients_homogeneous (R := R) (σ := σ) xs.length (m - d) y.val
    · change differential (polynomialModule R σ) xs (projectCoefficients xs.length (m - d) y) = z
      rw [← projectCoefficients_differential xs d hxs, hdy, sub_add_cancel,
        projectCoefficients_eq_self _ _ _ hzHom]
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    change (Ideal.ofList xs).mkQ
      (projectZero (polynomialModule R σ) xs.length (differential (polynomialModule R σ) xs y)) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using
      projectZero_differential_mem (polynomialModule R σ) xs y

end Projective.Koszul
