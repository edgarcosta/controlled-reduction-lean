import PoleReduction.DifferentialForms.SparsePolarPrimitive

/-!
# Individual scalar denominators in the finite coefficient model

An arbitrary compatible coefficient map retains each original scalar
denominator and each own-pole weight. Its intended scalar-extension instance
is the map `w |-> 1 tensor w`. These finite identities do not identify any
actual generic-fiber principal-part module or choose a new normal splitting.
-/

noncomputable section

namespace Projective.FinitePolarMixedDenominators

open scoped BigOperators

section Tail

variable (F N : Type*) [CommRing F] [AddCommGroup N] [Module F N]

/-- The existing primitive's tangential array, extracted from its normal source array. -/
def normalPrimitive (m : ℕ) (c : Fin (m + 1) → F) :
    (Fin (m + 1) → N) →ₗ[F] (Fin m → N) :=
  LinearMap.pi (fun i => c i.castSucc • (-LinearMap.proj i.succ))

@[simp]
theorem normalPrimitive_apply (m : ℕ) (c : Fin (m + 1) → F)
    (b : Fin (m + 1) → N) (i : Fin m) :
    normalPrimitive F N m c b i = c i.castSucc • (-b i.succ) := rfl

theorem normalPrimitive_extend {m n : ℕ} (h : m ≤ n) (c : Fin (n + 1) → F)
    (b : Fin (m + 1) → N) :
    normalPrimitive F N n c
        (PolarStageInclusions.extendLE F N (Nat.succ_le_succ h) b) =
      PolarStageInclusions.extendLE F N h
        (normalPrimitive F N m (fun j => c (Fin.castLE (Nat.succ_le_succ h) j)) b) :=
  SparsePolarPrimitive.weightedTail_extendLE F N h c b

theorem normalPrimitive_eq_sum (m : ℕ) (c : Fin (m + 1) → F)
    (b : Fin (m + 1) → N) :
    normalPrimitive F N m c b = ∑ i : Fin m, c i.castSucc • Pi.single i (-b i.succ) :=
  SparsePolarPrimitive.primitiveDegreeOne_eq_sum F (fun _ => N) m c (0, b)

end Tail

section CoefficientMap

variable (R K N N' : Type*) [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] [Module K N']
  (rho : N →ₗ[R] N')

theorem coefficientMap_single (m : ℕ) (i : Fin m) (b : N) :
    PolarCoefficientComplex.coefficientMap R rho m (Pi.single i b) = Pi.single i (rho b) := by
  funext j
  by_cases h : i = j
  · subst j
    simp only [PolarCoefficientComplex.coefficientMap_apply, Pi.single_eq_same]
  · simp only [PolarCoefficientComplex.coefficientMap_apply, Pi.single_eq_of_ne (Ne.symm h),
      map_zero]

/-- An integral single weight mapped coefficientwise, still in its own pole stage. -/
def singleWeightImage (m : ℕ) (i : Fin m) (b : Fin (m + 1) → N) :
    Fin (i.val + 1) → N' :=
  PolarCoefficientComplex.coefficientMap R rho (i.val + 1)
    (Pi.single (Fin.last i.val) (-b i.succ))

@[simp]
theorem singleWeightImage_eq (m : ℕ) (i : Fin m) (b : Fin (m + 1) → N) :
    singleWeightImage R N N' rho m i b =
      Pi.single (Fin.last i.val) (-rho (b i.succ)) := by
  rw [singleWeightImage, coefficientMap_single, map_neg]

omit [Algebra R K] in
/-- Sparse assembly after a coefficient map still retains the individual pole stages. -/
theorem normalPrimitive_coefficientMap (m : ℕ) (c : Fin (m + 1) → K)
    (b : Fin (m + 1) → N) :
    normalPrimitive K N' m c (PolarCoefficientComplex.coefficientMap R rho (m + 1) b) =
      ∑ i : Fin m, c i.castSucc •
        PolarStageInclusions.extendLE K N' (Nat.succ_le_of_lt i.isLt)
          (singleWeightImage R N N' rho m i b) := by
  rw [normalPrimitive_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [singleWeightImage_eq, PolarStageInclusions.extendLE_single]
  have hi : Fin.castLE (Nat.succ_le_of_lt i.isLt) (Fin.last i.val) = i := Fin.ext rfl
  rw [hi]
  rfl

variable {J : Type*} [Fintype J]

/-- The total normal array with its original scalar denominators and native pole bounds. -/
def mixedNormal (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M) (c : J → R)
    (b : ∀ j, Fin (m j + 1) → N) : Fin (M + 1) → N' :=
  ∑ j, (algebraMap R K (c j))⁻¹ •
    PolarStageInclusions.extendLE K N' (Nat.succ_le_succ (h j))
      (PolarCoefficientComplex.coefficientMap R rho (m j + 1) (b j))

/-- Every term keeps denominator `c_j*k` and is included from its own pole-`k` stage. -/
def mixedCorrection (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M) (c : J → R)
    (b : ∀ j, Fin (m j + 1) → N) : Fin M → N' :=
  ∑ j, ∑ i : Fin (m j),
    (algebraMap R K (c j) * ((i.val + 1 : ℕ) : K))⁻¹ •
      PolarStageInclusions.extendLE K N' ((Nat.succ_le_of_lt i.isLt).trans (h j))
        (singleWeightImage R N N' rho (m j) i (b j))

/-- Distribution over a mixed sum uses no hypothesis on any input derivative. -/
theorem normalPrimitive_mixedNormal (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M)
    (c : J → R) (b : ∀ j, Fin (m j + 1) → N) :
    normalPrimitive K N' M (fun i => (((i.val + 1 : ℕ) : K))⁻¹)
        (mixedNormal R K N N' rho m M h c b) =
      mixedCorrection R K N N' rho m M h c b := by
  rw [mixedNormal, mixedCorrection, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, normalPrimitive_extend K N' (h j)
      (fun i : Fin (M + 1) => (((i.val + 1 : ℕ) : K))⁻¹)
      (PolarCoefficientComplex.coefficientMap R rho (m j + 1) (b j)),
    normalPrimitive_coefficientMap,
    map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_smul,
    PolarStageInclusions.extendLE_trans K N' (Nat.succ_le_of_lt i.isLt) (h j)]
  simp only [Fin.val_castLE, Fin.val_castSucc, mul_inv_rev, mul_comm]

end CoefficientMap

section Forms

variable (R K : Type*) [CommRing R] [Field K] [Algebra R K]
variable (G H : ℕ → Type*)
  [∀ q, AddCommGroup (G q)] [∀ q, Module R (G q)]
  [∀ q, AddCommGroup (H q)] [∀ q, Module R (H q)] [∀ q, Module K (H q)]
  (rho : ∀ q, G q →ₗ[R] H q)

/-- Apply the original coefficient maps separately to the two finite polar arrays. -/
def positiveImage (q s : ℕ) :
    ((Fin s → G (q + 1)) × (Fin s → G q)) →ₗ[R]
      (Fin s → H (q + 1)) × (Fin s → H q) :=
  (PolarCoefficientComplex.coefficientMap R (rho (q + 1)) s).prodMap
    (PolarCoefficientComplex.coefficientMap R (rho q) s)

variable {J : Type*} [Fintype J]

/-- The finite total after coefficient change, with every original scalar denominator. -/
def mixedTotal (q : ℕ) (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M) (c : J → R)
    (x : ∀ j, (Fin (m j + 1) → G (q + 1)) × (Fin (m j + 1) → G q)) :
    (Fin (M + 1) → H (q + 1)) × (Fin (M + 1) → H q) :=
  ∑ j, (algebraMap R K (c j))⁻¹ •
    PolarStageInclusions.includePositiveLE K H (Nat.succ_le_succ (h j)) q
      (positiveImage R G H rho q (m j + 1) (x j))

theorem mixedTotal_snd (q : ℕ) (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M)
    (c : J → R)
    (x : ∀ j, (Fin (m j + 1) → G (q + 1)) × (Fin (m j + 1) → G q)) :
    (mixedTotal R K G H rho q m M h c x).2 =
      mixedNormal R K (G q) (H q) (rho q) m M h c (fun j => (x j).2) := by
  change (LinearMap.snd K _ _) (∑ j, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  rfl

/-- The degree-one primitive distributes over the total with each strict native weight range. -/
theorem primitiveDegreeOne_mixedTotal (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M)
    (c : J → R) (x : ∀ j, (Fin (m j + 1) → G 1) × (Fin (m j + 1) → G 0)) :
    FinitePolarPrimitive.primitiveDegreeOne K H M (fun i => (((i.val + 1 : ℕ) : K))⁻¹)
        (mixedTotal R K G H rho 0 m M h c x) =
      mixedCorrection R K (G 0) (H 0) (rho 0) m M h c (fun j => (x j).2) := by
  change normalPrimitive K (H 0) M (fun i => (((i.val + 1 : ℕ) : K))⁻¹)
    (mixedTotal R K G H rho 0 m M h c x).2 = _
  rw [mixedTotal_snd]
  exact normalPrimitive_mixedNormal R K (G 0) (H 0) (rho 0) m M h c _

/-- The higher primitive has the same mixed tangential sum and zero normal component. -/
theorem primitivePositive_mixedTotal (q : ℕ) (m : J → ℕ) (M : ℕ)
    (h : ∀ j, m j ≤ M) (c : J → R)
    (x : ∀ j, (Fin (m j + 1) → G (q + 2)) × (Fin (m j + 1) → G (q + 1))) :
    FinitePolarPrimitive.primitivePositive K H M q (fun i => (((i.val + 1 : ℕ) : K))⁻¹)
        (mixedTotal R K G H rho (q + 1) m M h c x) =
      (mixedCorrection R K (G (q + 1)) (H (q + 1)) (rho (q + 1))
        m M h c (fun j => (x j).2), (0 : Fin M → H q)) := by
  change (normalPrimitive K (H (q + 1)) M (fun i => (((i.val + 1 : ℕ) : K))⁻¹)
    (mixedTotal R K G H rho (q + 1) m M h c x).2, 0) = _
  rw [mixedTotal_snd, normalPrimitive_mixedNormal]

/-- Weight zero retains just the original scalar denominators, without an integer division. -/
theorem residue_mixedTotal (q : ℕ) (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M)
    (c : J → R)
    (x : ∀ j, (Fin (m j + 1) → G (q + 1)) × (Fin (m j + 1) → G q)) :
    PolarCoefficientComplex.residue K H M q (mixedTotal R K G H rho q m M h c x) =
      ∑ j, (algebraMap R K (c j))⁻¹ • rho q ((x j).2 0) := by
  change (mixedTotal R K G H rho q m M h c x).2 0 = _
  rw [mixedTotal_snd, mixedNormal]
  simp only [Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun z : H q => (algebraMap R K (c j))⁻¹ • z)
  simp [PolarStageInclusions.extendLE_apply, PolarCoefficientComplex.coefficientMap_apply]

variable [CharZero K] (d : ∀ q, H q →ₗ[K] H (q + 1))

/-- Only the total derivative is assumed logarithmic in the function-correction boundary. -/
theorem mixed_reductionDegreeOne (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M)
    (c : J → R) (x : ∀ j, (Fin (m j + 1) → G 1) × (Fin (m j + 1) → G 0))
    (hx : PolarCoefficientComplex.positive K H d (M + 1) 0
        (mixedTotal R K G H rho 0 m M h c x) =
      FinitePolarLogReduction.logarithmicPart K H (M + 1) 1
        (PolarCoefficientComplex.positive K H d (M + 1) 0
          (mixedTotal R K G H rho 0 m M h c x))) :
    PolarCoefficientComplex.degreeZero K H d M
        (mixedCorrection R K (G 0) (H 0) (rho 0) m M h c (fun j => (x j).2)) =
      mixedTotal R K G H rho 0 m M h c x -
        FinitePolarLogReduction.logarithmicPart K H M 0
          (mixedTotal R K G H rho 0 m M h c x) := by
  have hc (i : Fin (M + 1)) :
      (((i.val + 1 : ℕ) : K))⁻¹ * ((i.val + 1 : ℕ) : K) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  have hr := FinitePolarLogReduction.scaled_reductionDegreeOne K H d M 1 _ hc
    (mixedTotal R K G H rho 0 m M h c x) hx
  rw [primitiveDegreeOne_mixedTotal R K G H rho m M h c x] at hr
  simpa only [one_smul] using hr

/-- In higher degree, the total logarithmic hypothesis gives the same original denominators. -/
theorem mixed_reductionPositive (q : ℕ) (m : J → ℕ) (M : ℕ)
    (h : ∀ j, m j ≤ M) (c : J → R)
    (x : ∀ j, (Fin (m j + 1) → G (q + 2)) × (Fin (m j + 1) → G (q + 1)))
    (hx : PolarCoefficientComplex.positive K H d (M + 1) (q + 1)
        (mixedTotal R K G H rho (q + 1) m M h c x) =
      FinitePolarLogReduction.logarithmicPart K H (M + 1) (q + 2)
        (PolarCoefficientComplex.positive K H d (M + 1) (q + 1)
          (mixedTotal R K G H rho (q + 1) m M h c x))) :
    PolarCoefficientComplex.positive K H d M q
        (mixedCorrection R K (G (q + 1)) (H (q + 1)) (rho (q + 1))
          m M h c (fun j => (x j).2), (0 : Fin M → H q)) =
      mixedTotal R K G H rho (q + 1) m M h c x -
        FinitePolarLogReduction.logarithmicPart K H M (q + 1)
          (mixedTotal R K G H rho (q + 1) m M h c x) := by
  have hc (i : Fin (M + 1)) :
      (((i.val + 1 : ℕ) : K))⁻¹ * ((i.val + 1 : ℕ) : K) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  have hr := FinitePolarLogReduction.scaled_reductionPositive K H d M q 1 _ hc
    (mixedTotal R K G H rho (q + 1) m M h c x) hx
  rw [primitivePositive_mixedTotal R K G H rho q m M h c x] at hr
  simpa only [one_smul] using hr

end Forms

end Projective.FinitePolarMixedDenominators
