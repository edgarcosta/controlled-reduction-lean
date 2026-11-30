import PoleReduction.DifferentialForms.FinitePolarPrimitive

/-!
# Finite logarithmic projection and lower-pole reduction

The logarithmic summand is the normal weight-zero coefficient. Its differential
is the negative coefficient differential. If differentiation of a polar form
lands in that summand, subtracting its logarithmic projection is closed and
has zero residue. The lower-pole primitive therefore applies without assuming
that the original form is closed. Scalar clearing and top tangential torsion
remain explicit throughout.
-/

noncomputable section

namespace Projective.FinitePolarLogReduction

open PolarCoefficientComplex FinitePolarPrimitive

variable (R : Type*) [CommRing R]
variable (G : ℕ → Type*) [∀ q, AddCommGroup (G q)] [∀ q, Module R (G q)]
variable (d : ∀ q, G q →ₗ[R] G (q + 1))

/-- Include a coefficient form as pure normal logarithmic weight zero. -/
def residueSection (m q : ℕ) : G q →ₗ[R]
    (Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q) where
  toFun b := (0, Fin.cons b (fun _ => 0))
  map_add' b c := by
    apply Prod.ext
    · simp
    · funext i
      cases i using Fin.cases <;> simp
  map_smul' c b := by
    apply Prod.ext
    · simp
    · funext i
      cases i using Fin.cases <;> simp

@[simp]
theorem residueSection_apply (m q : ℕ) (b : G q) :
    residueSection R G m q b = (0, Fin.cons b (fun _ => 0)) := rfl

/-- The selected logarithmic projection keeps only `b_0`. -/
def logarithmicPart (m q : ℕ) :
    ((Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q)) →ₗ[R]
      (Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q) :=
  (residueSection R G m q).comp (residue R G m q)

@[simp]
theorem logarithmicPart_apply (m q : ℕ)
    (x : (Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q)) :
    logarithmicPart R G m q x = residueSection R G m q (residue R G m q x) := rfl

@[simp]
theorem residue_residueSection (m q : ℕ) (b : G q) :
    residue R G m q (residueSection R G m q b) = b := by
  simp only [residueSection_apply, residue_apply, Fin.cons_zero]

@[simp]
theorem weightComponent_residueSection (m q : ℕ) (b : G q) (i : Fin (m + 1)) :
    weightComponent R G (m + 1) q i (residueSection R G m q b) = 0 := by
  cases i using Fin.lastCases with
  | last =>
    simp only [residueSection_apply, weightComponent_apply, Pi.zero_apply, Fin.succ_last,
      extend_last]
    rfl
  | cast i =>
    simp only [residueSection_apply, weightComponent_apply, Pi.zero_apply, Fin.succ_castSucc,
      extend_castSucc, Fin.cons_succ]
    rfl

/-- The logarithmic summand is a shifted coefficient complex with negative differential. -/
theorem positive_residueSection (m q : ℕ) (b : G q) :
    positive R G d (m + 1) q (residueSection R G m q b) =
      residueSection R G (m + 1) (q + 1) (-d q b) := by
  apply ext_weights R G (m + 1) (q + 1)
  · rw [residue_positive, residue_residueSection, residue_residueSection]
  · intro i
    cases i using Fin.lastCases with
    | last => rw [weightComponent_last_positive, weightComponent_residueSection]
    | cast i =>
      rw [weightComponent_positive, weightComponent_residueSection, map_zero,
        weightComponent_residueSection]

/-- Logarithmic projection commutes with the finite differential across pole bounds. -/
theorem positive_logarithmicPart (m q : ℕ)
    (x : (Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q)) :
    positive R G d (m + 1) q (logarithmicPart R G m q x) =
      logarithmicPart R G (m + 1) (q + 1) (positive R G d (m + 1) q x) := by
  rw [logarithmicPart_apply, positive_residueSection, logarithmicPart_apply,
    residue_positive]

/-- The selected logarithmic map is a projection. -/
theorem logarithmicPart_idem (m q : ℕ)
    (x : (Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q)) :
    logarithmicPart R G m q (logarithmicPart R G m q x) = logarithmicPart R G m q x := by
  simp only [logarithmicPart_apply, residue_residueSection]

/-- A finite polar form is logarithmic exactly when all its positive weights vanish. -/
theorem eq_logarithmicPart_iff (m q : ℕ)
    (x : (Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q)) :
    x = logarithmicPart R G m q x ↔
      ∀ i, weightComponent R G (m + 1) q i x = 0 := by
  constructor
  · intro hx i
    conv_lhs => rw [hx]
    rw [logarithmicPart_apply, weightComponent_residueSection]
  · intro hx
    apply ext_weights R G m q
    · rw [logarithmicPart_apply, residue_residueSection]
    · intro i
      rw [hx, logarithmicPart_apply, weightComponent_residueSection]

/-- The positive weight differential criterion for logarithmic differentiation. -/
theorem positive_eq_logarithmicPart_iff (m q : ℕ)
    (x : (Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q)) :
    positive R G d (m + 1) q x =
        logarithmicPart R G (m + 1) (q + 1) (positive R G d (m + 1) q x) ↔
      ∀ i : Fin (m + 1),
        WeightedCoefficientHomotopy.positive R G d ((i.val + 1 : ℕ) : R) q
          (weightComponent R G (m + 1) q i x) = 0 := by
  rw [eq_logarithmicPart_iff]
  constructor
  · intro h i
    simpa only [weightComponent_positive] using h i.castSucc
  · intro h i
    cases i using Fin.lastCases with
    | last => exact weightComponent_last_positive R G d (m + 1) q x
    | cast i => rw [weightComponent_positive, h]

/-- Subtracting the logarithmic projection removes the residue. -/
theorem residue_sub_logarithmicPart (m q : ℕ)
    (x : (Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q)) :
    residue R G m q (x - logarithmicPart R G m q x) = 0 := by
  rw [map_sub, logarithmicPart_apply, residue_residueSection, sub_self]

/-- Logarithmic differentiation makes the non-logarithmic part closed. -/
theorem positive_sub_logarithmicPart (m q : ℕ)
    (x : (Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q))
    (hx : positive R G d (m + 1) q x =
      logarithmicPart R G (m + 1) (q + 1) (positive R G d (m + 1) q x)) :
    positive R G d (m + 1) q (x - logarithmicPart R G m q x) = 0 := by
  rw [map_sub, positive_logarithmicPart]
  exact sub_eq_zero.mpr hx

/-- The degree-one primitive ignores the logarithmic residue. -/
theorem primitiveDegreeOne_logarithmicPart (m : ℕ) (c : Fin (m + 1) → R)
    (x : (Fin (m + 1) → G 1) × (Fin (m + 1) → G 0)) :
    primitiveDegreeOne R G m c (logarithmicPart R G m 0 x) = 0 := by
  funext i
  simp only [primitiveDegreeOne_apply, logarithmicPart_apply, residueSection_apply,
    Fin.cons_succ, neg_zero, smul_zero, Pi.zero_apply]

/-- The higher primitive ignores normal weight zero. -/
theorem primitivePositive_logarithmicPart (m q : ℕ) (c : Fin (m + 1) → R)
    (x : (Fin (m + 1) → G (q + 2)) × (Fin (m + 1) → G (q + 1))) :
    primitivePositive R G m q c (logarithmicPart R G m (q + 1) x) = 0 := by
  apply Prod.ext
  · funext i
    change c i.castSucc • (-((logarithmicPart R G m (q + 1) x).2 i.succ)) = 0
    simp only [logarithmicPart_apply, residueSection_apply, Fin.cons_succ, neg_zero,
      smul_zero]
  · rfl

/-- Degree-one logarithmic reduction with explicit used-weight and top-torsion hypotheses. -/
theorem scaled_reductionDegreeOne_of_top (m : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin m, c i.castSucc * ((i.val + 1 : ℕ) : R) = C)
    (x : (Fin (m + 1) → G 1) × (Fin (m + 1) → G 0))
    (hx : positive R G d (m + 1) 0 x =
      logarithmicPart R G (m + 1) 1 (positive R G d (m + 1) 0 x))
    (htop : C • x.1 (Fin.last m) = 0) :
    degreeZero R G d m (primitiveDegreeOne R G m c x) =
      C • (x - logarithmicPart R G m 0 x) := by
  have htop' : C • (x - logarithmicPart R G m 0 x).1 (Fin.last m) = 0 := by
    simpa only [logarithmicPart_apply, residueSection_apply, Prod.fst_sub,
      Pi.sub_apply, Pi.zero_apply, sub_zero] using htop
  have h := scaled_primitiveDegreeOne_of_top R G d m C c hc _
    (positive_sub_logarithmicPart R G d m 0 x hx)
    (residue_sub_logarithmicPart R G m 0 x) htop'
  rw [map_sub, primitiveDegreeOne_logarithmicPart, sub_zero] at h
  exact h

/-- Higher logarithmic reduction retains the top-torsion and used-weight conditions. -/
theorem scaled_reductionPositive_of_top (m q : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin m, c i.castSucc * ((i.val + 1 : ℕ) : R) = C)
    (x : (Fin (m + 1) → G (q + 2)) × (Fin (m + 1) → G (q + 1)))
    (hx : positive R G d (m + 1) (q + 1) x =
      logarithmicPart R G (m + 1) (q + 2) (positive R G d (m + 1) (q + 1) x))
    (htop : C • x.1 (Fin.last m) = 0) :
    positive R G d m q (primitivePositive R G m q c x) =
      C • (x - logarithmicPart R G m (q + 1) x) := by
  have htop' : C • (x - logarithmicPart R G m (q + 1) x).1 (Fin.last m) = 0 := by
    simpa only [logarithmicPart_apply, residueSection_apply, Prod.fst_sub,
      Pi.sub_apply, Pi.zero_apply, sub_zero] using htop
  have h := scaled_primitivePositive_of_top R G d m q C c hc _
    (positive_sub_logarithmicPart R G d m (q + 1) x hx)
    (residue_sub_logarithmicPart R G m (q + 1) x) htop'
  rw [map_sub, primitivePositive_logarithmicPart, sub_zero] at h
  exact h

/-- All-weight clearing gives degree-one logarithmic reduction without original closedness. -/
theorem scaled_reductionDegreeOne (m : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin (m + 1), c i * ((i.val + 1 : ℕ) : R) = C)
    (x : (Fin (m + 1) → G 1) × (Fin (m + 1) → G 0))
    (hx : positive R G d (m + 1) 0 x =
      logarithmicPart R G (m + 1) 1 (positive R G d (m + 1) 0 x)) :
    degreeZero R G d m (primitiveDegreeOne R G m c x) =
      C • (x - logarithmicPart R G m 0 x) := by
  have h := scaled_primitiveDegreeOne R G d m C c hc _
    (positive_sub_logarithmicPart R G d m 0 x hx)
    (residue_sub_logarithmicPart R G m 0 x)
  rw [map_sub, primitiveDegreeOne_logarithmicPart, sub_zero] at h
  exact h

/-- All-weight clearing gives higher logarithmic reduction without original closedness. -/
theorem scaled_reductionPositive (m q : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin (m + 1), c i * ((i.val + 1 : ℕ) : R) = C)
    (x : (Fin (m + 1) → G (q + 2)) × (Fin (m + 1) → G (q + 1)))
    (hx : positive R G d (m + 1) (q + 1) x =
      logarithmicPart R G (m + 1) (q + 2) (positive R G d (m + 1) (q + 1) x)) :
    positive R G d m q (primitivePositive R G m q c x) =
      C • (x - logarithmicPart R G m (q + 1) x) := by
  have h := scaled_primitivePositive R G d m q C c hc _
    (positive_sub_logarithmicPart R G d m (q + 1) x hx)
    (residue_sub_logarithmicPart R G m (q + 1) x)
  rw [map_sub, primitivePositive_logarithmicPart, sub_zero] at h
  exact h

/-- Unit weights give exact degree-one logarithmic reduction at one lower pole. -/
theorem unit_reductionDegreeOne (m : ℕ) (u : Fin (m + 1) → Rˣ)
    (hu : ∀ i : Fin (m + 1), (u i : R) = ((i.val + 1 : ℕ) : R))
    (x : (Fin (m + 1) → G 1) × (Fin (m + 1) → G 0))
    (hx : positive R G d (m + 1) 0 x =
      logarithmicPart R G (m + 1) 1 (positive R G d (m + 1) 0 x)) :
    degreeZero R G d m (primitiveDegreeOne R G m (fun i => ↑((u i)⁻¹)) x) =
      x - logarithmicPart R G m 0 x := by
  have hc (i : Fin (m + 1)) : (↑((u i)⁻¹) : R) * ((i.val + 1 : ℕ) : R) = 1 := by
    rw [← hu]
    simp
  simpa only [one_smul] using scaled_reductionDegreeOne R G d m 1 _ hc x hx

/-- Unit weights give exact higher-degree logarithmic reduction at one lower pole. -/
theorem unit_reductionPositive (m q : ℕ) (u : Fin (m + 1) → Rˣ)
    (hu : ∀ i : Fin (m + 1), (u i : R) = ((i.val + 1 : ℕ) : R))
    (x : (Fin (m + 1) → G (q + 2)) × (Fin (m + 1) → G (q + 1)))
    (hx : positive R G d (m + 1) (q + 1) x =
      logarithmicPart R G (m + 1) (q + 2) (positive R G d (m + 1) (q + 1) x)) :
    positive R G d m q (primitivePositive R G m q (fun i => ↑((u i)⁻¹)) x) =
      x - logarithmicPart R G m (q + 1) x := by
  have hc (i : Fin (m + 1)) : (↑((u i)⁻¹) : R) * ((i.val + 1 : ℕ) : R) = 1 := by
    rw [← hu]
    simp
  simpa only [one_smul] using scaled_reductionPositive R G d m q 1 _ hc x hx

end Projective.FinitePolarLogReduction
