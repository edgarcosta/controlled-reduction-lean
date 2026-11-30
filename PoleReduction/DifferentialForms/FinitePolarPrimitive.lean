import PoleReduction.DifferentialForms.PolarCoefficientComplex

/-!
# Lower-pole primitives with explicit scalar denominators

For a closed finite polar form of ordinary pole order `m+1`, only normal
weights `1,...,m` enter the primitive; the weight-zero residue is excluded.
The top tangential coefficient can contain torsion. Its vanishing after the
selected common multiplier is stated explicitly. A second version kills it
using divisibility by the top weight. Exact primitives require unit weights.

All statements concern the finite coefficient model. They do not assert
comparison with actual principal parts or integral residue exactness.
-/

noncomputable section

namespace Projective.FinitePolarPrimitive

open PolarCoefficientComplex

variable (R : Type*) [CommRing R]
variable (G : ℕ → Type*) [∀ q, AddCommGroup (G q)] [∀ q, Module R (G q)]
variable (d : ∀ q, G q →ₗ[R] G (q + 1))

/-- A degree-one primitive uses only `b_1,...,b_m` and lowers the pole bound by one. -/
def primitiveDegreeOne (m : ℕ) (c : Fin (m + 1) → R) :
    ((Fin (m + 1) → G 1) × (Fin (m + 1) → G 0)) →ₗ[R] (Fin m → G 0) :=
  LinearMap.pi (fun i => c i.castSucc •
    ((-LinearMap.proj i.succ).comp (LinearMap.snd R _ _)))

/-- The higher primitive has only a tangential part, and the pole bound decreases by one. -/
def primitivePositive (m q : ℕ) (c : Fin (m + 1) → R) :
    ((Fin (m + 1) → G (q + 2)) × (Fin (m + 1) → G (q + 1))) →ₗ[R]
      (Fin m → G (q + 1)) × (Fin m → G q) :=
  (LinearMap.pi (fun i => c i.castSucc •
    ((-LinearMap.proj i.succ).comp (LinearMap.snd R _ _)))).prod 0

@[simp]
theorem primitiveDegreeOne_apply (m : ℕ) (c : Fin (m + 1) → R)
    (x : (Fin (m + 1) → G 1) × (Fin (m + 1) → G 0)) (i : Fin m) :
    primitiveDegreeOne R G m c x i = c i.castSucc • (-x.2 i.succ) := rfl

@[simp]
theorem primitivePositive_apply (m q : ℕ) (c : Fin (m + 1) → R)
    (x : (Fin (m + 1) → G (q + 2)) × (Fin (m + 1) → G (q + 1))) :
    primitivePositive R G m q c x = ((fun i => c i.castSucc • (-x.2 i.succ)), 0) := rfl

/-- Closedness kills the top tangent only after multiplication by the top weight. -/
theorem closed_top_nsmul (m q : ℕ)
    (x : (Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q))
    (hx : positive R G d (m + 1) q x = 0) :
    (m + 1) • x.1 (Fin.last m) = 0 := by
  have h := congrArg (fun y => y.2 (Fin.last m).succ) hx
  change normalWeight R (G (q + 1)) (m + 1) x.1 (Fin.last m).succ -
    tangential R G d (m + 1) q x.2 (Fin.last m).succ = 0 at h
  rw [normalWeight_succ, Fin.succ_last, tangential_apply, Fin.snoc_last,
    sub_zero, neg_eq_zero] at h
  exact h

/-- The non-top weights of the degree-one primitive are the prescribed scalar contractions. -/
theorem weight_primitiveDegreeOne (m : ℕ) (c : Fin (m + 1) → R)
    (x : (Fin (m + 1) → G 1) × (Fin (m + 1) → G 0)) (i : Fin m) :
    primitiveDegreeOne R G m c x i =
      c i.castSucc • WeightedCoefficientHomotopy.homotopyZero R G
        (weightComponent R G (m + 1) 0 i.castSucc x) := by
  simp only [primitiveDegreeOne_apply, weightComponent_apply,
    WeightedCoefficientHomotopy.homotopyZero_apply, Fin.succ_castSucc, extend_castSucc]

/-- The non-top weights of the higher primitive are scalar normal contractions. -/
theorem weight_primitivePositive (m q : ℕ) (c : Fin (m + 1) → R)
    (x : (Fin (m + 1) → G (q + 2)) × (Fin (m + 1) → G (q + 1))) (i : Fin m) :
    weightComponent R G m q i (primitivePositive R G m q c x) =
      c i.castSucc • WeightedCoefficientHomotopy.homotopyPositive R G q
        (weightComponent R G (m + 1) (q + 1) i.castSucc x) := by
  simp only [primitivePositive_apply, weightComponent_apply,
    WeightedCoefficientHomotopy.homotopyPositive_apply, Fin.succ_castSucc,
    extend_castSucc, map_zero, Pi.zero_apply, Prod.smul_mk, smul_zero]

/-- Clearing the used weights gives a degree-one primitive when the multiplied
top tangent vanishes. -/
theorem scaled_primitiveDegreeOne_of_top (m : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin m, c i.castSucc * ((i.val + 1 : ℕ) : R) = C)
    (x : (Fin (m + 1) → G 1) × (Fin (m + 1) → G 0))
    (hx : positive R G d (m + 1) 0 x = 0) (hr : residue R G m 0 x = 0)
    (htop : C • x.1 (Fin.last m) = 0) :
    degreeZero R G d m (primitiveDegreeOne R G m c x) = C • x := by
  have hw := ((positive_eq_zero_iff R G d m 0 x).mp hx).2
  apply ext_weights R G m 0
  · rw [residue_degreeZero, map_smul, hr, smul_zero]
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [weightComponent_last_degreeZero, map_smul]
      simp only [weightComponent_apply, Fin.succ_last, extend_last, Prod.smul_mk, smul_zero,
        htop]
      rfl
    | cast i =>
      rw [weightComponent_degreeZero, weight_primitiveDegreeOne, map_smul,
        WeightedCoefficientHomotopy.scaled_primitive_degreeOne R G d
          ((i.val + 1 : ℕ) : R) _ (hw i.castSucc),
        smul_smul, hc, map_smul]

/-- The higher primitive clears only its used weights; its multiplied top tangent is explicit. -/
theorem scaled_primitivePositive_of_top (m q : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin m, c i.castSucc * ((i.val + 1 : ℕ) : R) = C)
    (x : (Fin (m + 1) → G (q + 2)) × (Fin (m + 1) → G (q + 1)))
    (hx : positive R G d (m + 1) (q + 1) x = 0) (hr : residue R G m (q + 1) x = 0)
    (htop : C • x.1 (Fin.last m) = 0) :
    positive R G d m q (primitivePositive R G m q c x) = C • x := by
  have hw := ((positive_eq_zero_iff R G d m (q + 1) x).mp hx).2
  apply ext_weights R G m (q + 1)
  · rw [map_smul, hr, smul_zero]
    change normalWeight R (G (q + 1)) m (fun i => c i.castSucc • (-x.2 i.succ)) 0 -
      tangential R G d m q 0 0 = 0
    rw [normalWeight_zero, map_zero]
    simp only [Pi.zero_apply, sub_self]
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [weightComponent_last_positive, map_smul]
      simp only [weightComponent_apply, Fin.succ_last, extend_last, Prod.smul_mk, smul_zero,
        htop]
      rfl
    | cast i =>
      rw [weightComponent_positive, weight_primitivePositive, map_smul,
        WeightedCoefficientHomotopy.scaled_primitive_positive R G d
          ((i.val + 1 : ℕ) : R) q _ (hw i.castSucc),
        smul_smul, hc, map_smul]

/-- A multiple of every positive weight also kills the possible top tangential torsion. -/
theorem scaled_top_eq_zero (m q : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin (m + 1), c i * ((i.val + 1 : ℕ) : R) = C)
    (x : (Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q))
    (hx : positive R G d (m + 1) q x = 0) : C • x.1 (Fin.last m) = 0 := by
  rw [← hc (Fin.last m), mul_smul, Fin.val_last, Nat.cast_smul_eq_nsmul,
    closed_top_nsmul R G d m q x hx, smul_zero]

/-- A common integral multiple of all weights gives a lower-pole degree-one primitive. -/
theorem scaled_primitiveDegreeOne (m : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin (m + 1), c i * ((i.val + 1 : ℕ) : R) = C)
    (x : (Fin (m + 1) → G 1) × (Fin (m + 1) → G 0))
    (hx : positive R G d (m + 1) 0 x = 0) (hr : residue R G m 0 x = 0) :
    degreeZero R G d m (primitiveDegreeOne R G m c x) = C • x :=
  scaled_primitiveDegreeOne_of_top R G d m C c (fun i => hc i.castSucc) x hx hr
    (scaled_top_eq_zero R G d m 0 C c hc x hx)

/-- A common integral weight multiple gives a lower-pole primitive in all higher degrees. -/
theorem scaled_primitivePositive (m q : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin (m + 1), c i * ((i.val + 1 : ℕ) : R) = C)
    (x : (Fin (m + 1) → G (q + 2)) × (Fin (m + 1) → G (q + 1)))
    (hx : positive R G d (m + 1) (q + 1) x = 0) (hr : residue R G m (q + 1) x = 0) :
    positive R G d m q (primitivePositive R G m q c x) = C • x :=
  scaled_primitivePositive_of_top R G d m q C c (fun i => hc i.castSucc) x hx hr
    (scaled_top_eq_zero R G d m (q + 1) C c hc x hx)

/-- When every positive weight is a unit, the finite degree-one primitive is exact. -/
theorem unit_primitiveDegreeOne (m : ℕ) (u : Fin (m + 1) → Rˣ)
    (hu : ∀ i : Fin (m + 1), (u i : R) = ((i.val + 1 : ℕ) : R))
    (x : (Fin (m + 1) → G 1) × (Fin (m + 1) → G 0))
    (hx : positive R G d (m + 1) 0 x = 0) (hr : residue R G m 0 x = 0) :
    degreeZero R G d m (primitiveDegreeOne R G m (fun i => ↑((u i)⁻¹)) x) = x := by
  have hc (i : Fin (m + 1)) : (↑((u i)⁻¹) : R) * ((i.val + 1 : ℕ) : R) = 1 :=
    Units.inv_mul_eq_one.mpr (hu i)
  simpa only [one_smul] using scaled_primitiveDegreeOne R G d m 1 _ hc x hx hr

/-- Unit weights give the finite higher-degree primitive with one less ordinary pole. -/
theorem unit_primitivePositive (m q : ℕ) (u : Fin (m + 1) → Rˣ)
    (hu : ∀ i : Fin (m + 1), (u i : R) = ((i.val + 1 : ℕ) : R))
    (x : (Fin (m + 1) → G (q + 2)) × (Fin (m + 1) → G (q + 1)))
    (hx : positive R G d (m + 1) (q + 1) x = 0) (hr : residue R G m (q + 1) x = 0) :
    positive R G d m q (primitivePositive R G m q (fun i => ↑((u i)⁻¹)) x) = x := by
  have hc (i : Fin (m + 1)) : (↑((u i)⁻¹) : R) * ((i.val + 1 : ℕ) : R) = 1 :=
    Units.inv_mul_eq_one.mpr (hu i)
  simpa only [one_smul] using scaled_primitivePositive R G d m q 1 _ hc x hx hr

end Projective.FinitePolarPrimitive
