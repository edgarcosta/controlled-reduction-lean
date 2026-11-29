import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-!
# Integral homotopy of a normal-first coefficient weight

For a base-linear coefficient differential, the weight operator has matrix
`(a,b) ↦ (d a,-k • a-d b)`. The degree-minus-one operator is `(-b,0)`.
Their anticommutator is multiplication by `k`, including the degree-zero
and degree-one boundaries. No invertibility or torsion-freeness is used in
this identity. A primitive is obtained only when the weight is a unit.
-/

noncomputable section

namespace Projective.WeightedCoefficientHomotopy

variable (R : Type*) [CommRing R]
variable (G : ℕ → Type*) [∀ q, AddCommGroup (G q)] [∀ q, Module R (G q)]
variable (d : ∀ q, G q →ₗ[R] G (q + 1)) (k : R)

/-- A degree-zero polar coefficient has no normal source component. -/
def degreeZero : G 0 →ₗ[R] G 1 × G 0 :=
  (d 0).prod (-k • LinearMap.id)

/-- The differential at one logarithmic weight in positive degree. -/
def positive (q : ℕ) : G (q + 1) × G q →ₗ[R] G (q + 2) × G (q + 1) :=
  ((d (q + 1)).comp (LinearMap.fst R _ _)).prod
    ((-k • LinearMap.fst R _ _) - (d q).comp (LinearMap.snd R _ _))

@[simp]
theorem degreeZero_apply (a : G 0) :
    degreeZero R G d k a = (d 0 a, -k • a) := rfl

@[simp]
theorem positive_apply (q : ℕ) (a : G (q + 1)) (b : G q) :
    positive R G d k q (a, b) = (d (q + 1) a, -k • a - d q b) := rfl

/-- The homotopy from degree one to degree zero. -/
def homotopyZero : G 1 × G 0 →ₗ[R] G 0 := -LinearMap.snd R _ _

/-- The homotopy between positive degrees. -/
def homotopyPositive (q : ℕ) : G (q + 2) × G (q + 1) →ₗ[R] G (q + 1) × G q :=
  (-LinearMap.snd R _ _).prod 0

@[simp]
theorem homotopyZero_apply (a : G 1) (b : G 0) :
    homotopyZero R G (a, b) = -b := rfl

@[simp]
theorem homotopyPositive_apply (q : ℕ) (a : G (q + 2)) (b : G (q + 1)) :
    homotopyPositive R G q (a, b) = (-b, 0) := rfl

/-- The scaled homotopy identity at the bottom of the complex. -/
theorem homotopy_degreeZero (a : G 0) :
    homotopyZero R G (degreeZero R G d k a) = k • a := by
  simp [degreeZero_apply, homotopyZero_apply]

/-- The integral identity in degree one, including its degree-zero target. -/
theorem homotopy_degreeOne (x : G 1 × G 0) :
    degreeZero R G d k (homotopyZero R G x) +
        homotopyPositive R G 0 (positive R G d k 0 x) = k • x := by
  rcases x with ⟨a, b⟩
  apply Prod.ext
  · change d 0 (-b) + -(-k • a - d 0 b) = k • a
    rw [map_neg, neg_smul]
    abel
  · change -k • (-b) + 0 = k • b
    simp

/-- The integral anticommutator in every remaining positive degree. -/
theorem homotopy_positive (q : ℕ) (x : G (q + 2) × G (q + 1)) :
    positive R G d k q (homotopyPositive R G q x) +
        homotopyPositive R G (q + 1) (positive R G d k (q + 1) x) = k • x := by
  rcases x with ⟨a, b⟩
  apply Prod.ext
  · change d (q + 1) (-b) + -(-k • a - d (q + 1) b) = k • a
    rw [map_neg, neg_smul]
    abel
  · change -k • (-b) - d q 0 + 0 = k • b
    simp

variable (hd : ∀ q (x : G q), d (q + 1) (d q x) = 0)

include hd in
/-- Square zero from degree zero retains the normal weight. -/
theorem positive_degreeZero (a : G 0) :
    positive R G d k 0 (degreeZero R G d k a) = 0 := by
  apply Prod.ext
  · exact hd 0 a
  · change -k • d 0 a - d 0 (-k • a) = 0
    rw [map_smul, sub_self]

include hd in
/-- Square zero in positive degree needs only the coefficient square-zero rule. -/
theorem positive_sq (q : ℕ) (x : G (q + 1) × G q) :
    positive R G d k (q + 1) (positive R G d k q x) = 0 := by
  rcases x with ⟨a, b⟩
  apply Prod.ext
  · exact hd (q + 1) a
  · change -k • d (q + 1) a - d (q + 1) (-k • a - d q b) = 0
    rw [map_sub, map_smul, hd, sub_zero, sub_self]

/-- A closed degree-one coefficient becomes a boundary after multiplication by its weight. -/
theorem scaled_primitive_degreeOne (x : G 1 × G 0)
    (hx : positive R G d k 0 x = 0) :
    degreeZero R G d k (homotopyZero R G x) = k • x := by
  simpa only [hx, map_zero, add_zero] using homotopy_degreeOne R G d k x

/-- The integral primitive identity in higher degrees keeps the integer factor. -/
theorem scaled_primitive_positive (q : ℕ) (x : G (q + 2) × G (q + 1))
    (hx : positive R G d k (q + 1) x = 0) :
    positive R G d k q (homotopyPositive R G q x) = k • x := by
  simpa only [hx, map_zero, add_zero] using homotopy_positive R G d k q x

/-- A unit weight can be divided out in degree one. -/
theorem unit_primitive_degreeOne (u : Rˣ) (x : G 1 × G 0)
    (hx : positive R G d (u : R) 0 x = 0) :
    degreeZero R G d (u : R) ((↑(u⁻¹) : R) • homotopyZero R G x) = x := by
  rw [map_smul, scaled_primitive_degreeOne R G d (u : R) x hx, smul_smul]
  simp

/-- A unit weight can be divided out in every higher degree. -/
theorem unit_primitive_positive (u : Rˣ) (q : ℕ) (x : G (q + 2) × G (q + 1))
    (hx : positive R G d (u : R) (q + 1) x = 0) :
    positive R G d (u : R) q ((↑(u⁻¹) : R) • homotopyPositive R G q x) = x := by
  rw [map_smul, scaled_primitive_positive R G d (u : R) q x hx, smul_smul]
  simp

/-- A closed degree-zero coefficient at a unit weight vanishes. -/
theorem unit_degreeZero_eq_zero (u : Rˣ) (a : G 0)
    (ha : degreeZero R G d (u : R) a = 0) : a = 0 := by
  have h : (u : R) • a = 0 := by
    rw [← homotopy_degreeZero R G d (u : R) a, ha, map_zero]
  have h' := congrArg (fun b : G 0 => (↑(u⁻¹) : R) • b) h
  simpa only [smul_smul, Units.inv_mul, one_smul, smul_zero] using h'

/-- The weight-zero normal residue has the negative coefficient differential. -/
theorem zero_weight_normal (q : ℕ) (b : G q) :
    positive R G d (0 : R) q (0, b) = (0, -d q b) := by
  simp only [positive_apply, map_zero, neg_zero, zero_smul, zero_sub]

end Projective.WeightedCoefficientHomotopy
