import PoleReduction.DifferentialForms.ToricControlledRow
import Mathlib.LinearAlgebra.Pi

/-! # A stored row of a toric controlled reduction

A coefficient array indexed by a finite set of lattice points is extended by zero
outside that set. Multiplication by a monomial shifts its indices. The rows below
use any fixed integral linear maps on the shifted input, in particular the CHK
splitting. Its decomposition identity enters the separate cohomology theorem.
-/

namespace CHK

open scoped BigOperators

noncomputable section

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- The Laurent polynomial with coefficients `g` and exponents in `s`. -/
def laurent {s : Finset (ι → ℤ)} (g : s → R) : (ι → ℤ) →₀ R :=
  Finsupp.onFinset s (fun v ↦ if h : v ∈ s then g ⟨v, h⟩ else 0)
    (fun v hv ↦ by by_contra h; simp [h] at hv)

@[simp] theorem laurent_at {s : Finset (ι → ℤ)} (g : s → R) (v : s) :
    laurent g v = g v := by simp [laurent]

/-- Embed multiplication by the monomial with exponent `ν` in the target support.
The containment ensures that every shifted input coefficient is retained. -/
def shiftInto (s t : Finset (ι → ℤ)) (ν : ι → ℤ) (_fits : ∀ v ∈ s, v + ν ∈ t) :
    (s → R) →ₗ[R] (t → R) where
  toFun g u := if h : (u.val - ν) ∈ s then g ⟨u.val - ν, h⟩ else 0
  map_add' g g' := by ext u; dsimp; split <;> simp
  map_smul' r g := by ext u; dsimp; split <;> simp

@[simp] theorem shiftInto_at (s t : Finset (ι → ℤ)) (ν : ι → ℤ)
    (fits : ∀ v ∈ s, v + ν ∈ t) (g : s → R) (v : s) :
    shiftInto s t ν fits g ⟨v.val + ν, fits _ v.property⟩ = g v := by
  simp [shiftInto, v.property]

variable {s t : Finset (ι → ℤ)}

/-- A fixed integral splitting component after multiplication by the monomial. -/
def component (ν : ι → ℤ) (fits : ∀ v ∈ s, v + ν ∈ t) (A : (t → R) →ₗ[R] (s → R)) :
    (s → R) →ₗ[R] (s → R) := A.comp (shiftInto s t ν fits)

section Numerator

variable (k : R) (w ν : ι → ℤ) (fits : ∀ v ∈ s, v + ν ∈ t)
  (A₀ : (t → R) →ₗ[R] (s → R)) (A : ι → (t → R) →ₗ[R] (s → R))

/-- The Laurent numerator before the one scalar division at pole index `k`. -/
def numerator (g : s → R) : (ι → ℤ) →₀ R :=
  k • laurent (component ν fits A₀ g) +
    ∑ i, CHKToricRow.weighted i w (laurent (component ν fits (A i) g))

theorem numerator_coeff (g : s → R) (v : s) :
    numerator k w ν fits A₀ A g v =
      k * component ν fits A₀ g v +
        ∑ i, ((v.val i + w i : ℤ) : R) * component ν fits (A i) g v := by
  unfold numerator
  rw [CHKToricRow.row_coeff]
  simp

/-- The coefficient of the controlled numerator at `v`, as an integral linear functional. -/
def storedRow (v : s) : (s → R) →ₗ[R] R where
  toFun g := numerator k w ν fits A₀ A g v
  map_add' g h := by
    simp only [numerator_coeff, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  map_smul' r g := by
    simp only [numerator_coeff, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp only [mul_left_comm k r, mul_left_comm _ r, ← Finset.mul_sum, mul_add]

/-- The common multiplier divisor divides this stored row for every input. -/
theorem dvd_storedRow (v : s) (g : s → R) (c : R) (hk : c ∣ k)
    (hw : ∀ i, c ∣ ((v.val i + w i : ℤ) : R)) :
    c ∣ storedRow k w ν fits A₀ A v g :=
  CHKToricRow.dvd_row k c w _ _ v hk hw

end Numerator

/-- A stored coefficient in column `t` is the row evaluated at its monomial. -/
def entry {σ : Type*} [DecidableEq σ] (L : (σ → R) →ₗ[R] R) (t : σ) : R :=
  L (Pi.single t 1)

/-- The matrix row applied to a coefficient array is the dot product with its entries. -/
theorem row_as_sum {σ : Type*} [Fintype σ] [DecidableEq σ] (L : (σ → R) →ₗ[R] R) (g : σ → R) :
    L g = ∑ t, entry L t * g t := by
  calc
    L g = L (∑ t, Pi.single t (g t)) :=
      congrArg L (LinearMap.sum_single_apply (fun _ : σ ↦ R) g).symm
    _ = _ := ?_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  have h : Pi.single t (g t) = g t • Pi.single (M := fun _ : σ ↦ R) t 1 := by
    rw [← Pi.single_smul]; simp
  rw [h, map_smul, smul_eq_mul, mul_comm]
  rfl

end

end CHK
