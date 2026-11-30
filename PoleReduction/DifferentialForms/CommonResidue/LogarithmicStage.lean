import PoleReduction.DifferentialForms.CommonResidue.LogPrincipalParts

/-! # Geometric logarithmic stages along the normal divisor

Regular forms and wedges of `dt/t` with regular logarithmic forms define
these stages before choosing normal coordinates. Their classes lie in every
positive pole stage.
-/

noncomputable section

namespace Projective.CommonResidue

variable (R P A : Type*) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P) (t : P) [IsLocalization.Away t A]

/-- The actual form `dt/t` wedged on the left with a restricted regular form. -/
def logWedge (q : ℕ) : LogForms R P y q →ₗ[P]
    LogForms R A (fun i => algebraMap P A (y i)) (q + 1) :=
  (divide R P A y t (q + 1) 1).comp
    (logWedgeLeft R P y q (LogCotangent.d R P y t))

/-- Logarithmic forms along the enlarged boundary, as actual localized forms. -/
def L : (q : ℕ) → Submodule P (LogForms R A (fun i => algebraMap P A (y i)) q)
  | 0 => pole R P A y t 0 0
  | q + 1 => LinearMap.range (reg R P A y (q + 1)) ⊔ LinearMap.range (logWedge R P A y t q)

@[simp] theorem L_zero : L R P A y t 0 = pole R P A y t 0 0 := rfl

/-- The principal part of a geometric logarithmic generator. -/
def logGenerator (q : ℕ) : LogForms R P y q →ₗ[P] Q R P A y (q + 1) :=
  (classOf R P A y (q + 1)).comp (logWedge R P A y t q)

/-- A logarithmic generator with its membership in the geometric image. -/
def logGeneratorInRange (q : ℕ) : LogForms R P y q →ₗ[P]
    LinearMap.range (logGenerator R P A y t q) :=
  (logGenerator R P A y t q).rangeRestrict

/-- Geometric logarithmic generators represented at any positive pole bound. -/
def logStage (q : ℕ) : (m : ℕ) → LogForms R P y q →ₗ[P] PP R P A y t (q + 1) (m + 1)
  | 0 => (numerator R P A y t (q + 1) 1).comp
      (logWedgeLeft R P y q (LogCotangent.d R P y t))
  | m + 1 => (inc R P A y t).comp (logStage q m)

@[simp] theorem logStage_val (q m : ℕ) (w : LogForms R P y q) :
    (logStage R P A y t q m w).val = logGenerator R P A y t q w := by
  induction m with
  | zero => rfl
  | succ m hm => exact hm

@[simp] theorem inc_logStage (q m : ℕ) (w : LogForms R P y q) :
    inc R P A y t (logStage R P A y t q m w) = logStage R P A y t q (m + 1) w := rfl

/-- The image modulo regular forms is exactly the geometric logarithmic generator image. -/
theorem classOf_L (q : ℕ) :
    (L R P A y t (q + 1)).map (classOf R P A y (q + 1)) =
      LinearMap.range (logGenerator R P A y t q) := by
  rw [L, Submodule.map_sup, ← LinearMap.range_comp, ← LinearMap.range_comp]
  have h : (classOf R P A y (q + 1)).comp (reg R P A y (q + 1)) = 0 := by
    apply LinearMap.ext
    intro w
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, rfl⟩
  rw [h, LinearMap.range_zero, bot_sup_eq]
  rfl

/-- Logarithmic membership of an actual form is detected by its principal-part class. -/
theorem mem_L_iff (q : ℕ) (w : LogForms R A (fun i => algebraMap P A (y i)) (q + 1)) :
    w ∈ L R P A y t (q + 1) ↔
      classOf R P A y (q + 1) w ∈ LinearMap.range (logGenerator R P A y t q) := by
  constructor
  · intro hw
    rw [← classOf_L]
    exact ⟨w, hw, rfl⟩
  · rintro ⟨v, hv⟩
    have hz : w - logWedge R P A y t q v ∈ LinearMap.range (reg R P A y (q + 1)) := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change classOf R P A y (q + 1) (w - logWedge R P A y t q v) = 0
      rw [map_sub, ← hv]
      exact sub_self _
    have hd : w = (w - logWedge R P A y t q v) + logWedge R P A y t q v := by abel
    rw [hd]
    exact Submodule.add_mem_sup hz ⟨v, rfl⟩

end Projective.CommonResidue
