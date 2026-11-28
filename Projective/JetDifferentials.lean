import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Submodule.RestrictScalars

/-!
# Differentiation between successive principal jets

An actual derivation sends multiples of `t^(m+1)` to multiples of `t^m`.
It therefore induces a map from the order `m+1` function quotient to the
order `m` quotient of the original differential module. The target is a
quotient of the original module, not the differential module of a quotient
ring. These maps commute with every further truncation.
-/

noncomputable section

namespace Projective.JetDifferentials

variable (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Multiples of a parameter power, retaining the base-ring linear structure. -/
def multiples (t : A) (m : Nat) : Submodule R M :=
  LinearMap.range ((t ^ m) • (LinearMap.id : M →ₗ[R] M))

@[simp]
theorem mem_multiples (t : A) (m : Nat) (w : M) :
    w ∈ multiples R A M t m ↔ ∃ v : M, t ^ m • v = w := Iff.rfl

/-- The finite quotient of the original module by a parameter power. -/
abbrev Jet (t : A) (m : Nat) := M ⧸ multiples R A M t m

theorem multiples_antitone (t : A) : Antitone (multiples R A M t) := by
  intro m n h w hw
  obtain ⟨v, rfl⟩ := hw
  refine ⟨t ^ (n - m) • v, ?_⟩
  change t ^ m • (t ^ (n - m) • v) = t ^ n • v
  rw [smul_smul, ← pow_add, Nat.add_sub_of_le h]

/-- The actual map between finite quotients of the original module. -/
def truncate (t : A) {m n : Nat} (h : m ≤ n) :
    Jet R A M t n →ₗ[R] Jet R A M t m :=
  Submodule.factor (multiples_antitone R A M t h)

@[simp]
theorem truncate_mk (t : A) {m n : Nat} (h : m ≤ n) (w : M) :
    truncate R A M t h ((multiples R A M t n).mkQ w) =
      (multiples R A M t m).mkQ w := rfl

variable {R A M}

omit [IsScalarTower R A M] in
/-- The Leibniz rule gives the precise loss of one parameter-adic order. -/
theorem derivation_pow_mul (d : Derivation R A M) (t a : A) (m : Nat) :
    d (t ^ (m + 1) * a) =
      t ^ m • ((m + 1) • (a • d t) + t • d a) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel, smul_add]
  rw [add_comm]
  congr 1
  · rw [smul_comm a (m + 1), smul_comm a (t ^ m), smul_comm (m + 1) (t ^ m)]
  · rw [pow_succ, mul_smul]

theorem derivation_maps_multiples (d : Derivation R A M) (t : A) (m : Nat) :
    multiples R A A t (m + 1) ≤
      (multiples R A M t m).comap d.toLinearMap := by
  rintro a ⟨b, rfl⟩
  exact ⟨(m + 1) • (b • d t) + t • d b, (derivation_pow_mul d t b m).symm⟩

/-- A derivation on functions modulo one extra order, valued in module jets. -/
def derivation (d : Derivation R A M) (t : A) (m : Nat) :
    Jet R A A t (m + 1) →ₗ[R] Jet R A M t m :=
  (multiples R A A t (m + 1)).mapQ (multiples R A M t m)
    d.toLinearMap (derivation_maps_multiples d t m)

@[simp]
theorem derivation_mk (d : Derivation R A M) (t : A) (m : Nat) (a : A) :
    derivation d t m ((multiples R A A t (m + 1)).mkQ a) =
      (multiples R A M t m).mkQ (d a) := rfl

/-- Changing the order before or after differentiation gives the same map. -/
theorem truncate_comp_derivation (d : Derivation R A M) (t : A)
    {m n : Nat} (h : m ≤ n) :
    (truncate R A M t h).comp (derivation d t n) =
      (derivation d t m).comp
        (truncate R A A t (Nat.add_le_add_right h 1)) := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := (multiples R A A t (n + 1)).mkQ_surjective x
  rfl

/-- The universal relative differential has the same genuine finite-jet map. -/
abbrev kaehlerDerivative (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (t : A) (m : Nat) :=
  derivation (KaehlerDifferential.D R A) t m

@[simp]
theorem kaehlerDerivative_mk (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (t : A) (m : Nat) (a : A) :
    kaehlerDerivative R A t m ((multiples R A A t (m + 1)).mkQ a) =
      (multiples R A (KaehlerDifferential R A) t m).mkQ
        (KaehlerDifferential.D R A a) := rfl

end Projective.JetDifferentials
