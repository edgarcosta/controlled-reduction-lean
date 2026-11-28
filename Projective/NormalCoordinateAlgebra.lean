import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial coordinates along a nilpotent principal ideal

An algebra section of a quotient with nilpotent principal kernel generates
the entire thickening after adjoining one normal variable.  This statement
does not require regularity of that variable; regularity is needed for the
injectivity statement in `NormalJetCoordinates`.
-/

noncomputable section

namespace Projective.NormalCoordinates

open Polynomial

variable {R B C : Type*} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra R C]

/-- Evaluation in a commutative target, with the given algebra coefficient map. -/
def evaluation (sigma : B →ₐ[R] C) (x : C) : B[X] →ₐ[R] C :=
  Polynomial.eval₂AlgHom sigma x (fun _ => Commute.all _ _)

@[simp]
theorem evaluation_C (sigma : B →ₐ[R] C) (x : C) (b : B) :
    evaluation sigma x (Polynomial.C b) = sigma b := by
  simp [evaluation]

@[simp]
theorem evaluation_X (sigma : B →ₐ[R] C) (x : C) :
    evaluation sigma x Polynomial.X = x := by
  simp [evaluation]

/-- Evaluation commutes with a homomorphism on the target. -/
theorem map_evaluation {E : Type*} [CommRing E] [Algebra R E]
    (q : C →ₐ[R] E) (sigma : B →ₐ[R] C) (x : C) (P : B[X]) :
    q (evaluation sigma x P) = evaluation (q.comp sigma) (q x) P := by
  exact Polynomial.hom_eval₂ P sigma.toRingHom q.toRingHom x

/-- Reducing a polynomial along a section extracts its constant coefficient. -/
theorem reduction_evaluation (q : C →ₐ[R] B) (sigma : B →ₐ[R] C)
    (hsigma : q.comp sigma = AlgHom.id R B) (x : C) (hx : q x = 0)
    (P : B[X]) : q (evaluation sigma x P) = P.coeff 0 := by
  rw [map_evaluation, hsigma, hx]
  exact Polynomial.eval₂_at_zero _

/-- Every element is its lifted residue plus a multiple of the normal variable. -/
theorem exists_residue_add_mul (q : C →ₐ[R] B) (sigma : B →ₐ[R] C)
    (hsigma : q.comp sigma = AlgHom.id R B) (x : C)
    (hker : RingHom.ker q.toRingHom = Ideal.span {x}) (c : C) :
    ∃ d : C, c = sigma (q c) + x * d := by
  have hs (b : B) : q (sigma b) = b := congrArg (fun f : B →ₐ[R] B => f b) hsigma
  have h : c - sigma (q c) ∈ RingHom.ker q.toRingHom := by
    change q (c - sigma (q c)) = 0
    simp [hs]
  rw [hker, Ideal.mem_span_singleton] at h
  obtain ⟨d, hd⟩ := h
  exact ⟨d, by linear_combination hd⟩

/-- A section and a nilpotent generator of the quotient kernel give polynomial
coordinates on the entire thickening. -/
theorem evaluation_surjective_of_nilpotent_kernel
    (q : C →ₐ[R] B) (sigma : B →ₐ[R] C)
    (hsigma : q.comp sigma = AlgHom.id R B) (x : C)
    (hker : RingHom.ker q.toRingHom = Ideal.span {x})
    (n : ℕ) (hn : x ^ n = 0) : Function.Surjective (evaluation sigma x) := by
  have approx : ∀ k : ℕ, ∀ c : C,
      ∃ P : B[X], ∃ d : C, c = evaluation sigma x P + x ^ k * d := by
    intro k
    induction k with
    | zero =>
      intro c
      exact ⟨0, c, by simp⟩
    | succ k ih =>
      intro c
      obtain ⟨P, d, hd⟩ := ih c
      obtain ⟨e, he⟩ := exists_residue_add_mul q sigma hsigma x hker d
      refine ⟨P + Polynomial.C (q d) * Polynomial.X ^ k, e, ?_⟩
      simp only [map_add, map_mul, map_pow, evaluation_C, evaluation_X]
      calc
        c = evaluation sigma x P + x ^ k * d := hd
        _ = evaluation sigma x P + x ^ k * (sigma (q d) + x * e) := by rw [← he]
        _ = evaluation sigma x P + sigma (q d) * x ^ k + x ^ (k + 1) * e := by
          rw [pow_succ]
          ring
  intro c
  obtain ⟨P, d, hd⟩ := approx n c
  exact ⟨P, by simpa [hn] using hd.symm⟩

end Projective.NormalCoordinates
