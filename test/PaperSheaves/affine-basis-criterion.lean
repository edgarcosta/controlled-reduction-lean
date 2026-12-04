import PoleReduction.DifferentialForms.AffineCech.BasisCriterion

open CategoryTheory TopologicalSpace Opposite
open Projective.GeometricCohomology.AffineCech

universe u

example {T : TopCat.{u}} (B : Set (Opens T)) (F : TopCat.Sheaf AddCommGrpCat.{u} T) :
    BasisCechExact B F ↔
      ∀ W ∈ B, ∀ (n : ℕ) (U : Fin n → Opens T),
        (∀ i, U i ∈ B) → (∀ i, U i ≤ W) → iSup U = W →
        ∀ q : ℕ, ((cechComplexFunctor U).obj F.obj).ExactAt (q + 1) := Iff.rfl
