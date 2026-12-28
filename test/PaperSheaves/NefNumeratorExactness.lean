import PoleReduction.Toric.ToricNefExactness
import Mathlib.Data.ZMod.Basic

/-! Public applications of positive numerator exactness over arbitrary coefficient rings. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Projective Projective.FiniteOrderedCech
open Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : ToricChart.SmoothFan f)
  {Q : Finset (s → ℤ)} (a : F.CartierSupportData Q) [LinearOrder F.Cone]

example (r : ℕ) (hr : 0 < r) : IsZero ((F.numeratorCech a).homology r) :=
  F.numeratorCech_homology_isZero a r hr

private def zeroSupportData : F.CartierSupportData {0} where
  q := fun _ => 0
  q_mem := fun _ => Finset.mem_singleton_self _
  q_le := by
    intro c u hu i
    have hu' : u = 0 := Finset.mem_singleton.mp hu
    simp [hu']

example : IsZero ((F.numeratorCech (zeroSupportData F)).homology 1) :=
  F.numeratorCech_homology_isZero (zeroSupportData F) 1 (by decide)

example (x : Cochains (fun I => F.Numerators a I) 2)
    (hx : F.numeratorDelta a 2 x = 0) :
    ∃ y : Cochains (fun I => F.Numerators a I) 1, F.numeratorDelta a 1 y = x := by
  have h := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    (F.numeratorCech_homology_isZero a 2 (by decide))
  rw [HomologicalComplex.exactAt_iff' _ 1 2 3 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h
  exact h x hx

example {f : AddMonoidAlgebra (ZMod 6) (s → ℤ)} (F : ToricChart.SmoothFan f)
    [LinearOrder F.Cone] (a : F.CartierSupportData Q) :
    IsZero ((F.numeratorCech a).homology 1) :=
  F.numeratorCech_homology_isZero a 1 (by decide)

example {f : AddMonoidAlgebra (ZMod 1) (Empty → ℤ)} (F : ToricChart.SmoothFan f)
    [LinearOrder F.Cone] (r : ℕ) (hr : 0 < r) :
    IsZero ((F.numeratorCech (zeroSupportData F)).homology r) :=
  F.numeratorCech_homology_isZero (zeroSupportData F) r hr
