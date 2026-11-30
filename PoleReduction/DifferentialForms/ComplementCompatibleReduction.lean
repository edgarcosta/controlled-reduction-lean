import PoleReduction.DifferentialForms.ComplementPrimitiveOverlap
import PoleReduction.DifferentialForms.ComplementCompatibleForms

/-! # Integral reduction by a compatible explicit primitive

The primitive is an element of the actual equalizer complex. Consequently the
integral reduction difference is exact in that complex, before any comparison
with scheme de Rham cohomology.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d m : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Homogeneous coefficients give a specified compatible primitive, including negative degrees. -/
def complementCompatiblePrimitive {q : ℤ} (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ l, (a l).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) q)
    (k : ℕ) (hq : q + (n + 1 : ℕ) = (k : ℤ) * (d : ℤ)) :
    complementCompatibleForms R f hf n :=
  ⟨fun i => complementChartReductionPrimitive R f hf i a k,
    fun i j => complementOverlap_primitive_int R f hf a ha i j k hq⟩

@[simp]
theorem complementCompatiblePrimitive_apply {q : ℤ} (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ l, (a l).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) q)
    (k : ℕ) (hq : q + (n + 1 : ℕ) = (k : ℤ) * (d : ℤ)) (i : Fin (n + 2)) :
    (complementCompatiblePrimitive R f hf a ha k hq).val i =
      complementChartReductionPrimitive R f hf i a k := rfl

/-- A homogeneous splitting has the coefficient weight required for the pole step. -/
theorem splittingCoefficient_pole_degree (f : Coordinates R (n + 1))
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun l => pderiv l f) (d - 1) (fun _ => hf.pderiv) m)
    (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ))
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d) (l : Fin (n + 2)) :
    (s.coefficient l b).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ)) := by
  have hdeg : (m : ℤ) - ((d - 1 : ℕ) : ℤ) =
      (k : ℤ) * (d : ℤ) - (n + 1 : ℕ) := by
    have hm' : (m : ℤ) + ((n : ℤ) + 2) = ((k : ℤ) + 1) * (d : ℤ) := by
      exact_mod_cast hm
    rw [Nat.cast_sub hd]
    push_cast
    nlinarith only [hm']
  have hi : (s.coefficient l b).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((m : ℤ) - ((d - 1 : ℕ) : ℤ)) := (s.sectionMap b l).property
  simpa only [hdeg] using hi

/-- The reduction operator lowers numerator degree by the hypersurface degree. -/
theorem splittingReduction_pole_degree (f : Coordinates R (n + 1))
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun l => pderiv l f) (d - 1) (fun _ => hf.pderiv) m)
    (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ)) :
    (s.reductionOperator b).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((m : ℤ) - (d : ℤ)) := by
  have h := s.reductionOperator_homogeneous b
  convert h using 1
  rw [Nat.cast_sub hd]
  ring

/-- The compatible primitive supplied by one fixed integral linear splitting. -/
def complementCompatibleSplittingPrimitive (f : Coordinates R (n + 1))
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun l => pderiv l f) (d - 1) (fun _ => hf.pderiv) m)
    (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ))
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d) :
    complementCompatibleForms R f hf n :=
  complementCompatiblePrimitive R f hf (fun l => s.coefficient l b)
    (splittingCoefficient_pole_degree R f hd hf s b k hm) k (by omega)

/-- The high-pole term as an element of the compatible-family complex. -/
def complementCompatibleSplittingInput (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ))
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d) :
    complementCompatibleForms R f hf (n + 1) :=
  complementCompatiblePoleForm R f b.val hf (Koszul.homogeneous_nat_of_int b.property)
    (k + 1) hm

/-- The reduced numerator defines a compatible pole form, including negative zero degrees. -/
def complementCompatibleSplittingOutput (f : Coordinates R (n + 1))
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun l => pderiv l f) (d - 1) (fun _ => hf.pderiv) m)
    (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ))
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d) :
    complementCompatibleForms R f hf (n + 1) :=
  complementCompatiblePoleFormInt R f (s.reductionOperator b) hf
    (splittingReduction_pole_degree R f hd hf s b) k (by
      have he : (m : ℤ) + (n + 2 : ℕ) = ((k : ℤ) + 1) * (d : ℤ) := by
        exact_mod_cast hm
      nlinarith only [he])

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 800000 in
-- The subtype equality is checked on the actual forms on each original chart.
/-- The integral reduction difference is the derivative of one compatible primitive. -/
theorem complementCompatibleSplittingPrimitive_derivative (f : Coordinates R (n + 1))
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun l => pderiv l f) (d - 1) (fun _ => hf.pderiv) m)
    (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ))
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d) :
    complementCompatibleDerivative R f hf n
        (complementCompatibleSplittingPrimitive R f hd hf s b k hm) =
      k • complementCompatibleSplittingInput R f hf b k hm -
        complementCompatibleSplittingOutput R f hd hf s b k hm := by
  apply Subtype.ext
  funext i
  exact complementChart_splitting_primitive_derivative R f hd hf s b k hm i

/-- Exactness in the equalizer complex is now proved, with its primitive specified. -/
theorem complementCompatibleSplitting_exact (f : Coordinates R (n + 1))
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun l => pderiv l f) (d - 1) (fun _ => hf.pderiv) m)
    (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ))
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d) :
    k • complementCompatibleSplittingInput R f hf b k hm -
        complementCompatibleSplittingOutput R f hd hf s b k hm ∈
      LinearMap.range (complementCompatibleDerivative R f hf n) :=
  ⟨complementCompatibleSplittingPrimitive R f hd hf s b k hm,
    complementCompatibleSplittingPrimitive_derivative R f hd hf s b k hm⟩

end Projective.DifferentialForms
