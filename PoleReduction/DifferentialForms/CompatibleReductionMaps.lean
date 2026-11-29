import PoleReduction.DifferentialForms.ComplementCompatibleReduction

/-! # The integral reduction identity as an identity of linear maps

The displayed compatible primitive is linear in the numerator for one fixed
integral splitting. The derivative identity therefore holds before choosing an
individual numerator or any matrix basis.
-/

set_option backward.isDefEq.respectTransparency true

noncomputable section
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

section PrimitiveLinear

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- The displayed primitive is linear in its numerator coefficient family. -/
def eulerReductionPrimitiveLinear {n : ℕ} (t : Fin (n + 2) → A) (u : A) (k : ℕ) :
    (Fin (n + 2) → A) →ₗ[A] Forms R A n where
  toFun a := eulerReductionPrimitive R A t a u k
  map_add' a b := by
    simp only [eulerReductionPrimitive, Pi.add_apply, add_mul, add_smul,
      smul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    change eulerReductionPrimitive R A t (fun i => c * a i) u k =
      c • eulerReductionPrimitive R A t a u k
    simpa only [one_mul, one_pow, mul_one] using
      eulerReductionPrimitive_scale R A t a u 1 c k

/-- The same coefficient map over the base ring, with its scalar action explicit. -/
def eulerReductionPrimitiveBaseLinear {n : ℕ} (t : Fin (n + 2) → A) (u : A) (k : ℕ) :
    (Fin (n + 2) → A) →ₗ[R] Forms R A n where
  toFun a := eulerReductionPrimitive R A t a u k
  map_add' a b := (eulerReductionPrimitiveLinear R A t u k).map_add a b
  map_smul' r a := by
    change eulerReductionPrimitive R A t (r • a) u k =
      (algebraMap R A r) • eulerReductionPrimitive R A t a u k
    have he : r • a = (algebraMap R A r) • a := by
      funext i
      exact Algebra.smul_def r (a i)
    rw [he]
    exact (eulerReductionPrimitiveLinear R A t u k).map_smul (algebraMap R A r) a

theorem form_zsmul_base_smul {q : ℕ} (z : ℤ) (r : R) (w : Forms R A q) :
    z • (r • w) = r • (z • w) := by
  change z • ((algebraMap R A r) • w) = (algebraMap R A r) • (z • w)
  exact smul_comm z (algebraMap R A r) w

end PrimitiveLinear

open Hypersurface
variable (R : Type*) [CommRing R] {n d m : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The chart primitive depends linearly on the original homogeneous numerator. -/
def complementChartSplittingPrimitiveLinear (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun l => pderiv l f) (d - 1) (fun _ => hf.pderiv) m)
    (i : Fin (n + 2)) (k : ℕ) :
    Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ) →ₗ[R]
      Forms R (ComplementChartRing R (n + 1) f hf i) n :=
  (eulerReductionPrimitiveBaseLinear R (ComplementChartRing R (n + 1) f hf i)
      (fun l => complementChartSpecialization R f hf i (X l))
      (IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
        (chartEquation R (n + 1) f hf i)) k).comp
    (LinearMap.pi (fun l => (complementChartSpecialization R f hf i).toLinearMap.comp
      (s.coefficient l)))

@[simp]
theorem complementChartSplittingPrimitiveLinear_apply (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun l => pderiv l f) (d - 1) (fun _ => hf.pderiv) m)
    (i : Fin (n + 2)) (k : ℕ) (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ)) :
    complementChartSplittingPrimitiveLinear R f hf s i k b =
      complementChartReductionPrimitive R f hf i (fun l => s.coefficient l b) k := rfl

/-- One linear map supplies the compatible primitive for every numerator. -/
def complementCompatiblePrimitiveLinear (f : Coordinates R (n + 1))
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun l => pderiv l f) (d - 1) (fun _ => hf.pderiv) m)
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d) :
    Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ) →ₗ[R]
      complementCompatibleForms R f hf n :=
  LinearMap.codRestrict (complementCompatibleForms R f hf n)
    (LinearMap.pi (fun i => complementChartSplittingPrimitiveLinear R f hf s i k))
    (fun b => (complementCompatibleSplittingPrimitive R f hd hf s b k hm).property)

@[simp]
theorem complementCompatiblePrimitiveLinear_apply (f : Coordinates R (n + 1))
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun l => pderiv l f) (d - 1) (fun _ => hf.pderiv) m)
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d)
    (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ)) :
    complementCompatiblePrimitiveLinear R f hd hf s k hm b =
      complementCompatibleSplittingPrimitive R f hd hf s b k hm := rfl

/-- The high-pole term is a linear map into compatible top forms. -/
def complementCompatibleInputLinear (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (k : ℕ) (hm : m + (n + 2) = (k + 1) * d) :
    Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ) →ₗ[R]
      complementCompatibleForms R f hf (n + 1) where
  toFun b := complementCompatibleSplittingInput R f hf b k hm
  map_add' b c := by
    apply Subtype.ext
    funext i
    change (-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i (b.val + c.val) (k + 1) =
      (-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i b.val (k + 1) +
        (-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i c.val (k + 1)
    simp only [complementChartPoleForm, map_add, add_mul, add_smul, smul_add]
  map_smul' r b := by
    apply Subtype.ext
    funext i
    change (-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i (r • b.val) (k + 1) =
      r • ((-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i b.val (k + 1))
    simp only [complementChartPoleForm, map_smul, smul_mul_assoc, smul_assoc]
    exact form_zsmul_base_smul R (ComplementChartRing R (n + 1) f hf i) _ r _

/-- The reduced pole term is linear for the same fixed integral splitting. -/
def complementCompatibleOutputLinear (f : Coordinates R (n + 1))
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun l => pderiv l f) (d - 1) (fun _ => hf.pderiv) m)
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d) :
    Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ) →ₗ[R]
      complementCompatibleForms R f hf (n + 1) where
  toFun b := complementCompatibleSplittingOutput R f hd hf s b k hm
  map_add' b c := by
    apply Subtype.ext
    funext i
    change (-1 : ℤ) ^ (i : ℕ) •
        complementChartPoleForm R f hf i (s.reductionOperator (b + c)) k =
      (-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i (s.reductionOperator b) k +
        (-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i (s.reductionOperator c) k
    simp only [complementChartPoleForm, map_add, add_mul, add_smul, smul_add]
  map_smul' r b := by
    apply Subtype.ext
    funext i
    change (-1 : ℤ) ^ (i : ℕ) •
        complementChartPoleForm R f hf i (s.reductionOperator (r • b)) k =
      r • ((-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i (s.reductionOperator b) k)
    simp only [complementChartPoleForm, map_smul, smul_mul_assoc, smul_assoc]
    exact form_zsmul_base_smul R (ComplementChartRing R (n + 1) f hf i) _ r _

/-- Integral reduction holds as an identity of linear maps on the full numerator space. -/
theorem complementCompatible_linear_reduction (f : Coordinates R (n + 1))
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun l => pderiv l f) (d - 1) (fun _ => hf.pderiv) m)
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d) :
    (complementCompatibleDerivative R f hf n).comp
        (complementCompatiblePrimitiveLinear R f hd hf s k hm) =
      k • complementCompatibleInputLinear R f hf k hm -
        complementCompatibleOutputLinear R f hd hf s k hm := by
  apply LinearMap.ext
  intro b
  exact complementCompatibleSplittingPrimitive_derivative R f hd hf s b k hm

end Projective.DifferentialForms
