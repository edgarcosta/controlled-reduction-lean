import PoleReduction.DifferentialForms.ComplementOverlapDeRham

/-! # The complex of compatible forms on the original complement cover

Compatibility is equality under the actual overlap restrictions. Naturality
makes these equalizers into a cochain complex. Identification with the global
scheme de Rham complex is not asserted in this module.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Families of actual chart forms agreeing on every actual pairwise overlap. -/
def complementCompatibleForms (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (q : ℕ) :
    Submodule R (∀ i : Fin (n + 2), Forms R (ComplementChartRing R (n + 1) f hf i) q) where
  carrier := {w | ∀ i j,
    formMapOfHom R (ComplementChartRing R (n + 1) f hf i)
        (ComplementOverlapRing R (n + 1) f hf i j)
        (complementOverlapLeft R (n + 1) f hf i j) q (w i) =
      formMapOfHom R (ComplementChartRing R (n + 1) f hf j)
        (ComplementOverlapRing R (n + 1) f hf i j)
        (complementOverlapRight R (n + 1) f hf i j) q (w j)}
  zero_mem' := by intro i j; simp only [Pi.zero_apply, map_zero]
  add_mem' := by intro a b ha hb i j; simp only [Pi.add_apply, map_add, ha i j, hb i j]
  smul_mem' := by intro r a ha i j; simp only [Pi.smul_apply, map_smul, ha i j]

/-- The componentwise derivative preserves the proved overlap compatibility. -/
def complementCompatibleDerivative (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (q : ℕ) :
    complementCompatibleForms R f hf q →ₗ[R] complementCompatibleForms R f hf (q + 1) where
  toFun w := ⟨fun i =>
    exteriorDerivative R (ComplementChartRing R (n + 1) f hf i) (dehomogenize R i f) q (w.val i), by
      intro i j
      have hL := formMapOfHom_exteriorDerivative R (ComplementChartRing R (n + 1) f hf i)
        (ComplementOverlapRing R (n + 1) f hf i j)
        (dehomogenize R i f) (complementOverlapPolynomial R (n + 1) f hf i j)
        (complementOverlapLeft R (n + 1) f hf i j) q (w.val i)
      have hM := formMapOfHom_exteriorDerivative R (ComplementChartRing R (n + 1) f hf j)
        (ComplementOverlapRing R (n + 1) f hf i j)
        (dehomogenize R j f) (complementOverlapPolynomial R (n + 1) f hf i j)
        (complementOverlapRight R (n + 1) f hf i j) q (w.val j)
      exact hL.trans ((congrArg (exteriorDerivative R (ComplementOverlapRing R (n + 1) f hf i j)
        (complementOverlapPolynomial R (n + 1) f hf i j) q) (w.property i j)).trans hM.symm)⟩
  map_add' a b := by
    apply Subtype.ext
    funext i
    exact (exteriorDerivative R _ (dehomogenize R i f) q).map_add (a.val i) (b.val i)
  map_smul' r a := by
    apply Subtype.ext
    funext i
    exact (exteriorDerivative R _ (dehomogenize R i f) q).map_smul r (a.val i)

@[simp]
theorem complementCompatibleDerivative_apply (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (q : ℕ) (w : complementCompatibleForms R f hf q)
    (i : Fin (n + 2)) :
    (complementCompatibleDerivative R f hf q w).val i =
      exteriorDerivative R (ComplementChartRing R (n + 1) f hf i)
        (dehomogenize R i f) q (w.val i) :=
  rfl

theorem complementCompatibleDerivative_sq (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (q : ℕ) (w : complementCompatibleForms R f hf q) :
    complementCompatibleDerivative R f hf (q + 1)
      (complementCompatibleDerivative R f hf q w) = 0 := by
  apply Subtype.ext
  funext i
  exact exteriorDerivative_sq R (ComplementChartRing R (n + 1) f hf i) (dehomogenize R i f) q _

/-- The equalizer complex of compatible local forms; no global comparison is assumed. -/
def complementCompatibleDeRhamComplex (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of R (complementCompatibleForms R f hf q))
    (fun q => ModuleCat.ofHom (complementCompatibleDerivative R f hf q))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      exact complementCompatibleDerivative_sq R f hf q w)

/-- A homogeneous rational pole form gives an actual compatible family. -/
def complementCompatiblePoleForm {m : ℕ} (f b : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hb : b.IsHomogeneous m)
    (k : ℕ) (hm : m + (n + 2) = k * d) : complementCompatibleForms R f hf (n + 1) :=
  ⟨fun i => (-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i b k,
    fun i j => complementOverlap_poleForm R f b hf hb i j k hm⟩

/-- Integer-degree homogeneous pieces, including negative zero pieces, give compatible forms. -/
def complementCompatiblePoleFormInt {m : ℤ} (f b : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hb : b.IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) m)
    (k : ℕ) (hm : m + (n + 2 : ℕ) = (k : ℤ) * (d : ℤ)) :
    complementCompatibleForms R f hf (n + 1) :=
  ⟨fun i => (-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i b k,
    fun i j => complementOverlap_poleForm_int R f b hf hb i j k hm⟩

/-- All top-degree compatible families are cocycles, by the proved chart rank bound. -/
theorem complementCompatibleDerivative_top (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (w : complementCompatibleForms R f hf (n + 1)) :
    complementCompatibleDerivative R f hf (n + 1) w = 0 := by
  apply Subtype.ext
  funext i
  change exteriorDerivative R (ComplementChartRing R (n + 1) f hf i)
    (dehomogenize R i f) (n + 1) (w.val i) = 0
  exact LinearMap.congr_fun
    (exteriorDerivative_eq_zero_of_card_le R (ComplementChartRing R (n + 1) f hf i)
      (dehomogenize R i f) (n + 1) (by simp)) (w.val i)

end Projective.DifferentialForms
