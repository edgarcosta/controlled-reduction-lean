import PoleReduction.Projective.ComplementChartBaseChange
import PoleReduction.DifferentialForms.ComplementNumeratorBaseChange
import PoleReduction.Projective.RelativeFormNaturality

/-! # Naturality of actual global numerator forms under coefficient extension

The coefficient-extension map carries the descended numerator form to the
descended form of the coefficientwise mapped polynomial. This is proved on
the original charts and then by the established injectivity of form descent.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

open Hypersurface
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Submodule.module
attribute [local instance 2000] Algebra.toSMul
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 100] complementCoefficientAlgebra complementCoefficientTower
attribute [local instance 100] complementChartCoefficientAlgebra complementChartCoefficientTower
attribute [local instance] complementBaseChangeAlgebra complementBaseChangeTower
attribute [local instance] complementChartBaseChangeAlgebra complementChartBaseChangeTower
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

/-- Map every coefficient of an actual homogeneous numerator. -/
def complementNumeratorMap (m : ℕ) (b : complementNumeratorSpace R n d m) :
    complementNumeratorSpace S n d m :=
  ⟨MvPolynomial.map (algebraMap R S) b.val, by
    intro u hu
    apply b.property
    intro hz
    exact hu (by rw [coeff_map, hz, map_zero])⟩

variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

local instance mappedChartBaseChangeTower (i : Fin (n + 2)) :
    IsScalarTower R (ComplementChartRing R (n + 1) f hf i)
      (ComplementChartRing S (n + 1) (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) i) := by
  apply IsScalarTower.of_algebraMap_eq
  intro r
  change algebraMap R (ComplementChartRing S (n + 1)
      (MvPolynomial.map (algebraMap R S) f) (hf.map (algebraMap R S)) i) r =
    complementChartBaseChangeRingHom R S (n + 1) f hf i
      (algebraMap R (ComplementChartRing R (n + 1) f hf i) r)
  rw [complementChartBaseChange_constants R S (n + 1) f hf i r]
  change algebraMap (ChartRing S (n + 1) i) _
      (algebraMap S (ChartRing S (n + 1) i) (algebraMap R S r)) =
    algebraMap S _ (algebraMap R S r)
  exact (IsScalarTower.algebraMap_apply S (ChartRing S (n + 1) i) _ _).symm

/-- Actual coefficient extension on forms commutes with original chart restriction. -/
theorem complementBaseChangeForm_restrict (q : ℕ)
    (w : Forms R (ComplementRing R (n + 1) f) q) (i : Fin (n + 2)) :
    formMapOfHom S _ _
      (complementRestriction S (n + 1) (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) i) q (complementBaseChangeForm R S f q w) =
      relativeFormMap R S (ComplementChartRing R (n + 1) f hf i)
        (ComplementChartRing S (n + 1) (MvPolynomial.map (algebraMap R S) f)
          (hf.map (algebraMap R S)) i) q
        (formMapOfHom R _ _ (complementRestriction R (n + 1) f hf i) q w) :=
  relativeFormMap_naturality R S (ComplementRing R (n + 1) f)
    (ComplementRing S (n + 1) (MvPolynomial.map (algebraMap R S) f))
    (ComplementChartRing R (n + 1) f hf i)
    (ComplementChartRing S (n + 1) (MvPolynomial.map (algebraMap R S) f)
      (hf.map (algebraMap R S)) i)
    (complementRestriction R (n + 1) f hf i)
    (complementRestriction S (n + 1) (MvPolynomial.map (algebraMap R S) f)
      (hf.map (algebraMap R S)) i)
    (fun a => (complementChartBaseChange_restriction R S (n + 1) f hf i a).symm) q w

theorem complementChartBaseChangeForm_volume (i : Fin (n + 2)) :
    relativeFormMap R S (ComplementChartRing R (n + 1) f hf i)
      (ComplementChartRing S (n + 1) (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) i) (n + 1) (complementChartVolume R f hf i) =
      complementChartVolume S (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) i := by
  unfold complementChartVolume
  rw [relativeFormMap_exact_wedge]
  congr 1
  funext j
  congr 1
  exact complementChartBaseChange_coordinate R S (n + 1) f hf i (i.succAbove j)

set_option maxHeartbeats 800000 in
-- The coefficient and denominator rewrites unfold the chart base-change map.
/-- The displayed rational numerator form follows coefficient extension on each chart. -/
theorem complementChartBaseChangeForm_poleForm (i : Fin (n + 2))
    (b : Coordinates R (n + 1)) (m : ℕ) :
    relativeFormMap R S (ComplementChartRing R (n + 1) f hf i)
      (ComplementChartRing S (n + 1) (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) i) (n + 1) (complementChartPoleForm R f hf i b m) =
      complementChartPoleForm S (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) i (MvPolynomial.map (algebraMap R S) b) m := by
  unfold complementChartPoleForm
  rw [relativeFormMap_smul, complementChartBaseChangeForm_volume R S f hf i]
  congr 1
  change complementChartBaseChange R S (n + 1) f hf i
    (complementChartSpecialization R f hf i b *
      IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
        (chartEquation R (n + 1) f hf i) ^ m) = _
  rw [map_mul, map_pow, complementChartBaseChange_specialization R S f hf i b,
    complementChartBaseChange_invSelf R S f hf i]

variable (hd : 0 < d)

/-- The actual global form of a numerator commutes with coefficient extension. -/
theorem complementBaseChangeForm_numerator (m : ℕ)
    (b : complementNumeratorSpace R n d m) :
    complementBaseChangeForm R S f (n + 1)
      (complementGlobalNumeratorLinear R f hf hd m b) =
      complementGlobalNumeratorLinear S (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) hd m (complementNumeratorMap R S m b) := by
  apply (complementGlobalFormsEquiv S (MvPolynomial.map (algebraMap R S) f)
    (hf.map (algebraMap R S)) hd (n + 1)).injective
  apply Subtype.ext
  funext i
  change formMapOfHom S _ _
    (complementRestriction S (n + 1) (MvPolynomial.map (algebraMap R S) f)
      (hf.map (algebraMap R S)) i) (n + 1) _ =
    formMapOfHom S _ _
    (complementRestriction S (n + 1) (MvPolynomial.map (algebraMap R S) f)
      (hf.map (algebraMap R S)) i) (n + 1) _
  let F := relativeFormMap R S (ComplementChartRing R (n + 1) f hf i)
    (ComplementChartRing S (n + 1) (MvPolynomial.map (algebraMap R S) f)
      (hf.map (algebraMap R S)) i) (n + 1)
  calc
    _ = F (formMapOfHom R _ _ (complementRestriction R (n + 1) f hf i) (n + 1)
        (complementGlobalNumeratorLinear R f hf hd m b)) :=
      complementBaseChangeForm_restrict R S f hf (n + 1)
        (complementGlobalNumeratorLinear R f hf hd m b) i
    _ = F ((-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i b.val m) :=
      congrArg F (complementGlobalNumeratorLinear_restrict R f hf hd m b i)
    _ = (-1 : ℤ) ^ (i : ℕ) • F (complementChartPoleForm R f hf i b.val m) :=
      map_zsmul F _ _
    _ = (-1 : ℤ) ^ (i : ℕ) •
        complementChartPoleForm S (MvPolynomial.map (algebraMap R S) f)
          (hf.map (algebraMap R S)) i (MvPolynomial.map (algebraMap R S) b.val) m :=
      congrArg (fun w => (-1 : ℤ) ^ (i : ℕ) • w)
        (complementChartBaseChangeForm_poleForm R S f hf i b.val m)
    _ = _ := (complementGlobalNumeratorLinear_restrict S
      (MvPolynomial.map (algebraMap R S) f) (hf.map (algebraMap R S)) hd m
      (complementNumeratorMap R S m b) i).symm

/-- The actual class after coefficient extension is the directly constructed
target-base global numerator class. -/
theorem complementNumeratorClass_eq_mapped_global (m : ℕ)
    (b : complementNumeratorSpace R n d m) :
    complementNumeratorClass R S f hf hd m b =
      complementGlobalTopClass S (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) hd
        (complementGlobalNumeratorLinear S (MvPolynomial.map (algebraMap R S) f)
          (hf.map (algebraMap R S)) hd m (complementNumeratorMap R S m b)) := by
  rw [complementNumeratorClass_eq, complementBaseChangeForm_numerator]

end Projective.DifferentialForms
