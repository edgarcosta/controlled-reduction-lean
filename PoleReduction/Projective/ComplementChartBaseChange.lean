import PoleReduction.DifferentialForms.ComplementBaseChangeCohomology

/-! # Coefficient extension on the original projective complement charts

The coefficient maps on homogeneous localizations commute with the actual
global restrictions and preserve the original projective chart coordinates.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial HomogeneousLocalization

namespace Projective.Hypersurface

universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Coefficient extension with the target denominator identified explicitly. -/
def coefficientAwayBaseChange (f : Coordinates R n) (g : Coordinates S n)
    (hfg : MvPolynomial.map (algebraMap R S) f = g) :
    Away (grading R n) f →+* Away (grading S n) g :=
  HomogeneousLocalization.map (coordinateBaseChange R S n) (by
    rintro _ ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    change g ^ k = MvPolynomial.map (algebraMap R S) (f ^ k)
    rw [map_pow, hfg])

theorem coefficientAwayBaseChange_mk {d : ℕ}
    (f : Coordinates R n) (g : Coordinates S n)
    (hfg : MvPolynomial.map (algebraMap R S) f = g)
    (hf : f.IsHomogeneous d)
    (k : ℕ) (a : Coordinates R n) (ha : a.IsHomogeneous (k * d)) :
    coefficientAwayBaseChange R S n f g hfg (Away.mk (grading R n) hf k a ha) =
      Away.mk (grading S n) (hfg ▸ hf.map (algebraMap R S)) k
        (MvPolynomial.map (algebraMap R S) a)
        (ha.map (algebraMap R S)) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (MvPolynomial.map (algebraMap R S) a)
      (⟨MvPolynomial.map (algebraMap R S) (f ^ k), _⟩ : Submonoid.powers g) =
    Localization.mk (MvPolynomial.map (algebraMap R S) a) ⟨g ^ k, _⟩
  congr 1
  apply Subtype.ext
  change MvPolynomial.map (algebraMap R S) (f ^ k) = g ^ k
  exact (map_pow _ _ _).trans (congrArg (fun x => x ^ k) hfg)

theorem coefficientAwayBaseChange_constants
    (f : Coordinates R n) (g : Coordinates S n)
    (hfg : MvPolynomial.map (algebraMap R S) f = g) (r : R) :
    coefficientAwayBaseChange R S n f g hfg (algebraMap R (ComplementRing R n f) r) =
      algebraMap S (ComplementRing S n g) (algebraMap R S r) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (MvPolynomial.map (algebraMap R S) (C r))
      (⟨MvPolynomial.map (algebraMap R S) 1, _⟩ : Submonoid.powers g) =
    Localization.mk (C (algebraMap R S r)) 1
  simp only [MvPolynomial.map_C, map_one]
  rfl

local instance (priority := 100) complementChartCoefficientAlgebra {d : ℕ}
    (g : Coordinates S n) (hg : g.IsHomogeneous d) (i : Fin (n + 1)) :
    Algebra R (ComplementChartRing S n g hg i) :=
  ((algebraMap S (ComplementChartRing S n g hg i)).comp (algebraMap R S)).toAlgebra

local instance (priority := 100) complementChartCoefficientTower {d : ℕ}
    (g : Coordinates S n) (hg : g.IsHomogeneous d) (i : Fin (n + 1)) :
    @IsScalarTower R S (ComplementChartRing S n g hg i) Algebra.toSMul
      Algebra.toSMul (complementChartCoefficientAlgebra R S n g hg i).toSMul :=
  IsScalarTower.of_algebraMap_eq' rfl

variable {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d) (i : Fin (n + 1))

/-- The coefficient map on the original, rather than replacement, chart localization. -/
def complementChartBaseChangeRingHom :
    ComplementChartRing R n f hf i →+*
      ComplementChartRing S n (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) i :=
  (complementChartHomogeneousEquiv S n (MvPolynomial.map (algebraMap R S) f)
    (hf.map (algebraMap R S)) i).symm.toRingHom.comp
    ((coefficientAwayBaseChange R S n (X i * f)
      (X i * MvPolynomial.map (algebraMap R S) f) (by simp)).comp
      (complementChartHomogeneousEquiv R n f hf i).toRingHom)

theorem complementChartBaseChange_constants (r : R) :
    complementChartBaseChangeRingHom R S n f hf i (algebraMap R _ r) =
      algebraMap S _ (algebraMap R S r) := by
  change (complementChartHomogeneousEquiv S n (MvPolynomial.map (algebraMap R S) f)
    (hf.map (algebraMap R S)) i).symm
    (coefficientAwayBaseChange R S n (X i * f)
      (X i * MvPolynomial.map (algebraMap R S) f) (by simp)
      ((complementChartHomogeneousEquiv R n f hf i) (algebraMap R _ r))) = _
  rw [AlgEquiv.commutes, coefficientAwayBaseChange_constants, AlgEquiv.commutes]

/-- The coefficient map, bundled over the original coefficient ring. -/
def complementChartBaseChange :
    ComplementChartRing R n f hf i →ₐ[R]
      ComplementChartRing S n (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) i where
  __ := complementChartBaseChangeRingHom R S n f hf i
  commutes' := complementChartBaseChange_constants R S n f hf i

theorem complementChartBaseChange_homogeneous (a : ComplementChartRing R n f hf i) :
    complementChartHomogeneousEquiv S n (MvPolynomial.map (algebraMap R S) f)
      (hf.map (algebraMap R S)) i (complementChartBaseChange R S n f hf i a) =
      coefficientAwayBaseChange R S n (X i * f)
        (X i * MvPolynomial.map (algebraMap R S) f) (by simp)
        (complementChartHomogeneousEquiv R n f hf i a) := by
  exact (complementChartHomogeneousEquiv S n (MvPolynomial.map (algebraMap R S) f)
    (hf.map (algebraMap R S)) i).apply_symm_apply _

/-- Coefficient extension commutes with the actual global-to-chart ring restriction. -/
theorem complementChartBaseChange_restriction (a : ComplementRing R n f) :
    complementChartBaseChange R S n f hf i (complementRestriction R n f hf i a) =
      complementRestriction S n (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) i (complementBaseChange R S n f a) := by
  apply (complementChartHomogeneousEquiv S n (MvPolynomial.map (algebraMap R S) f)
    (hf.map (algebraMap R S)) i).injective
  rw [complementChartBaseChange_homogeneous]
  simp only [complementRestriction, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.apply_symm_apply]
  obtain ⟨k, b, hb, rfl⟩ := Away.mk_surjective (grading R n) hf a
  change coefficientAwayBaseChange R S n (X i * f)
    (X i * MvPolynomial.map (algebraMap R S) f) (by simp)
    (awayMap (grading R n) (isHomogeneous_X R i) (mul_comm (X i) f)
      (Away.mk (grading R n) hf k b hb)) = _
  rw [awayMap_mk, coefficientAwayBaseChange_mk]
  change _ = awayMap (grading S n) (isHomogeneous_X S i)
    (mul_comm (X i) (MvPolynomial.map (algebraMap R S) f))
    (complementBaseChangeRingHom R S n f (Away.mk (grading R n) hf k b hb))
  rw [complementBaseChange_mk, awayMap_mk]
  congr 1
  simp only [map_mul, map_pow, MvPolynomial.map_X]

/-- The original ratio coordinate follows coefficient extension. -/
theorem complementChartBaseChange_coordinate (j : Fin (n + 1)) :
    complementChartBaseChange R S n f hf i
      (algebraMap (ChartRing R n i) _ (chartCoordinate R n i j)) =
      algebraMap (ChartRing S n i) _ (chartCoordinate S n i j) := by
  apply (complementChartHomogeneousEquiv S n (MvPolynomial.map (algebraMap R S) f)
    (hf.map (algebraMap R S)) i).injective
  rw [complementChartBaseChange_homogeneous]
  simp only [complementChartHomogeneousEquiv_map]
  rw [chartCoordinate, awayMap_mk, coefficientAwayBaseChange_mk,
    chartCoordinate, awayMap_mk]
  congr 1
  simp only [map_mul, map_pow, MvPolynomial.map_X]

local instance complementChartBaseChangeAlgebra :
    Algebra (ComplementChartRing R n f hf i)
      (ComplementChartRing S n (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) i) :=
  (complementChartBaseChange R S n f hf i).toAlgebra

local instance complementChartBaseChangeTower :
    @IsScalarTower R (ComplementChartRing R n f hf i)
      (ComplementChartRing S n (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) i) Algebra.toSMul
      (complementChartBaseChangeAlgebra R S n f hf i).toSMul
      (complementChartCoefficientAlgebra R S n _ _ i).toSMul :=
  IsScalarTower.of_algebraMap_eq
    (fun r => ((complementChartBaseChange R S n f hf i).commutes r).symm)

end Projective.Hypersurface

namespace Projective.DifferentialForms

open Hypersurface
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] complementChartCoefficientAlgebra complementChartCoefficientTower
variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) (i : Fin (n + 2))

/-- Every specialized polynomial follows the coefficient-extension square. -/
theorem complementChartBaseChange_specialization (b : Coordinates R (n + 1)) :
    complementChartBaseChange R S (n + 1) f hf i
      (complementChartSpecialization R f hf i b) =
      complementChartSpecialization S (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) i (MvPolynomial.map (algebraMap R S) b) := by
  induction b using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.map_C]
    change complementChartBaseChange R S (n + 1) f hf i
        (complementChartSpecialization R f hf i (algebraMap R _ r)) =
      complementChartSpecialization S (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) i (algebraMap S _ (algebraMap R S r))
    simp only [AlgHom.commutes]
    rfl
  | add b c hb hc => simp only [map_add, hb, hc]
  | mul_X b j hb =>
    simp only [map_mul, MvPolynomial.map_X, hb, complementChartSpecialization_X,
      complementChartBaseChange_coordinate]

theorem complementChartBaseChange_equation :
    complementChartBaseChange R S (n + 1) f hf i
      (algebraMap (ChartRing R (n + 1) i) _ (chartEquation R (n + 1) f hf i)) =
      algebraMap (ChartRing S (n + 1) i) _
        (chartEquation S (n + 1) (MvPolynomial.map (algebraMap R S) f)
          (hf.map (algebraMap R S)) i) := by
  simpa only [complementChartSpecialization, AlgHom.comp_apply,
    IsScalarTower.coe_toAlgHom', chartSpecialization_homogeneous R n f hf i,
    chartSpecialization_homogeneous S n (MvPolynomial.map (algebraMap R S) f)
      (hf.map (algebraMap R S)) i] using
    complementChartBaseChange_specialization R S f hf i f

/-- The inverse of the actual chart equation is preserved. -/
theorem complementChartBaseChange_invSelf :
    complementChartBaseChange R S (n + 1) f hf i
      (IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
        (chartEquation R (n + 1) f hf i)) =
      IsLocalization.Away.invSelf
        (S := ComplementChartRing S (n + 1) (MvPolynomial.map (algebraMap R S) f)
          (hf.map (algebraMap R S)) i)
        (chartEquation S (n + 1) (MvPolynomial.map (algebraMap R S) f)
          (hf.map (algebraMap R S)) i) := by
  let A := ComplementChartRing R (n + 1) f hf i
  let B := ComplementChartRing S (n + 1) (MvPolynomial.map (algebraMap R S) f)
    (hf.map (algebraMap R S)) i
  let x := algebraMap (ChartRing S (n + 1) i) B
    (chartEquation S (n + 1) (MvPolynomial.map (algebraMap R S) f)
      (hf.map (algebraMap R S)) i)
  let v := IsLocalization.Away.invSelf (S := B)
    (chartEquation S (n + 1) (MvPolynomial.map (algebraMap R S) f)
      (hf.map (algebraMap R S)) i)
  let u := complementChartBaseChange R S (n + 1) f hf i
    (IsLocalization.Away.invSelf (S := A) (chartEquation R (n + 1) f hf i))
  have hx : x * v = 1 := IsLocalization.Away.mul_invSelf _
  have hu : x * u = 1 := by
    have h := congrArg (complementChartBaseChange R S (n + 1) f hf i)
      (IsLocalization.Away.mul_invSelf (S := A) (chartEquation R (n + 1) f hf i))
    simp only [map_mul, map_one] at h
    change complementChartBaseChange R S (n + 1) f hf i
      (algebraMap (ChartRing R (n + 1) i) (ComplementChartRing R (n + 1) f hf i)
        (chartEquation R (n + 1) f hf i)) * u = 1 at h
    rw [complementChartBaseChange_equation R S f hf i] at h
    exact h
  change u = v
  calc
    u = u * (x * v) := by rw [hx, mul_one]
    _ = (x * u) * v := by ring
    _ = v := by rw [hu, one_mul]

end Projective.DifferentialForms
