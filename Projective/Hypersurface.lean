import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Projective hypersurface constructions

Projective space is Proj of the standard graded polynomial ring. The equation on
its i-th chart is the degree-zero fraction f / X i ^ d. The closed subscheme is
constructed from the scheme-theoretic images of the zero schemes of these
chart equations. Identification of its ideal on each chart is a separate lemma.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

namespace Projective
namespace Hypersurface

universe u
variable (R : Type u) [CommRing R] (n : ℕ)

abbrev Coordinates := MvPolynomial (Fin (n + 1)) R
abbrev grading := homogeneousSubmodule (Fin (n + 1)) R

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Projective n-space over R, as a scheme. -/
abbrev space : Scheme := Proj (grading R n)

/-- The coefficient map to the degree-zero part of the homogeneous coordinate ring. -/
def constants : R →+* grading R n 0 :=
  {
    toFun := fun r ↦ ⟨C r, isHomogeneous_C (Fin (n + 1)) r⟩
    map_zero' := Subtype.ext (map_zero _)
    map_one' := Subtype.ext (map_one _)
    map_add' := fun r s ↦ Subtype.ext (map_add _ r s)
    map_mul' := fun r s ↦ Subtype.ext (map_mul _ r s) }

/-- The structure morphism to the specified coefficient base. -/
def toBase : space R n ⟶ Spec (.of R) :=
  Proj.toSpecZero (grading R n) ≫ Spec.map (CommRingCat.ofHom (constants R n))

/-- The standard projective chart D_+(X_i). -/
def chart (i : Fin (n + 1)) : (space R n).Opens :=
  Proj.basicOpen (grading R n) (X i)

abbrev ChartRing (i : Fin (n + 1)) := Away (grading R n) (X i)

def chartIso (i : Fin (n + 1)) :
    (chart R n i).toScheme ≅ Spec (.of (ChartRing R n i)) :=
  Proj.basicOpenIsoSpec _ _ (isHomogeneous_X R i) (by decide)

/-- The equation f / X_i^d in the actual homogeneous localization. -/
def chartEquation {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) : ChartRing R n i :=
  Away.mk _ (isHomogeneous_X R i) d f (by simpa using hf)

abbrev DivisorChartRing {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) :=
  ChartRing R n i ⧸ Ideal.span {chartEquation R n f hf i}

/-- The zero scheme of the dehomogenized equation, mapped into projective space. -/
def chartZeroMap {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) : Spec (.of (DivisorChartRing R n f hf i)) ⟶ space R n :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫
    Proj.awayι _ _ (isHomogeneous_X R i) (by decide)

/-- The ideal of the union of the chart zero schemes in projective space. -/
def equationIdeal {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d) :
    (space R n).IdealSheafData :=
  ⨅ i, (chartZeroMap R n f hf i).ker

/-- The projective closed subscheme defined by the chart equations of f. -/
def divisor {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d) : Scheme :=
  (equationIdeal R n f hf).subscheme

def divisorι {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d) :
    divisor R n f hf ⟶ space R n :=
  (equationIdeal R n f hf).subschemeι

def divisorToBase {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d) :
    divisor R n f hf ⟶ Spec (.of R) :=
  divisorι R n f hf ≫ toBase R n

/-- The open D_+(f), with its induced scheme structure. -/
def complementOpen (f : Coordinates R n) : (space R n).Opens :=
  Proj.basicOpen (grading R n) f

abbrev complement (f : Coordinates R n) : Scheme := (complementOpen R n f).toScheme

def complementToBase (f : Coordinates R n) : complement R n f ⟶ Spec (.of R) :=
  (complementOpen R n f).ι ≫ toBase R n

/-- A positive-degree equation defines an affine basic open. -/
def complementIso {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hd : 0 < d) :
    complement R n f ≅ Spec (.of (Away (grading R n) f)) :=
  Proj.basicOpenIsoSpec _ _ hf hd

/-- Smoothness of the divisor morphism implies formal smoothness on affine opens. -/
theorem affine_formallySmooth {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    [Smooth (divisorToBase R n f hf)]
    (V : (Spec (.of R)).affineOpens) (W : (divisor R n f hf).affineOpens)
    (h : W.1 ≤ divisorToBase R n f hf ⁻¹ᵁ V.1) :
    ((divisorToBase R n f hf).appLE V.1 W.1 h).hom.FormallySmooth :=
  ((divisorToBase R n f hf).smooth_appLE V.2 W.2 h).formallySmooth

/-- Euler's implication uses invertibility of the degree in the field. -/
theorem eval_eq_zero_of_partials {F : Type*} [Field F] {d : ℕ}
    (f : Coordinates R n) (hf : f.IsHomogeneous d) (c : R →+* F)
    (x : Fin (n + 1) → F) (hd : (d : F) ≠ 0)
    (h : ∀ i, eval₂ c x (pderiv i f) = 0) : eval₂ c x f = 0 := by
  have he := congrArg (eval₂Hom c x) hf.sum_X_mul_pderiv
  have he' : ∑ i, x i * eval₂ c x (pderiv i f) = (d : F) * eval₂ c x f := by
    simpa only [map_sum, map_mul, eval₂Hom_X', map_nsmul, nsmul_eq_mul, map_natCast,
      coe_eval₂Hom] using he
  simpa [h, hd] using he'.symm

end Hypersurface
end Projective
