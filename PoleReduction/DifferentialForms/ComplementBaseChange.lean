import PoleReduction.DifferentialForms.ComplementGlobalCohomology

/-! # Coefficient extension on the actual global complement ring -/

noncomputable section
open MvPolynomial HomogeneousLocalization

namespace Projective.Hypersurface

universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Coefficient extension preserves the actual homogeneous grading. -/
def coordinateBaseChange : grading R n →+*ᵍ grading S n where
  __ := MvPolynomial.map (algebraMap R S)
  map_mem h := h.map (algebraMap R S)

/-- Extension of coefficients on degree-zero homogeneous localized fractions. -/
def complementBaseChangeRingHom (f : Coordinates R n) :
    ComplementRing R n f →+* ComplementRing S n (MvPolynomial.map (algebraMap R S) f) :=
  HomogeneousLocalization.Away.map (coordinateBaseChange R S n) f

@[simp]
theorem complementBaseChange_mk {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (k : ℕ) (g : Coordinates R n) (hg : g.IsHomogeneous (k * d)) :
    complementBaseChangeRingHom R S n f (Away.mk (grading R n) hf k g hg) =
      Away.mk (grading S n) (hf.map (algebraMap R S)) k
        (MvPolynomial.map (algebraMap R S) g) (hg.map (algebraMap R S)) :=
  HomogeneousLocalization.Away.map_mk (coordinateBaseChange R S n) f hf k g hg

/-- Constants follow the specified coefficient extension. -/
theorem complementBaseChange_constants (f : Coordinates R n) (r : R) :
    complementBaseChangeRingHom R S n f (algebraMap R (ComplementRing R n f) r) =
      algebraMap S (ComplementRing S n (MvPolynomial.map (algebraMap R S) f))
        (algebraMap R S r) := by
  change HomogeneousLocalization.Away.map (coordinateBaseChange R S n) f
    (fromZeroRingHom (grading R n) _ (constants R n r)) =
      fromZeroRingHom (grading S n) _ (constants S n (algebraMap R S r))
  apply HomogeneousLocalization.val_injective
  change Localization.mk (MvPolynomial.map (algebraMap R S) (C r))
      (⟨MvPolynomial.map (algebraMap R S) 1, by simp⟩ :
        Submonoid.powers (MvPolynomial.map (algebraMap R S) f)) =
    Localization.mk (C (algebraMap R S r)) 1
  simp only [MvPolynomial.map_C, map_one]
  rfl

/-- Restrict the specified S-algebra on the complement along R -> S. -/
local instance complementCoefficientAlgebra (g : Coordinates S n) :
    Algebra R (ComplementRing S n g) :=
  ((algebraMap S (ComplementRing S n g)).comp (algebraMap R S)).toAlgebra

local instance complementCoefficientTower (g : Coordinates S n) :
    @IsScalarTower R S (ComplementRing S n g) (Algebra.toSMul)
      (complementAlgebra S n g).toSMul (complementCoefficientAlgebra R S n g).toSMul :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The actual coefficient-extension map, bundled over the original base ring. -/
def complementBaseChange (f : Coordinates R n) :
    ComplementRing R n f →ₐ[R] ComplementRing S n (MvPolynomial.map (algebraMap R S) f) where
  __ := complementBaseChangeRingHom R S n f
  commutes' := complementBaseChange_constants R S n f

end Projective.Hypersurface
