import PoleReduction.DifferentialForms.ComplementBaseChange
import PoleReduction.DifferentialForms.RelativeFormBaseChange

/-! # Coefficient extension on actual global forms and top cohomology

The map of homogeneous complement rings induces maps on relative forms and on
the already constructed top homology objects. The top-class square commutes.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.Hypersurface

universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] complementCoefficientAlgebra complementCoefficientTower

local instance complementBaseChangeAlgebra (f : Coordinates R n) :
    Algebra (ComplementRing R n f)
      (ComplementRing S n (MvPolynomial.map (algebraMap R S) f)) :=
  (complementBaseChange R S n f).toAlgebra

local instance complementBaseChangeTower (f : Coordinates R n) :
    @IsScalarTower R (ComplementRing R n f)
      (ComplementRing S n (MvPolynomial.map (algebraMap R S) f))
      (complementAlgebra R n f).toSMul (complementBaseChangeAlgebra R S n f).toSMul
      (complementCoefficientAlgebra R S n (MvPolynomial.map (algebraMap R S) f)).toSMul :=
  IsScalarTower.of_algebraMap_eq
    (fun r => ((complementBaseChange R S n f).commutes r).symm)

end Projective.Hypersurface

namespace Projective.DifferentialForms

open Hypersurface
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Submodule.module
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance] complementCoefficientAlgebra complementCoefficientTower
attribute [local instance] complementBaseChangeAlgebra complementBaseChangeTower
attribute [local instance] relativeExactQuotientModule relativeExactQuotientTower

variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) (hd : 0 < d)

/-- Actual relative forms under coefficient extension of the projective complement. -/
def complementBaseChangeForm (q : ℕ) :
    Forms R (ComplementRing R (n + 1) f) q →ₗ[R]
      Forms S (ComplementRing S (n + 1) (MvPolynomial.map (algebraMap R S) f)) q :=
  relativeFormMap R S (ComplementRing R (n + 1) f)
    (ComplementRing S (n + 1) (MvPolynomial.map (algebraMap R S) f)) q

/-- The same map on the intrinsic exact quotients. -/
def complementBaseChangeExactQuotient :
    ExactQuotient R (ComplementRing R (n + 1) f) n →ₗ[R]
      ExactQuotient S (ComplementRing S (n + 1) (MvPolynomial.map (algebraMap R S) f)) n :=
  relativeExactQuotientMap R S (ComplementRing R (n + 1) f)
    (ComplementRing S (n + 1) (MvPolynomial.map (algebraMap R S) f)) n

@[simp]
theorem complementBaseChangeExactQuotient_mkQ
    (w : Forms R (ComplementRing R (n + 1) f) (n + 1)) :
    complementBaseChangeExactQuotient R S f ((exactDifferentialSpan R _ n).mkQ w) =
      (exactDifferentialSpan S _ n).mkQ (complementBaseChangeForm R S f (n + 1) w) :=
  relativeExactQuotientMap_mkQ R S _ _ n w

/-- Restriction of the coefficient ring on an actual homology module. -/
local instance baseChangeModuleCatModule (M : ModuleCat S) : Module R M :=
  Module.compHom _ (algebraMap R S)

local instance baseChangeModuleCatTower (M : ModuleCat S) : IsScalarTower R S M :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- Coefficient extension on the already constructed top de Rham homology object. -/
def complementBaseChangeTopMap :
    (complementGlobalDeRhamComplex R f hf hd).homology (n + 1) →ₗ[R]
      (complementGlobalDeRhamComplex S (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) hd).homology (n + 1) :=
  ((complementGlobalTopIso S (MvPolynomial.map (algebraMap R S) f)
      (hf.map (algebraMap R S)) hd).symm.toLinearEquiv.toLinearMap.restrictScalars R).comp
    ((complementBaseChangeExactQuotient R S f).comp
      (complementGlobalTopIso R f hf hd).toLinearEquiv.toLinearMap)

/-- The extension map takes the class of a form to the class of its actual relative pullback. -/
theorem complementBaseChangeTopMap_class
    (w : Forms R (ComplementRing R (n + 1) f) (n + 1)) :
    complementBaseChangeTopMap R S f hf hd (complementGlobalTopClass R f hf hd w) =
      complementGlobalTopClass S (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) hd (complementBaseChangeForm R S f (n + 1) w) := by
  simp only [complementBaseChangeTopMap, complementGlobalTopClass, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, ← CategoryTheory.Iso.toLinearEquiv_symm,
    LinearEquiv.apply_symm_apply,
    complementBaseChangeExactQuotient_mkQ]

end Projective.DifferentialForms
