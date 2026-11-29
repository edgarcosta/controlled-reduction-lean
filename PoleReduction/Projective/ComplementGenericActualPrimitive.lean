import PoleReduction.Projective.ComplementGenericGlobalPrimitive
import PoleReduction.DifferentialForms.RelativeDerivativeBaseChange

/-!
# One actual generic global primitive from the proved Cech descent

The scalar-extended global primitive maps to the original generic global
complement ring by the existing coefficient-extension form map. This map
commutes with the original global derivative. The resulting equation is
an equality of actual forms on the affine generic complement.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
open scoped TensorProduct

namespace Projective.DifferentialForms

section LinearNaturality

variable (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
  {M M' N N' : Type*} [AddCommGroup M] [AddCommGroup M']
  [AddCommGroup N] [AddCommGroup N'] [Module R M] [Module R M']
  [Module R N] [Module R N'] [Module K N] [Module K N']
  [IsScalarTower R K N] [IsScalarTower R K N']

/-- The linear scalar-extension construction preserves an actual commuting differential square. -/
theorem liftBaseChange_intertwines (g : M →ₗ[R] N) (g' : M' →ₗ[R] N')
    (dM : M →ₗ[R] M') (dN : N →ₗ[K] N') (h : ∀ w, g' (dM w) = dN (g w))
    (w : K ⊗[R] M) :
    g'.liftBaseChange K (dM.baseChange K w) = dN (g.liftBaseChange K w) := by
  induction w using TensorProduct.inductionOn with
  | tmul c w =>
      rw [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
        LinearMap.liftBaseChange_tmul, h, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

end LinearNaturality

open Hypersurface
universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] {n d : Nat}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Submodule.module
attribute [local instance] complementCoefficientAlgebra complementCoefficientTower

variable (f : Coordinates R (n + 1))

local instance (priority := 2400) complementTensorGenericFieldModule (q : Nat) :
    Module K (Forms K
      (ComplementRing K (n + 1) (MvPolynomial.map (algebraMap R K) f)) q) :=
  coefficientModule K
    (ComplementRing K (n + 1) (MvPolynomial.map (algebraMap R K) f)) q

local instance (priority := 2300) complementTensorGenericCoefficientModule (q : Nat) :
    Module R (Forms K
      (ComplementRing K (n + 1) (MvPolynomial.map (algebraMap R K) f)) q) :=
  formsScalarModule K
    (ComplementRing K (n + 1) (MvPolynomial.map (algebraMap R K) f)) R q

local instance (priority := 2300) complementTensorGenericCoefficientTower (q : Nat) :
    IsScalarTower R K (Forms K
      (ComplementRing K (n + 1) (MvPolynomial.map (algebraMap R K) f)) q) := by
  apply IsScalarTower.of_algebraMap_smul
  intro r w
  rfl

set_option maxHeartbeats 1600000 in
-- Resolve the two coefficient actions on the original generic homogeneous complement ring.
/-- Scalar extension of global forms mapped to the original actual generic global ring. -/
def complementTensorBaseChangeForm (q : Nat) :
    K ⊗[R] Forms R (ComplementRing R (n + 1) f) q →ₗ[K]
      Forms K (ComplementRing K (n + 1) (MvPolynomial.map (algebraMap R K) f)) q :=
  (complementBaseChangeForm R K f q).liftBaseChange K

/-- Pure tensors are the scalar multiples of the existing actual coefficient form map. -/
theorem complementTensorBaseChangeForm_tmul (q : Nat) (c : K)
    (w : Forms R (ComplementRing R (n + 1) f) q) :
    complementTensorBaseChangeForm R K f q (c ⊗ₜ[R] w) =
      c • complementBaseChangeForm R K f q w :=
  LinearMap.liftBaseChange_tmul _ _ _ _

set_option maxHeartbeats 1600000 in
-- Compare the original coefficient action on the actual generic global forms.
/-- The actual generic global derivative agrees with the scalar-extended original derivative. -/
theorem complementTensorBaseChangeForm_derivative (hf : f.IsHomogeneous d)
    (hd : 0 < d) (q : Nat) (w : K ⊗[R] Forms R (ComplementRing R (n + 1) f) q) :
    complementTensorBaseChangeForm R K f (q + 1)
        ((complementGlobalDerivative R f hf hd q).baseChange K w) =
      complementGlobalDerivative K (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) hd q (complementTensorBaseChangeForm R K f q w) :=
  liftBaseChange_intertwines R K
    (complementBaseChangeForm R K f q) (complementBaseChangeForm R K f (q + 1))
    (complementGlobalDerivative R f hf hd q)
    (complementGlobalDerivative K (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) hd q)
    (complementBaseChangeForm_derivative R K f hf hd q) w

end Projective.DifferentialForms

set_option backward.isDefEq.respectTransparency true

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]
  [Module.Flat R K] {n d : Nat}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Submodule.module
attribute [local instance 2400] complementTensorGenericFieldModule
attribute [local instance 2300] complementTensorGenericCoefficientModule
  complementTensorGenericCoefficientTower
attribute [local instance] complementCoefficientAlgebra complementCoefficientTower

variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

local instance (priority := 2500) complementActualPrimitiveSourceModule (q : Nat) :
    Module R (Forms R (ComplementRing R (n + 1) f) q) :=
  coefficientModule R (ComplementRing R (n + 1) f) q

set_option maxHeartbeats 1600000 in
-- Retain the original generic global ring through the scalar-extension derivative comparison.
/-- A total Cech boundary of a scaled difference gives one actual global
generic primitive. Affine row exactness and global descent are proved,
so neither is an additional hypothesis of this implication. -/
theorem standardCechScaledDifference_has_globalPrimitive (hd : 0 < d) (q : Nat)
    (c : K) (omega eta : Forms R (ComplementRing R (n + 1) f) (q + 1))
    (tau : StandardCechTotalForms R K (n + 1) f hf 0 q)
    (htau : standardCechTotalDifferential R K (n + 1) f hf 0 q tau =
      standardCechTotalHead R K (n + 1) f hf 0 (q + 1)
        (c • standardCechGlobalAugmentation R K (n + 1) f hf (q + 1) omega -
          standardCechGlobalAugmentation R K (n + 1) f hf (q + 1) eta)) :
    ∃ xi : Forms K
      (ComplementRing K (n + 1) (MvPolynomial.map (algebraMap R K) f)) q,
      c • complementBaseChangeForm R K f (q + 1) omega =
        complementBaseChangeForm R K f (q + 1) eta +
          complementGlobalDerivative K (MvPolynomial.map (algebraMap R K) f)
            (hf.map (algebraMap R K)) hd q xi := by
  let x := c ⊗ₜ[R] omega - (1 : K) ⊗ₜ[R] eta
  have hx : standardCechTotalDifferential R K (n + 1) f hf 0 q tau =
      standardCechTotalHead R K (n + 1) f hf 0 (q + 1)
        (standardCechTensorGlobalAugmentation R K f hf (q + 1) x) := by
    simpa only [x, map_sub, standardCechTensorGlobalAugmentation_tmul, one_smul] using htau
  obtain ⟨xi, hxi⟩ := standardCechGlobalBoundary_has_tensorPrimitive R K f hf hd q x tau hx
  refine ⟨complementTensorBaseChangeForm R K f q xi, ?_⟩
  have h := congrArg (complementTensorBaseChangeForm R K f (q + 1)) hxi
  have hdmap := complementTensorBaseChangeForm_derivative R K f hf hd q xi
  have hraw := hdmap.symm.trans h
  have homega := complementTensorBaseChangeForm_tmul R K f (q + 1) c omega
  have heta := (complementTensorBaseChangeForm_tmul R K f (q + 1) 1 eta).trans (one_smul _ _)
  have hdiff := (complementTensorBaseChangeForm R K f (q + 1)).map_sub
    (c ⊗ₜ[R] omega) ((1 : K) ⊗ₜ[R] eta)
  have hscaled := hdiff.trans (congrArg₂ Sub.sub homega heta)
  have hprimitive := hraw.trans hscaled
  exact (sub_eq_iff_eq_add.mp hprimitive.symm).trans (add_comm _ _)


end Projective.Hypersurface
