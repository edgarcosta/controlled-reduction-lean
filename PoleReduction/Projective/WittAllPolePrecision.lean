import PoleReduction.Projective.WittStandardCechClosedIntegralLift
import PoleReduction.Projective.AmbientStandardCechGenericRestrictionBoundary
import PoleReduction.Projective.StandardCechBoundedRepresentative
import PoleReduction.Projective.ComplementGenericActualPrimitive
import PoleReduction.Projective.GeometricPoleClearingFromPrimitive

/-!
# All-pole precision on the actual Witt hypersurface complement

The recorded residue bound supplies an integral logarithmic cocycle after
the proved integral ambient correction. The proved generic ambient
restriction boundary identifies its class with the scaled original form.
Integral bounded descent then constructs a single global bounded form.
The proved affine comparison gives one actual global generic primitive.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
open AlgebraicGeometry

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable {p : Nat} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
  [PerfectRing k p]
variable (F : Type u) [Field F] [Algebra (WittVector p k) F]
  [IsFractionRing (WittVector p k) F] {n d : Nat}
local notation "W" => WittVector p k
local instance wittAllPoleFlat : Module.Flat W F :=
  IsLocalization.flat F (nonZeroDivisors W)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
variable (f : Coordinates (WittVector p k) (n + 1)) (hf : f.IsHomogeneous d)
  [Smooth (divisorToBase (WittVector p k) (n + 1) f hf)]

/-- The all-pole exponent gives one actual global integral bounded form and
an actual total primitive of the scaled difference, with no descent hypothesis. -/
theorem wittAllPoleBoundedCechRepresentative (hd : 0 < d) (hf0 : f ≠ 0)
    (m : Nat) (hm : 1 ≤ m)
    (omega : Forms W (ComplementRing W (n + 1) f) (n + 1))
    (homega : omega ∈ complementGeometricPoleForms W f hf (n + 1) m) :
    ∃ eta : Forms W (ComplementRing W (n + 1) f) (n + 1),
      ∃ theta : StandardCechTotalForms W F (n + 1) f hf 0 n,
        eta ∈ complementGeometricPoleForms W f hf (n + 1) (n + 1) ∧
        standardCechTotalDifferential W F (n + 1) f hf 0 n theta =
          standardCechTotalHead W F (n + 1) f hf 0 (n + 1)
            ((p : F) ^ poleExponent p (n + 1) m •
                standardCechGlobalAugmentation W F (n + 1) f hf (n + 1) omega -
              standardCechGlobalAugmentation W F (n + 1) f hf (n + 1) eta) := by
  let : CharZero F := wittFractionField_charZero (p := p) (k := k) F
  obtain ⟨rho, tau, lambda, psi, _, _, _, _, hclass, hlog, hclosed, hpsi, hdiff⟩ :=
    wittStandardCechGlobalClosedIntegralLift F f hf hf0 hd m hm omega homega
  obtain ⟨chi, hchi⟩ :=
    ambientStandardCechGeneric_restriction_boundary W F n f hf hd n psi hpsi
  exact standardCechLogarithmicRepresentative_has_boundedRepresentative W F f hf hf0 hd n
    ((p : F) ^ poleExponent p (n + 1) m) omega rho tau hclass lambda hlog hclosed chi
      (hchi.trans hdiff)

attribute [local instance 2400] complementTensorGenericFieldModule
attribute [local instance 2300] complementTensorGenericCoefficientModule
  complementTensorGenericCoefficientTower
attribute [local instance] complementCoefficientAlgebra complementCoefficientTower

set_option maxHeartbeats 800000 in
-- Match the existing actual global form and coefficient structures in the two descent endpoints.
/-- The all-pole precision equation on the actual generic complement: the bounded
representative is integral and the primitive is one global regular generic form. -/
theorem wittAllPoleBoundedRepresentative (hd : 0 < d) (hf0 : f ≠ 0)
    (m : Nat) (hm : 1 ≤ m)
    (omega : Forms W (ComplementRing W (n + 1) f) (n + 1))
    (homega : omega ∈ complementGeometricPoleForms W f hf (n + 1) m) :
    ∃ eta : Forms W (ComplementRing W (n + 1) f) (n + 1),
      eta ∈ complementGeometricPoleForms W f hf (n + 1) (n + 1) ∧
      ∃ xi : Forms F
        (ComplementRing F (n + 1) (MvPolynomial.map (algebraMap W F) f)) n,
        (p : F) ^ poleExponent p (n + 1) m •
            complementBaseChangeForm W F f (n + 1) omega =
          complementBaseChangeForm W F f (n + 1) eta +
            complementGlobalDerivative F (MvPolynomial.map (algebraMap W F) f)
              (hf.map (algebraMap W F)) hd n xi := by
  obtain ⟨eta, theta, heta, htheta⟩ :=
    wittAllPoleBoundedCechRepresentative (p := p) (k := k) (n := n) (d := d)
      F f hf hd hf0 m hm omega homega
  obtain ⟨xi, hxi⟩ := standardCechScaledDifference_has_globalPrimitive W F f hf hd n
    ((p : F) ^ poleExponent p (n + 1) m) omega eta theta htheta
  exact ⟨eta, heta, xi, hxi⟩

end Projective.Hypersurface

namespace Projective.DifferentialForms

open Hypersurface
universe u
variable {p : Nat} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
  [PerfectRing k p]
variable (F : Type u) [Field F] [Algebra (WittVector p k) F]
  [IsFractionRing (WittVector p k) F] {n d : Nat}
local notation "W" => WittVector p k
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance] complementCoefficientAlgebra complementCoefficientTower
  complementBaseChangeAlgebra complementBaseChangeTower
  baseChangeModuleCatModule baseChangeModuleCatTower
variable (f : Coordinates (WittVector p k) (n + 1)) (hf : f.IsHomogeneous d)
  [Smooth (divisorToBase (WittVector p k) (n + 1) f hf)]

/-- The actual geometric all-pole inclusion, proved from the explicit actual global
precision equation. No pole cutoff or dimension-characteristic inequality is used. -/
theorem wittAllPoleGeometricClearing (hd : 0 < d) (hf0 : f ≠ 0)
    (m : Nat) (hm : 1 ≤ m) :
    Clears (complementGeometricPoleSubmodule W f hf F hd)
      (complementGeometricPoleSubmodule W f hf F hd (n + 1)) p m
      (poleExponent p (n + 1) m) := by
  apply complementGeometricPoleSubmodule_clears_of_globalPrimitives W F f hf hd
  intro omega homega
  exact wittAllPoleBoundedRepresentative F f hf hd hf0 m hm omega homega

end Projective.DifferentialForms
