import PoleReduction.Projective.WittStandardCechGlobalIntegralLift
import PoleReduction.Projective.IntegralStandardCechAmbientCorrection
import PoleReduction.Projective.AmbientStandardCechIntegralExactness

/-!
# Removing the actual integral ambient obstruction

The integral ambient primitive is supplied by the proved saturation theorem.
Subtracting its restriction gives an actual integral logarithmic cocycle.
Its difference from the scaled recorded representative is the restriction
of an explicitly closed actual generic ambient cocycle.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable {p : Nat} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
  [PerfectRing k p]
variable (F : Type u) [Field F] [Algebra (WittVector p k) F]
  [IsFractionRing (WittVector p k) F] {n d : Nat}
local notation "W" => WittVector p k
local instance wittClosedIntegralLiftFlat : Module.Flat W F :=
  IsLocalization.flat F (nonZeroDivisors W)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable (f : Coordinates (WittVector p k) (n + 1)) (hf : f.IsHomogeneous d)
  (hf0 : f ≠ 0) [Smooth (divisorToBase (WittVector p k) (n + 1) f hf)]

/-- An integral global top form has a scaled integral logarithmic cocycle whose
actual generic difference is an actual closed ambient cocycle. -/
theorem wittStandardCechGlobalClosedIntegralLift (hd : 0 < d) (m : Nat) (hm : 1 ≤ m)
    (omega : Forms W (ComplementRing W (n + 1) f) (n + 1))
    (homega : omega ∈ complementGeometricPoleForms W f hf (n + 1) m) :
    ∃ rho : StandardCechTotalForms W F (n + 1) f hf 0 (n + 1),
      ∃ tau : StandardCechTotalForms W F (n + 1) f hf 0 n,
        ∃ lambda : IntegralStandardCechTotalForms W (n + 1) f hf 0 (n + 1),
          ∃ psi : TensorAmbientStandardCechTotalForms W F (n + 1) 0 (n + 1),
            StandardCechTotalLogarithmic W F (n + 1) f hf 0 (n + 1) rho ∧
            StandardCechResidueWitnesses W F (n + 1) f hf hf0 1 m 0 (n + 1) rho ∧
            StandardCechIntegralResidues F (n + 1) f hf hf0
              (poleExponent p (n + 1) m) 0 (n + 1) rho ∧
            standardCechTotalDifferential W F (n + 1) f hf 0 (n + 1) rho = 0 ∧
            rho = standardCechTotalHead W F (n + 1) f hf 0 (n + 1)
                (standardCechGlobalAugmentation W F (n + 1) f hf (n + 1) omega) -
              standardCechTotalDifferential W F (n + 1) f hf 0 n tau ∧
            IntegralStandardCechTotalLogarithmic W (n + 1) f hf 0 (n + 1) lambda ∧
            integralStandardCechTotalDifferential W (n + 1) f hf 0 (n + 1) lambda = 0 ∧
            tensorAmbientStandardCechTotalDifferential W F (n + 1) 0 (n + 1) psi = 0 ∧
            tensorAmbientStandardCechTotalToComplement W F (n + 1) f hf 0 (n + 1) psi =
              integralStandardCechTotalToGeneric W F (n + 1) f hf 0 (n + 1) lambda -
                (p : F) ^ poleExponent p (n + 1) m • rho := by
  obtain ⟨rho, tau, lambda, z, phi, hlog, hrecords, hres, hclosed, hclass,
      hlambda, _, hz, _, hphi, hgeneric⟩ :=
    wittStandardCechGlobalIntegralAmbientObstruction F f hf hf0 hd m hm omega homega
  obtain ⟨w, hw⟩ := ambientStandardCechResidueObstruction_integral W n F z phi hgeneric
  let lambda' := lambda - ambientStandardCechTotalToComplement W (n + 1) f hf 0 (n + 1) w
  let psi := phi - ambientStandardCechTotalToGeneric W F (n + 1) 0 (n + 1) w
  refine ⟨rho, tau, lambda', psi, hlog, hrecords, hres, hclosed, hclass, ?_, ?_, ?_, ?_⟩
  · exact integralStandardCechSubtractAmbient_logarithmic W (n + 1) f hf 0 (n + 1)
      lambda hlambda w
  · apply integralStandardCechSubtractAmbientPrimitive_closed W (n + 1) f hf 0 (n + 1)
    rw [hw]
    exact hz
  · exact ambientStandardCechSubtractPrimitive_closed W (n + 1) F 0 (n + 1)
      z phi hgeneric w hw
  · exact integralStandardCechSubtractAmbient_toGeneric W (n + 1) f hf F 0 (n + 1)
      ((p : F) ^ poleExponent p (n + 1) m) rho lambda phi hphi w

end Projective.Hypersurface
