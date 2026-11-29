import PoleReduction.Projective.WittStandardCechAmbientObstruction

/-!
# The integral ambient obstruction attached to an integral global top form

This specializes the actual local lift and obstruction construction to the
already verified recorded Cech representative. The projective exponent and
all original denominator witnesses are retained. The conclusion constructs
the obstruction and its generic primitive; it does not assert integral
ambient exactness or bounded global descent.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open AlgebraicGeometry
open scoped TensorProduct

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms

universe u
variable {p : Nat} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
variable (F : Type u) [Field F] [Algebra (WittVector p k) F]
  [IsFractionRing (WittVector p k) F] {n d : Nat}

local notation "W" => WittVector p k

local instance wittGlobalIntegralLiftFlat : Module.Flat W F :=
  IsLocalization.flat F (nonZeroDivisors W)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

variable (f : Coordinates (WittVector p k) (n + 1)) (hf : f.IsHomogeneous d)
  (hf0 : f ≠ 0) [Smooth (divisorToBase (WittVector p k) (n + 1) f hf)]

set_option maxHeartbeats 1000000 in
-- Specialize the independently checked total-diagonal witnesses to the actual global form.
/-- The scaled recorded representative of an actual integral global top form has
an integral logarithmic cochain lift. Its obstruction is an actual integral
ambient cocycle with an explicit actual generic ambient primitive. -/
theorem wittStandardCechGlobalIntegralAmbientObstruction [PerfectRing k p]
    (hd : 0 < d) (m : Nat) (hm : 1 ≤ m)
    (omega : Forms W (ComplementRing W (n + 1) f) (n + 1))
    (homega : omega ∈ complementGeometricPoleForms W f hf (n + 1) m) :
    ∃ rho : StandardCechTotalForms W F (n + 1) f hf 0 (n + 1),
      ∃ tau : StandardCechPrimitiveForms W F (n + 1) f hf 0 (n + 1),
        ∃ lambda : IntegralStandardCechTotalForms W (n + 1) f hf 0 (n + 1),
          ∃ z : AmbientStandardCechTotalForms W (n + 1) 0 (n + 2),
            ∃ phi : TensorAmbientStandardCechTotalForms W F (n + 1) 0 (n + 1),
              StandardCechTotalLogarithmic W F (n + 1) f hf 0 (n + 1) rho ∧
              StandardCechResidueWitnesses W F (n + 1) f hf hf0 1 m 0 (n + 1) rho ∧
              StandardCechIntegralResidues F (n + 1) f hf hf0
                (poleExponent p (n + 1) m) 0 (n + 1) rho ∧
              standardCechTotalDifferential W F (n + 1) f hf 0 (n + 1) rho = 0 ∧
              rho = standardCechTotalHead W F (n + 1) f hf 0 (n + 1)
                  (standardCechGlobalAugmentation W F (n + 1) f hf (n + 1) omega) -
                standardCechPrimitiveDifferential W F (n + 1) f hf 0 (n + 1) tau ∧
              IntegralStandardCechTotalLogarithmic W (n + 1) f hf 0 (n + 1) lambda ∧
              IntegralStandardCechTerminalZero (n + 1) f hf 0 (n + 1) lambda ∧
              ambientStandardCechTotalToComplement W (n + 1) f hf 0 (n + 2) z =
                integralStandardCechTotalDifferential W (n + 1) f hf 0 (n + 1) lambda ∧
              ambientStandardCechTotalDifferential W (n + 1) 0 (n + 2) z = 0 ∧
              tensorAmbientStandardCechTotalToComplement W F (n + 1) f hf 0 (n + 1) phi =
                integralStandardCechTotalToGeneric W F (n + 1) f hf 0 (n + 1) lambda -
                  (p : F) ^ poleExponent p (n + 1) m • rho ∧
              ambientStandardCechTotalToGeneric W F (n + 1) 0 (n + 2) z =
                tensorAmbientStandardCechTotalDifferential W F (n + 1) 0 (n + 1) phi := by
  obtain ⟨rho, tau, hlog, hrecords, hres, hclosed, hclass⟩ :=
    wittStandardCechGlobalResidueIntegral F f hf hf0 hd m hm omega homega
  obtain ⟨lambda, z, phi, hlambda, hzero, hz, hzclosed, hphi, hgeneric⟩ :=
    wittStandardCechIntegralAmbientObstruction F (n + 1) f hf hf0
      (poleExponent p (n + 1) m) 0 (n + 1) rho hres hclosed
  exact ⟨rho, tau, lambda, z, phi, hlog, hrecords, hres, hclosed, hclass,
    hlambda, hzero, hz, hzclosed, hphi, hgeneric⟩

end Projective.Hypersurface
