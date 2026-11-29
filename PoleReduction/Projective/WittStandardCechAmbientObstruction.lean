import PoleReduction.Projective.WittStandardCechIntegralLift
import PoleReduction.Projective.WittStandardCechGlobalDescent

/-!
# The actual integral ambient obstruction to logarithmic lifting

The local integral logarithmic lifts give an integral cochain lambda. Its
total derivative is an actual integral ambient cocycle. The generic-fiber
ambient primitive is the regular difference between lambda and the scaled
input logarithmic cocycle. No integral ambient exactness or cohomology
vanishing is assumed in this construction.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry
open scoped TensorProduct

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms

universe u
variable {p : Nat} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
variable (F : Type u) [Field F] [Algebra (WittVector p k) F]
  [IsFractionRing (WittVector p k) F] (n : Nat)

local notation "W" => WittVector p k

local instance wittCechObstructionFlat : Module.Flat W F :=
  IsLocalization.flat F (nonZeroDivisors W)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

variable {d : Nat} (f : Coordinates (WittVector p k) n) (hf : f.IsHomogeneous d)
  (hf0 : f ≠ 0) [Smooth (divisorToBase (WittVector p k) n f hf)] [PerfectRing k p]

set_option maxHeartbeats 1000000 in
-- Retain the original Witt and generic total-diagonal modules in the commuting squares.
/-- Componentwise integral residues construct an actual integral ambient cocycle
with an explicit primitive in the actual generic ambient complex. -/
theorem wittStandardCechIntegralAmbientObstruction (e a q : Nat)
    (rho : StandardCechTotalForms W F n f hf a q)
    (hres : StandardCechIntegralResidues F n f hf hf0 e a q rho)
    (hclosed : standardCechTotalDifferential W F n f hf a q rho = 0) :
    ∃ lambda : IntegralStandardCechTotalForms W n f hf a q,
      ∃ z : AmbientStandardCechTotalForms W n a (q + 1),
        ∃ phi : TensorAmbientStandardCechTotalForms W F n a q,
          IntegralStandardCechTotalLogarithmic W n f hf a q lambda ∧
          IntegralStandardCechTerminalZero n f hf a q lambda ∧
          ambientStandardCechTotalToComplement W n f hf a (q + 1) z =
            integralStandardCechTotalDifferential W n f hf a q lambda ∧
          ambientStandardCechTotalDifferential W n a (q + 1) z = 0 ∧
          tensorAmbientStandardCechTotalToComplement W F n f hf a q phi =
            integralStandardCechTotalToGeneric W F n f hf a q lambda -
              (p : F) ^ e • rho ∧
          ambientStandardCechTotalToGeneric W F n a (q + 1) z =
            tensorAmbientStandardCechTotalDifferential W F n a q phi := by
  obtain ⟨lambda, hlog, hzero, hregular⟩ :=
    wittStandardCechIntegralResiduesLift F n f hf hf0 e a q rho hres
  have hgeneric : integralStandardCechTotalToGeneric W F n f hf a (q + 1)
      (integralStandardCechTotalDifferential W n f hf a q lambda) =
      standardCechTotalDifferential W F n f hf a q
        (integralStandardCechTotalToGeneric W F n f hf a q lambda -
          (p : F) ^ e • rho) := by
    rw [integralStandardCechTotalToGeneric_differential, map_sub, map_smul,
      hclosed, smul_zero, sub_zero]
  have hTregular : IntegralStandardCechTotalRegular W n f hf a (q + 1)
      (integralStandardCechTotalDifferential W n f hf a q lambda) := by
    apply wittStandardCechLogarithmic_regular_of_generic_regular F n f hf hf0
    · exact integralStandardCechTotalDifferential_mem_logarithmic W n f hf a q lambda hlog
    · rw [hgeneric]
      exact standardCechTotalRegular_differential W F n f hf a q _ hregular
  obtain ⟨z, hz⟩ := (ambientStandardCechTotalToComplement_range W n f hf a (q + 1) _).mpr
    hTregular
  obtain ⟨phi, hphi⟩ :=
    (tensorAmbientStandardCechTotalToComplement_range W F n f hf a q _).mpr hregular
  refine ⟨lambda, z, phi, hlog, hzero, hz, ?_, hphi, ?_⟩
  · apply ambientStandardCechTotalToComplement_injective W n f hf hf0 a (q + 2)
    rw [ambientStandardCechTotalToComplement_differential, hz,
      integralStandardCechTotalDifferential_sq_apply, map_zero]
  · apply tensorAmbientStandardCechTotalToComplement_injective W F n f hf hf0 a (q + 1)
    calc
      tensorAmbientStandardCechTotalToComplement W F n f hf a (q + 1)
          (ambientStandardCechTotalToGeneric W F n a (q + 1) z) =
          integralStandardCechTotalToGeneric W F n f hf a (q + 1)
            (ambientStandardCechTotalToComplement W n f hf a (q + 1) z) :=
        (ambientStandardCechTotalToComplement_toGeneric W F n f hf a (q + 1) z).symm
      _ = standardCechTotalDifferential W F n f hf a q
          (integralStandardCechTotalToGeneric W F n f hf a q lambda -
            (p : F) ^ e • rho) := by rw [hz, hgeneric]
      _ = standardCechTotalDifferential W F n f hf a q
          (tensorAmbientStandardCechTotalToComplement W F n f hf a q phi) := by rw [hphi]
      _ = tensorAmbientStandardCechTotalToComplement W F n f hf a (q + 1)
          (tensorAmbientStandardCechTotalDifferential W F n a q phi) :=
        (tensorAmbientStandardCechTotalToComplement_differential W F n f hf a q phi).symm

end Projective.Hypersurface
