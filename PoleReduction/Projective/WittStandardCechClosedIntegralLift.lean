import PoleReduction.DifferentialForms.CommonResidue.ClosedIntegralLift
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
      hlambda, _, hz, _, hphi, _⟩ :=
    wittStandardCechGlobalIntegralAmbientObstruction F f hf hf0 hd m hm omega homega
  let log := (integralStandardCechTotalLogarithmicForms W (n + 1) f hf 0 (n + 1)).restrictScalars ℤ
  let i := (ambientStandardCechTotalToComplement W (n + 1) f hf 0 (n + 1)).restrictScalars ℤ
  let i' := (ambientStandardCechTotalToComplement W (n + 1) f hf 0 (n + 2)).restrictScalars ℤ
  let dm := (ambientStandardCechTotalDifferential W (n + 1) 0 (n + 1)).restrictScalars ℤ
  let dl := (integralStandardCechTotalDifferential W (n + 1) f hf 0 (n + 1)).restrictScalars ℤ
  let b := (integralStandardCechTotalToGeneric W F (n + 1) f hf 0 (n + 1)).toIntLinearMap
  let b' := (integralStandardCechTotalToGeneric W F (n + 1) f hf 0 (n + 2)).toIntLinearMap
  let dg := (standardCechTotalDifferential W F (n + 1) f hf 0 (n + 1)).restrictScalars ℤ
  let ambient := (standardCechTotalRegularForms W F (n + 1) f hf 0 (n + 1)).restrictScalars ℤ
  have hi : ∀ w, i w ∈ log := by
    intro w
    exact integralStandardCechTotalRegular_logarithmic W (n + 1) f hf 0 (n + 1) _
      ((ambientStandardCechTotalToComplement_range W (n + 1) f hf 0 (n + 1) _).mp ⟨w, rfl⟩)
  have hdesc : ∀ x, b' (i' x) ∈ LinearMap.range (dg.domRestrict ambient) →
      x ∈ LinearMap.range dm := by
    intro x hx
    obtain ⟨a, ha⟩ := hx
    obtain ⟨phi, hphi⟩ := a.property
    have he : ambientStandardCechTotalToGeneric W F (n + 1) 0 (n + 2) x =
        tensorAmbientStandardCechTotalDifferential W F (n + 1) 0 (n + 1) phi := by
      apply tensorAmbientStandardCechTotalToComplement_injective W F (n + 1) f hf hf0 0 (n + 2)
      rw [← ambientStandardCechTotalToComplement_toGeneric,
        tensorAmbientStandardCechTotalToComplement_differential, hphi]
      exact ha.symm
    exact ambientStandardCechResidueObstruction_integral W n F x phi he
  obtain ⟨lambda', hclosed', hgeneric'⟩ :=
    Projective.CommonResidue.exists_closed_lift_of_ambient_descent
    (i.codRestrict log hi) i' dm (dl.domRestrict log)
    (b.comp log.subtype) b' dg ambient
    (fun w => (ambientStandardCechTotalToComplement_differential W (n + 1) f hf 0 (n + 1) w).symm)
    (fun x => (integralStandardCechTotalToGeneric_differential
      W F (n + 1) f hf 0 (n + 1) x.val).symm)
    (fun w => ⟨ambientStandardCechTotalToGeneric W F (n + 1) 0 (n + 1) w,
      (ambientStandardCechTotalToComplement_toGeneric W F (n + 1) f hf 0 (n + 1) w).symm⟩)
    hdesc ⟨lambda, hlambda⟩ ((p : F) ^ poleExponent p (n + 1) m • rho)
    (by change standardCechTotalDifferential W F (n + 1) f hf 0 (n + 1) _ = 0
        rw [map_smul, hclosed, smul_zero])
    ⟨phi, hphi⟩ ⟨z, hz⟩
  change integralStandardCechTotalDifferential W (n + 1) f hf 0 (n + 1) lambda'.val = 0 at hclosed'
  obtain ⟨psi, hpsi⟩ := hgeneric'
  change tensorAmbientStandardCechTotalToComplement W F (n + 1) f hf 0 (n + 1) psi =
    integralStandardCechTotalToGeneric W F (n + 1) f hf 0 (n + 1) lambda'.val -
      (p : F) ^ poleExponent p (n + 1) m • rho at hpsi
  refine ⟨rho, tau, lambda'.val, psi, hlog, hrecords, hres, hclosed, hclass,
    lambda'.property, hclosed', ?_, hpsi⟩
  apply tensorAmbientStandardCechTotalToComplement_injective W F (n + 1) f hf hf0 0 (n + 2)
  rw [map_zero, tensorAmbientStandardCechTotalToComplement_differential, hpsi,
    map_sub, ← integralStandardCechTotalToGeneric_differential, hclosed', map_zero,
    map_smul, hclosed, smul_zero, sub_zero]

end Projective.Hypersurface
