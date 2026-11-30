import PoleReduction.Projective.GriffithsCohomologySpanAllPrimes
import PoleReduction.Projective.GriffithsIndependence
import PoleReduction.Projective.WittCharacteristicZero
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.RingTheory.Flat.Localization

/-! # The specified Griffiths basis and its integral lattice

The selected coefficient-one monomial classes are independent in actual global
cohomology. Consequently they give an explicit Witt basis of their specified
integral span. With the global spanning theorem they also give a basis of the
entire generic-fiber top cohomology.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Module AlgebraicGeometry
open scoped TensorProduct

namespace Projective.DifferentialForms

open Hypersurface
universe u
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
variable (F : Type u) [Field F] [Algebra (WittVector p k) F]
  [IsFractionRing (WittVector p k) F] {n d : ℕ}
local notation "W" => WittVector p k
variable (f : MvPolynomial (Fin (n + 2)) (WittVector p k))
  (hf : f.IsHomogeneous d) (hd : 0 < d) (h0 : f ≠ 0)
  [hSmooth : Smooth (divisorToBase (WittVector p k) (n + 1) f hf)]
  (hpd : ¬p ∣ d)

include h0 hSmooth hpd

/-- The selected Griffiths classes, with their original indexing, form a Witt
basis of the specified integral lattice. -/
def wittGriffithsNumeratorLatticeBasis :
    Basis (wittGriffithsNumeratorIndex (d := d) f (n + 1)) W
      (wittGriffithsNumeratorLattice F f hf hd) := by
  letI : CharZero F := wittFractionField_charZero (p := p) (k := k) F
  exact (Basis.span ((wittGriffithsNumeratorFamily_linearIndependent F f hf h0 hpd hd
    (n + 1)).restrict_scalars' W)).map
      (LinearEquiv.ofEq _ _ (wittGriffithsNumeratorSubmodule_eq_span F f hf hd (n + 1)).symm)

/-- The lattice basis consists of the literal selected global numerator classes. -/
@[simp] theorem wittGriffithsNumeratorLatticeBasis_apply
    (i : wittGriffithsNumeratorIndex (d := d) f (n + 1)) :
    (wittGriffithsNumeratorLatticeBasis F f hf hd h0 hpd i :
      (complementGlobalDeRhamComplex F (map (algebraMap W F) f)
        (hf.map (algebraMap W F)) hd).homology (n + 1)) =
      wittGriffithsNumeratorFamily F f hf hd (n + 1) i := by
  simp [wittGriffithsNumeratorLatticeBasis]

section Full

local notation "H" => HomologicalComplex.homology (C := ModuleCat F)
  (complementGlobalDeRhamComplex F (MvPolynomial.map (algebraMap W F) f)
    (hf.map (algebraMap W F)) hd) (n + 1)

/-- The specified Griffiths monomials form a basis of the entire actual
fraction-field top de Rham cohomology for every residue characteristic. -/
def wittGriffithsCohomologyBasis :
    Basis (wittGriffithsNumeratorIndex (d := d) f (n + 1)) F H := by
  letI : CharZero F := wittFractionField_charZero (p := p) (k := k) F
  exact Basis.mk (wittGriffithsNumeratorFamily_linearIndependent F f hf h0 hpd hd (n + 1))
    (by rw [wittGriffithsNumeratorFamily_span_allPrimes F f hf hd h0 hpd])

/-- The cohomology basis keeps the actual selected classes unchanged. -/
@[simp] theorem wittGriffithsCohomologyBasis_apply
    (i : wittGriffithsNumeratorIndex (d := d) f (n + 1)) :
    wittGriffithsCohomologyBasis F f hf hd h0 hpd i =
      wittGriffithsNumeratorFamily F f hf hd (n + 1) i := by
  simp [wittGriffithsCohomologyBasis]

/-- The canonical scalar-extension map from the specified Witt lattice to
actual generic-fiber cohomology is a linear equivalence. -/
def wittGriffithsNumeratorLatticeBaseChange :
    F ⊗[W] wittGriffithsNumeratorLattice F f hf hd ≃ₗ[F] H := by
  letI : CharZero F := wittFractionField_charZero (p := p) (k := k) F
  letI : Module.Flat W F := IsLocalization.flat F (nonZeroDivisors W)
  exact ((wittGriffithsNumeratorLattice F f hf hd).tensorEquivSpan F).trans
    ((LinearEquiv.ofEq _ _
      (wittGriffithsNumeratorLattice_span_allPrimes F f hf hd h0 hpd)).trans
        Submodule.topEquiv)

/-- A class belongs to the specified integral lattice exactly when all its
coordinates in the specified Griffiths basis are integral Witt scalars. -/
theorem mem_wittGriffithsNumeratorLattice_iff_coordinates (x : H) :
    x ∈ wittGriffithsNumeratorLattice F f hf hd ↔
      ∀ i, (wittGriffithsCohomologyBasis F f hf hd h0 hpd).repr x i ∈
        Set.range (algebraMap W F) := by
  rw [wittGriffithsNumeratorLattice, wittGriffithsNumeratorSubmodule_eq_span]
  simpa only [wittGriffithsCohomologyBasis, Basis.coe_mk] using
    (wittGriffithsCohomologyBasis F f hf hd h0 hpd).mem_span_iff_repr_mem W x

end Full
end Projective.DifferentialForms
