import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Integral complexes with torsion-free cohomology and arbitrary coefficient extension

For a complex of torsion-free abelian groups whose cohomology is torsion-free,
the cokernel of each differential is torsion-free.  Its image and cokernel are
therefore flat over the integers.  Tensoring with an arbitrary coefficient ring
preserves its cycles, and right exactness then preserves its cohomology.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace Projective.GeometricCohomology.ProjectiveIntegralHomologyBaseChange

set_option backward.isDefEq.respectTransparency false

attribute [local instance 2000] Submodule.module Submodule.Quotient.module

/-- The quotient by incoming boundaries is torsion-free when both the next term
and the homology are torsion-free. -/
private theorem quotientRange_torsionFree {R : Type*} [CommRing R] [IsDomain R]
    (C : ShortComplex (ModuleCat R))
    [Module.IsTorsionFree R C.X₃] [Module.IsTorsionFree R C.homology] :
    Module.IsTorsionFree R (C.X₂ ⧸ LinearMap.range C.f.hom) := by
  let e := C.moduleCatHomologyIso.toLinearEquiv
  let : Module.IsTorsionFree R
      (LinearMap.ker C.g.hom ⧸ LinearMap.range C.moduleCatToCycles) :=
    e.symm.injective.moduleIsTorsionFree e.symm (fun r z => e.symm.map_smul r z)
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x hx
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    have hx' : r • x ∈ LinearMap.range C.f.hom :=
      (Submodule.Quotient.mk_eq_zero _).mp hx
    have hgx : C.g x = 0 := by
      have h : r • C.g x = 0 := by
        obtain ⟨y, hy⟩ := hx'
        rw [← map_smul, ← hy]
        exact C.moduleCat_zero_apply y
      exact (smul_eq_zero.mp h).resolve_left hr
    let z : LinearMap.ker C.g.hom := ⟨x, hgx⟩
    have hz : r • (Submodule.Quotient.mk z :
        LinearMap.ker C.g.hom ⧸ LinearMap.range C.moduleCatToCycles) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      obtain ⟨y, hy⟩ := hx'
      exact ⟨y, Subtype.ext hy⟩
    have hz0 := (smul_eq_zero.mp hz).resolve_left hr
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨y, congrArg Subtype.val hy⟩

/-- The concrete kernel remains a kernel after tensoring if the image and
cokernel of the map are flat. -/
private theorem lTensor_kernel_exact {R : Type} [CommRing R]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) [Module.Flat R (LinearMap.range f)]
    [Module.Flat R (N ⧸ LinearMap.range f)]
    (A : Type*) [AddCommGroup A] [Module R A] :
    Function.Exact ((LinearMap.ker f).subtype.lTensor A) (f.lTensor A) ∧
      Function.Injective ((LinearMap.ker f).subtype.lTensor A) := by
  let p : M →ₗ[R] LinearMap.range f := f.rangeRestrict
  let j : LinearMap.range f →ₗ[R] N := (LinearMap.range f).subtype
  have hp : Function.Surjective p := f.surjective_rangeRestrict
  have hj : Function.Injective (j.lTensor A) :=
    LinearMap.lTensor_injective_of_exact_of_flat (LinearMap.range f).mkQ
      (Submodule.mkQ_surjective _) j (Submodule.subtype_injective _)
      (LinearMap.exact_subtype_mkQ _) A
  have he : Function.Exact (LinearMap.ker f).subtype p := by
    intro x
    change p x = 0 ↔ ∃ y : LinearMap.ker f, y.val = x
    constructor
    · intro h
      exact ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext y.property
  have hf : (j.lTensor A).comp (p.lTensor A) = f.lTensor A := by
    rw [← LinearMap.lTensor_comp]
    rfl
  constructor
  · rw [← hf]
    exact (lTensor_exact A he hp).comp_injective _ hj (map_zero _)
  · exact LinearMap.lTensor_injective_of_exact_of_flat p hp
      (LinearMap.ker f).subtype (Submodule.subtype_injective _) he A

/-- Extension of scalars preserves a kernel whenever its image and cokernel
are flat over the source ring. -/
private theorem preservesKernel {R S : Type} [CommRing R] [CommRing S]
    (rho : R →+* S) {M N : ModuleCat R} (f : M ⟶ N)
    [Module.Flat R (LinearMap.range f.hom)]
    [Module.Flat R (N ⧸ LinearMap.range f.hom)] :
    PreservesLimit (parallelPair f 0) (ModuleCat.extendScalars rho) := by
  let E := ModuleCat.extendScalars rho
  let : Module R S := Module.compHom S rho
  have h := lTensor_kernel_exact f.hom S
  apply preservesLimit_of_preserves_limit_cone (ModuleCat.kernelIsLimit f)
  exact (KernelFork.isLimitMapConeEquiv (ModuleCat.kernelCone f) E).symm
    (ModuleCat.isLimitKernelFork
      (E.map (ModuleCat.ofHom (LinearMap.ker f.hom).subtype)) (E.map f) h.1 h.2)

/-- Every scalar extension preserves the homology of an integral complex
with torsion-free terms and torsion-free cohomology. -/
theorem preservesLeftHomology (S : Type) [CommRing S]
    (C : CochainComplex (ModuleCat ℤ) Nat)
    (hX : ∀ i, Module.IsTorsionFree ℤ (C.X i))
    (hH : ∀ i, Module.IsTorsionFree ℤ (C.homology i)) (m : Nat) :
    (ModuleCat.extendScalars (algebraMap ℤ S)).PreservesLeftHomologyOf (C.sc m) := by
  let D := C.sc' m (m + 1) (m + 2)
  have : Module.IsTorsionFree ℤ D.X₃ := hX (m + 2)
  have : Module.IsTorsionFree ℤ (C.homology (m + 1)) := hH (m + 1)
  let e := (C.homologyIsoSc' m (m + 1) (m + 2) (by simp) (by simp)).toLinearEquiv
  have : Module.IsTorsionFree ℤ D.homology :=
    e.symm.injective.moduleIsTorsionFree e.symm (fun r z => e.symm.map_smul r z)
  have : Module.IsTorsionFree ℤ (D.X₂ ⧸ LinearMap.range D.f.hom) :=
    quotientRange_torsionFree D
  have : Module.IsTorsionFree ℤ (C.X (m + 1)) := hX (m + 1)
  have hnext : (ComplexShape.up Nat).next m = m + 1 := by simp
  have : Module.Flat ℤ (LinearMap.range (C.sc m).g.hom) := by
    change Module.Flat ℤ (LinearMap.range (C.d m ((ComplexShape.up Nat).next m)).hom)
    rw [hnext]
    infer_instance
  have : Module.Flat ℤ ((C.sc m).X₃ ⧸ LinearMap.range (C.sc m).g.hom) := by
    change Module.Flat ℤ (C.X ((ComplexShape.up Nat).next m) ⧸
      LinearMap.range (C.d m ((ComplexShape.up Nat).next m)).hom)
    rw [hnext]
    exact inferInstanceAs (Module.Flat ℤ (D.X₂ ⧸ LinearMap.range D.f.hom))
  have := preservesKernel (algebraMap ℤ S) (C.sc m).g
  exact ⟨fun _ => ⟨inferInstance, inferInstance⟩⟩

end Projective.GeometricCohomology.ProjectiveIntegralHomologyBaseChange
