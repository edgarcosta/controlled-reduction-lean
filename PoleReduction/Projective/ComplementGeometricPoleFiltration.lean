import PoleReduction.DifferentialForms.LocalizedPoleFiltration
import PoleReduction.DifferentialForms.ComplementGlobalDescent

/-! # Geometric pole bounds on the projective complement

These pole bounds ask that each standard-chart form, after multiplication by
the specified power of the chart equation, extend across that equation. They
are defined independently of homogeneous numerator images. In every degree
the filtration is increasing, is compatible with the proved global descent,
and exhausts all actual forms. The homogeneous-numerator comparison and
cohomological stages are developed separately.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

open Hypersurface
universe u
variable (R : Type u) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

/-- The local pole stage uses regular polynomial-chart forms as numerators. -/
abbrev complementChartPoleForms (i : Fin (n + 2)) (q m : ℕ) :
    Submodule R (Forms R (ComplementChartRing R (n + 1) f hf i) q) :=
  localizedPoleForms R (MvPolynomial (Fin (n + 1)) R)
    (ComplementChartRing R (n + 1) f hf i) (dehomogenize R i f) q m

/-- Compatible chart sections having the specified geometric pole bound. -/
def complementCompatibleGeometricPoleForms (q m : ℕ) :
    Submodule R (complementCompatibleForms R f hf q) where
  carrier := {w | ∀ i, w.val i ∈ complementChartPoleForms R f hf i q m}
  zero_mem' := fun i => (complementChartPoleForms R f hf i q m).zero_mem
  add_mem' hw hz := fun i =>
    (complementChartPoleForms R f hf i q m).add_mem (hw i) (hz i)
  smul_mem' r _ hw := fun i =>
    (complementChartPoleForms R f hf i q m).smul_mem r (hw i)

/-- Actual global forms whose restrictions have regular chart numerators. -/
def complementGeometricPoleForms (q m : ℕ) :
    Submodule R (Forms R (ComplementRing R (n + 1) f) q) :=
  ⨅ i : Fin (n + 2),
    (complementChartPoleForms R f hf i q m).comap
      (formMapOfHom R _ _ (complementRestriction R (n + 1) f hf i) q)

/-- The geometric bound is exactly the independent chartwise extension condition. -/
theorem mem_complementGeometricPoleForms_iff (q m : ℕ)
    (w : Forms R (ComplementRing R (n + 1) f) q) :
    w ∈ complementGeometricPoleForms R f hf q m ↔
      ∀ i : Fin (n + 2),
        formMapOfHom R _ _ (complementRestriction R (n + 1) f hf i) q w ∈
          complementChartPoleForms R f hf i q m := by
  simp only [complementGeometricPoleForms, Submodule.mem_iInf, Submodule.mem_comap]

/-- Pole bounds agree under the existing actual global descent equivalence. -/
theorem complementGlobalFormsEquiv_mem_geometricPoleForms (hd : 0 < d) (q m : ℕ)
    (w : Forms R (ComplementRing R (n + 1) f) q) :
    complementGlobalFormsEquiv R f hf hd q w ∈
        complementCompatibleGeometricPoleForms R f hf q m ↔
      w ∈ complementGeometricPoleForms R f hf q m := by
  exact (mem_complementGeometricPoleForms_iff R f hf q m w).symm

/-- Actual descent restricts to the independent bounded-pole chart sections. -/
def complementGeometricPoleFormsEquiv (hd : 0 < d) (q m : ℕ) :
    complementGeometricPoleForms R f hf q m ≃ₗ[R]
      complementCompatibleGeometricPoleForms R f hf q m where
  toFun w := ⟨complementGlobalFormsEquiv R f hf hd q w.val,
    (complementGlobalFormsEquiv_mem_geometricPoleForms R f hf hd q m w.val).mpr w.property⟩
  invFun w := ⟨(complementGlobalFormsEquiv R f hf hd q).symm w.val, by
    apply (complementGlobalFormsEquiv_mem_geometricPoleForms R f hf hd q m _).mp
    simpa only [LinearEquiv.apply_symm_apply] using w.property⟩
  left_inv w := Subtype.ext ((complementGlobalFormsEquiv R f hf hd q).symm_apply_apply w.val)
  right_inv w := Subtype.ext ((complementGlobalFormsEquiv R f hf hd q).apply_symm_apply w.val)
  map_add' w z := Subtype.ext ((complementGlobalFormsEquiv R f hf hd q).map_add w.val z.val)
  map_smul' r w := Subtype.ext ((complementGlobalFormsEquiv R f hf hd q).map_smul r w.val)

/-- The geometric pole stages increase with their allowed order. -/
theorem complementGeometricPoleForms_mono (q : ℕ) :
    Monotone (complementGeometricPoleForms R f hf q) := by
  intro m k hmk w hw
  rw [mem_complementGeometricPoleForms_iff] at hw ⊢
  intro i
  exact localizedPoleForms_mono R (MvPolynomial (Fin (n + 1)) R)
    (ComplementChartRing R (n + 1) f hf i) (dehomogenize R i f) q hmk (hw i)

/-- A finite projective chart cover supplies a common pole bound for every global form. -/
theorem exists_mem_complementGeometricPoleForms (q : ℕ)
    (w : Forms R (ComplementRing R (n + 1) f) q) :
    ∃ m : ℕ, w ∈ complementGeometricPoleForms R f hf q m := by
  classical
  choose m hm using fun i : Fin (n + 2) =>
    exists_mem_localizedPoleForms R (MvPolynomial (Fin (n + 1)) R)
      (ComplementChartRing R (n + 1) f hf i) (dehomogenize R i f) q
      (formMapOfHom R _ _ (complementRestriction R (n + 1) f hf i) q w)
  refine ⟨Finset.univ.sup m, ?_⟩
  rw [mem_complementGeometricPoleForms_iff]
  intro i
  exact localizedPoleForms_mono R (MvPolynomial (Fin (n + 1)) R)
    (ComplementChartRing R (n + 1) f hf i) (dehomogenize R i f) q
    (Finset.le_sup (Finset.mem_univ i)) (hm i)

/-- The independent geometric filtration exhausts actual global forms in every degree. -/
theorem iSup_complementGeometricPoleForms (q : ℕ) :
    (⨆ m : ℕ, complementGeometricPoleForms R f hf q m) = ⊤ := by
  apply top_unique
  intro w _
  obtain ⟨m, hm⟩ := exists_mem_complementGeometricPoleForms R f hf q w
  exact (le_iSup (complementGeometricPoleForms R f hf q) m) hm

/-- Polynomial coordinate volume is preserved by the actual localization map. -/
theorem formMap_polynomialVolume (A : Type*) [CommRing A] [Algebra R A]
    [Algebra (MvPolynomial (Fin (n + 1)) R) A]
    [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A] :
    formMap R (MvPolynomial (Fin (n + 1)) R) A (n + 1)
        (volumeForm R (MvPolynomial (Fin (n + 1)) R)) = volumeForm R A := by
  simp only [volumeForm, formMap_ιMulti, KaehlerDifferential.map_D,
    polynomialCoordinates, Algebra.algebraMap_self_apply]

set_option maxHeartbeats 1600000 in
-- Rewriting the chart pole form unfolds the localized scalar action.
/-- An affine polynomial numerator has the displayed geometric pole bound. -/
theorem complementChartPoleForm_mem (i : Fin (n + 2))
    (b : Coordinates R (n + 1)) (m : ℕ) :
    complementChartPoleForm R f hf i b m ∈ complementChartPoleForms R f hf i (n + 1) m := by
  rw [complementChartPoleForm_eq]
  refine ⟨dehomogenize R i b • volumeForm R (MvPolynomial (Fin (n + 1)) R), ?_⟩
  simp only [localizedPoleFormMap, LinearMap.coe_mk, AddHom.coe_mk, formMap_smul,
    formMap_polynomialVolume, smul_smul, poleForm]
  rw [mul_comm]

end Projective.DifferentialForms
