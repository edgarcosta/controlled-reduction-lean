import PoleReduction.DifferentialForms.ComplementGlobalDescent
import PoleReduction.DifferentialForms.ComplexDescent
import PoleReduction.DifferentialForms.ComplementCompatibleCohomology

/-! # The de Rham complex of the actual global complement ring

Descent gives a differential on the exterior powers of relative differentials
of the global ring. Its standard formula on elementary forms is proved, and
the resulting complex is isomorphic to the original compatible-family complex.
Comparison with a scheme hypercohomology definition is a separate question.
-/

set_option backward.isDefEq.respectTransparency true

noncomputable section
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Submodule.module

variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) (hd : 0 < d)

/-- The differential on actual global relative forms, obtained from proved descent. -/
def complementGlobalDerivative (q : ℕ) :
    Forms R (ComplementRing R (n + 1) f) q →ₗ[R]
      Forms R (ComplementRing R (n + 1) f) (q + 1) :=
  (complementGlobalFormsEquiv R f hf hd (q + 1)).symm.toLinearMap.comp
    ((complementCompatibleDerivative R f hf q).comp
      (complementGlobalFormsEquiv R f hf hd q).toLinearMap)

@[simp]
theorem complementGlobalDerivative_compatible (q : ℕ)
    (w : Forms R (ComplementRing R (n + 1) f) q) :
    complementGlobalFormsEquiv R f hf hd (q + 1)
        (complementGlobalDerivative R f hf hd q w) =
      complementCompatibleDerivative R f hf q (complementGlobalFormsEquiv R f hf hd q w) :=
  (complementGlobalFormsEquiv R f hf hd (q + 1)).apply_symm_apply _

/-- The global differential restricts to the already constructed differential on every chart. -/
theorem complementGlobalDerivative_restrict (q : ℕ)
    (w : Forms R (ComplementRing R (n + 1) f) q) (i : Fin (n + 2)) :
    formMapOfHom R _ _ (complementRestriction R (n + 1) f hf i) (q + 1)
        (complementGlobalDerivative R f hf hd q w) =
      exteriorDerivative R (ComplementChartRing R (n + 1) f hf i) (dehomogenize R i f) q
        (formMapOfHom R _ _ (complementRestriction R (n + 1) f hf i) q w) :=
  congrArg (fun z : complementCompatibleForms R f hf (q + 1) => z.val i)
    (complementGlobalDerivative_compatible R f hf hd q w)

set_option maxHeartbeats 800000 in
-- The elementary formula is compared under all original chart restrictions.
/-- The descended differential has the intrinsic formula d(a db_1 ... db_q)=da db_1 ... db_q. -/
theorem complementGlobalDerivative_smul_exact_wedge (q : ℕ)
    (a : ComplementRing R (n + 1) f) (t : Fin q → ComplementRing R (n + 1) f) :
    complementGlobalDerivative R f hf hd q
        (a • exteriorPower.ιMulti (ComplementRing R (n + 1) f) q
          (fun i => D R (ComplementRing R (n + 1) f) (t i))) =
      exteriorPower.ιMulti (ComplementRing R (n + 1) f) (q + 1)
        (fun i => D R (ComplementRing R (n + 1) f)
          ((Fin.cons a t : Fin (q + 1) → ComplementRing R (n + 1) f) i)) := by
  apply (complementGlobalFormsEquiv R f hf hd (q + 1)).injective
  apply Subtype.ext
  funext i
  change formMapOfHom R _ _ (complementRestriction R (n + 1) f hf i) (q + 1) _ =
    formMapOfHom R _ _ (complementRestriction R (n + 1) f hf i) (q + 1) _
  rw [complementGlobalDerivative_restrict, formMapOfHom_smul,
    formMapOfHom_exact_wedge, exteriorDerivative_smul_exact_wedge, formMapOfHom_exact_wedge]
  congr 1
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> rfl

/-- The elementary formula determines this differential uniquely on actual global forms. -/
theorem complementGlobalDerivative_unique (q : ℕ)
    (D' : Forms R (ComplementRing R (n + 1) f) q →ₗ[R]
      Forms R (ComplementRing R (n + 1) f) (q + 1))
    (h : ∀ (a : ComplementRing R (n + 1) f) (t : Fin q → ComplementRing R (n + 1) f),
      D' (a • exteriorPower.ιMulti (ComplementRing R (n + 1) f) q
          (fun i => D R (ComplementRing R (n + 1) f) (t i))) =
        exteriorPower.ιMulti (ComplementRing R (n + 1) f) (q + 1)
          (fun i => D R (ComplementRing R (n + 1) f)
          ((Fin.cons a t : Fin (q + 1) → ComplementRing R (n + 1) f) i))) :
    D' = complementGlobalDerivative R f hf hd q := by
  apply forms_linearMap_ext_general R (ComplementRing R (n + 1) f) q
  intro a t
  exact (h a t).trans (complementGlobalDerivative_smul_exact_wedge R f hf hd q a t).symm

set_option maxHeartbeats 800000 in
-- Transport the square-zero identity across the proved degreewise equivalences.
theorem complementGlobalDerivative_sq (q : ℕ)
    (w : Forms R (ComplementRing R (n + 1) f) q) :
    complementGlobalDerivative R f hf hd (q + 1)
      (complementGlobalDerivative R f hf hd q w) = 0 := by
  apply (complementGlobalFormsEquiv R f hf hd (q + 1 + 1)).injective
  calc
    _ = complementCompatibleDerivative R f hf (q + 1)
        (complementGlobalFormsEquiv R f hf hd (q + 1)
          (complementGlobalDerivative R f hf hd q w)) :=
      complementGlobalDerivative_compatible R f hf hd (q + 1) _
    _ = complementCompatibleDerivative R f hf (q + 1)
        (complementCompatibleDerivative R f hf q (complementGlobalFormsEquiv R f hf hd q w)) :=
      congrArg (complementCompatibleDerivative R f hf (q + 1))
        (complementGlobalDerivative_compatible R f hf hd q w)
    _ = 0 := complementCompatibleDerivative_sq R f hf q _
    _ = _ := ((complementGlobalFormsEquiv R f hf hd (q + 1 + 1)).map_zero).symm

/-- The affine de Rham complex on the degree-zero homogeneous complement ring. -/
def complementGlobalDeRhamComplex : CochainComplex (ModuleCat R) ℕ :=
  linearCochainComplex R (fun q => Forms R (ComplementRing R (n + 1) f) q)
    (complementGlobalDerivative R f hf hd) (complementGlobalDerivative_sq R f hf hd)

theorem complementGlobalDeRhamComplex_d (q : ℕ) :
    (complementGlobalDeRhamComplex R f hf hd).d q (q + 1) =
      ModuleCat.ofHom (complementGlobalDerivative R f hf hd q) := by
  exact linearCochainComplex_d R _ _ _ q

set_option maxHeartbeats 800000 in
-- Assemble the degreewise descent equivalences with the proved differential compatibility.
/-- Restriction is an isomorphism from the actual affine de Rham complex to compatible families. -/
def complementGlobalDeRhamIso :
    complementGlobalDeRhamComplex R f hf hd ≅ complementCompatibleDeRhamComplex R f hf :=
  linearCochainIso R
    (fun q => Forms R (ComplementRing R (n + 1) f) q)
    (fun q => complementCompatibleForms R f hf q)
    (complementGlobalDerivative R f hf hd) (complementCompatibleDerivative R f hf)
    (complementGlobalDerivative_sq R f hf hd) (complementCompatibleDerivative_sq R f hf)
    (complementGlobalFormsEquiv R f hf hd) (complementGlobalDerivative_compatible R f hf hd)

/-- The proved complex isomorphism induces the corresponding cohomology isomorphism. -/
def complementGlobalCohomologyIso (q : ℕ) :
    (complementGlobalDeRhamComplex R f hf hd).homology q ≅
      (complementCompatibleDeRhamComplex R f hf).homology q :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) q).mapIso
    (complementGlobalDeRhamIso R f hf hd)

end Projective.DifferentialForms
