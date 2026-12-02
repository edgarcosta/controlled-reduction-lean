import PoleReduction.Algorithm.ToricInput
import PoleReduction.Toric.ToricFan
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Finite checks for integer fan data

The determinant test constructs lattice bases from integer ray matrices.
The support tests certify the supplied minimizing vertices on every ray.
Intersection, completeness, and equality with the normal cones remain separate.
-/

namespace Projective.VerifiedAlgorithm

open Projective.ToricChart

/-- Columns of each integer matrix are the proposed ray generators. -/
structure ToricFanData (N : Nat) where
  cones : Nat
  rays : Fin cones -> Matrix (Fin N) (Fin N) Int
  vertex : Fin cones -> Fin N -> Int

variable {C : CoefficientInput} (I : ToricInput C) (D : ToricFanData I.N)

/-- Check unimodularity, support membership, and minimization on every ray. -/
def toricFanCheck : Bool :=
  decide (forall c, ((D.rays c).det = 1 ∨ (D.rays c).det = -1) ∧
    D.vertex c ∈ I.equation.coeff.support ∧
      forall v, v ∈ I.equation.coeff.support -> forall i,
        0 <= dotProduct (v - D.vertex c) (fun j => D.rays c j i))

theorem toricFanCheck_spec (h : toricFanCheck I D = true) : forall c,
    ((D.rays c).det = 1 ∨ (D.rays c).det = -1) ∧
      D.vertex c ∈ I.equation.coeff.support ∧
        forall v, v ∈ I.equation.coeff.support -> forall i,
          0 <= dotProduct (v - D.vertex c) (fun j => D.rays c j i) :=
  of_decide_eq_true h

theorem toricFanCheck_smooth (h : toricFanCheck I D = true) (c : Fin D.cones) :
    IsUnit (D.rays c).det := by
  rcases (toricFanCheck_spec I D h c).1 with hc | hc <;> simp [hc]

noncomputable def ToricFanData.basis (h : toricFanCheck I D = true) (c : Fin D.cones) :
    Module.Basis (Fin I.N) Int (Fin I.N -> Int) :=
  (Pi.basisFun Int (Fin I.N)).map
    ((D.rays c).toLinearEquiv (Pi.basisFun Int (Fin I.N)) (toricFanCheck_smooth I D h c))

theorem ToricFanData.basis_apply (h : toricFanCheck I D = true)
    (c : Fin D.cones) (i j : Fin I.N) :
    D.basis I h c i j = D.rays c j i := by
  simp [ToricFanData.basis, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin']

theorem toricFanCheck_vertex_mem (h : toricFanCheck I D = true) (c : Fin D.cones) :
    D.vertex c ∈ I.equation.coeff.support :=
  (toricFanCheck_spec I D h c).2.1

theorem toricFanCheck_vertex_le (h : toricFanCheck I D = true)
    (c : Fin D.cones) (v : Fin I.N -> Int) (hv : v ∈ I.equation.coeff.support)
    (i : Fin I.N) : 0 <= dotProduct (v - D.vertex c) (D.basis I h c i) := by
  have hc := (toricFanCheck_spec I D h c).2.2 v hv i
  simpa only [show D.basis I h c i = (fun j => D.rays c j i) by
    funext j; exact D.basis_apply I h c i j] using hc

theorem toricFanCheck_of_basis
    (B : Fin D.cones -> Module.Basis (Fin I.N) Int (Fin I.N -> Int))
    (hB : forall c i j, B c i j = D.rays c j i)
    (hmem : forall c, D.vertex c ∈ I.equation.coeff.support)
    (hle : forall c v, v ∈ I.equation.coeff.support -> forall i,
      0 <= dotProduct (v - D.vertex c) (B c i)) : toricFanCheck I D = true := by
  rw [toricFanCheck, decide_eq_true_eq]
  intro c
  have hm : D.rays c = (Pi.basisFun Int (Fin I.N)).toMatrix (B c) := by
    ext j i
    simpa only [Module.Basis.toMatrix_apply, Pi.basisFun_repr] using (hB c i j).symm
  have hu : IsUnit (D.rays c).det := by
    rw [hm]
    let := Module.Basis.invertibleToMatrix (Pi.basisFun Int (Fin I.N)) (B c)
    exact Matrix.isUnit_det_of_invertible _
  refine ⟨Int.isUnit_iff.mp hu, hmem c, ?_⟩
  intro v hv i
  simpa only [show B c i = (fun j => D.rays c j i) by funext j; exact hB c i j]
    using hle c v hv i

/-- These three lattice-wide conditions are not consequences of the finite check. -/
structure ToricFanValidity (h : toricFanCheck I D = true) : Prop where
  inter : forall c c' w, (forall i, 0 <= (D.basis I h c).repr w i) ->
    (forall j, 0 <= (D.basis I h c').repr w j) ->
      forall i, D.basis I h c i ∉ Set.range (D.basis I h c') ->
        (D.basis I h c).repr w i = 0
  complete : forall w, exists c, forall i, 0 <= (D.basis I h c).repr w i
  normal_cones : forall c w,
    (forall i, 0 <= (D.basis I h c).repr w i) ↔
      forall v, v ∈ I.equation.coeff.support -> 0 <= dotProduct (v - D.vertex c) w

end Projective.VerifiedAlgorithm
