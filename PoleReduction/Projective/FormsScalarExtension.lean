import PoleReduction.DifferentialForms.ExteriorBaseChange
import PoleReduction.DifferentialForms.ExteriorRankOneSplitting
import PoleReduction.Projective.RelativeFormNaturality
import Mathlib.RingTheory.Kaehler.TensorProduct

/-!
# Actual relative forms under arbitrary scalar extension

The canonical relative form map identifies the scalar extension of every
exterior degree with the actual forms of an algebra pushout. The equivalence
retains its pure-tensor representative formula, including exterior degree zero.
No flatness, freeness, or smoothness hypothesis is imposed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 8

open scoped TensorProduct
open KaehlerDifferential

namespace Projective.DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

variable (R S P P_S : Type*) [CommRing R] [CommRing S] [CommRing P] [CommRing P_S]
  [Algebra R S] [Algebra R P] [Algebra R P_S] [Algebra S P_S] [Algebra P P_S]
  [IsScalarTower R P P_S] [IsScalarTower R S P_S] [SMulCommClass S P P_S]
  [Algebra.IsPushout R S P P_S]

local instance (priority := 2100) formsScalarExtensionCoefficientTower (q : ℕ) :
    @IsScalarTower R P (Forms R P q) _
      (inferInstance :
        Module P (Forms R P q)).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul
      (coefficientModule R P q).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul :=
  coefficientScalarTower R P q

/-- The function-algebra-linear form of the canonical exterior base change. -/
def formsBaseChangeAlgebraEquiv (q : ℕ) :
    P_S ⊗[P] Forms R P q ≃ₗ[P_S] Forms S P_S q :=
  (ExteriorBaseChange.equiv P P_S (KaehlerDifferential R P) q).symm.trans
    (ExteriorRankOne.exteriorCongr P_S (P_S ⊗[P] KaehlerDifferential R P)
      (KaehlerDifferential.tensorKaehlerEquiv R S P P_S) q)

omit [SMulCommClass S P P_S] in
/-- Pure tensors of exact wedges retain their actual relative differentials. -/
theorem formsBaseChangeAlgebraEquiv_tmul_exact_wedge (q : ℕ) (a : P_S)
    (v : Fin q → P) :
    formsBaseChangeAlgebraEquiv R S P P_S q
        (a ⊗ₜ[P] exteriorPower.ιMulti P q (fun i => D R P (v i))) =
      a • exteriorPower.ιMulti P_S q (fun i => D S P_S (algebraMap P P_S (v i))) := by
  simp only [formsBaseChangeAlgebraEquiv, LinearEquiv.trans_apply,
    ExteriorBaseChange.equiv_symm_tmul_ιMulti, map_smul,
    ExteriorRankOne.exteriorCongr_ιMulti, KaehlerDifferential.tensorKaehlerEquiv_tmul_D,
    one_smul]

/-- The function-algebra base-change equivalence is the actual relative form map. -/
theorem formsBaseChangeAlgebraEquiv_tmul (q : ℕ) (a : P_S) (w : Forms R P q) :
    formsBaseChangeAlgebraEquiv R S P P_S q (a ⊗ₜ[P] w) =
      a • relativeFormMap R S P P_S q w := by
  have hw : w ∈ Submodule.span P (Set.range (fun v : Fin q → P =>
      exteriorPower.ιMulti P q (fun i => D R P (v i)))) := by
    rw [span_exactWedges]
    trivial
  have h : ∀ b : P_S, formsBaseChangeAlgebraEquiv R S P P_S q (b ⊗ₜ[P] w) =
      b • relativeFormMap R S P P_S q w := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, rfl⟩ := hw
      intro b
      rw [formsBaseChangeAlgebraEquiv_tmul_exact_wedge, relativeFormMap_exact_wedge]
    | zero => intro b; simp only [TensorProduct.tmul_zero, map_zero, smul_zero]
    | add x y _ _ hx hy =>
      intro b
      simp only [TensorProduct.tmul_add, map_add, hx, hy, smul_add]
    | smul p w _ hw =>
      intro b
      have ht : b ⊗ₜ[P] (p • w) = (b * algebraMap P P_S p) ⊗ₜ[P] w := by
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        rw [Algebra.smul_def, mul_comm]
      rw [ht, hw, relativeFormMap_smul, mul_smul]
  exact h a

/-- Scalar extension of the actual form module in every exterior degree. -/
def formsBaseChangeEquiv (q : ℕ) : S ⊗[R] Forms R P q ≃ₗ[S] Forms S P_S q := by
  let e : P_S ⊗[P] Forms R P q ≃ₗ[S] S ⊗[R] Forms R P q :=
    @Algebra.IsPushout.cancelBaseChange R S _ _ _ P P_S _ _ _ _ _ _ _ _ _
      (Forms R P q) _ _ _ (formsScalarExtensionCoefficientTower R P q)
  let F := formsBaseChangeAlgebraEquiv R S P P_S q
  let F' : P_S ⊗[P] Forms R P q ≃ₗ[S] Forms S P_S q :=
    { F.toAddEquiv with
      map_smul' := fun s x => by
        induction x using TensorProduct.inductionOn with
        | tmul a w =>
          change F (s • (a ⊗ₜ[P] w)) = s • F (a ⊗ₜ[P] w)
          rw [TensorProduct.smul_tmul', formsBaseChangeAlgebraEquiv_tmul,
            formsBaseChangeAlgebraEquiv_tmul]
          exact smul_assoc s a (relativeFormMap R S P P_S q w)
        | add x y hx hy =>
          change F (s • x) = s • F x at hx
          change F (s • y) = s • F y at hy
          change F (s • (x + y)) = s • F (x + y)
          simp only [smul_add, map_add, hx, hy]
          exact (smul_add s (F x) (F y)).symm }
  exact e.symm.trans F'

/-- The equivalence is canonical on every pure tensor of actual forms. -/
@[simp]
theorem formsBaseChangeEquiv_tmul (q : ℕ) (s : S) (w : Forms R P q) :
    formsBaseChangeEquiv R S P P_S q (s ⊗ₜ[R] w) =
      s • relativeFormMap R S P P_S q w := by
  rw [formsBaseChangeEquiv, LinearEquiv.trans_apply]
  change formsBaseChangeAlgebraEquiv R S P P_S q
    ((@Algebra.IsPushout.cancelBaseChange R S _ _ _ P P_S _ _ _ _ _ _ _ _ _
      (Forms R P q) _ _ _ (formsScalarExtensionCoefficientTower R P q)).symm (s ⊗ₜ[R] w)) = _
  rw [Algebra.IsPushout.cancelBaseChange_symm_tmul, formsBaseChangeAlgebraEquiv_tmul]
  rfl

/-- The canonical equivalence agrees with relative pullback on exact wedges. -/
theorem formsBaseChangeEquiv_tmul_exact_wedge (q : ℕ) (s : S) (v : Fin q → P) :
    formsBaseChangeEquiv R S P P_S q
        (s ⊗ₜ[R] exteriorPower.ιMulti P q (fun i => D R P (v i))) =
      s • exteriorPower.ιMulti P_S q (fun i => D S P_S (algebraMap P P_S (v i))) := by
  rw [formsBaseChangeEquiv_tmul, relativeFormMap_exact_wedge]

end Projective.DifferentialForms
