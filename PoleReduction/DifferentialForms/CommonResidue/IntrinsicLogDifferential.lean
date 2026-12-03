import PoleReduction.DifferentialForms.CommonResidue.LogFormMaps
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold

/-! The intrinsic logarithmic differential comes from an exterior algebra fold.
Leibniz's rule is encoded in the scalar action on a form and its derivative.
The logarithmic relations lift because `dy wedge dlog(y) = 0`.
-/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Projective.CommonResidue.IntrinsicLogDifferential

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable {I : Type*} (y : I → A)

private abbrev E := ExteriorAlgebra A (LogCotangent R A y)

private def delta : Derivation R A (E R A y) :=
  (ExteriorAlgebra.ι A).compDer (LogCotangent.d R A y)

private def Jet := E R A y × E R A y
  deriving AddCommGroup

private instance : SMul A (Jet R A y) :=
  ⟨fun a x => (a • x.1, delta R A y a * x.1 + a • x.2)⟩

private instance : Module A (Jet R A y) where
  one_smul x := by
    change ((1 : A) • x.1, delta R A y 1 * x.1 + (1 : A) • x.2) = x
    simpa using Prod.eta x
  mul_smul a b x := by
    change ((a * b) • x.1, delta R A y (a * b) * x.1 + (a * b) • x.2) =
      (a • b • x.1, delta R A y a * (b • x.1) + a • (delta R A y b * x.1 + b • x.2))
    simp only [Derivation.leibniz, add_mul, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul]
    congr 1
    abel
  smul_zero a := by
    change (a • (0 : E R A y), delta R A y a * 0 + a • 0) = (0, 0)
    simp
  smul_add a x z := by
    change (a • (x.1 + z.1), delta R A y a * (x.1 + z.1) + a • (x.2 + z.2)) =
      (a • x.1 + a • z.1, (delta R A y a * x.1 + a • x.2) +
        (delta R A y a * z.1 + a • z.2))
    simp only [smul_add, mul_add]
    congr 1
    abel
  add_smul a b x := by
    change ((a + b) • x.1, delta R A y (a + b) * x.1 + (a + b) • x.2) =
      (a • x.1 + b • x.1, (delta R A y a * x.1 + a • x.2) +
        (delta R A y b * x.1 + b • x.2))
    simp only [add_smul, map_add, add_mul]
    congr 1
    abel
  zero_smul x := by
    change ((0 : A) • x.1, delta R A y 0 * x.1 + (0 : A) • x.2) = (0, 0)
    simp

private instance : Module R (Jet R A y) := Module.compHom _ (algebraMap R A)

private instance : IsScalarTower R A (Jet R A y) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

private def fst : Jet R A y →ₗ[A] E R A y where
  toFun := Prod.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def snd : Jet R A y →ₗ[R] E R A y where
  toFun := Prod.snd
  map_add' _ _ := rfl
  map_smul' r x := by
    change delta R A y (algebraMap R A r) * x.1 + (algebraMap R A r) • x.2 = r • x.2
    simp [algebraMap_smul]

private theorem anticomm (w z : LogCotangent R A y) :
    ExteriorAlgebra.ι A w * ExteriorAlgebra.ι A z =
      -(ExteriorAlgebra.ι A z * ExteriorAlgebra.ι A w) := by
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap w z)

private def generatorDerivation : Derivation R A (Jet R A y) where
  toFun a := (delta R A y a, 0)
  map_add' a b := by
    change (delta R A y (a + b), (0 : E R A y)) =
      (delta R A y a + delta R A y b, 0 + 0)
    simp
  map_one_eq_zero' := by
    change (delta R A y 1, (0 : E R A y)) = (0, 0)
    simp
  map_smul' r a := by
    change (delta R A y (r • a), (0 : E R A y)) =
      ((algebraMap R A r) • delta R A y a,
        delta R A y (algebraMap R A r) * delta R A y a + (algebraMap R A r) • 0)
    simp [algebraMap_smul]
  leibniz' a b := by
    change (delta R A y (a * b), (0 : E R A y)) =
      (a • delta R A y b + b • delta R A y a,
        (delta R A y a * delta R A y b + a • 0) +
          (delta R A y b * delta R A y a + b • 0))
    simp only [Derivation.leibniz, smul_zero, add_zero]
    congr 1
    exact (ExteriorAlgebra.ι_add_mul_swap _ _).symm

private def oneJet : LogCotangent R A y →ₗ[A] Jet R A y :=
  LogCotangent.lift (generatorDerivation R A y)
    (fun i => (ExteriorAlgebra.ι A (LogCotangent.dlog R A y i), 0)) (by
      intro i
      change (y i • ExteriorAlgebra.ι A (LogCotangent.dlog R A y i),
        delta R A y (y i) * ExteriorAlgebra.ι A (LogCotangent.dlog R A y i) + y i • 0) =
          (delta R A y (y i), 0)
      simp only [delta, Derivation.coe_comp, LinearMap.comp_apply,
        LinearMap.restrictScalars_apply, Derivation.coeFn_coe, ← map_smul,
        LogCotangent.relation, smul_zero, add_zero]
      congr 1
      rw [← LogCotangent.relation R A y i, map_smul, smul_mul_assoc,
        ExteriorAlgebra.ι_sq_zero, smul_zero])

private theorem oneJet_generator (v : Sum A I) :
    oneJet R A y (logDifferentialGenerator R A y v) =
      (ExteriorAlgebra.ι A (logDifferentialGenerator R A y v), 0) := by
  cases v with
  | inl a => exact LogCotangent.lift_d _ _ _ _
  | inr i => exact LogCotangent.lift_dlog _ _ _ _

private theorem oneJet_fst (w : LogCotangent R A y) :
    (oneJet R A y w).1 = ExteriorAlgebra.ι A w := by
  have h : (fst R A y).comp (oneJet R A y) = ExteriorAlgebra.ι A := by
    apply LogCotangent.linearMap_ext_d
    · intro a
      exact congrArg Prod.fst (oneJet_generator R A y (.inl a))
    · intro i
      exact congrArg Prod.fst (oneJet_generator R A y (.inr i))
  exact LinearMap.congr_fun h w

private theorem oneJet_snd_zero : (oneJet R A y 0).2 = 0 := by
  rw [map_zero]
  rfl

private theorem oneJet_snd_add (w z : LogCotangent R A y) :
    (oneJet R A y (w + z)).2 = (oneJet R A y w).2 + (oneJet R A y z).2 := by
  rw [map_add]
  rfl

private theorem oneJet_snd_smul (a : A) (w : LogCotangent R A y) :
    (oneJet R A y (a • w)).2 =
      delta R A y a * ExteriorAlgebra.ι A w + a • (oneJet R A y w).2 := by
  rw [map_smul]
  change delta R A y a * (oneJet R A y w).1 + a • (oneJet R A y w).2 = _
  rw [oneJet_fst]

private theorem pair_commutes (w z t : LogCotangent R A y) :
    (ExteriorAlgebra.ι A w * ExteriorAlgebra.ι A z) * ExteriorAlgebra.ι A t =
      ExteriorAlgebra.ι A t * (ExteriorAlgebra.ι A w * ExteriorAlgebra.ι A z) := by
  rw [mul_assoc, anticomm R A y z t, mul_neg, ← mul_assoc,
    anticomm R A y w t, neg_mul, neg_neg, mul_assoc]

private theorem oneJet_snd_commutes (w z : LogCotangent R A y) :
    (oneJet R A y w).2 * ExteriorAlgebra.ι A z =
      ExteriorAlgebra.ι A z * (oneJet R A y w).2 := by
  have hw : w ∈ Submodule.span A (Set.range (logDifferentialGenerator R A y)) := by
    rw [logDifferentialGenerator_span]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    rw [oneJet_generator]
    simp
  | zero => rw [oneJet_snd_zero, zero_mul, mul_zero]
  | add w t _ _ hw ht => simp only [oneJet_snd_add, add_mul, mul_add, hw, ht]
  | smul a w _ hw =>
    rw [oneJet_snd_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hw]
    congr 1
    exact pair_commutes R A y (LogCotangent.d R A y a) w z

private def left (w : LogCotangent R A y) : Jet R A y →ₗ[A] Jet R A y where
  toFun x := (ExteriorAlgebra.ι A w * x.1,
    (oneJet R A y w).2 * x.1 - ExteriorAlgebra.ι A w * x.2)
  map_add' x z := by
    change (ExteriorAlgebra.ι A w * (x.1 + z.1),
      (oneJet R A y w).2 * (x.1 + z.1) - ExteriorAlgebra.ι A w * (x.2 + z.2)) =
      (ExteriorAlgebra.ι A w * x.1 + ExteriorAlgebra.ι A w * z.1,
        ((oneJet R A y w).2 * x.1 - ExteriorAlgebra.ι A w * x.2) +
        ((oneJet R A y w).2 * z.1 - ExteriorAlgebra.ι A w * z.2))
    simp only [mul_add]
    congr 1
    abel
  map_smul' a x := by
    change (ExteriorAlgebra.ι A w * (a • x.1),
      (oneJet R A y w).2 * (a • x.1) -
        ExteriorAlgebra.ι A w * (delta R A y a * x.1 + a • x.2)) =
      (a • (ExteriorAlgebra.ι A w * x.1),
        delta R A y a * (ExteriorAlgebra.ι A w * x.1) +
          a • ((oneJet R A y w).2 * x.1 - ExteriorAlgebra.ι A w * x.2))
    simp only [mul_smul_comm, mul_add, smul_sub]
    congr 1
    have hc : ExteriorAlgebra.ι A w * (delta R A y a * x.1) =
        -(delta R A y a * (ExteriorAlgebra.ι A w * x.1)) := by
      change ExteriorAlgebra.ι A w * (ExteriorAlgebra.ι A (LogCotangent.d R A y a) * x.1) = _
      rw [← mul_assoc, anticomm R A y w (LogCotangent.d R A y a), neg_mul, mul_assoc]
      rfl
    rw [hc]
    abel

private def leftMap : LogCotangent R A y →ₗ[A] Module.End A (Jet R A y) where
  toFun := left R A y
  map_add' w z := by
    ext x
    change (ExteriorAlgebra.ι A (w + z) * x.1,
      (oneJet R A y (w + z)).2 * x.1 - ExteriorAlgebra.ι A (w + z) * x.2) =
      (ExteriorAlgebra.ι A w * x.1 + ExteriorAlgebra.ι A z * x.1,
        ((oneJet R A y w).2 * x.1 - ExteriorAlgebra.ι A w * x.2) +
        ((oneJet R A y z).2 * x.1 - ExteriorAlgebra.ι A z * x.2))
    rw [oneJet_snd_add]
    simp only [map_add, add_mul]
    congr 1
    abel
  map_smul' a w := by
    ext x
    change (ExteriorAlgebra.ι A (a • w) * x.1,
      (oneJet R A y (a • w)).2 * x.1 - ExteriorAlgebra.ι A (a • w) * x.2) =
      (a • (ExteriorAlgebra.ι A w * x.1),
        delta R A y a * (ExteriorAlgebra.ι A w * x.1) +
          a • ((oneJet R A y w).2 * x.1 - ExteriorAlgebra.ι A w * x.2))
    rw [oneJet_snd_smul]
    simp only [map_smul, add_mul, smul_mul_assoc, smul_sub, mul_assoc]
    congr 1
    abel

private theorem leftMap_sq (w : LogCotangent R A y) (x : Jet R A y) :
    leftMap R A y w (leftMap R A y w x) = 0 := by
  change (ExteriorAlgebra.ι A w * (ExteriorAlgebra.ι A w * x.1),
    (oneJet R A y w).2 * (ExteriorAlgebra.ι A w * x.1) -
      ExteriorAlgebra.ι A w * ((oneJet R A y w).2 * x.1 - ExteriorAlgebra.ι A w * x.2)) =
        (0, 0)
  simp only [mul_sub, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, sub_zero]
  rw [oneJet_snd_commutes, sub_self]

private def fold : E R A y →ₗ[A] Jet R A y :=
  CliffordAlgebra.foldr (0 : QuadraticForm A (LogCotangent R A y)) (leftMap R A y)
    (by intro w x; simpa using leftMap_sq R A y w x) (1, 0)

private theorem fold_one : fold R A y 1 = (1, 0) :=
  CliffordAlgebra.foldr_one _ _ _ _

private theorem fold_ι_mul (w : LogCotangent R A y) (x : E R A y) :
    fold R A y (ExteriorAlgebra.ι A w * x) = left R A y w (fold R A y x) := by
  unfold fold
  erw [CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]
  rfl

private theorem fold_wedge (q : ℕ) (v : Fin q → Sum A I) :
    fold R A y (ExteriorAlgebra.ιMulti A q (logDifferentialGenerator R A y ∘ v)) =
      (ExteriorAlgebra.ιMulti A q (logDifferentialGenerator R A y ∘ v), 0) := by
  induction q with
  | zero =>
    simp only [ExteriorAlgebra.ιMulti_zero_apply, fold_one]
    rfl
  | succ q ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, fold_ι_mul]
    have ht : Matrix.vecTail (logDifferentialGenerator R A y ∘ v) =
        logDifferentialGenerator R A y ∘ (fun i => v i.succ) := rfl
    rw [ht, ih]
    change (ExteriorAlgebra.ι A (logDifferentialGenerator R A y (v 0)) *
        ExteriorAlgebra.ιMulti A q (logDifferentialGenerator R A y ∘ (fun i => v i.succ)),
      (oneJet R A y (logDifferentialGenerator R A y (v 0))).2 *
        ExteriorAlgebra.ιMulti A q (logDifferentialGenerator R A y ∘ (fun i => v i.succ)) -
      ExteriorAlgebra.ι A (logDifferentialGenerator R A y (v 0)) * 0) = _
    rw [oneJet_generator]
    simp only [zero_mul, mul_zero, sub_zero]
    rfl

private def total : E R A y →ₗ[R] E R A y :=
  (snd R A y).comp ((fold R A y).restrictScalars R)

private theorem total_weightedWedge (q : ℕ) (a : A) (v : Fin q → Sum A I) :
    total R A y (a • ExteriorAlgebra.ιMulti A q (logDifferentialGenerator R A y ∘ v)) =
      ExteriorAlgebra.ιMulti A (q + 1)
        (logDifferentialGenerator R A y ∘ Fin.cons (Sum.inl a) v) := by
  change (fold R A y (a • ExteriorAlgebra.ιMulti A q
    (logDifferentialGenerator R A y ∘ v))).2 = _
  rw [map_smul, fold_wedge]
  change delta R A y a * ExteriorAlgebra.ιMulti A q (logDifferentialGenerator R A y ∘ v) +
    a • 0 = _
  simp only [smul_zero, add_zero, ExteriorAlgebra.ιMulti_succ_apply]
  rfl

private theorem total_mem (q : ℕ) (w : LogForms R A y q) :
    total R A y w.val ∈ (⋀[A]^(q + 1) (LogCotangent R A y)) := by
  induction w using logForms_induction R A y q with
  | hz => simp
  | ha w z hw hz =>
    change total R A y (w.val + z.val) ∈ _
    rw [map_add]
    exact add_mem hw hz
  | hv a v =>
    change total R A y (a • ExteriorAlgebra.ιMulti A q
      (logDifferentialGenerator R A y ∘ v)) ∈ _
    rw [total_weightedWedge]
    exact ExteriorAlgebra.ιMulti_range A (q + 1) (Set.mem_range_self _)

private def differential (q : ℕ) : LogForms R A y q →ₗ[R] LogForms R A y (q + 1) where
  toFun w := ⟨total R A y w.val, total_mem R A y q w⟩
  map_add' w z := Subtype.ext ((total R A y).map_add w.val z.val)
  map_smul' r w := Subtype.ext ((total R A y).map_smul r w.val)

private theorem differential_generator (q : ℕ) (a : A) (v : Fin q → Sum A I) :
    differential R A y q (weightedLogWedge R A y q a v) =
      weightedLogWedge R A y (q + 1) 1 (Fin.cons (Sum.inl a) v) := by
  apply Subtype.ext
  change total R A y (a • ExteriorAlgebra.ιMulti A q
    (logDifferentialGenerator R A y ∘ v)) =
      1 • ExteriorAlgebra.ιMulti A (q + 1)
        (logDifferentialGenerator R A y ∘ Fin.cons (Sum.inl a) v)
  rw [one_smul, total_weightedWedge]

end Projective.CommonResidue.IntrinsicLogDifferential

namespace Projective.CommonResidue

open Projective.CommonResidue
open Projective.CommonResidue.IntrinsicLogDifferential

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable {I : Type*} (y : I -> A)

/-- The rule `d(a w) = da wedge w` on wedges of exact differentials and `dlog(y i)`
for a degree-one family of `R`-linear maps on logarithmic forms. -/
def IsLogDifferential (d : (q : Nat) -> LogForms R A y q →ₗ[R] LogForms R A y (q+1)) : Prop :=
  ∀ q a v, d q (weightedLogWedge R A y q a v) =
    weightedLogWedge R A y (q+1) 1 (Fin.cons (Sum.inl a) v)

/-- Logarithmic forms over a commutative `R`-algebra admit an `R`-linear differential
satisfying the generator rule `IsLogDifferential` and `d (d x) = 0` in every degree. -/
theorem exists_logDifferential_sq_zero :
    ∃ d : (q : Nat) -> LogForms R A y q →ₗ[R] LogForms R A y (q+1),
      IsLogDifferential R A y d ∧ ∀ q x, d (q+1) (d q x) = 0 := by
  refine ⟨differential R A y, differential_generator R A y, ?_⟩
  intro q x
  induction x using logForms_induction R A y q with
  | hz => simp
  | ha w z hw hz => simp only [map_add, hw, hz, add_zero]
  | hv a v =>
    rw [differential_generator, differential_generator, weightedLogWedge, one_smul]
    apply (exteriorPower.ιMulti A (q + 1 + 1)).map_coord_zero 0
    exact (LogCotangent.d R A y).map_one_eq_zero

end Projective.CommonResidue
