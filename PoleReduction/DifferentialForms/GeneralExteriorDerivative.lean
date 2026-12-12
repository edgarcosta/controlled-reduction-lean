import PoleReduction.DifferentialForms.CommonResidue.IntrinsicDifferential
import PoleReduction.DifferentialForms.RelativeDerivativeBaseChange
import PoleReduction.DifferentialForms.ClosedExactForms
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-! # Exterior differentiation over arbitrary commutative algebras

The empty-boundary logarithmic differential gives an ordinary differential
without a choice of coordinates. Exterior multiplication gives its graded laws.
-/

noncomputable section

open KaehlerDifferential
open Projective.CommonResidue

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

private abbrev emptyBoundary : PEmpty.{1} → A := PEmpty.elim

private def emptyToForms (q : Nat) : LogForms R A (emptyBoundary A) q →ₗ[R] Forms R A q where
  toFun := logFormsEmptyEquiv R A (emptyBoundary A) q
  map_add' := map_add _
  map_smul' r x := by
    rw [RingHom.id_apply, ← algebraMap_smul A r x, map_smul]
    rfl

private def formsToEmpty (q : Nat) : Forms R A q →ₗ[R] LogForms R A (emptyBoundary A) q where
  toFun := (logFormsEmptyEquiv R A (emptyBoundary A) q).symm
  map_add' := map_add _
  map_smul' r x := by
    change (logFormsEmptyEquiv R A (emptyBoundary A) q).symm (algebraMap R A r • x) = _
    rw [map_smul, RingHom.id_apply, algebraMap_smul]

/-- Exterior differentiation transported from the empty logarithmic boundary. -/
def generalExteriorDerivative (q : Nat) : Forms R A q →ₗ[R] Forms R A (q + 1) :=
  (emptyToForms R A (q + 1)).comp
    ((Intrinsic.dP R A (emptyBoundary A) q).comp (formsToEmpty R A q))

private theorem emptyToForms_generator (q : Nat) (a : A) (t : Fin q → A) :
    logFormsEmptyEquiv R A (emptyBoundary A) q
      (weightedLogWedge R A (emptyBoundary A) q a (Sum.inl ∘ t)) =
    a • exteriorPower.ιMulti A q (fun i => D R A (t i)) := by
  rw [weightedLogWedge, map_smul]
  simp only [logFormsEmptyEquiv, exteriorEquiv, LinearEquiv.coe_ofLinearMap,
    exteriorPower.map_apply_ιMulti]
  congr 2

/-- On a weighted exact wedge, differentiation inserts the coefficient differential. -/
theorem generalExteriorDerivative_generator (q : Nat) (a : A) (t : Fin q → A) :
    generalExteriorDerivative R A q
      (a • exteriorPower.ιMulti A q (fun i => D R A (t i))) =
    exteriorPower.ιMulti A (q + 1) (fun i => D R A ((Fin.cons a t : Fin (q + 1) → A) i)) := by
  have hs : (logFormsEmptyEquiv R A (emptyBoundary A) q).symm
      (a • exteriorPower.ιMulti A q (fun i => D R A (t i))) =
      weightedLogWedge R A (emptyBoundary A) q a (Sum.inl ∘ t) := by
    rw [LinearEquiv.symm_apply_eq, emptyToForms_generator]
  have hc : (Fin.cons (Sum.inl a) (Sum.inl ∘ t) : Fin (q + 1) → A ⊕ PEmpty.{1}) =
      Sum.inl ∘ (Fin.cons a t : Fin (q + 1) → A) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  change logFormsEmptyEquiv R A (emptyBoundary A) (q + 1)
    (Intrinsic.dP R A (emptyBoundary A) q
      ((logFormsEmptyEquiv R A (emptyBoundary A) q).symm _)) = _
  rw [hs, Intrinsic.dP_generator, hc, emptyToForms_generator, one_smul]

private theorem generator_cons (q : Nat) (a : A) (t : Fin q → A) :
    generalExteriorDerivative R A q
      (a • exteriorPower.ιMulti A q (fun i => D R A (t i))) =
    exteriorPower.ιMulti A (q + 1) (Fin.cons (D R A a) (fun i => D R A (t i))) := by
  rw [generalExteriorDerivative_generator]
  exact congrArg (exteriorPower.ιMulti A (q + 1)) (Fin.comp_cons (D R A) a t)

/-- A second generator derivative has the zero factor `D(1)`. -/
theorem generalExteriorDerivative_sq_generator (q : Nat) (a : A) (t : Fin q → A) :
    generalExteriorDerivative R A (q + 1)
      (generalExteriorDerivative R A q
        (a • exteriorPower.ιMulti A q (fun i => D R A (t i)))) = 0 := by
  rw [generalExteriorDerivative_generator]
  rw [← one_smul A (exteriorPower.ιMulti A (q + 1) _),
    generalExteriorDerivative_generator]
  exact (exteriorPower.ιMulti A (q + 1 + 1)).map_coord_zero 0
    (Derivation.map_one_eq_zero (D R A))

/-- Exterior differentiation squares to zero in every characteristic. -/
theorem generalExteriorDerivative_sq (q : Nat) (w : Forms R A q) :
    generalExteriorDerivative R A (q + 1) (generalExteriorDerivative R A q w) = 0 := by
  have h : (generalExteriorDerivative R A (q + 1)).comp
      (generalExteriorDerivative R A q) = 0 := by
    apply forms_linearMap_ext_general R A q
    intro a t
    exact generalExteriorDerivative_sq_generator R A q a t
  exact LinearMap.congr_fun h w

private theorem forms_induction (q : Nat) (P : Forms R A q → Prop)
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hg : ∀ (a : A) (t : Fin q → A),
      P (a • exteriorPower.ιMulti A q (fun i => D R A (t i)))) (w : Forms R A q) : P w := by
  have hw : w ∈ Submodule.span A (Set.range (fun t : Fin q → A =>
      exteriorPower.ιMulti A q (fun i => D R A (t i)))) := by
    rw [span_exactWedges R A]
    trivial
  have h : ∀ a : A, P (a • w) := by
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨t, rfl⟩ := hx; exact fun a => hg a t
    | zero => simpa only [smul_zero] using fun _ : A => hz
    | add x y _ _ hx hy => intro a; rw [smul_add]; exact ha _ _ (hx a) (hy a)
    | smul b x _ hx => intro a; simpa only [smul_smul] using hx (a * b)
  simpa only [one_smul] using h 1

/-- Differentiation satisfies the coefficient rule for the actual left wedge. -/
theorem generalExteriorDerivative_smul (q : Nat) (a : A) (w : Forms R A q) :
    generalExteriorDerivative R A q (a • w) =
    wedgeLeft R A q (D R A a) w + a • generalExteriorDerivative R A q w := by
  induction w using forms_induction R A q with
  | hz => simp
  | ha x y hx hy => simp only [smul_add, map_add, hx, hy]; abel
  | hg b t =>
    rw [smul_smul, generator_cons, generator_cons]
    change exteriorPower.ιMulti A (q + 1)
      (Fin.cons (D R A (a * b)) (fun i => D R A (t i))) = _
    rw [Derivation.leibniz, ← wedgeLeft_ιMulti]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, wedgeLeft_ιMulti]
    exact add_comm _ _

/-- In degree zero, the differential is the universal Kaehler derivation. -/
theorem generalExteriorDerivative_zero (w : Forms R A 0) :
    exteriorPower.oneEquiv A (KaehlerDifferential R A)
      (generalExteriorDerivative R A 0 w) =
    D R A (exteriorPower.zeroEquiv A (KaehlerDifferential R A) w) := by
  obtain ⟨a, rfl⟩ := (exteriorPower.zeroEquiv A (KaehlerDifferential R A)).symm.surjective w
  have h := generalExteriorDerivative_generator R A 0 a Fin.elim0
  have he : generalExteriorDerivative R A 0
      ((exteriorPower.zeroEquiv A (KaehlerDifferential R A)).symm a) =
      (exteriorPower.oneEquiv A (KaehlerDifferential R A)).symm (D R A a) := by
    rw [exteriorPower.zeroEquiv_symm_apply, exteriorPower.oneEquiv_symm_apply]
    convert h using 1
    · congr 3
    · congr 1
      funext i
      fin_cases i
      rfl
  rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

local notation "W" => GradedMonoid.GMul.mul (A := fun n : Nat => Forms R A n)

private theorem wedge_add_left {p q : Nat} (u u' : Forms R A p) (v : Forms R A q) :
    W (u + u') v = W u v + W u' v := Subtype.ext (add_mul _ _ _)

private theorem wedge_add_right {p q : Nat} (u : Forms R A p) (v v' : Forms R A q) :
    W u (v + v') = W u v + W u v' := Subtype.ext (mul_add _ _ _)

private theorem wedge_zero_left {p q : Nat} (v : Forms R A q) :
    W (0 : Forms R A p) v = 0 := Subtype.ext (zero_mul _)

private theorem wedge_zero_right {p q : Nat} (u : Forms R A p) :
    W u (0 : Forms R A q) = 0 := Subtype.ext (mul_zero _)

private theorem cast_val {m n : Nat} (h : m = n) (w : Forms R A m) :
    (Eq.ndrec (motive := fun n => Forms R A n) w h).val = w.val := by
  subst n
  rfl

/-- The graded product concatenates the exact factors and multiplies coefficients. -/
theorem generalFormWedge_generator (p q : Nat) (a b : A) (t : Fin p → A) (s : Fin q → A) :
    W (a • exteriorPower.ιMulti A p (fun i => D R A (t i)))
      (b • exteriorPower.ιMulti A q (fun i => D R A (s i))) =
    (a * b) • exteriorPower.ιMulti A (p + q) (fun i => D R A ((Fin.append t s) i)) := by
  apply Subtype.ext
  change (a • ExteriorAlgebra.ιMulti A p _) * (b • ExteriorAlgebra.ιMulti A q _) = _
  rw [smul_mul_smul_comm, ExteriorAlgebra.ιMulti_mul_ιMulti]
  congr 2
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp only [Fin.append_left, Fin.append_right]

/-- Degree transport identifies the graded product with left exterior multiplication. -/
theorem generalFormWedge_one (q : Nat) (v : KaehlerDifferential R A) (w : Forms R A q) :
    Eq.ndrec (motive := fun n => Forms R A n)
      (W ((exteriorPower.oneEquiv A (KaehlerDifferential R A)).symm v) w)
      (Nat.add_comm 1 q) = wedgeLeft R A q v w := by
  induction w using forms_induction R A q with
  | hz =>
    apply Subtype.ext
    rw [cast_val, map_zero]
    exact mul_zero _
  | ha x y hx hy =>
    apply Subtype.ext
    have hx' := congrArg Subtype.val hx
    have hy' := congrArg Subtype.val hy
    simp only [cast_val] at hx' hy' ⊢
    change _ * (x.val + y.val) = _
    change ((exteriorPower.oneEquiv A (KaehlerDifferential R A)).symm v).val * x.val = _ at hx'
    change ((exteriorPower.oneEquiv A (KaehlerDifferential R A)).symm v).val * y.val = _ at hy'
    rw [mul_add, hx', hy', map_add]
    rfl
  | hg a t =>
    apply Subtype.ext
    rw [cast_val, map_smul, wedgeLeft_ιMulti]
    change ((exteriorPower.oneEquiv A (KaehlerDifferential R A)).symm v).val *
      (a • ExteriorAlgebra.ιMulti A q _) = a • ExteriorAlgebra.ιMulti A (q + 1) _
    rw [exteriorPower.oneEquiv_symm_apply]
    simp only [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, Fin.cons_zero, Matrix.vecTail, Fin.cons_comp_succ,
      mul_smul_comm, mul_one]

/-- The graded product is associative with its natural-number degree transport. -/
theorem generalFormWedge_assoc (p q r : Nat)
    (u : Forms R A p) (v : Forms R A q) (w : Forms R A r) :
    Eq.ndrec (motive := fun n => Forms R A n) (W (W u v) w) (Nat.add_assoc p q r) =
      W u (W v w) := by
  apply Subtype.ext
  rw [cast_val]
  exact mul_assoc _ _ _

/-- A degree-zero scalar acts by left multiplication. -/
theorem generalFormWedge_zero_left (q : Nat) (a : A) (w : Forms R A q) :
    Eq.ndrec (motive := fun n => Forms R A n)
      (W ((exteriorPower.zeroEquiv A (KaehlerDifferential R A)).symm a) w)
      (Nat.zero_add q) = a • w := by
  apply Subtype.ext
  rw [cast_val, exteriorPower.zeroEquiv_symm_apply]
  change (a • ExteriorAlgebra.ιMulti A 0 _) * w.val = a • w.val
  simp only [ExteriorAlgebra.ιMulti_zero_apply, smul_mul_assoc, one_mul]

/-- A degree-zero scalar acts by right multiplication. -/
theorem generalFormWedge_zero_right (p : Nat) (a : A) (w : Forms R A p) :
    Eq.ndrec (motive := fun n => Forms R A n)
      (W w ((exteriorPower.zeroEquiv A (KaehlerDifferential R A)).symm a))
      (Nat.add_zero p) = a • w := by
  apply Subtype.ext
  rw [exteriorPower.zeroEquiv_symm_apply]
  change w.val * (a • ExteriorAlgebra.ιMulti A 0 _) = a • w.val
  simp only [ExteriorAlgebra.ιMulti_zero_apply, mul_smul_comm, mul_one]

private theorem sign_smul (p : Nat) (x : ExteriorAlgebra A (KaehlerDifferential R A)) :
    ((-1 : ℤˣ) ^ p) • x = (-1 : R) ^ p • x := by
  induction p with
  | zero => simp
  | succ p ih => simp only [pow_succ, mul_smul, Units.neg_smul, one_smul, neg_smul, smul_neg, ih]

private theorem leibniz_val (p q : Nat) (u : Forms R A p) (v : Forms R A q) :
    (generalExteriorDerivative R A (p + q) (W u v)).val =
    (generalExteriorDerivative R A p u).val * v.val +
      (-1 : R) ^ p • (u.val * (generalExteriorDerivative R A q v).val) := by
  induction u using forms_induction R A p with
  | hz => simp only [wedge_zero_left, map_zero, Submodule.coe_zero, zero_mul, smul_zero, add_zero]
  | ha x y hx hy =>
    simp only [wedge_add_left, map_add, Submodule.coe_add, add_mul, smul_add, hx, hy]
    abel
  | hg a t =>
    induction v using forms_induction R A q with
    | hz =>
      simp only [wedge_zero_right, map_zero, Submodule.coe_zero, mul_zero, smul_zero, add_zero]
    | ha x y hx hy =>
      simp only [wedge_add_right, map_add, Submodule.coe_add, mul_add, smul_add, hx, hy]
      abel
    | hg b s =>
      rw [generalFormWedge_generator, generator_cons, generator_cons, generator_cons]
      have happ : (fun i => D R A ((Fin.append t s) i)) =
          Fin.append (fun i => D R A (t i)) (fun i => D R A (s i)) := by
        funext i
        refine Fin.addCases ?_ ?_ i <;> intro j <;>
          simp only [Fin.append_left, Fin.append_right]
      change ExteriorAlgebra.ιMulti A (p + q + 1)
          (Fin.cons (D R A (a * b)) (fun i => D R A ((Fin.append t s) i))) =
        ExteriorAlgebra.ιMulti A (p + 1) (Fin.cons (D R A a) (fun i => D R A (t i))) *
          (b • ExteriorAlgebra.ιMulti A q (fun i => D R A (s i))) +
        (-1 : R) ^ p • ((a • ExteriorAlgebra.ιMulti A p (fun i => D R A (t i))) *
          ExteriorAlgebra.ιMulti A (q + 1) (Fin.cons (D R A b) (fun i => D R A (s i))))
      rw [happ]
      simp only [ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero,
        Matrix.vecTail, Fin.cons_comp_succ]
      rw [← ExteriorAlgebra.ιMulti_mul_ιMulti, Derivation.leibniz, map_add, map_smul, map_smul]
      have hswap := ExteriorAlgebra.ι_mul_ιMulti_anticomm A (D R A b)
        (fun i => D R A (t i))
      rw [sign_smul R A] at hswap
      rw [add_mul, smul_mul_assoc, smul_mul_assoc,
        ← mul_assoc (ExteriorAlgebra.ι A (D R A b))
          (ExteriorAlgebra.ιMulti A p (fun i => D R A (t i)))
          (ExteriorAlgebra.ιMulti A q (fun i => D R A (s i))), hswap]
      simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      rw [smul_comm a ((-1 : R) ^ p)]
      exact add_comm _ _

/-- Exterior differentiation satisfies graded Leibniz with the displayed degree transports. -/
theorem generalExteriorDerivative_leibniz (p q : Nat) (u : Forms R A p) (v : Forms R A q) :
    generalExteriorDerivative R A (p + q) (W u v) =
    Eq.ndrec (motive := fun n => Forms R A n)
      (W (generalExteriorDerivative R A p u) v) (Nat.add_right_comm p 1 q) +
    (-1 : R) ^ p • Eq.ndrec (motive := fun n => Forms R A n)
      (W u (generalExteriorDerivative R A q v)) (Nat.add_assoc p q 1).symm := by
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, cast_val]
  exact leibniz_val R A p q u v

section Naturality
universe u v
variable (R' : Type u) (A' B' : Type v) [CommRing R'] [CommRing A'] [CommRing B']
  [Algebra R' A'] [Algebra R' B']

/-- Differentiation commutes with every algebra homomorphism. -/
theorem generalExteriorDerivative_natural (phi : A' →ₐ[R'] B') (q : Nat) (w : Forms R' A' q) :
    formMapOfHom R' A' B' phi (q + 1) (generalExteriorDerivative R' A' q w) =
    generalExteriorDerivative R' B' q (formMapOfHom R' A' B' phi q w) := by
  have h : (formMapOfHom R' A' B' phi (q + 1)).comp (generalExteriorDerivative R' A' q) =
      (generalExteriorDerivative R' B' q).comp (formMapOfHom R' A' B' phi q) := by
    apply forms_linearMap_ext_general R' A' q
    intro a t
    simp only [LinearMap.comp_apply, generalExteriorDerivative_generator,
      formMapOfHom_smul, formMapOfHom_exact_wedge]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h w

variable [Algebra A' B'] [IsScalarTower R' A' B']

/-- The naturality equation applies to any localization submonoid. -/
theorem generalExteriorDerivative_localization (T : Submonoid A') [IsLocalization T B']
    (q : Nat) (w : Forms R' A' q) :
    formMapAlgebraLinear R' A' B' (q + 1) (generalExteriorDerivative R' A' q w) =
    generalExteriorDerivative R' B' q (formMapAlgebraLinear R' A' B' q w) := by
  have h : (formMap R' A' B' (q + 1)).comp (generalExteriorDerivative R' A' q) =
      (generalExteriorDerivative R' B' q).comp (formMap R' A' B' q) := by
    apply forms_linearMap_ext_general R' A' q
    intro a t
    simp only [LinearMap.comp_apply, generalExteriorDerivative_generator,
      formMap_smul, formMap_ιMulti, KaehlerDifferential.map_D]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h w

end Naturality

section BaseChange
variable (S B : Type*) [CommRing S] [CommRing B]
  [Algebra R S] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]

/-- Relative base-ring change commutes with exterior differentiation. -/
theorem generalExteriorDerivative_baseChange (q : Nat) (w : Forms R A q) :
    relativeFormMap R S A B (q + 1) (generalExteriorDerivative R A q w) =
    generalExteriorDerivative S B q (relativeFormMap R S A B q w) :=
  relativeFormMap_derivative_natural R A S B q
    (generalExteriorDerivative R A q) (generalExteriorDerivative S B q)
    (generalExteriorDerivative_generator R A q) (generalExteriorDerivative_generator S B q) w
end BaseChange

section Computational
variable {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]

/-- On polynomial localizations, the intrinsic and computational differentials agree. -/
theorem generalExteriorDerivative_eq_exteriorDerivative (q : Nat) :
    generalExteriorDerivative R A q = exteriorDerivative R A f q := by
  apply forms_linearMap_ext_general R A q
  intro a t
  rw [generator_cons, exteriorDerivative_smul_exact_wedge]
end Computational

end Projective.DifferentialForms
