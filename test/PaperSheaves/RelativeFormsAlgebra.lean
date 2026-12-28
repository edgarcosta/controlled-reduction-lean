import PoleReduction.DifferentialForms.GeneralExteriorDerivative
import Lean.Util.CollectAxioms

open Projective.DifferentialForms KaehlerDifferential

universe u v
section
variable (R : Type u) (A B : Type v) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

noncomputable example (q : Nat) : Forms R A q →ₗ[R] Forms R A (q + 1) :=
  generalExteriorDerivative R A q

example (q : Nat) (a : A) (t : Fin q → A) :
    generalExteriorDerivative R A q
      (a • exteriorPower.ιMulti A q (fun i => D R A (t i))) =
    exteriorPower.ιMulti A (q + 1) (fun i => D R A ((Fin.cons a t : Fin (q + 1) → A) i)) :=
  generalExteriorDerivative_generator R A q a t

example (q : Nat) (w : Forms R A q) :
    generalExteriorDerivative R A (q + 1) (generalExteriorDerivative R A q w) = 0 :=
  generalExteriorDerivative_sq R A q w

example (phi : A →ₐ[R] B) (q : Nat) (w : Forms R A q) :
    formMapOfHom R A B phi (q + 1) (generalExteriorDerivative R A q w) =
    generalExteriorDerivative R B q (formMapOfHom R A B phi q w) :=
  generalExteriorDerivative_natural R A B phi q w

example (w : Forms R A 0) :
    exteriorPower.oneEquiv A (KaehlerDifferential R A)
      (generalExteriorDerivative R A 0 w) =
    D R A (exteriorPower.zeroEquiv A (KaehlerDifferential R A) w) :=
  generalExteriorDerivative_zero R A w

example (p q : Nat) (x : Forms R A p) (y : Forms R A q) :
    generalExteriorDerivative R A (p + q)
      (GradedMonoid.GMul.mul (A := fun n : Nat => Forms R A n) x y) =
    Eq.ndrec (motive := fun n => Forms R A n)
      (GradedMonoid.GMul.mul (A := fun n : Nat => Forms R A n)
        (generalExteriorDerivative R A p x) y) (Nat.add_right_comm p 1 q) +
    (-1 : R) ^ p • Eq.ndrec (motive := fun n => Forms R A n)
      (GradedMonoid.GMul.mul (A := fun n : Nat => Forms R A n)
        x (generalExteriorDerivative R A q y)) (Nat.add_assoc p q 1).symm :=
  generalExteriorDerivative_leibniz R A p q x y

example (q : Nat) (a : A) (w : Forms R A q) :
    generalExteriorDerivative R A q (a • w) =
    wedgeLeft R A q (D R A a) w + a • generalExteriorDerivative R A q w :=
  generalExteriorDerivative_smul R A q a w

example (q : Nat) (v : KaehlerDifferential R A) (w : Forms R A q) :
    Eq.ndrec (motive := fun n => Forms R A n)
      (GradedMonoid.GMul.mul (A := fun n : Nat => Forms R A n)
        ((exteriorPower.oneEquiv A (KaehlerDifferential R A)).symm v) w)
      (Nat.add_comm 1 q) = wedgeLeft R A q v w :=
  generalFormWedge_one R A q v w

example [CharP R 2] [CharP A 2] (q : Nat) (w : Forms R A q) :
    generalExteriorDerivative R A (q + 1) (generalExteriorDerivative R A q w) = 0 :=
  generalExteriorDerivative_sq R A q w
end

section Localization
variable (R : Type u) (A B : Type v) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

example (T : Submonoid A) [IsLocalization T B] (q : Nat) (w : Forms R A q) :
    formMapAlgebraLinear R A B (q + 1) (generalExteriorDerivative R A q w) =
    generalExteriorDerivative R B q (formMapAlgebraLinear R A B q w) :=
  generalExteriorDerivative_localization R A B T q w

example (T : Submonoid A) [IsLocalization T B] (q : Nat) :
    IsLocalizedModule T (formMapAlgebraLinear R A B q) :=
  formMap_isLocalizedModule R A B T q
end Localization

section BaseChange
variable (R S A B : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]

example (q : Nat) (w : Forms R A q) :
    relativeFormMap R S A B (q + 1) (generalExteriorDerivative R A q w) =
    generalExteriorDerivative S B q (relativeFormMap R S A B q w) :=
  generalExteriorDerivative_baseChange R A S B q w
end BaseChange

section Computational
variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]

example (q : Nat) : generalExteriorDerivative R A q = exteriorDerivative R A f q :=
  generalExteriorDerivative_eq_exteriorDerivative R A f q
end Computational

section Quotients
variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

example (I : Ideal A) (q : Nat) (w : Forms R (A ⧸ I) q) :
    generalExteriorDerivative R (A ⧸ I) (q + 1)
      (generalExteriorDerivative R (A ⧸ I) q w) = 0 :=
  generalExteriorDerivative_sq R (A ⧸ I) q w

example [CharP R 2] [CharP A 2] (p q : Nat) (x : Forms R A p) (y : Forms R A q) :
    generalExteriorDerivative R A (p + q)
      (GradedMonoid.GMul.mul (A := fun n : Nat => Forms R A n) x y) =
    Eq.ndrec (motive := fun n => Forms R A n)
      (GradedMonoid.GMul.mul (A := fun n : Nat => Forms R A n)
        (generalExteriorDerivative R A p x) y) (Nat.add_right_comm p 1 q) +
    (-1 : R) ^ p • Eq.ndrec (motive := fun n => Forms R A n)
      (GradedMonoid.GMul.mul (A := fun n : Nat => Forms R A n)
        x (generalExteriorDerivative R A q y)) (Nat.add_assoc p q 1).symm :=
  generalExteriorDerivative_leibniz R A p q x y
end Quotients

section Product
variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
local notation "W" => GradedMonoid.GMul.mul (A := fun n : Nat => Forms R A n)

example (p q : Nat) (a b : A) (t : Fin p → A) (s : Fin q → A) :
    W (a • exteriorPower.ιMulti A p (fun i => D R A (t i)))
      (b • exteriorPower.ιMulti A q (fun i => D R A (s i))) =
    (a * b) • exteriorPower.ιMulti A (p + q) (fun i => D R A ((Fin.append t s) i)) :=
  generalFormWedge_generator R A p q a b t s

example (p q r : Nat) (u : Forms R A p) (v : Forms R A q) (w : Forms R A r) :
    Eq.ndrec (motive := fun n => Forms R A n) (W (W u v) w) (Nat.add_assoc p q r) =
    W u (W v w) := generalFormWedge_assoc R A p q r u v w

example (q : Nat) (w : Forms R A q) :
    Eq.ndrec (motive := fun n => Forms R A n)
      (W ((exteriorPower.zeroEquiv A (KaehlerDifferential R A)).symm 1) w)
      (Nat.zero_add q) = w := by
  simpa only [one_smul] using generalFormWedge_zero_left R A q 1 w

example (q : Nat) (w : Forms R A q) :
    Eq.ndrec (motive := fun n => Forms R A n)
      (W w ((exteriorPower.zeroEquiv A (KaehlerDifferential R A)).symm 1))
      (Nat.add_zero q) = w := by
  simpa only [one_smul] using generalFormWedge_zero_right R A q 1 w

example (q : Nat) (a : A) (t : Fin q → A) :
    generalExteriorDerivative R A (q + 1)
      (generalExteriorDerivative R A q
        (a • exteriorPower.ιMulti A q (fun i => D R A (t i)))) = 0 :=
  generalExteriorDerivative_sq_generator R A q a t
end Product

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? ``generalExteriorDerivative
    | throwError "the ordinary differential is missing"
  let names := env.constants.toList.filterMap fun (n, _) =>
    if env.getModuleIdxFor? n == some idx then some n else none
  if names.isEmpty then throwError "the differential module inventory is empty"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in names do
    for ax in (← collectAxioms n) do
      unless allowed.contains ax do
        throwError "{n} depends on unexpected axiom {ax}"
    logInfo m!"checked {n}"
  logInfo m!"{names.length} differential module constants checked"
