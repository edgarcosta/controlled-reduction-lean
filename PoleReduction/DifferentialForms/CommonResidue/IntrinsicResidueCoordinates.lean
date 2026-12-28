import PoleReduction.DifferentialForms.CommonResidue.IntrinsicPrincipalParts

/-! Finite Laurent coordinates identify logarithmic membership and its integral residue. -/

noncomputable section
set_option autoImplicit false
open scoped Pointwise TensorProduct BigOperators

namespace Projective.CommonResidue.Intrinsic
variable (R P : Type*) [CommRing R] [CommRing P] [Algebra R P]
  {I : Type*} (y : I → P) [Algebra (MvPolynomial I R) P]
  [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  (t : P) [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))
local notation "C" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "yC" => fun i => algebraMap P C (y i)
local notation "G" => fun q => (LogForms R C yC q : Type _)

variable (A : Type*) [CommRing A] [Algebra R A] [Algebra P A]
  [IsScalarTower R P A] [IsLocalization.Away t A]
def coord (q s : ℕ) : PP R P A y t (q + 1) s ≃ₗ[R]
    (Fin s → G (q + 1)) × (Fin s → G q) :=
  ((logNumeratorEquiv R P A y hyS t ht (q + 1) s).symm.restrictScalars R).trans
    ((logNumeratorCoordinates R P y hyS t ht q s).trans
      ((NormalPolarPrincipalPartCoordinates.reverseArray R (G (q + 1)) s).prodCongr
        (NormalPolarPrincipalPartCoordinates.reverseArray R (G q) s)))

def coordZero (s : ℕ) : PP R P A y t 0 s ≃ₗ[R] (Fin s → G 0) :=
  ((logNumeratorEquiv R P A y hyS t ht 0 s).symm.restrictScalars R).trans
    ((logZeroNumeratorCoordinates R P y hyS t ht s).trans
      (NormalPolarPrincipalPartCoordinates.reverseArray R (G 0) s))

@[simp] theorem coord_numerator (q s : ℕ) (w : LogForms R P y (q + 1)) :
    coord R P y hyS t ht A q s (numerator R P A y t (q + 1) s w) =
      ((fun i => (logNumeratorCoordinates R P y hyS t ht q s (Submodule.Quotient.mk w)).1 i.rev),
        (fun i => (logNumeratorCoordinates R P y hyS t ht q s
          (Submodule.Quotient.mk w)).2 i.rev)) := by
  exact congrArg
    ((logNumeratorCoordinates R P y hyS t ht q s).trans
      ((NormalPolarPrincipalPartCoordinates.reverseArray R (G (q + 1)) s).prodCongr
        (NormalPolarPrincipalPartCoordinates.reverseArray R (G q) s)))
    ((logNumeratorEquiv R P A y hyS t ht (q + 1) s).symm_apply_apply
      (Submodule.Quotient.mk w))

@[simp] theorem coordZero_numerator (s : ℕ) (w : LogForms R P y 0) :
    coordZero R P y hyS t ht A s (numerator R P A y t 0 s w) =
      fun i => logZeroNumeratorCoordinates R P y hyS t ht s (Submodule.Quotient.mk w) i.rev := by
  exact congrArg
    ((logZeroNumeratorCoordinates R P y hyS t ht s).trans
      (NormalPolarPrincipalPartCoordinates.reverseArray R (G 0) s))
    ((logNumeratorEquiv R P A y hyS t ht 0 s).symm_apply_apply
      (Submodule.Quotient.mk w))

theorem coord_inc (q s : ℕ) (x : PP R P A y t (q + 1) s) :
    coord R P y hyS t ht A q (s + 1) (inc R P A y t x) =
      @PolarCoefficientComplex.includePositive R _ G (fun _j => inferInstance)
        (fun j => Module.compHom (G j) (algebraMap R C)) s q
        (coord R P y hyS t ht A q s x) := by
  classical
  let w : LogForms R P y (q + 1) := Classical.choose x.property
  have hx : numerator R P A y t (q + 1) s w = x :=
    Subtype.ext (Classical.choose_spec x.property)
  let J := @PolarCoefficientComplex.includePositive R _ G (fun _j => inferInstance)
    (fun j => Module.compHom (G j) (algebraMap R C)) s q
  let F := fun z : PP R P A y t (q + 1) s =>
    coord R P y hyS t ht A q (s + 1) (inc R P A y t z)
  let H := fun z : PP R P A y t (q + 1) s => J (coord R P y hyS t ht A q s z)
  let rh := (NormalPolarPrincipalPartCoordinates.reverseArray R (G (q + 1)) (s + 1)).prodCongr
    (NormalPolarPrincipalPartCoordinates.reverseArray R (G q) (s + 1))
  let rl := (NormalPolarPrincipalPartCoordinates.reverseArray R (G (q + 1)) s).prodCongr
    (NormalPolarPrincipalPartCoordinates.reverseArray R (G q) s)
  let low := logNumeratorCoordinates R P y hyS t ht q s (Submodule.Quotient.mk w)
  have hrev : rh (Fin.cons 0 low.1, Fin.cons 0 low.2) = J (rl low) := Prod.ext
    (NormalPolarPrincipalPartCoordinates.reverseArray_cons_zero R (G (q + 1)) s
      (logNumeratorCoordinates R P y hyS t ht q s (Submodule.Quotient.mk w)).1)
    (NormalPolarPrincipalPartCoordinates.reverseArray_cons_zero R (G q) s
      (logNumeratorCoordinates R P y hyS t ht q s (Submodule.Quotient.mk w)).2)
  have hn : F (numerator R P A y t (q + 1) s w) = H (numerator R P A y t (q + 1) s w) :=
    (congrArg (coord R P y hyS t ht A q (s + 1))
      (inc_numerator R P A y t (q + 1) s w)).trans
      ((coord_numerator R P y hyS t ht A q (s + 1) (t • w)).trans
        ((congrArg rh (logNumeratorCoordinates_succ R P y hyS t ht q s w)).trans
          (hrev.trans (congrArg J (coord_numerator R P y hyS t ht A q s w)).symm)))
  exact (congrArg F hx).symm.trans (hn.trans (congrArg H hx))

theorem coordZero_inc (s : ℕ) (x : PP R P A y t 0 s) :
    coordZero R P y hyS t ht A (s + 1) (inc R P A y t x) =
      PolarCoefficientComplex.extend R (G 0) s (coordZero R P y hyS t ht A s x) := by
  classical
  let w : LogForms R P y 0 := Classical.choose x.property
  have hx : numerator R P A y t 0 s w = x :=
    Subtype.ext (Classical.choose_spec x.property)
  let J := PolarCoefficientComplex.extend R (G 0) s
  let F := fun z : PP R P A y t 0 s =>
    coordZero R P y hyS t ht A (s + 1) (inc R P A y t z)
  let H := fun z : PP R P A y t 0 s => J (coordZero R P y hyS t ht A s z)
  let rh := NormalPolarPrincipalPartCoordinates.reverseArray R (G 0) (s + 1)
  have hrev := NormalPolarPrincipalPartCoordinates.reverseArray_cons_zero R (G 0) s
    (logZeroNumeratorCoordinates R P y hyS t ht s (Submodule.Quotient.mk w))
  have hn : F (numerator R P A y t 0 s w) = H (numerator R P A y t 0 s w) :=
    (congrArg (coordZero R P y hyS t ht A (s + 1))
      (inc_numerator R P A y t 0 s w)).trans
      ((coordZero_numerator R P y hyS t ht A (s + 1) (t • w)).trans
        ((congrArg rh (logZeroNumeratorCoordinates_succ R P y hyS t ht s w)).trans
          (hrev.trans (congrArg J (coordZero_numerator R P y hyS t ht A s w)).symm)))
  exact (congrArg F hx).symm.trans (hn.trans (congrArg H hx))

end Projective.CommonResidue.Intrinsic

namespace Projective.CommonResidue.Intrinsic
variable (R P A : Type*) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P) (t : P) [IsLocalization.Away t A]
  [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective fun p : P => t * p)
local notation "C" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "yC" => fun i => algebraMap P C (y i)
local notation "G" => fun q => (LogForms R C yC q : Type _)
local notation "coordinates" => coord R P y hyS t ht A

set_option maxRecDepth 2048 in
-- The logarithmic stage comparison exceeds the default recursion depth.
set_option maxHeartbeats 800000 in
-- The logarithmic stage comparison exceeds the default heartbeat budget.
theorem coord_logStage (q m : ℕ) (w : LogForms R P y q) :
    coordinates q (m + 1) (logStage R P A y t q m w) =
      FinitePolarLogReduction.residueSection R G m q (logFormMap R P y C q w) := by
  induction m with
  | zero =>
    change coordinates q 1 (numerator R P A y t (q + 1) 1
      (logWedgeLeft R P y q (LogCotangent.d R P y t) w)) = _
    rw [coord_numerator, logNumeratorCoordinates_wedge_one]
    apply Prod.ext
    · rfl
    · funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
  | succ m hm =>
    refine (coord_inc R P y hyS t ht A q (m + 1)
      (logStage R P A y t q m w)).trans ?_
    refine (congrArg (PolarCoefficientComplex.includePositive R G (m + 1) q) hm).trans ?_
    change (PolarCoefficientComplex.extend R (G (q + 1)) (m + 1) 0,
      Fin.snoc (Fin.cons (α := fun _ => G q) (logFormMap R P y C q w)
        (fun _ : Fin m => (0 : G q))) 0) =
        (0, Fin.cons (α := fun _ => G q) (logFormMap R P y C q w)
          (fun _ : Fin (m + 1) => (0 : G q)))
    rw [map_zero, ← Fin.cons_snoc_eq_snoc_cons]
    congr 2
    funext i
    cases i using Fin.lastCases <;> simp

set_option maxHeartbeats 800000 in
-- The logarithmic coordinate comparison exceeds the default heartbeat budget.
theorem log_membership (q m : ℕ) (x : PP R P A y t (q + 1) (m + 1)) :
    x.val ∈ LinearMap.range (logGenerator R P A y t q) ↔
      coordinates q (m + 1) x =
        FinitePolarLogReduction.logarithmicPart R G m q (coordinates q (m + 1) x) := by
  constructor
  · rintro ⟨w, hw⟩
    have hx : x = logStage R P A y t q m w :=
      Subtype.ext (hw.symm.trans (logStage_val R P A y t q m w).symm)
    rw [hx, coord_logStage, FinitePolarLogReduction.logarithmicPart_apply,
      FinitePolarLogReduction.residue_residueSection]
  · intro hx
    obtain ⟨w, hw⟩ := logDivisorRestriction_surjective R P y t q
      (PolarCoefficientComplex.residue R G m q (coordinates q (m + 1) x))
    have he : logStage R P A y t q m w = x := by
      apply (coordinates q (m + 1)).injective
      exact (coord_logStage R P A y t hyS ht q m w).trans
        ((congrArg (FinitePolarLogReduction.residueSection R G m q) hw).trans hx.symm)
    exact ⟨w, (logStage_val R P A y t q m w).symm.trans (congrArg Subtype.val he)⟩

def logarithmicResidue (q : ℕ) : LinearMap.range (logGenerator R P A y t q) →ₗ[R] G q :=
  (PolarCoefficientComplex.residue R G 0 q).comp
    ((coordinates q 1).toLinearMap.comp ((logToPoleOne R P A y t q).restrictScalars R))

@[simp] theorem logarithmicResidue_generator (q : ℕ) (w : LogForms R P y q) :
    logarithmicResidue R P A y t hyS ht q (logGeneratorInRange R P A y t q w) =
      logFormMap R P y C q w := by
  change PolarCoefficientComplex.residue R G 0 q
    (coordinates q 1 (logStage R P A y t q 0 w)) = _
  rw [coord_logStage, FinitePolarLogReduction.residue_residueSection]

set_option maxHeartbeats 800000 in
-- The logarithmic coordinate comparison exceeds the default heartbeat budget.
theorem logarithmicResidue_injective (q : ℕ) :
    Function.Injective (logarithmicResidue R P A y t hyS ht q) := by
  intro x z hxz
  obtain ⟨w, hw⟩ := x.property
  obtain ⟨v, hv⟩ := z.property
  have hx : logGeneratorInRange R P A y t q w = x := Subtype.ext hw
  have hz : logGeneratorInRange R P A y t q v = z := Subtype.ext hv
  rw [← hx, ← hz, logarithmicResidue_generator, logarithmicResidue_generator] at hxz
  have he : logStage R P A y t q 0 w = logStage R P A y t q 0 v := by
    apply (coordinates q 1).injective
    rw [coord_logStage, coord_logStage, hxz]
  apply Subtype.ext
  exact hw.symm.trans ((congrArg Subtype.val he).trans hv)

theorem logarithmicResidue_surjective (q : ℕ) :
    Function.Surjective (logarithmicResidue R P A y t hyS ht q) := by
  intro b
  obtain ⟨w, hw⟩ := logDivisorRestriction_surjective R P y t q b
  exact ⟨logGeneratorInRange R P A y t q w, (logarithmicResidue_generator
    R P A y t hyS ht q w).trans hw⟩

def residueEquiv (q : ℕ) : LinearMap.range (logGenerator R P A y t q) ≃ₗ[R] G q :=
  LinearEquiv.ofBijective (logarithmicResidue R P A y t hyS ht q)
    ⟨logarithmicResidue_injective R P A y t hyS ht q,
      logarithmicResidue_surjective R P A y t hyS ht q⟩

theorem residue_generator (q : ℕ) (w : LogForms R P y q) :
    residueEquiv R P A y t hyS ht q (logGeneratorInRange R P A y t q w) =
      logFormMap R P y C q w :=
  logarithmicResidue_generator R P A y t hyS ht q w

end Projective.CommonResidue.Intrinsic
