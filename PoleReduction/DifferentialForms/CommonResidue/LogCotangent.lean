import PoleReduction.DifferentialForms.KaehlerPoleReduction
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Logarithmic differentials from generators and relations

Adjoining one symbol for each boundary equation and imposing
`dy = y dlog y` gives the logarithmic cotangent module. Its universal
property constructs restriction and changes of boundary equations.
-/

noncomputable section

open KaehlerDifferential

namespace Projective.CommonResidue

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable {I : Type*} (y : I → A)

/-- The relations identifying an ordinary boundary differential with its logarithmic symbol. -/
def logRelations : Submodule A (Ω[A⁄R] × (I →₀ A)) :=
  Submodule.span A (Set.range fun i => (D R A (y i), -Finsupp.single i (y i)))

/-- The intrinsic module of logarithmic differentials. -/
abbrev LogCotangent := (Ω[A⁄R] × (I →₀ A)) ⧸ logRelations R A y

namespace LogCotangent

/-- Ordinary differentials regarded as logarithmic differentials. -/
def ofKaehler : Ω[A⁄R] →ₗ[A] LogCotangent R A y :=
  (logRelations R A y).mkQ.comp (LinearMap.inl A _ _)

/-- The logarithmic symbol of a boundary equation. -/
def dlog (i : I) : LogCotangent R A y :=
  (logRelations R A y).mkQ (0, Finsupp.single i 1)

/-- The universal derivation followed by the logarithmic quotient. -/
def d : Derivation R A (LogCotangent R A y) :=
  (ofKaehler R A y).compDer (D R A)

@[simp] theorem d_apply (a : A) : d R A y a = ofKaehler R A y (D R A a) := rfl

theorem relation (i : I) : y i • dlog R A y i = d R A y (y i) := by
  classical
  have h : (logRelations R A y).mkQ (D R A (y i), -Finsupp.single i (y i)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨i, rfl⟩)
  have he : (D R A (y i), -Finsupp.single i (y i)) =
      (D R A (y i), 0) - y i • (0, Finsupp.single i 1) := by
    simp [Prod.smul_mk, Finsupp.smul_single]
  rw [he, map_sub, map_smul, sub_eq_zero] at h
  exact h.symm

variable {R A y}
variable {M : Type*} [AddCommGroup M] [Module A M]

/-- A linear map out of the presentation, specified on its two summands. -/
def liftLinear (f : Ω[A⁄R] →ₗ[A] M) (n : I → M)
    (h : ∀ i, y i • n i = f (D R A (y i))) : LogCotangent R A y →ₗ[A] M :=
  (logRelations R A y).liftQ (f.coprod (Finsupp.linearCombination A n)) (by
    rw [logRelations, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp [LinearMap.mem_ker, h])

@[simp] theorem liftLinear_ofKaehler (f : Ω[A⁄R] →ₗ[A] M) (n : I → M)
    (h : ∀ i, y i • n i = f (D R A (y i))) (w : Ω[A⁄R]) :
    liftLinear f n h (ofKaehler R A y w) = f w := by
  simp [liftLinear, ofKaehler]

@[simp] theorem liftLinear_dlog (f : Ω[A⁄R] →ₗ[A] M) (n : I → M)
    (h : ∀ i, y i • n i = f (D R A (y i))) (i : I) :
    liftLinear f n h (dlog R A y i) = n i := by
  simp [liftLinear, dlog]

@[ext] theorem linearMap_ext (f g : LogCotangent R A y →ₗ[A] M)
    (hw : ∀ w, f (ofKaehler R A y w) = g (ofKaehler R A y w))
    (hi : ∀ i, f (dlog R A y i) = g (dlog R A y i)) : f = g := by
  apply (LinearMap.cancel_right (logRelations R A y).mkQ_surjective).mp
  apply LinearMap.prod_ext
  · ext w
    exact hw w
  · apply Finsupp.lhom_ext
    intro i a
    change f ((logRelations R A y).mkQ (0, Finsupp.single i a)) =
      g ((logRelations R A y).mkQ (0, Finsupp.single i a))
    have hs : ((0 : Ω[A⁄R]), Finsupp.single i a) = a • (0, Finsupp.single i (1 : A)) := by
      simp [Prod.smul_mk, Finsupp.smul_single]
    rw [hs, map_smul, map_smul, map_smul]
    exact congrArg (fun z => a • z) (hi i)

variable [Module R M] [IsScalarTower R A M]

/-- A derivation and compatible logarithmic values determine a linear map. -/
def lift (δ : Derivation R A M) (n : I → M) (h : ∀ i, y i • n i = δ (y i)) :
    LogCotangent R A y →ₗ[A] M :=
  liftLinear δ.liftKaehlerDifferential n (by simpa using h)

@[simp] theorem lift_d (δ : Derivation R A M) (n : I → M)
    (h : ∀ i, y i • n i = δ (y i)) (a : A) : lift δ n h (d R A y a) = δ a := by
  simp [lift]

@[simp] theorem lift_dlog (δ : Derivation R A M) (n : I → M)
    (h : ∀ i, y i • n i = δ (y i)) (i : I) : lift δ n h (dlog R A y i) = n i := by
  simp [lift]

theorem lift_unique (δ : Derivation R A M) (n : I → M)
    (h : ∀ i, y i • n i = δ (y i)) (f : LogCotangent R A y →ₗ[A] M)
    (hd : ∀ a, f (d R A y a) = δ a) (hn : ∀ i, f (dlog R A y i) = n i) :
    f = lift δ n h := by
  apply linearMap_ext
  · have he : f.comp (ofKaehler R A y) = δ.liftKaehlerDifferential := by
      apply Derivation.liftKaehlerDifferential_unique
      ext a
      simpa using hd a
    intro w
    simpa [lift] using LinearMap.congr_fun he w
  · intro i
    simp [hn]

/-- Linear maps are determined by ordinary derivatives and logarithmic symbols. -/
theorem linearMap_ext_d (f g : LogCotangent R A y →ₗ[A] M)
    (hd : ∀ a, f (d R A y a) = g (d R A y a))
    (hn : ∀ i, f (dlog R A y i) = g (dlog R A y i)) : f = g := by
  apply linearMap_ext _ _ _ hn
  have h : f.comp (ofKaehler R A y) = g.comp (ofKaehler R A y) := by
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    exact hd a
  exact LinearMap.congr_fun h

variable (R A y)

/-- Equal boundary equations give the same presentation. -/
def boundaryEquiv {y' : I → A} (h : y = y') :
    LogCotangent R A y ≃ₗ[A] LogCotangent R A y' :=
  h ▸ LinearEquiv.refl A _

@[simp] theorem boundaryEquiv_d {y' : I → A} (h : y = y') (a : A) :
    boundaryEquiv R A y h (d R A y a) = d R A y' a := by
  subst y'
  rfl

@[simp] theorem boundaryEquiv_dlog {y' : I → A} (h : y = y') (i : I) :
    boundaryEquiv R A y h (dlog R A y i) = dlog R A y' i := by
  subst y'
  rfl

variable (B : Type*) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- Restriction along an algebra map, with the target viewed as an `A`-module. -/
def restrictionLinear : LogCotangent R A y →ₗ[A]
    LogCotangent R B (fun i => algebraMap A B (y i)) :=
  lift (((d R B (fun i => algebraMap A B (y i))).restrictScalars R).compAlgebraMap A)
    (dlog R B (fun i => algebraMap A B (y i))) (by
      intro i
      simpa [algebraMap_smul] using relation R B (fun i => algebraMap A B (y i)) i)

@[simp] theorem restrictionLinear_d (a : A) :
    restrictionLinear R A y B (d R A y a) =
      d R B (fun i => algebraMap A B (y i)) (algebraMap A B a) := by
  simp [restrictionLinear, lift]

@[simp] theorem restrictionLinear_dlog (i : I) :
    restrictionLinear R A y B (dlog R A y i) =
      dlog R B (fun i => algebraMap A B (y i)) i := by
  simp [restrictionLinear]

@[simp] theorem restrictionLinear_self : restrictionLinear R A y A = LinearMap.id := by
  exact (lift_unique (d R A y) (dlog R A y) (relation R A y) LinearMap.id
    (fun _ => rfl) (fun _ => rfl)).symm

variable (C : Type*) [CommRing C] [Algebra R C] [Algebra A C] [Algebra B C]
  [IsScalarTower R B C] [IsScalarTower A B C] [IsScalarTower R A C]

theorem restrictionLinear_comp :
    ((boundaryEquiv R C (fun i => algebraMap B C (algebraMap A B (y i)))
      (funext fun i =>
        (IsScalarTower.algebraMap_apply A B C (y i)).symm)).toLinearMap.restrictScalars A).comp
      (((restrictionLinear R B (fun i => algebraMap A B (y i)) C).restrictScalars A).comp
        (restrictionLinear R A y B)) = restrictionLinear R A y C := by
  apply linearMap_ext_d
  · intro a
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearEquiv.coe_coe, restrictionLinear_d, boundaryEquiv_d]
    rw [← IsScalarTower.algebraMap_apply A B C a]
  · intro i
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearEquiv.coe_coe, restrictionLinear_dlog, boundaryEquiv_dlog]

section UnitChange

variable {y' : I → A} (u : I → Aˣ) (hy : ∀ i, y' i = (u i : A) * y i)

/-- Changing a boundary equation by a unit adds its logarithmic derivative. -/
def unitChangeMap : LogCotangent R A y' →ₗ[A] LogCotangent R A y :=
  lift (d R A y) (fun i => dlog R A y i + (↑(u i)⁻¹ : A) • d R A y (u i)) (by
    intro i
    rw [hy i, Derivation.leibniz, smul_add, mul_smul, relation, smul_smul]
    have hu : (u i : A) * y i * (↑(u i)⁻¹ : A) = y i := by
      calc
        _ = ((u i : A) * ↑(u i)⁻¹) * y i := by ring
        _ = y i := by simp
    rw [hu])

@[simp] theorem unitChangeMap_d (a : A) :
    unitChangeMap R A y u hy (d R A y' a) = d R A y a := by
  exact lift_d _ _ _ _

@[simp] theorem unitChangeMap_dlog (i : I) :
    unitChangeMap R A y u hy (dlog R A y' i) =
      dlog R A y i + (↑(u i)⁻¹ : A) • d R A y (u i) := by
  exact lift_dlog _ _ _ _

include hy in
private theorem inverse_boundary (i : I) : y i = (↑(u i)⁻¹ : A) * y' i := by
  rw [hy i, ← mul_assoc, Units.inv_mul, one_mul]

private theorem inverse_derivative (i : I) :
    (↑(u i)⁻¹ : A) • d R A y (u i) +
      (u i : A) • d R A y (↑(u i)⁻¹ : A) = 0 := by
  have h := (d R A y).leibniz (u i : A) (↑(u i)⁻¹ : A)
  simpa only [Units.mul_inv, Derivation.map_one_eq_zero, add_comm] using h.symm

/-- Unit multiples of boundary equations have equivalent logarithmic cotangent modules. -/
def unitChangeEquiv : LogCotangent R A y' ≃ₗ[A] LogCotangent R A y := by
  let f := unitChangeMap R A y u hy
  let g := unitChangeMap R A y' (fun i => (u i)⁻¹) (inverse_boundary A y u hy)
  have hgf : g.comp f = LinearMap.id := by
    apply linearMap_ext_d
    · intro a
      change g (f (d R A y' a)) = d R A y' a
      simp only [f, g, unitChangeMap_d]
    · intro i
      change g (f (dlog R A y' i)) = dlog R A y' i
      simp only [f, g, unitChangeMap_dlog, map_add, map_smul, unitChangeMap_d,
        inv_inv]
      have h := inverse_derivative R A y' u i
      simpa only [add_assoc, add_comm, add_left_comm, add_zero, zero_add] using
        congrArg (fun z => dlog R A y' i + z) h
  have hfg : f.comp g = LinearMap.id := by
    apply linearMap_ext_d
    · intro a
      change f (g (d R A y a)) = d R A y a
      simp only [f, g, unitChangeMap_d]
    · intro i
      change f (g (dlog R A y i)) = dlog R A y i
      simp only [f, g, unitChangeMap_dlog, map_add, map_smul, unitChangeMap_d,
        inv_inv]
      have h := inverse_derivative R A y u i
      simpa only [add_assoc, add_comm, add_left_comm, add_zero, zero_add] using
        congrArg (fun z => dlog R A y i + z) h
  exact LinearEquiv.ofLinearMap f g hfg hgf

@[simp] theorem unitChangeEquiv_d (a : A) :
    unitChangeEquiv R A y u hy (d R A y' a) = d R A y a :=
  unitChangeMap_d R A y u hy a

@[simp] theorem unitChangeEquiv_dlog (i : I) :
    unitChangeEquiv R A y u hy (dlog R A y' i) =
      dlog R A y i + (↑(u i)⁻¹ : A) • d R A y (u i) :=
  unitChangeMap_dlog R A y u hy i

end UnitChange

/-- With no boundary equations the presentation is the ordinary cotangent module. -/
def emptyEquiv [IsEmpty I] : LogCotangent R A y ≃ₗ[A] Ω[A⁄R] := by
  let f : LogCotangent R A y →ₗ[A] Ω[A⁄R] :=
    liftLinear LinearMap.id (fun i => isEmptyElim i) (fun i => isEmptyElim i)
  refine LinearEquiv.ofLinearMap f (ofKaehler R A y) ?_ ?_
  · ext w
    simp [f]
  · apply linearMap_ext
    · intro w
      simp [f]
    · intro i
      exact isEmptyElim i

@[simp] theorem emptyEquiv_ofKaehler [IsEmpty I] (w : Ω[A⁄R]) :
    emptyEquiv R A y (ofKaehler R A y w) = w := by
  simp [emptyEquiv]

@[simp] theorem emptyEquiv_d [IsEmpty I] (a : A) :
    emptyEquiv R A y (d R A y a) = D R A a := by
  simp

end LogCotangent

/-- Logarithmic forms are exterior powers of the intrinsic cotangent module. -/
abbrev LogForms (q : ℕ) := ⋀[A]^q (LogCotangent R A y)

/-- An equivalence of modules induces an equivalence of their exterior powers. -/
def exteriorEquiv {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) (q : ℕ) :
    (⋀[A]^q M) ≃ₗ[A] (⋀[A]^q N) :=
  LinearEquiv.ofLinearMap (exteriorPower.map q e.toLinearMap)
    (exteriorPower.map q e.symm.toLinearMap)
    (by
      rw [← exteriorPower.map_comp]
      convert exteriorPower.map_id (R := A) (M := N) (n := q) using 1
      ext w
      simp)
    (by
      rw [← exteriorPower.map_comp]
      convert exteriorPower.map_id (R := A) (M := M) (n := q) using 1
      ext w
      simp)

/-- Exterior powers recover ordinary forms when the boundary is empty. -/
def logFormsEmptyEquiv [IsEmpty I] (q : ℕ) :
    LogForms R A y q ≃ₗ[A] DifferentialForms.Forms R A q :=
  exteriorEquiv A (LogCotangent.emptyEquiv R A y) q

end Projective.CommonResidue
