import PoleReduction.DifferentialForms.KaehlerPoleReduction
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Logarithmic differentials from generators and relations

Adjoining one symbol for each boundary equation and imposing
`dy = y dlog y` gives the logarithmic cotangent module. Its universal
property constructs restriction and identifies equal boundary equations.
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
  apply linearMap_ext_d
  · intro a; exact lift_d _ _ _ a
  · intro i; exact lift_dlog _ _ _ i

end LogCotangent

/-- Logarithmic forms are exterior powers of the intrinsic cotangent module. -/
abbrev LogForms (q : ℕ) := ⋀[A]^q (LogCotangent R A y)

/-- An equivalence of modules induces an equivalence of their exterior powers. -/
def exteriorEquiv {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) (q : ℕ) :
    (⋀[A]^q M) ≃ₗ[A] (⋀[A]^q N) :=
  LinearEquiv.ofLinearMap (exteriorPower.map q e.toLinearMap)
    (exteriorPower.map q e.symm.toLinearMap)
    (by simp [← exteriorPower.map_comp])
    (by simp [← exteriorPower.map_comp])

end Projective.CommonResidue
