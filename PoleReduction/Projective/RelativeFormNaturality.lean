import PoleReduction.DifferentialForms.RelativeDerivativeBaseChange

/-! # Naturality of coefficient extension on relative differential forms -/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open KaehlerDifferential

namespace Projective.DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

universe u
variable (R S A B A' B' : Type u)
  [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]
  [Algebra R A'] [Algebra R B'] [Algebra S B'] [Algebra A' B']
  [IsScalarTower R A' B'] [IsScalarTower R S B'] [SMulCommClass S A' B']

/-- A commuting square of coefficient and function maps gives the corresponding
commuting square on actual relative exterior powers. -/
theorem relativeFormMap_naturality
    (f : A →ₐ[R] A') (g : B →ₐ[S] B')
    (h : ∀ a, g (algebraMap A B a) = algebraMap A' B' (f a))
    (q : ℕ) (w : Forms R A q) :
    formMapOfHom S B B' g q (relativeFormMap R S A B q w) =
      relativeFormMap R S A' B' q (formMapOfHom R A A' f q w) := by
  have he : (formMapOfHom S B B' g q).toAddMonoidHom.comp
      (relativeFormMap R S A B q).toAddMonoidHom =
      (relativeFormMap R S A' B' q).toAddMonoidHom.comp
        (formMapOfHom R A A' f q).toAddMonoidHom := by
    apply forms_addMonoidHom_ext R A q
    intro a t
    change formMapOfHom S B B' g q
        (relativeFormMap R S A B q
          (a • exteriorPower.ιMulti A q (fun j => D R A (t j)))) =
      relativeFormMap R S A' B' q
        (formMapOfHom R A A' f q
          (a • exteriorPower.ιMulti A q (fun j => D R A (t j))))
    rw [relativeFormMap_smul, relativeFormMap_exact_wedge,
      formMapOfHom_smul, formMapOfHom_exact_wedge,
      formMapOfHom_smul, formMapOfHom_exact_wedge,
      relativeFormMap_smul, relativeFormMap_exact_wedge]
    simp only [h]
  exact DFunLike.congr_fun he w

end Projective.DifferentialForms
