import PoleReduction.Projective.CoefficientDeRham

/-!
# Functoriality of the actual divisor de Rham differential

The coefficient differential is characterized by its weighted exact-wedge
rule. Consequently every algebra map between actual smooth divisor quotient
algebras commutes with it, without choosing compatible normal splittings.
-/

noncomputable section

namespace Projective.CoefficientDeRham

open DifferentialForms KaehlerDifferential

universe u v
variable (R : Type u) (P Q : Type v) [CommRing R] [CommRing P] [CommRing Q]
  [Algebra R P] [Algebra R Q]
  {σ τ : Type*} [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ R) Q] [IsScalarTower R (MvPolynomial τ R) Q]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ R) [IsLocalization.Away g Q]
  (t : P) (s : Q)
  [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  [Algebra.FormallySmooth R (Q ⧸ Ideal.span {s})]
  (ht : Function.Injective (t * ·)) (hs : Function.Injective (s * ·))

/-- Every actual divisor algebra map commutes with the intrinsic exterior differential. -/
theorem formMapOfHom_differential
    (h : (P ⧸ Ideal.span {t}) →ₐ[R] Q ⧸ Ideal.span {s}) (q : Nat)
    (w : Forms R (P ⧸ Ideal.span {t}) q) :
    formMapOfHom R (P ⧸ Ideal.span {t}) (Q ⧸ Ideal.span {s}) h (q + 1)
        (differential R P f t ht q w) =
      differential R Q g s hs q
        (formMapOfHom R (P ⧸ Ideal.span {t}) (Q ⧸ Ideal.span {s}) h q w) := by
  have heq :
      (formMapOfHom R (P ⧸ Ideal.span {t}) (Q ⧸ Ideal.span {s}) h (q + 1)).comp
          (differential R P f t ht q) =
        (differential R Q g s hs q).comp
          (formMapOfHom R (P ⧸ Ideal.span {t}) (Q ⧸ Ideal.span {s}) h q) := by
    apply forms_linearMap_ext_general R (P ⧸ Ideal.span {t}) q
    intro a z
    simp only [LinearMap.comp_apply, formMapOfHom_smul, formMapOfHom_exact_wedge,
      differential_weighted_exact_wedge]
    have he :
        Fin.cons (D R (P ⧸ Ideal.span {t}) a)
            (fun i => D R (P ⧸ Ideal.span {t}) (z i)) =
          (fun i => D R (P ⧸ Ideal.span {t})
            ((Fin.cons a z : Fin (q + 1) → P ⧸ Ideal.span {t}) i)) := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    rw [he, formMapOfHom_exact_wedge]
    congr 1
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  exact LinearMap.congr_fun heq w

end Projective.CoefficientDeRham
