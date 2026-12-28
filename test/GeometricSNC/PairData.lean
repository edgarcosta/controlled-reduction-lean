import PoleReduction.DifferentialForms.CommonResidue.RelativeStrictSNCPair

/-! Pair hypotheses, empty intersections, and the evaluation algebras of adapted charts. -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Projective.CommonResidue Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

example : Finite G.J := inferInstance
example : G.X.IsSeparated := inferInstance

example (I : G.X.IdealSheafData) :
    CartierIdeal G.X I = AlgebraicGeometry.IsEffectiveCartierIdeal G.X I := rfl

example : beta G = Projective.GeometricCohomology.baseScalarMap G.toBase := rfl

example (F : G.X.Modules) (U : G.X.Opens) :
    Sec G F U = Projective.GeometricCohomology.SecR G.toBase F U := rfl

example (A : FiniteAffineCover G)
    (s : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)) :
    (inter G A s).val = iInf (fun i : s.val => (A.member i.val).val) :=
  inter_val G A s

example (A : FiniteAffineCover G)
    (s : Projective.FiniteOrderedCech.NonemptySet (Fin A.card))
    (i j : s.val) (h : Disjoint (A.member i.val).val (A.member j.val).val) :
    (inter G A s).val = Bot.bot := by
  rw [inter_val]
  apply le_antisymm _ bot_le
  apply (le_inf (iInf_le _ i) (iInf_le _ j)).trans
  exact h.le_bot

example (U : G.X.affineOpens) :
    AdaptedChartOn G U = AdaptedData (baseOn (beta G) U)
      (fun j => (G.boundary j).ideal U) (G.transverse.ideal U) := rfl

variable (U : G.X.affineOpens) (C : AdaptedChartOn G U)

example : (localChart G U C).P = AffineSections G.X U := rfl
example : (localChart G U C).I = Fin C.r := rfl
example : (localChart G U C).y = C.y := rfl
example : (localChart G U C).t = C.t := rfl

example (a : R) : algebraMap R (localChart G U C).P a = baseOn (beta G) U a := rfl

example (f : MvPolynomial (localChart G U C).I R) :
    algebraMap (MvPolynomial (localChart G U C).I R) (localChart G U C).P f =
      evalTwoHom (baseOn (beta G) U) C.y f := rfl

example (i : Fin C.r) :
    algebraMap (MvPolynomial (localChart G U C).I R) (localChart G U C).P (MvPolynomial.X i) =
      C.y i := (localChart G U C).hy i

example : IsScalarTower R (MvPolynomial (localChart G U C).I R) (localChart G U C).P :=
  inferInstance

example : IsScalarTower R (MvPolynomial (localChart G U C).I R)
    (HasQuotient.Quotient (localChart G U C).P
      (Ideal.span ({(localChart G U C).t} : Set (localChart G U C).P))) :=
  inferInstance

example (f : MvPolynomial (localChart G U C).I R) :
    algebraMap (MvPolynomial (localChart G U C).I R)
      (HasQuotient.Quotient (localChart G U C).P
        (Ideal.span ({(localChart G U C).t} : Set (localChart G U C).P))) f =
      algebraMap (localChart G U C).P
        (HasQuotient.Quotient (localChart G U C).P
          (Ideal.span ({(localChart G U C).t} : Set (localChart G U C).P)))
        (evalTwoHom (baseOn (beta G) U) C.y f) := rfl

example : Algebra.Smooth (MvPolynomial (localChart G U C).I R) (localChart G U C).P :=
  (localChart G U C).ambientSmooth

example : Algebra.Smooth (MvPolynomial (localChart G U C).I R)
    (HasQuotient.Quotient (localChart G U C).P
      (Ideal.span ({(localChart G U C).t} : Set (localChart G U C).P))) :=
  (localChart G U C).transverseSmooth

example : Function.Injective (fun a : (localChart G U C).P => (localChart G U C).t * a) :=
  C.transverseRegular

variable (D : SmoothLogChart R) (q : Nat)

example : LocalM D q = LogForms R D.P D.y q := rfl
example : LocalE D q = LogForms R (Localization.Away D.t)
    (fun i => algebraMap D.P (Localization.Away D.t) (D.y i)) q := rfl
example : LocalL D q = L R D.P (Localization.Away D.t) D.y D.t q := rfl
example : LocalN D q = LogForms R (HasQuotient.Quotient D.P (Ideal.span ({D.t} : Set D.P)))
    (fun i => algebraMap D.P
      (HasQuotient.Quotient D.P (Ideal.span ({D.t} : Set D.P))) (D.y i)) q := rfl

example : Module R (LocalM D q) := inferInstance
example : Module R (LocalE D q) := inferInstance
example : Module R (LocalL D q) := inferInstance
example : Module R (LocalN D q) := inferInstance

example (h : D.t = 1) :
    Subsingleton (HasQuotient.Quotient D.P (Ideal.span ({D.t} : Set D.P))) := by
  apply (Ideal.Quotient.subsingleton_iff).mpr
  simp [h]
