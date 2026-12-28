import PoleReduction.DifferentialForms.CommonResidue.RelativeStrictSNCPair

/-! Function actions and the quotient description of actual affine divisor sections. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication by a function on U on module sections, with R acting through `baseOn`. -/
def functionSMul (F : G.X.Modules) (U : G.X.affineOpens)
    (a : AffineSections G.X U) (x : Sec G F U.val) : Sec G F U.val :=
  show F.val.obj (op U.val) from SMul.smul a (show F.val.obj (op U.val) from x)

/-- The chart ring modulo the principal ideal of its transverse equation. -/
abbrev LocalDivRing (C : SmoothLogChart R) :=
  HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P))

/-- Sections of the transverse closed subscheme over the inverse image of U. -/
abbrev AffineDivisorSections (U : G.X.affineOpens) :=
  G.transverse.subscheme.presheaf.obj
    (op ((TopologicalSpace.Opens.map (closedInclusion G.transverse).base).obj U.val))

/-- The R-algebra on divisor sections induced by the subscheme's morphism to the base. -/
instance affineDivisorSectionsAlgebra (U : G.X.affineOpens) :
    Algebra R (AffineDivisorSections G U) :=
  (((G.transverse.subscheme.presheaf.map (homOfLE le_top).op).hom).comp
    (Projective.GeometricCohomology.baseScalarMap
      (CategoryStruct.comp (closedInclusion G.transverse) G.toBase))).toAlgebra

/-- Pullback of functions on U along the transverse closed inclusion. -/
def restrictFunctionToD (U : G.X.affineOpens) :
    RingHom (AffineSections G.X U) (AffineDivisorSections G U) :=
  ((closedInclusion G.transverse).app U.val).hom

variable (U : G.X.affineOpens) (C : AdaptedChartOn G U)

private theorem inclusion_quotient {X : Scheme} (I : X.IdealSheafData) (V : X.affineOpens) :
    (closedInclusion I).app V.val =
      CategoryStruct.comp (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal V)))
        (I.subschemeObjIso V).inv := by
  -- Project source must remain ASCII. Build the library lemma's iota-containing name
  -- from an escaped string, then apply it as an ordinary kernel-checked proof.
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    goal.apply (<- Lean.Meta.mkConstWithFreshMVarLevels
      (Lean.Name.str `AlgebraicGeometry.Scheme.IdealSheafData "subscheme\u03b9_app"))

private def divisorSectionEquiv :
    RingEquiv (LocalDivRing (localChart G U C)) (AffineDivisorSections G U) :=
  (Ideal.quotEquivOfEq C.transverseIdeal.symm).trans
    (G.transverse.subschemeObjIso U).commRingCatIsoToRingEquiv.symm

private theorem divisorSectionEquiv_mk (a : AffineSections G.X U) :
    divisorSectionEquiv G U C (Ideal.Quotient.mk _ a) = restrictFunctionToD G U a := by
  change (G.transverse.subschemeObjIso U).inv (Ideal.Quotient.mk _ a) = _
  exact (congrArg (fun f => f a) (inclusion_quotient G.transverse U)).symm

/-- The R-algebra map from the chart quotient to actual divisor sections, induced by restriction. -/
def divisorRingMap :
    AlgHom R (LocalDivRing (localChart G U C)) (AffineDivisorSections G U) where
  __ := (divisorSectionEquiv G U C).toRingHom
  commutes' r := by
    change divisorSectionEquiv G U C (Ideal.Quotient.mk _ (baseOn (beta G) U r)) = _
    rw [divisorSectionEquiv_mk]
    exact congrArg (fun f : Quiver.Hom (GlobalSections G.X) (AffineDivisorSections G U) =>
      f (beta G r)) ((closedInclusion G.transverse).naturality
        (homOfLE (show U.val <= Top.top from le_top)).op)

theorem divisorRingMap_mk (a : AffineSections G.X U) :
    divisorRingMap G U C (Ideal.Quotient.mk _ a) = restrictFunctionToD G U a :=
  divisorSectionEquiv_mk G U C a

theorem divisorRingMap_bijective : Function.Bijective (divisorRingMap G U C) :=
  (divisorSectionEquiv G U C).bijective

end Projective.CommonResidue.GeometricSNC
