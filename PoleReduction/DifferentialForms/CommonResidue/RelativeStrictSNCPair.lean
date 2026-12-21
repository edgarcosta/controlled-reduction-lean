import PoleReduction.DifferentialForms.CommonResidue.IntrinsicChartData
import PoleReduction.DifferentialForms.CommonResidue.SNCAdaptedAtlas
import PoleReduction.DifferentialForms.FiniteOrderedCech.Basic
import PoleReduction.DifferentialForms.SheafCartierData
import PoleReduction.DifferentialForms.SheafInterfaces
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Strict SNC pair data and conversion of adapted affine charts to smooth boundary charts. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

local infixr:35 " AND " => And
local infixr:30 " OR " => Or

namespace Projective.CommonResidue.GeometricSNC

abbrev closedInclusion {X : Scheme} (I : X.IdealSheafData) : Quiver.Hom I.subscheme X :=
  ((Scheme.IdealSheafData.subschemeFunctor X).obj (Opposite.op I)).hom

def openInclusion {X : Scheme} (U : X.Opens) : Quiver.Hom U.toScheme X :=
  CategoryTheory.over U.toScheme X

abbrev CartierIdeal (X : Scheme) (I : X.IdealSheafData) : Prop :=
  AlgebraicGeometry.IsEffectiveCartierIdeal X I

structure RelativeStrictSNCPair (R : Type) [CommRing R] (n : Nat) where
  X : Scheme
  toBase : Quiver.Hom X (Spec (CommRingCat.of R))
  proper : IsProper toBase
  dimension : SmoothOfRelativeDimension n toBase
  J : Type
  [finiteJ : Finite J]
  boundary : J -> X.IdealSheafData
  transverse : X.IdealSheafData
  boundaryCartier : forall j, CartierIdeal X (boundary j)
  transverseCartier : CartierIdeal X transverse
  boundaryStrata : forall s : Finset J,
    (s.card <= n AND SmoothOfRelativeDimension (n - s.card)
      (CategoryStruct.comp (closedInclusion (s.sup boundary)) toBase)) OR
    IsEmpty ((s.sup boundary).subscheme)
  transverseStrata : forall s : Finset J,
    (s.card + 1 <= n AND SmoothOfRelativeDimension (n - (s.card + 1))
      (CategoryStruct.comp (closedInclusion (Max.max (s.sup boundary) transverse)) toBase)) OR
    IsEmpty ((Max.max (s.sup boundary) transverse).subscheme)

attribute [instance] RelativeStrictSNCPair.finiteJ RelativeStrictSNCPair.proper
  RelativeStrictSNCPair.dimension

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

abbrev beta := Projective.GeometricCohomology.baseScalarMap G.toBase

abbrev Sec (F : G.X.Modules) (U : G.X.Opens) :=
  Projective.GeometricCohomology.SecR G.toBase F U

instance RelativeStrictSNCPair.isSeparated : G.X.IsSeparated where
  isSeparated_terminal_from := by
    have h : IsSeparated (CategoryStruct.comp G.toBase (terminal.from (Spec (CommRingCat.of R)))) :=
      inferInstance
    simpa only [terminal.comp_from] using h

structure FiniteAffineCover where
  card : Nat
  member : Fin card -> G.X.affineOpens
  covers : forall x : G.X, exists i, Membership.mem (member i).val x

structure FiniteAdaptedAtlas extends FiniteAffineCover G where
  adapted : forall i, Good (beta G) G.boundary G.transverse (member i)

variable (A : FiniteAffineCover G)

def inter (s : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)) :
    G.X.affineOpens := by
  letI : Nonempty s.val := s.property.to_subtype
  exact Subtype.mk (iInf (fun i : s.val => (A.member i.val).val))
    (IsAffineOpen.iInf (fun i : s.val => (A.member i.val).property))

theorem inter_val (s : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)) :
    (inter G A s).val = iInf (fun i : s.val => (A.member i.val).val) := rfl

abbrev AdaptedChartOn (U : G.X.affineOpens) :=
  AdaptedData (baseOn (beta G) U) (fun j => (G.boundary j).ideal U)
    (G.transverse.ideal U)

def localChart (U : G.X.affineOpens) (C : AdaptedChartOn G U) : SmoothLogChart R := by
  let rho := baseOn (beta G) U
  letI : Algebra R (AffineSections G.X U) := rho.toAlgebra
  letI : Algebra (MvPolynomial (Fin C.r) R) (AffineSections G.X U) :=
    (evalTwoHom rho C.y).toAlgebra
  letI : IsScalarTower R (MvPolynomial (Fin C.r) R) (AffineSections G.X U) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext a
      change rho a = evalTwoHom rho C.y (MvPolynomial.C a)
      simp [evalTwoHom])
  refine { P := AffineSections G.X U
           I := Fin C.r
           y := C.y
           t := C.t
           hy := ?_
           ambientSmooth := C.ambientSmooth
           transverseSmooth := ?_
           transverseRegular := C.transverseRegular }
  next => intro i; simp [evalTwoHom, RingHom.algebraMap_toAlgebra]
  next => exact C.transverseSmooth

end Projective.CommonResidue.GeometricSNC
