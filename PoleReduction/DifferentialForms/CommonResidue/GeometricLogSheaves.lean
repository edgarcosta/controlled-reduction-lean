import PoleReduction.DifferentialForms.CommonResidue.StrictSNCCoordinates
import PoleReduction.DifferentialForms.CommonResidue.SNCFiniteAtlas
import PoleReduction.DifferentialForms.SheafLogBoundary

/-! The actual pair ideals give the shared Cartier inputs for the residue sequence.
On the transverse divisor, smooth boundary coordinates preserve regular multiplication. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

def pairTwistData : EffectiveCartierData G.X :=
  Subtype.mk G.transverse G.transverseCartier

def pairLogBoundary : LabelledCartierBoundary G.X where
  J := G.J
  component j := Subtype.mk (G.boundary j) (G.boundaryCartier j)

def pairAugmentedBoundary : LabelledCartierBoundary G.X :=
  adjoinBoundary (pairLogBoundary G) (pairTwistData G)

private instance {X : Scheme} (U : X.Opens) : IsOpenImmersion (openInclusion U) := by
  rw [openInclusion, Scheme.Opens.over_def]
  infer_instance

private theorem ideal_comap_top {X Y : Scheme} [IsAffine X] [IsAffine Y]
    (I : Y.IdealSheafData) (f : Quiver.Hom X Y) :
    (I.comap f).ideal (Subtype.mk Top.top (isAffineOpen_top X)) =
      (I.ideal (Subtype.mk Top.top (isAffineOpen_top Y))).map f.appTop.hom := by
  apply le_antisymm
  next =>
    have h : I.comap f <= Scheme.IdealSheafData.ofIdealTop
        ((I.ideal (Subtype.mk Top.top (isAffineOpen_top Y))).map f.appTop.hom) := by
      rw [<- Scheme.IdealSheafData.le_map_iff_comap_le]
      apply Scheme.IdealSheafData.le_of_isAffine
      rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
      convert! (Ideal.le_comap_map (I := I.ideal (Subtype.mk Top.top (isAffineOpen_top Y)))
        (f := f.appTop.hom)) using 1
      simp
      rfl
    simpa using h (Subtype.mk Top.top (isAffineOpen_top X))
  next =>
    rw [Ideal.map_le_iff_le_comap]
    have h := I.le_map_comap f
    have hh := h (Subtype.mk Top.top (isAffineOpen_top Y))
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom] at hh
    exact hh

private theorem ideal_comap_open_top {X : Scheme} (I : X.IdealSheafData)
    (U : X.affineOpens) :
    (I.comap (openInclusion U.1)).ideal
        (show U.1.toScheme.affineOpens from Subtype.mk Top.top (isAffineOpen_top U.1.toScheme)) =
      (I.ideal U).map U.1.topIso.inv.hom := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have hIso : (openInclusion U.1).appIso (Top.top : U.1.toScheme.Opens) = Iso.refl _ :=
    X.ofRestrict_appIso _ _
  rw [hIso]
  simp only [Iso.refl_inv]
  have himage : (openInclusion U.1).opensFunctor.obj Top.top = U.1 :=
    U.1.isOpenEmbedding_obj_top
  convert! (I.map_ideal
    (U := Subtype.mk ((openInclusion U.1).opensFunctor.obj Top.top)
      ((isAffineOpen_top U.1.toScheme).image_of_isOpenImmersion
        (openInclusion U.1)))
    (V := U) (show (Subtype.mk _ _ : X.affineOpens) <= U from himage.le)).symm using 1

private theorem ideal_comap_affine {X Y : Scheme} (I : Y.IdealSheafData)
    (f : Quiver.Hom X Y) (U : Y.affineOpens) (V : X.affineOpens)
    (e : V.1 <= (TopologicalSpace.Opens.map f.base).obj U.1) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U V e).hom := by
  have h := ideal_comap_top (I.comap (openInclusion U.1)) (f.resLE U V e)
  have he : CategoryStruct.comp (f.resLE U V e) (openInclusion U.1) =
      CategoryStruct.comp (openInclusion V.1) f := by simp [openInclusion]
  rw [<- Scheme.IdealSheafData.comap_comp, he,
    Scheme.IdealSheafData.comap_comp, ideal_comap_open_top, ideal_comap_open_top] at h
  have hh := congrArg (Ideal.map V.1.topIso.hom.hom) h
  simp only [Ideal.map_map, <- CommRingCat.hom_comp, Scheme.Hom.appTop,
    Scheme.Hom.resLE_app_top, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, CommRingCat.hom_id, Ideal.map_id] at hh
  exact hh

private theorem adapted_boundary_regular_on_quotient
    (U : G.X.affineOpens) (C : AdaptedChartOn G U) (k : Fin C.r) :
    Function.Injective (fun a : HasQuotient.Quotient (AffineSections G.X U)
      (Ideal.span {C.t}) => Ideal.Quotient.mk (Ideal.span {C.t}) (C.y k) * a) := by
  let phi := (Ideal.Quotient.mk (Ideal.span {C.t})).comp
    (evalTwoHom (baseOn (beta G) U) C.y)
  let := phi.toAlgebra
  have : Algebra.Smooth (MvPolynomial (Fin C.r) R)
      (HasQuotient.Quotient (AffineSections G.X U) (Ideal.span {C.t})) :=
    C.transverseSmooth
  have hx : IsSMulRegular (MvPolynomial (Fin C.r) R)
      (MvPolynomial.X k : MvPolynomial (Fin C.r) R) :=
    (MvPolynomial.isRegular_X (R := R) (n := k)).left.isSMulRegular
  have h := IsSMulRegular.of_flat
    (S := HasQuotient.Quotient (AffineSections G.X U) (Ideal.span {C.t})) hx
  simpa only [IsSMulRegular, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
    phi, RingHom.comp_apply, evalTwoHom, MvPolynomial.map_X, MvPolynomial.eval_X,
    RingHom.id_apply] using h

theorem divisor_boundaryCartier (j : G.J) :
    CartierIdeal G.transverse.subscheme
      ((G.boundary j).comap (closedInclusion G.transverse)) := by
  classical
  intro x
  let i := closedInclusion G.transverse
  choose U hx hC using sncAt_exists_good_affine (beta G) G.boundary G.transverse
    (i x) (relativeStrictSNC_SNCAt G (i x))
  let C := Classical.choice hC
  have : IsClosedImmersion (closedInclusion G.transverse) := by
    dsimp [closedInclusion, Scheme.IdealSheafData.subschemeFunctor]
    infer_instance
  have : IsAffineHom (closedInclusion G.transverse) := inferInstance
  let V : G.transverse.subscheme.affineOpens :=
    Subtype.mk ((TopologicalSpace.Opens.map i.base).obj U.val) (U.property.preimage i)
  let phi := (i.app U.val).hom
  have hideal : ((G.boundary j).comap i).ideal V = ((G.boundary j).ideal U).map phi :=
    by simpa only [V, Scheme.Hom.appLE_eq_app] using
      ideal_comap_affine (G.boundary j) i U V le_rfl
  by_cases hj : Membership.mem (Set.range C.labels) j
  next =>
    choose k hk using hj
    subst j
    refine Exists.intro V (And.intro hx (Exists.intro (phi (C.y k)) (And.intro ?_ ?_)))
    next =>
      rw [hideal, C.boundaryIdeal, Ideal.map_span, Set.image_singleton]
    next =>
      have hkerI : i.ker = G.transverse := by
        simp [i, closedInclusion, Scheme.IdealSheafData.subschemeFunctor]
      have hker : RingHom.ker phi = G.transverse.ideal U := by
        change RingHom.ker (i.app U.val).hom = _
        rw [<- Scheme.Hom.ker_apply, hkerI]
      let e := phi.quotientKerEquivOfSurjective (i.app_surjective U.val U.property)
      have hreg : Function.Injective
          (fun a : HasQuotient.Quotient (AffineSections G.X U) (RingHom.ker phi) =>
            Ideal.Quotient.mk (RingHom.ker phi) (C.y k) * a) := by
        generalize hy : C.y k = y
        rw [hker, C.transverseIdeal]
        rw [<- hy]
        exact adapted_boundary_regular_on_quotient G U C k
      intro a b hab
      apply e.symm.injective
      apply hreg
      simpa only [e, map_mul, RingHom.quotientKerEquivOfSurjective_symm_apply] using
        congrArg e.symm hab
  next =>
    refine Exists.intro V (And.intro hx (Exists.intro 1 (And.intro ?_ ?_)))
    next => rw [hideal, C.omittedIdeal j hj, Ideal.map_top, Ideal.span_singleton_one]
    next => intro a b h; simpa only [one_mul] using h

def pairDivisorBoundary : LabelledCartierBoundary G.transverse.subscheme :=
  restrictBoundary (pairLogBoundary G) (closedInclusion G.transverse)
    (divisor_boundaryCartier G)

end Projective.CommonResidue.GeometricSNC
