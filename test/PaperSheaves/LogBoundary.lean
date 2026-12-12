import PoleReduction.DifferentialForms.SheafLogBoundary

/-! Public checks for labelled Cartier boundaries and their actual comap ideals. -/

open CategoryTheory AlgebraicGeometry

universe u v

theorem PaperSheaves.LogBoundary.empty_labels
    (X : Scheme.{u}) : IsEmpty (emptyBoundary.{u, v} X).J :=
  show IsEmpty PEmpty from inferInstance

theorem PaperSheaves.LogBoundary.finite_labels
    {X : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X) : Finite B.J :=
  inferInstance

theorem PaperSheaves.LogBoundary.adjoin_labels
    {X : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (D : EffectiveCartierData X) : (adjoinBoundary B D).J = Option B.J := rfl

theorem PaperSheaves.LogBoundary.adjoin_new_component
    {X : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (D : EffectiveCartierData X) : (adjoinBoundary B D).component none = D := rfl

theorem PaperSheaves.LogBoundary.adjoin_old_component
    {X : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (D : EffectiveCartierData X) (j : B.J) :
    (adjoinBoundary B D).component (some j) = B.component j := rfl

theorem PaperSheaves.LogBoundary.restriction_labels
    {X Y : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (i : Quiver.Hom Y X)
    (h : forall j, IsEffectiveCartierIdeal Y ((B.component j).val.comap i)) :
    (restrictBoundary B i h).J = B.J := rfl

theorem PaperSheaves.LogBoundary.restriction_ideal
    {X Y : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (i : Quiver.Hom Y X)
    (h : forall j, IsEffectiveCartierIdeal Y ((B.component j).val.comap i)) (j : B.J) :
    ((restrictBoundary B i h).component j).val = (B.component j).val.comap i := rfl

theorem PaperSheaves.LogBoundary.flat_ideal
    {X Y : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (i : Quiver.Hom Y X) [Flat i] (j : B.J) :
    ((flatPullbackBoundary B i).component j).val = (B.component j).val.comap i := rfl

theorem PaperSheaves.LogBoundary.flat_restriction
    {X Y : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (i : Quiver.Hom Y X) [Flat i] :
    flatPullbackBoundary B i = restrictBoundary B i
      (fun j => (effectiveCartierData_flatPullback (B.component j) i).property) := rfl

theorem PaperSheaves.LogBoundary.restriction_identity
    {X : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (h : forall j, IsEffectiveCartierIdeal X
      ((B.component j).val.comap (CategoryStruct.id X))) :
    restrictBoundary B (CategoryStruct.id X) h = B := restrictBoundary_id B h

theorem PaperSheaves.LogBoundary.restriction_composition
    {X Y Z : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (i : Quiver.Hom Y X) (k : Quiver.Hom Z Y)
    (h : forall j, IsEffectiveCartierIdeal Y ((B.component j).val.comap i))
    (hk : forall j, IsEffectiveCartierIdeal Z
      (((restrictBoundary B i h).component j).val.comap k))
    (hki : forall j, IsEffectiveCartierIdeal Z
      ((B.component j).val.comap (CategoryStruct.comp k i))) :
    restrictBoundary B (CategoryStruct.comp k i) hki =
      restrictBoundary (restrictBoundary B i h) k hk := restrictBoundary_comp B i k h hk hki

theorem PaperSheaves.LogBoundary.flat_identity
    {X : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X) :
    flatPullbackBoundary B (CategoryStruct.id X) = B := flatPullbackBoundary_id B

theorem PaperSheaves.LogBoundary.flat_composition
    {X Y Z : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (i : Quiver.Hom Y X) (k : Quiver.Hom Z Y) [Flat i] [Flat k] :
    flatPullbackBoundary B (CategoryStruct.comp k i) =
      flatPullbackBoundary (flatPullbackBoundary B i) k := flatPullbackBoundary_comp B i k

theorem PaperSheaves.LogBoundary.restriction_empty
    {X Y : Scheme.{u}} (i : Quiver.Hom Y X)
    (h : forall j : (emptyBoundary.{u, v} X).J,
      IsEffectiveCartierIdeal Y (((emptyBoundary X).component j).val.comap i)) :
    restrictBoundary (emptyBoundary X) i h = emptyBoundary Y := restrictBoundary_empty i h

theorem PaperSheaves.LogBoundary.flat_empty
    {X Y : Scheme.{u}} (i : Quiver.Hom Y X) [Flat i] :
    flatPullbackBoundary (emptyBoundary.{u, v} X) i = emptyBoundary Y :=
  flatPullbackBoundary_empty i

theorem PaperSheaves.LogBoundary.restriction_adjoin
    {X Y : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (D : EffectiveCartierData X) (i : Quiver.Hom Y X)
    (h : forall j, IsEffectiveCartierIdeal Y ((B.component j).val.comap i))
    (hD : IsEffectiveCartierIdeal Y (D.val.comap i)) :
    restrictBoundary (adjoinBoundary B D) i
      (fun j => Option.rec hD (fun j => h j) j) =
      adjoinBoundary (restrictBoundary B i h) (Subtype.mk (D.val.comap i) hD) :=
  restrictBoundary_adjoin B D i (fun j => Option.rec hD (fun j => h j) j)

theorem PaperSheaves.LogBoundary.flat_adjoin
    {X Y : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (D : EffectiveCartierData X) (i : Quiver.Hom Y X) [Flat i] :
    flatPullbackBoundary (adjoinBoundary B D) i =
      adjoinBoundary (flatPullbackBoundary B i) (effectiveCartierData_flatPullback D i) :=
  flatPullbackBoundary_adjoin B D i

theorem PaperSheaves.LogBoundary.open_labels
    {X Y : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (i : Quiver.Hom Y X) [IsOpenImmersion i] :
    (flatPullbackBoundary B i).J = B.J := rfl

theorem PaperSheaves.LogBoundary.flat_base_change
    {R S : CommRingCat.{u}} (phi : Quiver.Hom R S) (hphi : phi.hom.Flat)
    {X : Scheme.{u}} (pX : Quiver.Hom X (Spec R))
    (B : LabelledCartierBoundary.{u, v} X) (j : B.J) :
    Exists fun C : LabelledCartierBoundary.{u, v}
      (CategoryTheory.Limits.pullback pX (Spec.map phi)) =>
      Exists fun k : C.J => (C.component k).val =
        (B.component j).val.comap (CategoryTheory.Limits.pullback.fst pX (Spec.map phi)) := by
  let : Flat (Spec.map phi) := Flat.SpecMap_iff.mpr hphi
  exact Exists.intro (flatPullbackBoundary B _) (Exists.intro j rfl)

theorem PaperSheaves.LogBoundary.divisor_restriction
    {X : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (D : EffectiveCartierData X) (iD : Quiver.Hom D.val.subscheme X)
    (h : forall j, IsEffectiveCartierIdeal D.val.subscheme
      ((B.component j).val.comap iD)) :
    (restrictBoundary B iD h).J = B.J := rfl

theorem PaperSheaves.LogBoundary.unit_ideal
    {X Y : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (i : Quiver.Hom Y X)
    (h : forall j, IsEffectiveCartierIdeal Y
      (((adjoinBoundary B (zeroCartierData X)).component j).val.comap i)) :
    (((restrictBoundary (adjoinBoundary B (zeroCartierData X)) i h).component none).val) =
      Top.top := by
  exact Scheme.IdealSheafData.comap_top i

theorem PaperSheaves.LogBoundary.flat_adjoin_ideals
    {X Y : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (D : EffectiveCartierData X) (i : Quiver.Hom Y X) [Flat i] (j : B.J) :
    And (((flatPullbackBoundary (adjoinBoundary B D) i).component none).val = D.val.comap i)
      (((flatPullbackBoundary (adjoinBoundary B D) i).component (some j)).val =
        (B.component j).val.comap i) := And.intro rfl rfl
