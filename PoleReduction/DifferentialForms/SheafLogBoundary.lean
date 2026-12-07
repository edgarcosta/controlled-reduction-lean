import PoleReduction.DifferentialForms.SheafCartierData

/-!
# Labelled Cartier boundaries

A boundary is a finite family of effective Cartier ideals.
Restriction preserves its labels and comaps its ideals, with an explicit Cartier premise.
Flat pullback supplies that premise from flat preservation of regular multiplication.
-/

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u v

/-- A finite labelled family of effective Cartier divisors on a scheme. -/
structure LabelledCartierBoundary (X : Scheme.{u}) where
  J : Type v
  [finite : Finite J]
  component : J -> EffectiveCartierData X

attribute [instance] LabelledCartierBoundary.finite

/-- The boundary with no labels. -/
def emptyBoundary (X : Scheme.{u}) : LabelledCartierBoundary.{u, v} X where
  J := PEmpty
  component := PEmpty.elim

/-- Adjoin a divisor at `none`, retaining the old labels at `some`. -/
def adjoinBoundary {X : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (D : EffectiveCartierData X) : LabelledCartierBoundary.{u, v} X where
  J := Option B.J
  component j := Option.elim j D B.component

/-- Comap every component along a morphism when each comapped ideal is Cartier. -/
def restrictBoundary {X Y : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (i : Quiver.Hom Y X)
    (h : forall j, IsEffectiveCartierIdeal Y ((B.component j).val.comap i)) :
    LabelledCartierBoundary.{u, v} Y where
  J := B.J
  component j := Subtype.mk ((B.component j).val.comap i) (h j)

/-- Pull back every component along a flat morphism. -/
def flatPullbackBoundary {X Y : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (i : Quiver.Hom Y X) [Flat i] : LabelledCartierBoundary.{u, v} Y where
  J := B.J
  component j := effectiveCartierData_flatPullback (B.component j) i

@[simp]
theorem emptyBoundary_J (X : Scheme.{u}) : (emptyBoundary.{u, v} X).J = PEmpty := rfl

@[simp]
theorem adjoinBoundary_J {X : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (D : EffectiveCartierData X) : (adjoinBoundary B D).J = Option B.J := rfl

@[simp]
theorem adjoinBoundary_component_none {X : Scheme.{u}}
    (B : LabelledCartierBoundary.{u, v} X) (D : EffectiveCartierData X) :
    (adjoinBoundary B D).component none = D := rfl

@[simp]
theorem adjoinBoundary_component_some {X : Scheme.{u}}
    (B : LabelledCartierBoundary.{u, v} X) (D : EffectiveCartierData X) (j : B.J) :
    (adjoinBoundary B D).component (some j) = B.component j := rfl

@[simp]
theorem restrictBoundary_J {X Y : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (i : Quiver.Hom Y X)
    (h : forall j, IsEffectiveCartierIdeal Y ((B.component j).val.comap i)) :
    (restrictBoundary B i h).J = B.J := rfl

@[simp]
theorem restrictBoundary_component_val {X Y : Scheme.{u}}
    (B : LabelledCartierBoundary.{u, v} X) (i : Quiver.Hom Y X)
    (h : forall j, IsEffectiveCartierIdeal Y ((B.component j).val.comap i)) (j : B.J) :
    ((restrictBoundary B i h).component j).val = (B.component j).val.comap i := rfl

@[simp]
theorem flatPullbackBoundary_J {X Y : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (i : Quiver.Hom Y X) [Flat i] : (flatPullbackBoundary B i).J = B.J := rfl

@[simp]
theorem flatPullbackBoundary_component {X Y : Scheme.{u}}
    (B : LabelledCartierBoundary.{u, v} X) (i : Quiver.Hom Y X) [Flat i] (j : B.J) :
    (flatPullbackBoundary B i).component j =
      effectiveCartierData_flatPullback (B.component j) i := rfl

@[simp]
theorem flatPullbackBoundary_component_val {X Y : Scheme.{u}}
    (B : LabelledCartierBoundary.{u, v} X) (i : Quiver.Hom Y X) [Flat i] (j : B.J) :
    ((flatPullbackBoundary B i).component j).val = (B.component j).val.comap i := rfl

theorem flatPullbackBoundary_eq_restrictBoundary {X Y : Scheme.{u}}
    (B : LabelledCartierBoundary.{u, v} X) (i : Quiver.Hom Y X) [Flat i] :
    flatPullbackBoundary B i = restrictBoundary B i
      (fun j => (effectiveCartierData_flatPullback (B.component j) i).property) := rfl

@[simp]
theorem restrictBoundary_id {X : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (h : forall j, IsEffectiveCartierIdeal X
      ((B.component j).val.comap (CategoryStruct.id X))) :
    restrictBoundary B (CategoryStruct.id X) h = B := by
  cases B
  dsimp only [restrictBoundary, flatPullbackBoundary]
  congr 1
  funext j
  apply Subtype.ext
  exact Scheme.IdealSheafData.comap_id _

theorem restrictBoundary_comp {X Y Z : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (i : Quiver.Hom Y X) (k : Quiver.Hom Z Y)
    (h : forall j, IsEffectiveCartierIdeal Y ((B.component j).val.comap i))
    (hk : forall j, IsEffectiveCartierIdeal Z
      (((restrictBoundary B i h).component j).val.comap k))
    (hki : forall j, IsEffectiveCartierIdeal Z
      ((B.component j).val.comap (CategoryStruct.comp k i))) :
    restrictBoundary B (CategoryStruct.comp k i) hki =
      restrictBoundary (restrictBoundary B i h) k hk := by
  cases B
  dsimp only [restrictBoundary, flatPullbackBoundary]
  congr 1
  funext j
  apply Subtype.ext
  exact Scheme.IdealSheafData.comap_comp _ k i

@[simp]
theorem restrictBoundary_empty {X Y : Scheme.{u}} (i : Quiver.Hom Y X)
    (h : forall j : (emptyBoundary.{u, v} X).J,
      IsEffectiveCartierIdeal Y (((emptyBoundary X).component j).val.comap i)) :
    restrictBoundary (emptyBoundary X) i h = emptyBoundary Y := by
  dsimp only [restrictBoundary, emptyBoundary]
  congr 1
  funext j
  exact PEmpty.elim j

theorem restrictBoundary_adjoin {X Y : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (D : EffectiveCartierData X) (i : Quiver.Hom Y X)
    (h : forall j, IsEffectiveCartierIdeal Y (((adjoinBoundary B D).component j).val.comap i)) :
    restrictBoundary (adjoinBoundary B D) i h =
      adjoinBoundary (restrictBoundary B i (fun j => h (some j)))
        (Subtype.mk (D.val.comap i) (h none)) := by
  dsimp only [restrictBoundary, flatPullbackBoundary, adjoinBoundary]
  congr 1
  funext j
  cases j <;> rfl

@[simp]
theorem flatPullbackBoundary_id {X : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X) :
    flatPullbackBoundary B (CategoryStruct.id X) = B := by
  exact restrictBoundary_id B _

theorem flatPullbackBoundary_comp {X Y Z : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (i : Quiver.Hom Y X) (k : Quiver.Hom Z Y) [Flat i] [Flat k] :
    flatPullbackBoundary B (CategoryStruct.comp k i) =
      flatPullbackBoundary (flatPullbackBoundary B i) k := by
  cases B
  dsimp only [restrictBoundary, flatPullbackBoundary]
  congr 1
  funext j
  exact effectiveCartierData_flatPullback_comp _ i k

@[simp]
theorem flatPullbackBoundary_empty {X Y : Scheme.{u}} (i : Quiver.Hom Y X) [Flat i] :
    flatPullbackBoundary (emptyBoundary.{u, v} X) i = emptyBoundary Y := by
  exact restrictBoundary_empty i _

theorem flatPullbackBoundary_adjoin {X Y : Scheme.{u}} (B : LabelledCartierBoundary.{u, v} X)
    (D : EffectiveCartierData X) (i : Quiver.Hom Y X) [Flat i] :
    flatPullbackBoundary (adjoinBoundary B D) i =
      adjoinBoundary (flatPullbackBoundary B i) (effectiveCartierData_flatPullback D i) := by
  dsimp only [restrictBoundary, flatPullbackBoundary, adjoinBoundary]
  congr 1
  funext j
  cases j <;> rfl

end AlgebraicGeometry
