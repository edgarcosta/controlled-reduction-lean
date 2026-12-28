import PoleReduction.Toric.ToricNefCech

/-!
Public formulas, inverse laws, restrictions, and coefficient specializations for the toric total.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Projective Projective.FiniteOrderedCech Projective.GeometricCohomology
open Projective.ToricChart

namespace NefCechChecks

variable {R : Type} [CommRing R] {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)
  {Q : Finset (s → ℤ)} (a : F.CartierSupportData Q) [LinearOrder F.Cone]

example : FinOpenCover (TopCat.of F.schemeGlueData.glued) F.Cone := F.toricCechCover

example (c : F.Cone) : F.toricCechCover.opens c = F.toricCover c := rfl

example (n : Nat) (J : Index F.Cone n) :
    inter F.toricCechCover J = F.toricIntersectionOpen J.val := rfl

example : F.numeratorCech a ≅ cech F.toricCechCover
    (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a))) :=
  F.toricNumeratorCechIso a

example (n : Nat) :
    (F.toricNumeratorCechIso a).hom.f n =
      ModuleCat.ofHom (LinearEquiv.piCongrRight
        (fun J : Index F.Cone n => (F.toricSectionEquiv a J.val).symm)).toLinearMap ≫
        cechInject F.toricCechCover
          (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a))) n 0 n (Nat.add_zero n) :=
  F.toricNumeratorCechIso_hom_f a n

example : (F.toricNumeratorCechIso a).hom ≫ (F.toricNumeratorCechIso a).inv = 𝟙 _ :=
  (F.toricNumeratorCechIso a).hom_inv_id

example : (F.toricNumeratorCechIso a).inv ≫ (F.toricNumeratorCechIso a).hom = 𝟙 _ :=
  (F.toricNumeratorCechIso a).inv_hom_id

example (n : Nat) :
    (F.toricNumeratorCechIso a).hom.f n ≫ (F.toricNumeratorCechIso a).inv.f n = 𝟙 _ := by
  rw [← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f]

example (n : Nat) :
    (F.toricNumeratorCechIso a).inv.f n ≫ (F.toricNumeratorCechIso a).hom.f n = 𝟙 _ := by
  rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]

example (i j : Nat) :
    (F.toricNumeratorCechIso a).hom.f i ≫
        (cech F.toricCechCover (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a)))).d i j =
      (F.numeratorCech a).d i j ≫ (F.toricNumeratorCechIso a).hom.f j :=
  (F.toricNumeratorCechIso a).hom.comm i j

example (i j : Nat) :
    (F.toricNumeratorCechIso a).inv.f i ≫ (F.numeratorCech a).d i j =
      (cech F.toricCechCover (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a)))).d i j ≫
        (F.toricNumeratorCechIso a).inv.f j :=
  (F.toricNumeratorCechIso a).inv.comm i j

example (c : R) (x : (F.numeratorCech a).X 0) :
    (F.toricNumeratorCechIso a).hom.f 0 (c • x) =
      c • (F.toricNumeratorCechIso a).hom.f 0 x := map_smul _ _ _

example (n : Nat) (c : R)
    (x : (cech F.toricCechCover (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a)))).X n) :
    (F.toricNumeratorCechIso a).inv.f n (c • x) =
      c • (F.toricNumeratorCechIso a).inv.f n x := map_smul _ _ _

example (a0 : F.CartierSupportData {0}) : F.numeratorCech a0 ≅
    cech F.toricCechCover (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a0))) :=
  F.toricNumeratorCechIso a0

end NefCechChecks

#check (SmoothFan.toricNumeratorCechIso (R := ZMod 1))
#check (SmoothFan.toricNumeratorCechIso (R := ZMod 6))
#check (SmoothFan.toricNumeratorCechIso (s := Empty))

namespace NefCechChecks

variable {R : Type} [CommRing R] {T : TopCat.{0}}
  {I : Type} [Fintype I] [LinearOrder I]

private def projection (U : FinOpenCover T I) (M : RSheaf R T) (n : Nat) :
    (cech U (degreeZero M)).X n ⟶ ModuleCat.of R (OrderedSections.cochains U M n) :=
  (cechBicomplex U (degreeZero M)).totalDesc fun p q h =>
    if hq : q = 0 then
      eqToHom (by
        change p + q = n at h
        subst hq
        simp only [Nat.add_zero] at h
        subst h
        rfl)
    else 0

example (U : FinOpenCover T Empty) (M : RSheaf R T) (n : Nat) :
    cechInject U (degreeZero M) n 0 n (Nat.add_zero n) ≫ projection U M n = 𝟙 _ := by
  unfold cechInject projection
  rw [HomologicalComplex₂.ι_totalDesc]
  simp
  rfl

example (U : FinOpenCover T (Fin 1)) (M : RSheaf R T) (n : Nat) :
    cechInject U (degreeZero M) n 0 n (Nat.add_zero n) ≫ projection U M n = 𝟙 _ := by
  unfold cechInject projection
  rw [HomologicalComplex₂.ι_totalDesc]
  simp
  rfl

variable {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)
  {Q : Finset (s → ℤ)} (a : F.CartierSupportData Q) [LinearOrder F.Cone]

example (n : Nat) :
    (F.toricNumeratorCechIso a).inv.f n =
      projection F.toricCechCover ((baseLinear F.schemeBase).obj (F.lineSheaf a)) n ≫
        ModuleCat.ofHom (LinearEquiv.piCongrRight
          (fun J : Index F.Cone n => (F.toricSectionEquiv a J.val).symm)).symm.toLinearMap := rfl

example (n : Nat) :
    (cech F.toricCechCover (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a)))).d
      n (n + 2) = 0 :=
  HomologicalComplex.shape _ _ _ (by simp)

example {A B : NonemptySet F.Cone} (h : A.val ⊆ B.val) (g : F.Numerators a A) :
    F.toricSectionRestriction a h ((F.toricSectionEquiv a A).symm g) =
      (F.toricSectionEquiv a B).symm (F.numeratorRestriction a h g) := by
  apply (F.toricSectionEquiv a B).injective
  change ((F.toricSectionMap a B).comp (F.toricSectionRestriction a h))
      ((F.toricSectionEquiv a A).symm g) = _
  rw [F.toricSectionMap_restriction a h]
  change F.numeratorRestriction a h
      ((F.toricSectionEquiv a A) ((F.toricSectionEquiv a A).symm g)) =
    (F.toricSectionEquiv a B) ((F.toricSectionEquiv a B).symm _)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

example (n : Nat) (J : Index F.Cone n) (c : F.Cone) (hc : c ∈ J.val.val)
    (g : (F.numeratorCech a).X n) :
    F.toricSectionEquivAt a J.val c hc
      ((projection F.toricCechCover ((baseLinear F.schemeBase).obj (F.lineSheaf a)) n)
        ((F.toricNumeratorCechIso a).hom.f n g) J) = g J := by
  rw [F.toricNumeratorCechIso_hom_f]
  have hproj : cechInject F.toricCechCover
      (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a))) n 0 n (Nat.add_zero n) ≫
      projection F.toricCechCover ((baseLinear F.schemeBase).obj (F.lineSheaf a)) n = 𝟙 _ := by
    unfold cechInject projection
    rw [HomologicalComplex₂.ι_totalDesc]
    simp
    rfl
  change F.toricSectionEquivAt a J.val c hc
    ((cechInject F.toricCechCover (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a)))
      n 0 n (Nat.add_zero n) ≫
      projection F.toricCechCover ((baseLinear F.schemeBase).obj (F.lineSheaf a)) n)
        ((LinearEquiv.piCongrRight
          (fun J : Index F.Cone n => (F.toricSectionEquiv a J.val).symm)) g) J) = _
  rw [hproj]
  change (F.toricSectionEquivAt a J.val c hc).toLinearMap
    ((F.toricSectionEquiv a J.val).symm (g J)) = _
  rw [← F.toricSectionMap_eq_anchor a J.val c hc]
  exact (F.toricSectionEquiv a J.val).apply_symm_apply _

end NefCechChecks
