import PoleReduction.Projective.ProjectiveIntersectionSchemes

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory AlgebraicGeometry Projective.Hypersurface
open Projective.GeometricCohomology

universe u
variable (R : Type u) [CommRing R] (n : Nat)

example (i : Fin (n + 1)) : projectiveCover R n i = chart R n i := rfl

example (I : StandardIntersectionIndex n) :
    (projectiveIntersection R n I).toScheme ≅ Spec (.of (StandardIntersectionRing R n I.val)) :=
  projectiveIntersectionIso R n I

example (I : StandardIntersectionIndex n) :
    (projectiveIntersectionIso R n I).inv ≫ (projectiveIntersection R n I).ι =
      Proj.awayι (grading R n) (intersectionMonomial R n I.val)
        (intersectionMonomial_homogeneous R n I.val) (Finset.card_pos.mpr I.property) :=
  projectiveIntersectionIso_inv_ι R n I

example (I : StandardIntersectionIndex n) (i : Fin (n + 1)) (hi : i ∈ I.val) :
    (projectiveIntersectionIso R n I).hom ≫
        Spec.map (CommRingCat.ofHom (chartToStandardIntersection R n I.val i hi).toRingHom) =
      (space R n).homOfLE (projectiveIntersection_le_chart R n I i hi) ≫
        (chartIso R n i).hom :=
  projectiveIntersectionIso_chart R n I i hi

example {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) :
    (projectiveIntersectionIso R n J).hom ≫
        Spec.map (CommRingCat.ofHom (standardIntersectionMap R n hIJ).toRingHom) =
      (space R n).homOfLE (projectiveIntersection_antitone R n hIJ) ≫
        (projectiveIntersectionIso R n I).hom :=
  projectiveIntersectionIso_restriction R n hIJ

example {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (I : StandardIntersectionIndex n) :
    (projectiveComplementIntersection R n f I).toScheme ≅
      Spec (.of (StandardComplementIntersectionRing R n f hf I)) :=
  projectiveComplementIntersectionIso R n f hf hd I

example {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (I : StandardIntersectionIndex n) :
    (projectiveComplementIntersectionIso R n f hf hd I).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I))) =
      (space R n).homOfLE (show projectiveComplementIntersection R n f I ≤
        projectiveIntersection R n I from inf_le_left) ≫ (projectiveIntersectionIso R n I).hom :=
  projectiveComplementIntersectionIso_localization R n f hf hd I

example {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hd : 0 < d)
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) :
    (projectiveComplementIntersectionIso R n f hf hd J).hom ≫
        Spec.map (CommRingCat.ofHom (standardComplementIntersectionMap R n f hf hIJ).toRingHom) =
      (space R n).homOfLE (projectiveComplementIntersection_antitone R n f hIJ) ≫
        (projectiveComplementIntersectionIso R n f hf hd I).hom :=
  projectiveComplementIntersectionIso_restriction R n f hf hd hIJ

variable {S : Type u} [CommRing S] (c : R →+* S)

example (I : StandardIntersectionIndex n) :
    (projectiveIntersectionIso S n I).hom ≫
        Spec.map (CommRingCat.ofHom (projectiveIntersectionCoefficientMap R n c I)) =
      projectiveIntersectionBaseChange R n c I ≫ (projectiveIntersectionIso R n I).hom :=
  projectiveIntersectionIso_baseChange R n c I

example {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (I : StandardIntersectionIndex n) :
    (projectiveComplementIntersectionIso S n (MvPolynomial.map c f) (hf.map c) hd I).hom ≫
        Spec.map (CommRingCat.ofHom (projectiveComplementIntersectionCoefficientMap R n c f hf I)) =
      projectiveComplementIntersectionBaseChange R n c f I ≫
        (projectiveComplementIntersectionIso R n f hf hd I).hom :=
  projectiveComplementIntersectionIso_baseChange R n c f hf hd I

example (I : StandardIntersectionIndex n) :
    (projectiveIntersectionIso R n I).inv ≫ (projectiveIntersection R n I).ι ≫
        toBase R n =
      Spec.map (CommRingCat.ofHom (algebraMap R (StandardIntersectionRing R n I.val))) :=
  projectiveIntersectionIso_toBase R n I

example {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (I : StandardIntersectionIndex n) (i : Fin (n + 1)) (hi : i ∈ I.val) :
    (projectiveComplementIntersectionIso R n f hf hd I).hom ≫
        Spec.map (CommRingCat.ofHom
          (complementChartToStandardIntersection R n f hf I i hi).toRingHom) ≫
        complementChartMap R n f hf hd i =
      (space R n).homOfLE (show projectiveComplementIntersection R n f I ≤
        complementOpen R n f from inf_le_right) :=
  projectiveComplementIntersectionIso_chart R n f hf hd I i hi
