import PoleReduction.DifferentialForms.SheafCech.GodementRestriction

open CategoryTheory Projective.GeometricCohomology

noncomputable section

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]

example (U : FinOpenCover T I) (K : RSheafComplex R T) :
    QuasiIso (godementRestriction U K) := godementRestriction_isQIso U K

example (U : FinOpenCover T I) (K : RSheafComplex R T) :
    IsIso (HomologicalComplex.homologyMap (godementRestriction U K) 0) := by
  have := godementRestriction_isQIso U K
  infer_instance

example (U : FinOpenCover T I) (K : RSheafComplex R T) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (godementRestriction U K) (n + 1)) := by
  have := godementRestriction_isQIso U K
  infer_instance

open GodementRestriction

example (U : FinOpenCover T I) (M : RSheaf R T) (r : Nat) :
    QuasiIso (augmentation U ((Godement.resolution M).X r)) :=
  augmentation_quasiIso U M r

example (U : FinOpenCover T I) (K : RSheafComplex R T) (m : Nat) :
    QuasiIso ((comparison U K).f m) := comparison_column_quasiIso U K m

example (U : FinOpenCover T I) (K : RSheafComplex R T) (a r q n : Nat)
    (h : a + (r + q) = n) :
    alternateInject U K a r q n h ≫ (flipIso U K).hom.f n =
      (-1 : Int) ^ (a * (r + q)) • tripleInject U K a r q n h :=
  alternateInject_flip U K a r q n h

example (U : FinOpenCover T I) (K : RSheafComplex R T) (a r q n : Nat)
    (h : (a + 1) + ((r + 1) + (q + 1)) = n) :
    alternateInject U K (a + 1) (r + 1) (q + 1) n h ≫ (flipIso U K).hom.f n ≫
        (cechGodement U K).d n (n + 1) =
      (-1 : Int) ^ ((a + 1) * ((r + 1) + (q + 1))) •
        (tripleCechPart U K (a + 1) (r + 1) (q + 1) n h +
          (-1 : Int) ^ (a + 1) • tripleGodementPart U K (a + 1) (r + 1) (q + 1) n h +
          (-1 : Int) ^ ((a + 1) + (r + 1)) • tripleKPart U K (a + 1) (r + 1) (q + 1) n h) :=
  transported_d U K (a + 1) (r + 1) (q + 1) n h

example (U : FinOpenCover T I) (K : RSheafComplex R T) (r q n : Nat) (h : r + q = n) :
    rgInject K r q n h ≫ (transportedComparison U K).f n =
      restrictionComponent U K r q ≫ tripleInject U K 0 r q n (by omega) := by
  rw [transportedComparison_eq]
  exact rgInject_restriction U K r q n h

example (U : FinOpenCover T I) (K : RSheafComplex R T) (a r q m : Nat) (h : r + q = m) :
    (resolvedColumn U K a).ιTotal (ComplexShape.up Nat) r q m h ≫
        ((tripleBicomplex U K).flip.d m (m + 1)).f a =
      OrderedSections.map U ((Godement.resolution (K.X q)).d r (r + 1)) a ≫
        (resolvedColumn U K a).ιTotal (ComplexShape.up Nat) (r + 1) q (m + 1) (by
          change r + 1 + q = m + 1
          omega) +
      (-1 : Int) ^ r • ((OrderedSections.map U
        (((Godement.MonadResolution.complexFunctor
          (Godement.stalkMonad (ModuleCat R) T)).map (K.d q (q + 1))).f r) a ≫
        (resolvedColumn U K a).ιTotal (ComplexShape.up Nat) r (q + 1) (m + 1) (by
          change r + (q + 1) = m + 1
          omega)) : ModuleCat.of R (tripleTerm U K a r q) ⟶
            ((resolvedColumn U K a).total (ComplexShape.up Nat)).X (m + 1)) :=
              column_horizontal U K a r q m h

example (U : FinOpenCover T I) (K : RSheafComplex R T) (m a : Nat) (p : Diagonal m) :
    (columnInclusion U K m p).f a ≫ ((tripleBicomplex U K).flip.X m).d a (a + 1) =
      OrderedSections.delta U (term K p) a ≫ (columnInclusion U K m p).f (a + 1) :=
  column_vertical U K m a p

example (K : RSheafComplex R T) (n m : Nat) :
    (sourceEmbedding K).f n ≫ ((singleRow K).total (ComplexShape.up Nat)).d n m =
      (RGamma K).d n m ≫ (sourceEmbedding K).f m := (sourceEmbedding K).comm n m

example (K : RSheafComplex R T) : IsIso (sourceEmbedding K) := sourceEmbedding_isIso K

example (U : FinOpenCover T I) (K : RSheafComplex R T) (m : Nat) :
    (∐ fun p : Diagonal m => OrderedSections.complex U (term K p)) ≅
      (tripleBicomplex U K).flip.X m := columnIso U K m

example (U : FinOpenCover T I) (M : RSheaf R T) :
    GodementCover.rawAugment U.opens M = OrderedSections.augment U M := augmentation_eq U M

example (U : FinOpenCover T I) (M : RSheaf R T) (a : Nat) :
    GodementCover.rawDelta U.opens M a = OrderedSections.delta U M a := delta_eq U M a

example (U : FinOpenCover T I) (M : RSheaf R T) (a : Nat)
    (J : Projective.FiniteOrderedCech.Index I a) (h : inter U J = ⊥) :
    CategoryTheory.Limits.IsZero (sections M (inter U J)) := sections_inter_isZero U M J h

example [IsEmpty T] (K : RSheafComplex R T) :
    QuasiIso (godementRestriction
      ({ opens := fun i : Empty => isEmptyElim i
         covers := by ext x; exact isEmptyElim x } : FinOpenCover T Empty) K) :=
  godementRestriction_isQIso _ K

example [IsEmpty T] (K : RSheafComplex R T) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (godementRestriction
      ({ opens := fun i : Empty => isEmptyElim i
         covers := by ext x; exact isEmptyElim x } : FinOpenCover T Empty) K) n) := by
  have := godementRestriction_isQIso
    ({ opens := fun i : Empty => isEmptyElim i
       covers := by ext x; exact isEmptyElim x } : FinOpenCover T Empty) K
  infer_instance

example (U : FinOpenCover T I) (K : RSheafComplex R T) (m a : Nat) :
    ((tripleBicomplex U K).flip.X m).X a ≅
      ∏ᶜ (fun J : Projective.FiniteOrderedCech.Index I a =>
        ∐ (fun p : Diagonal m => sections (term K p) (inter U J))) := columnProductIso U K m a

example (U : FinOpenCover T I) (M : RSheaf R T) :
    (ShortComplex.mk (OrderedSections.augment U M) (OrderedSections.delta U M 0)
      (OrderedSections.augment_delta U M)).Exact := augmentation_exact U M

example : TotalComplexShapeSymmetry (ComplexShape.up Nat) (ComplexShape.up Nat)
    (ComplexShape.up Nat) := nonnegativeSymmetry

example (m : Nat) : (-1 : Int) ^ (0 * m) = 1 := flip_factor_zero m

example (U : FinOpenCover T I) (K : RSheafComplex R T) (a r q n : Nat)
    (h : a + (r + q) = n) :
    alternateInject U K a r q n h ≫
        ((tripleBicomplex U K).flip.total (ComplexShape.up Nat)).d n (n + 1) ≫
          (flipIso U K).hom.f (n + 1) =
      (-1 : Int) ^ (a * (r + q)) •
        (tripleCechPart U K a r q n h +
          (-1 : Int) ^ a • tripleGodementPart U K a r q n h +
          (-1 : Int) ^ (a + r) • tripleKPart U K a r q n h) := alternate_d_transport U K a r q n h
