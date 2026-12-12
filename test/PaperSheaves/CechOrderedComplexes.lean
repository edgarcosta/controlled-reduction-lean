import PoleReduction.DifferentialForms.SheafCech.Complexes

noncomputable section
open CategoryTheory TopologicalSpace Opposite
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable (U : FinOpenCover T I) (K : RSheafComplex R T)

#check cech U K
#check cechGodement U K
#check cechUnit U K
#check godementRestriction U K

example (M : RSheaf R T) : Limits.IsZero (sections M ⊥) := sections_bottom_isZero M

example (a q n : Nat) (h : a + q = n) :
    cechInject U K a q n h ≫ (cech U K).d n (n + 1) =
      cechCechPart U K a q n h + (-1 : Int) ^ a • cechKPart U K a q n h :=
  cechInject_d U K a q n h

example (a r q n : Nat) (h : a + (r + q) = n) :
    tripleInject U K a r q n h ≫ (cechGodement U K).d n (n + 1) =
      tripleCechPart U K a r q n h +
        (-1 : Int) ^ a • tripleGodementPart U K a r q n h +
        (-1 : Int) ^ (a + r) • tripleKPart U K a r q n h :=
  tripleInject_d U K a r q n h

example (a r q : Nat) :
    tripleInject U K (a + 1) (r + 1) (q + 1) _ rfl ≫
      (cechGodement U K).d _ ((a + 1 + (r + 1 + (q + 1))) + 1) =
      tripleCechPart U K (a + 1) (r + 1) (q + 1) _ rfl +
        (-1 : Int) ^ (a + 1) • tripleGodementPart U K (a + 1) (r + 1) (q + 1) _ rfl +
        (-1 : Int) ^ (a + 1 + (r + 1)) • tripleKPart U K (a + 1) (r + 1) (q + 1) _ rfl :=
  tripleInject_d U K (a + 1) (r + 1) (q + 1) _ rfl

example (n m : Nat) :
    (cechUnit U K).f n ≫ (cechGodement U K).d n m =
      (cech U K).d n m ≫ (cechUnit U K).f m :=
  (cechUnit U K).comm n m

example (n m : Nat) :
    (godementRestriction U K).f n ≫ (cechGodement U K).d n m =
      (RGamma K).d n m ≫ (godementRestriction U K).f m :=
  (godementRestriction U K).comm n m

example (a q n : Nat) (h : a + q = n) :
    cechInject U K a q n h ≫ (cechUnit U K).f n =
      germComponent U K a q ≫ tripleInject U K a 0 q n (by omega) :=
  cechInject_unit U K a q n h

example (r q n : Nat) (h : r + q = n) :
    rgInject K r q n h ≫ (godementRestriction U K).f n =
      restrictionComponent U K r q ≫ tripleInject U K 0 r q n (by omega) :=
  rgInject_restriction U K r q n h

example (a q : Nat) (z : doubleTerm U K a q) (J : Projective.FiniteOrderedCech.Index I a) :
    germComponent U K a q z J =
      ((Godement.unit T).app (K.X q)).hom.app (op (inter U J)) (z J) :=
  germComponent_apply U K a q z J

example (r q : Nat) (z : globalTerm K r q) (J : Projective.FiniteOrderedCech.Index I 0) :
    restrictionComponent U K r q z J =
      ((Godement.resolution (K.X q)).X r).obj.map
        (homOfLE (le_top : inter U J ≤ ⊤)).op z :=
  restrictionComponent_apply U K r q z J

example (a q : Nat) : germComponent U K a q ≫
    OrderedSections.map U ((Godement.resolution (K.X q)).d 0 1) a = 0 :=
  germComponent_d U K a q

example (r q : Nat) : restrictionComponent U K r q ≫
    OrderedSections.delta U ((Godement.resolution (K.X q)).X r) 0 = 0 :=
  restrictionComponent_delta U K r q

example (M : RSheaf R T) (a : Nat) :
    OrderedSections.delta U M a ≫ OrderedSections.delta U M (a + 1) = 0 :=
  OrderedSections.delta_comp U M a

example (M : RSheaf R T) {a : Nat} (J : Projective.FiniteOrderedCech.Index I a)
    (h : inter U J = ⊥) : Limits.IsZero (sections M (inter U J)) :=
  sections_inter_isZero U M J h

example (M : RSheaf R T) (a : Nat) [IsEmpty I] :
    Limits.IsZero (ModuleCat.of R (coverTerm U M a)) :=
  coverTerm_isZero_of_empty U M a

example (a r q : Nat) : ((resolvedColumn U K a).X r).X q =
    ModuleCat.of R (tripleTerm U K a r q) := rfl

example (n : Nat) : (cech U K).X n ≅
    ∐ (fun p : {p : Nat × Nat // p.1 + p.2 = n} =>
      ModuleCat.of R (doubleTerm U K p.val.1 p.val.2)) := cechXIso U K n

example (n : Nat) : (cechGodement U K).X n ≅
    ∐ (fun p : {p : Nat × Nat // p.1 + p.2 = n} =>
      ∐ (fun t : {t : Nat × Nat // t.1 + t.2 = p.val.2} =>
        ModuleCat.of R (tripleTerm U K p.val.1 t.val.1 t.val.2))) := tripleXIso U K n

example (n : Nat) : Finite {t : Nat × Nat × Nat // t.1 + (t.2.1 + t.2.2) = n} :=
  finite_tripleDiagonal n

example (a r q m n : Nat) (h : r + q = m) (k : a + m = n) :
    (resolvedColumn U K a).ιTotal (ComplexShape.up Nat) r q m h ≫
      (tripleBicomplex U K).ιTotal (ComplexShape.up Nat) a m n k =
        tripleInject U K a r q n (by omega) :=
  tripleInject_via U K a r q m n h k

example : tripleInject U K 0 0 0 0 rfl ≫ (cechGodement U K).d 0 1 =
    tripleCechPart U K 0 0 0 0 rfl + tripleGodementPart U K 0 0 0 0 rfl +
      tripleKPart U K 0 0 0 0 rfl := by
  simpa only [Nat.zero_add, pow_zero, one_smul] using tripleInject_d U K 0 0 0 0 rfl

example (n m k : Nat) : (cech U K).d n m ≫ (cech U K).d m k = 0 :=
  (cech U K).d_comp_d n m k

example (n m k : Nat) : (cechGodement U K).d n m ≫ (cechGodement U K).d m k = 0 :=
  (cechGodement U K).d_comp_d n m k

example (a r q : Nat) :
    OrderedSections.map U ((Godement.resolution (K.X q)).d r (r + 1)) a ≫
      OrderedSections.delta U ((Godement.resolution (K.X q)).X (r + 1)) a =
    OrderedSections.delta U ((Godement.resolution (K.X q)).X r) a ≫
      OrderedSections.map U ((Godement.resolution (K.X q)).d r (r + 1)) (a + 1) :=
  OrderedSections.delta_map U _ a

example [IsEmpty T] (K : RSheafComplex R T) :
    ∃ U : FinOpenCover T Empty, Nonempty (cech U K ⟶ cechGodement U K) := by
  let U : FinOpenCover T Empty :=
    { opens := fun i => nomatch i
      covers := by ext x; exact isEmptyElim x }
  exact ⟨U, ⟨cechUnit U K⟩⟩

example (a r q : Nat) : ((resolvedDelta U K a).f r).f q =
    OrderedSections.delta U ((Godement.resolution (K.X q)).X r) a := rfl

example (a r q : Nat) (z : tripleTerm U K a r q)
    (J : Projective.FiniteOrderedCech.Index I a) :
    OrderedSections.map U (((Godement.MonadResolution.complexFunctor
      (Godement.stalkMonad (ModuleCat R) T)).map (K.d q (q + 1))).f r) a z J =
    (((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) (r + 1)).map
      (K.d q (q + 1))).hom.app (op (inter U J))) (z J) := rfl
