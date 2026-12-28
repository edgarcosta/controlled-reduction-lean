import PoleReduction.DifferentialForms.SheafCech.Complexes
import PoleReduction.DifferentialForms.SheafCech.GodementCover
import PoleReduction.DifferentialForms.SheafGodement.TotalInvariance
import Mathlib.Algebra.Homology.TotalComplexSymmetry

/-!
# Godement restriction for a finite open cover

Augmented ordered sections are exact on each Godement term.
Finite column sums preserve their quasi-isomorphisms, and total symmetry
identifies the resulting map with restriction from RGamma.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]

namespace GodementRestriction

variable (U : FinOpenCover T I)

theorem coefficients_eq (M : RSheaf R T) :
    GodementCover.rawCoefficients U.opens M = OrderedSections.coefficients U M := rfl

theorem restriction_eq (M : RSheaf R T) {J L : FiniteOrderedCech.NonemptySet I}
    (h : J.val ⊆ L.val) :
    GodementCover.rawRestriction U.opens M h = OrderedSections.restrict U M h := rfl

theorem augmentation_eq (M : RSheaf R T) :
    GodementCover.rawAugment U.opens M = OrderedSections.augment U M := rfl

theorem delta_eq (M : RSheaf R T) (a : Nat) :
    GodementCover.rawDelta U.opens M a = OrderedSections.delta U M a := rfl

def augmentation (M : RSheaf R T) :
    (HomologicalComplex.single (ModuleCat R) (ComplexShape.up Nat) 0).obj (sections M ⊤) ⟶
      OrderedSections.complex U M :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨OrderedSections.augment U M, by
      dsimp only [OrderedSections.complex, CochainComplex.of]
      erw [CochainComplex.of_d]
      exact OrderedSections.augment_delta U M⟩

@[simp] theorem augmentation_f_zero (M : RSheaf R T) :
    (augmentation U M).f 0 = OrderedSections.augment U M :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

theorem augmentation_injective (M : RSheaf R T) :
    Function.Injective (OrderedSections.augment U M) :=
  GodementCover.rawAugment_injective U.opens U.covers M

theorem augmentation_exact (M : RSheaf R T) :
    (ShortComplex.mk (OrderedSections.augment U M) (OrderedSections.delta U M 0)
      (OrderedSections.augment_delta U M)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (OrderedSections.augment_delta U M) x
  · intro z hz
    exact GodementCover.rawAugment_exact U.opens U.covers M z hz

theorem column_exactAt (M : RSheaf R T) (r a : Nat) :
    (OrderedSections.complex U ((Godement.resolution M).X r)).ExactAt (a + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ a (a + 1) (a + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff_range_eq_ker]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom
      ((OrderedSections.complex U ((Godement.resolution M).X r)).d_comp_d a (a + 1) (a + 2)) x
  · intro z hz
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'] at hz ⊢
    change ∃ y, (OrderedSections.complex U ((Godement.resolution M).X r)).d a (a + 1) y = z
    have hd (b : Nat) :
        (OrderedSections.complex U ((Godement.resolution M).X r)).d b (b + 1) =
          OrderedSections.delta U ((Godement.resolution M).X r) b := by
      dsimp only [OrderedSections.complex, CochainComplex.of]
      erw [CochainComplex.of_d]
    rw [hd]
    apply GodementCover.rawDelta_exact U.opens U.covers M r a z
    change (OrderedSections.complex U ((Godement.resolution M).X r)).d (a + 1) (a + 2) z = 0 at hz
    rwa [show a + 2 = (a + 1) + 1 from rfl, hd] at hz

theorem augmentation_quasiIso (M : RSheaf R T) (r : Nat) :
    QuasiIso (augmentation U ((Godement.resolution M).X r)) := by
  rw [quasiIso_iff]
  intro a
  cases a with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff]
    apply (ShortComplex.quasiIso_iff_of_zeros _
      (by simp) (by simp) (by simp)).mpr
    constructor
    · rw [ShortComplex.moduleCat_exact_iff]
      intro z hz
      have hd : (OrderedSections.complex U ((Godement.resolution M).X r)).d 0 1 =
          OrderedSections.delta U ((Godement.resolution M).X r) 0 := by
        dsimp only [OrderedSections.complex, CochainComplex.of]
        erw [CochainComplex.of_d]
      change (OrderedSections.complex U ((Godement.resolution M).X r)).d 0 1 z = 0 at hz
      rw [hd] at hz
      obtain ⟨s, hs⟩ := GodementCover.rawAugment_exact U.opens U.covers _ z hz
      refine ⟨s, ?_⟩
      change (augmentation U ((Godement.resolution M).X r)).f 0 s = z
      rwa [augmentation_f_zero]
    · change Mono ((augmentation U ((Godement.resolution M).X r)).f 0)
      rw [show (augmentation U ((Godement.resolution M).X r)).f 0 =
        OrderedSections.augment U ((Godement.resolution M).X r) from augmentation_f_zero U _]
      exact (ModuleCat.mono_iff_injective _).mpr (augmentation_injective U _)
  | succ a =>
    apply (quasiIsoAt_iff_exactAt _ _ ?_).mpr (column_exactAt U M r a)
    exact HomologicalComplex.ExactAt.of_isZero
      (HomologicalComplex.isZero_single_obj_X _ 0 _ (a + 1) (by omega))

@[instance_reducible] def nonnegativeSymmetry :
    TotalComplexShapeSymmetry (ComplexShape.up Nat) (ComplexShape.up Nat)
      (ComplexShape.up Nat) where
  symm p q := Nat.add_comm q p
  σ p q := (-1 : Units Int) ^ (p * q)
  σ_ε₁ := by
    rintro p _ rfl q
    change (-1 : Units Int) ^ (p * q) * 1 =
      (-1 : Units Int) ^ q * (-1 : Units Int) ^ ((p + 1) * q)
    rw [mul_one, add_mul, one_mul, pow_add, mul_left_comm, Int.units_mul_self, mul_one]
  σ_ε₂ := by
    rintro p q _ rfl
    change (-1 : Units Int) ^ (p * q) * (-1 : Units Int) ^ p =
      1 * (-1 : Units Int) ^ (p * (q + 1))
    rw [one_mul, mul_add, mul_one, pow_add]

attribute [local instance] nonnegativeSymmetry

theorem nonnegativeSymmetrySymmetry :
    TotalComplexShapeSymmetrySymmetry (ComplexShape.up Nat) (ComplexShape.up Nat)
      (ComplexShape.up Nat) where
  σ_symm a m := by
    change (-1 : Units Int) ^ (m * a) = (-1 : Units Int) ^ (a * m)
    rw [Nat.mul_comm]

attribute [local instance] nonnegativeSymmetrySymmetry

def flipIso (K : RSheafComplex R T) :
    ((tripleBicomplex U K).flip.total (ComplexShape.up Nat)) ≅ cechGodement U K :=
  (tripleBicomplex U K).totalFlipIso (ComplexShape.up Nat)

theorem flip_component (K : RSheafComplex R T) (a m n : Nat) (h : m + a = n) :
    (tripleBicomplex U K).flip.ιTotal (ComplexShape.up Nat) m a n h ≫
        (flipIso U K).hom.f n =
      (-1 : Int) ^ (a * m) •
        (tripleBicomplex U K).ιTotal (ComplexShape.up Nat) a m n (by change a + m = n; omega) := by
  rw [flipIso, HomologicalComplex₂.ιTotal_totalFlipIso_f_hom]
  change ((-1 : Units Int) ^ (a * m)) • _ = _
  simp only [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

theorem flip_factor_zero (m : Nat) : (-1 : Int) ^ (0 * m) = 1 := by simp

def alternateInject (K : RSheafComplex R T) (a r q n : Nat)
    (h : a + (r + q) = n) : ModuleCat.of R (tripleTerm U K a r q) ⟶
      ((tripleBicomplex U K).flip.total (ComplexShape.up Nat)).X n :=
  (resolvedColumn U K a).ιTotal (ComplexShape.up Nat) r q (r + q) rfl ≫
    (tripleBicomplex U K).flip.ιTotal (ComplexShape.up Nat) (r + q) a n (by
      change r + q + a = n
      omega)

theorem alternateInject_flip (K : RSheafComplex R T) (a r q n : Nat)
    (h : a + (r + q) = n) :
    alternateInject U K a r q n h ≫ (flipIso U K).hom.f n =
      (-1 : Int) ^ (a * (r + q)) • tripleInject U K a r q n h := by
  unfold alternateInject
  rw [Category.assoc, flip_component, Preadditive.comp_zsmul]
  rfl

theorem transported_d (K : RSheafComplex R T) (a r q n : Nat)
    (h : a + (r + q) = n) :
    alternateInject U K a r q n h ≫ (flipIso U K).hom.f n ≫
        (cechGodement U K).d n (n + 1) =
      (-1 : Int) ^ (a * (r + q)) •
        (tripleCechPart U K a r q n h +
          (-1 : Int) ^ a • tripleGodementPart U K a r q n h +
          (-1 : Int) ^ (a + r) • tripleKPart U K a r q n h) := by
  rw [← Category.assoc, alternateInject_flip, Preadditive.zsmul_comp, tripleInject_d]

theorem alternate_d_transport (K : RSheafComplex R T) (a r q n : Nat)
    (h : a + (r + q) = n) :
    alternateInject U K a r q n h ≫
        ((tripleBicomplex U K).flip.total (ComplexShape.up Nat)).d n (n + 1) ≫
          (flipIso U K).hom.f (n + 1) =
      (-1 : Int) ^ (a * (r + q)) •
        (tripleCechPart U K a r q n h +
          (-1 : Int) ^ a • tripleGodementPart U K a r q n h +
          (-1 : Int) ^ (a + r) • tripleKPart U K a r q n h) := by
  rw [← (flipIso U K).hom.comm]
  exact transported_d U K a r q n h

def restrictionResolved (K : RSheafComplex R T) :
    godementBicomplex K ⟶ resolvedColumn U K 0 :=
  HomologicalComplex₂.homMk (fun ⟨r, q⟩ => restrictionComponent U K r q)
    (by intro r s q _; exact (OrderedSections.augment_naturality U
      ((Godement.resolution (K.X q)).d r s)).symm)
    (by intro r q p _; exact (OrderedSections.augment_naturality U
      (((Godement.MonadResolution.complexFunctor
        (Godement.stalkMonad (ModuleCat R) T)).map (K.d q p)).f r)).symm)

def restrictionTotal (K : RSheafComplex R T) :
    RGamma K ⟶ (tripleBicomplex U K).X 0 :=
  HomologicalComplex₂.total.map (restrictionResolved U K) (ComplexShape.up Nat)

theorem restrictionTotal_delta (K : RSheafComplex R T) :
    restrictionTotal U K ≫ (tripleBicomplex U K).d 0 1 = 0 := by
  dsimp only [tripleBicomplex, CochainComplex.of]
  erw [CochainComplex.of_d]
  ext m : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q h
  simp only [HomologicalComplex.comp_f, restrictionTotal,
    HomologicalComplex₂.ιTotal_map_assoc, HomologicalComplex₂.ιTotal_map,
    HomologicalComplex.zero_f, comp_zero]
  rw [← Category.assoc]
  change (OrderedSections.augment U ((Godement.resolution (K.X q)).X r) ≫
    OrderedSections.delta U _ 0) ≫ _ = 0
  rw [OrderedSections.augment_delta, zero_comp]

def singleRow (K : RSheafComplex R T) :
    HomologicalComplex₂ (ModuleCat R) (ComplexShape.up Nat) (ComplexShape.up Nat) :=
  (HomologicalComplex.single (CochainComplex (ModuleCat R) Nat)
    (ComplexShape.up Nat) 0).obj (RGamma K)

def rowComparison (K : RSheafComplex R T) : singleRow K ⟶ tripleBicomplex U K :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨restrictionTotal U K, restrictionTotal_delta U K⟩

def comparison (K : RSheafComplex R T) : (singleRow K).flip ⟶ (tripleBicomplex U K).flip :=
  (HomologicalComplex₂.flipFunctor _ _ _).map (rowComparison U K)

abbrev Diagonal (m : Nat) := {p : Nat × Nat // p.1 + p.2 = m}

abbrev term (K : RSheafComplex R T) {m : Nat} (p : Diagonal m) : RSheaf R T :=
  (Godement.resolution (K.X p.val.2)).X p.val.1

def columnInclusion (K : RSheafComplex R T) (m : Nat) (p : Diagonal m) :
    OrderedSections.complex U (term K p) ⟶ ((tripleBicomplex U K).flip.X m) :=
  CochainComplex.ofHom (fun a =>
    (resolvedColumn U K a).ιTotal (ComplexShape.up Nat) p.val.1 p.val.2 m p.property) (by
      intro a
      dsimp only [HomologicalComplex₂.flip, tripleBicomplex,
        OrderedSections.complex, CochainComplex.of]
      erw [CochainComplex.of_d, CochainComplex.of_d]
      rw [HomologicalComplex₂.ιTotal_map]
      rfl)

def columnCofan (K : RSheafComplex R T) (m : Nat) :
    Cofan (fun p : Diagonal m => OrderedSections.complex U (term K p)) :=
  Cofan.mk _ (columnInclusion U K m)

def columnIsColimit (K : RSheafComplex R T) (m : Nat) : IsColimit (columnCofan U K m) := by
  apply HomologicalComplex.isColimitOfEval
  intro a
  refine (Cofan.isColimitMapCoconeEquiv
    (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up Nat) a) _
    (columnCofan U K m)).symm ?_
  exact coproductIsCoproduct (fun p : Diagonal m =>
    (OrderedSections.complex U (term K p)).X a)

def columnIso (K : RSheafComplex R T) (m : Nat) :
    (∐ fun p : Diagonal m => OrderedSections.complex U (term K p)) ≅
      (tripleBicomplex U K).flip.X m :=
  (coproductIsCoproduct _).coconePointUniqueUpToIso (columnIsColimit U K m)

def columnProductIso (K : RSheafComplex R T) (m a : Nat) :
    ((tripleBicomplex U K).flip.X m).X a ≅
      ∏ᶜ (fun J : FiniteOrderedCech.Index I a =>
        ∐ (fun p : Diagonal m => sections (term K p) (inter U J))) := by
  let e : (∀ p : Diagonal m, ∀ J : FiniteOrderedCech.Index I a,
      sections (term K p) (inter U J)) ≃ₗ[R]
      (∀ J : FiniteOrderedCech.Index I a, ∀ p : Diagonal m,
        sections (term K p) (inter U J)) :=
    { toFun := fun z J p => z p J
      invFun := fun z p J => z J p
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (biproduct.isoCoproduct
    (fun p : Diagonal m => ModuleCat.of R (OrderedSections.cochains U (term K p) a))).symm ≪≫
    ModuleCat.biproductIsoPi _ ≪≫ e.toModuleIso ≪≫
    (ModuleCat.piIsoPi (fun J : FiniteOrderedCech.Index I a =>
      ModuleCat.of R (∀ p : Diagonal m, sections (term K p) (inter U J)))).symm ≪≫
    Limits.Pi.mapIso (fun J => (ModuleCat.biproductIsoPi
      (fun p : Diagonal m => sections (term K p) (inter U J))).symm ≪≫
        biproduct.isoCoproduct _)

theorem columnIso_inclusion (K : RSheafComplex R T) (m : Nat) (p : Diagonal m) :
    Sigma.ι (fun p : Diagonal m => OrderedSections.complex U (term K p)) p ≫
      (columnIso U K m).hom = columnInclusion U K m p := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom _ _ (Discrete.mk p)

def singleColumnIso (K : RSheafComplex R T) (m : Nat) :
    ((singleRow K).flip.X m) ≅
      (HomologicalComplex.single (ModuleCat R) (ComplexShape.up Nat) 0).obj ((RGamma K).X m) :=
  HomologicalComplex.Hom.isoOfComponents (fun a => by
    by_cases h : a = 0
    · subst a
      exact Iso.refl _
    · exact ((HomologicalComplex.eval (ModuleCat R) (ComplexShape.up Nat) m).map_isZero
        (HomologicalComplex.isZero_single_obj_X _ 0 (RGamma K) a h)).isoZero ≪≫
          (HomologicalComplex.isZero_single_obj_X _ 0 ((RGamma K).X m) a h).isoZero.symm)
    (by
      intro a b h
      simp [singleRow, HomologicalComplex₂.flip, HomologicalComplex.single_obj_d])

def sourceColumnIso (K : RSheafComplex R T) (m : Nat) :
    (∐ fun p : Diagonal m =>
      (HomologicalComplex.single (ModuleCat R) (ComplexShape.up Nat) 0).obj
        (globalTerm K p.val.1 p.val.2)) ≅
      (singleRow K).flip.X m :=
  (PreservesCoproduct.iso
    (HomologicalComplex.single (ModuleCat R) (ComplexShape.up Nat) 0)
    (fun p : Diagonal m => globalTerm K p.val.1 p.val.2)).symm ≪≫
      (singleColumnIso K m).symm

theorem finiteAugmentation_quasiIso (K : RSheafComplex R T) (m : Nat) :
    QuasiIso (Limits.Sigma.map (fun p : Diagonal m => augmentation U (term K p))) := by
  rw [quasiIso_iff]
  intro a
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up Nat) a
  let S := fun p : Diagonal m =>
    (HomologicalComplex.single (ModuleCat R) (ComplexShape.up Nat) 0).obj
      (globalTerm K p.val.1 p.val.2)
  let D := fun p : Diagonal m => OrderedSections.complex U (term K p)
  have h (p : Diagonal m) : QuasiIso (augmentation U (term K p)) :=
    augmentation_quasiIso U (K.X p.val.2) p.val.1
  have h' (p : Diagonal m) : IsIso (H.map (augmentation U (term K p))) := by
    have := h p
    change IsIso (HomologicalComplex.homologyMap (augmentation U (term K p)) a)
    infer_instance
  have eq : H.map (Limits.Sigma.map (fun p : Diagonal m => augmentation U (term K p))) =
      inv (sigmaComparison H S) ≫
        Limits.Sigma.map (fun p : Diagonal m => H.map (augmentation U (term K p))) ≫
          sigmaComparison H D := by
    apply (cancel_epi (sigmaComparison H S)).mp
    apply Sigma.hom_ext
    intro p
    simp only [IsIso.hom_inv_id_assoc]
    rw [ι_comp_sigmaComparison_assoc, ← H.map_comp, Limits.Sigma.ι_map, H.map_comp,
      Limits.Sigma.ι_map_assoc, ι_comp_sigmaComparison]
  change IsIso (H.map _)
  rw [eq]
  infer_instance

theorem comparison_f_zero (K : RSheafComplex R T) (m : Nat) :
    ((comparison U K).f m).f 0 = (restrictionTotal U K).f m := by
  change ((rowComparison U K).f 0).f m = _
  rw [rowComparison, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]

theorem sourceColumnIso_inclusion (K : RSheafComplex R T) (m : Nat) (p : Diagonal m) :
    Sigma.ι (fun p : Diagonal m =>
      (HomologicalComplex.single (ModuleCat R) (ComplexShape.up Nat) 0).obj
        (globalTerm K p.val.1 p.val.2)) p ≫ (sourceColumnIso K m).hom =
      (HomologicalComplex.single (ModuleCat R) (ComplexShape.up Nat) 0).map
        (rgInject K p.val.1 p.val.2 m p.property) ≫ (singleColumnIso K m).inv := by
  simp [sourceColumnIso, rgInject, PreservesCoproduct.inv_hom,
    ι_comp_sigmaComparison_assoc]
  rfl

theorem comparison_column_identification (K : RSheafComplex R T) (m : Nat) :
    (sourceColumnIso K m).hom ≫ (comparison U K).f m =
      Limits.Sigma.map (fun p : Diagonal m => augmentation U (term K p)) ≫
        (columnIso U K m).hom := by
  apply Sigma.hom_ext
  intro p
  rw [← Category.assoc, sourceColumnIso_inclusion, Category.assoc,
    Limits.Sigma.ι_map_assoc, columnIso_inclusion]
  apply HomologicalComplex.Hom.ext
  funext a
  cases a with
  | zero =>
    simp only [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
      CochainComplex.single₀ObjXSelf, augmentation_f_zero]
    change rgInject K p.val.1 p.val.2 m p.property ≫
      (singleColumnIso K m).inv.f 0 ≫ ((comparison U K).f m).f 0 = _
    rw [comparison_f_zero]
    change rgInject K p.val.1 p.val.2 m p.property ≫ (𝟙 _) ≫
      (restrictionTotal U K).f m = _
    rw [Category.id_comp]
    unfold rgInject restrictionTotal
    rw [HomologicalComplex₂.ιTotal_map]
    rfl
  | succ a =>
    exact (HomologicalComplex.isZero_single_obj_X _ 0 _ (a + 1) (by omega)).eq_of_src _ _

theorem comparison_column_quasiIso (K : RSheafComplex R T) (m : Nat) :
    QuasiIso ((comparison U K).f m) := by
  have := finiteAugmentation_quasiIso U K m
  have h : QuasiIso
      (Limits.Sigma.map (fun p : Diagonal m => augmentation U (term K p)) ≫
        (columnIso U K m).hom) := inferInstance
  rw [← comparison_column_identification] at h
  exact (quasiIso_iff_comp_left (sourceColumnIso K m).hom ((comparison U K).f m)).mp h

theorem comparison_total_quasiIso (K : RSheafComplex R T) :
    QuasiIso (HomologicalComplex₂.total.map (comparison U K) (ComplexShape.up Nat)) :=
  Godement.totalMap_quasiIso_of_vertical _ _ _ (comparison_column_quasiIso U K)

private theorem inclusion_d
    (B : HomologicalComplex₂ (ModuleCat R) (ComplexShape.up Nat) (ComplexShape.up Nat))
    (a m n : Nat) (h : a + m = n) :
    B.ιTotal (ComplexShape.up Nat) a m n h ≫ (B.total (ComplexShape.up Nat)).d n (n + 1) =
      (B.d a (a + 1)).f m ≫ B.ιTotal (ComplexShape.up Nat) (a + 1) m (n + 1) (by
        change a + 1 + m = n + 1
        omega) +
      (-1 : Int) ^ a • ((B.X a).d m (m + 1) ≫
        B.ιTotal (ComplexShape.up Nat) a (m + 1) (n + 1) (by
          change a + (m + 1) = n + 1
          omega)) := by
  change _ ≫ (B.D₁ _ _ _ + B.D₂ _ _ _) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ _ (show a + 1 = a + 1 from rfl) m (n + 1) (by
        change a + 1 + m = n + 1
        omega),
    HomologicalComplex₂.d₂_eq _ _ a (show m + 1 = m + 1 from rfl) (n + 1) (by
          change a + (m + 1) = n + 1
          omega)]
  change (1 : Intˣ) • _ + (-1 : Intˣ) ^ a • _ = _
  simp only [one_smul, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

theorem column_horizontal (K : RSheafComplex R T) (a r q m : Nat) (h : r + q = m) :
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
            ((resolvedColumn U K a).total (ComplexShape.up Nat)).X (m + 1)) := by
  exact inclusion_d (resolvedColumn U K a) r q m h

theorem column_vertical (K : RSheafComplex R T) (m a : Nat) (p : Diagonal m) :
    (columnInclusion U K m p).f a ≫ ((tripleBicomplex U K).flip.X m).d a (a + 1) =
      OrderedSections.delta U (term K p) a ≫ (columnInclusion U K m p).f (a + 1) := by
  have h := (columnInclusion U K m p).comm a (a + 1)
  dsimp only [OrderedSections.complex, CochainComplex.of] at h
  erw [CochainComplex.of_d] at h
  exact h

def sourceEmbedding (K : RSheafComplex R T) :
    RGamma K ⟶ (singleRow K).total (ComplexShape.up Nat) :=
  CochainComplex.ofHom (fun n =>
    (singleRow K).ιTotal (ComplexShape.up Nat) 0 n n (Nat.zero_add n)) (by
      intro n
      rw [inclusion_d]
      simp [singleRow, HomologicalComplex.single_obj_d])

def sourceRetraction (K : RSheafComplex R T) (n : Nat) :
    ((singleRow K).total (ComplexShape.up Nat)).X n ⟶ (RGamma K).X n :=
  (singleRow K).totalDesc (fun a m h => if ha : a = 0 then by
    subst a
    exact ((RGamma K).XIsoOfEq (by simpa using h)).hom
    else 0)

theorem sourceEmbedding_retraction (K : RSheafComplex R T) (n : Nat) :
    (sourceEmbedding K).f n ≫ sourceRetraction K n = 𝟙 _ := by
  change (singleRow K).ιTotal _ 0 n n _ ≫ (singleRow K).totalDesc _ = _
  rw [HomologicalComplex₂.ι_totalDesc]
  simp

theorem sourceRetraction_embedding (K : RSheafComplex R T) (n : Nat) :
    sourceRetraction K n ≫ (sourceEmbedding K).f n = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a m h
  change (singleRow K).ιTotal _ a m n h ≫ (singleRow K).totalDesc _ ≫ _ = _
  rw [HomologicalComplex₂.ι_totalDesc_assoc]
  by_cases ha : a = 0
  · subst a
    have hm : m = n := by simpa using h
    subst m
    simp only [sourceEmbedding, CochainComplex.ofHom, dite_true,
      HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact ((HomologicalComplex.eval (ModuleCat R) (ComplexShape.up Nat) m).map_isZero
      (HomologicalComplex.isZero_single_obj_X _ 0 (RGamma K) a ha)).eq_of_src _ _

theorem sourceEmbedding_isIso (K : RSheafComplex R T) : IsIso (sourceEmbedding K) := by
  have (n : Nat) : IsIso ((sourceEmbedding K).f n) :=
    ⟨⟨sourceRetraction K n, sourceEmbedding_retraction K n, sourceRetraction_embedding K n⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

def transportedComparison (K : RSheafComplex R T) : RGamma K ⟶ cechGodement U K :=
  sourceEmbedding K ≫ ((singleRow K).totalFlipIso (ComplexShape.up Nat)).inv ≫
    HomologicalComplex₂.total.map (comparison U K) (ComplexShape.up Nat) ≫ (flipIso U K).hom

theorem transportedComparison_eq (K : RSheafComplex R T) :
    transportedComparison U K = godementRestriction U K := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (singleRow K).ιTotal (ComplexShape.up Nat) 0 n n _ ≫
    ((singleRow K).totalFlipIso (ComplexShape.up Nat)).inv.f n ≫
      (HomologicalComplex₂.total.map (comparison U K) (ComplexShape.up Nat)).f n ≫
        (flipIso U K).hom.f n = _
  rw [HomologicalComplex₂.ιTotal_totalFlipIso_f_inv_assoc]
  simp only [show ComplexShape.σ (ComplexShape.up Nat) (ComplexShape.up Nat)
      (ComplexShape.up Nat) 0 n = 1 by change (-1 : Units Int) ^ (0 * n) = 1; simp,
    one_smul]
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  rw [comparison_f_zero, flip_component]
  simp only [zero_mul, pow_zero, one_smul]
  rfl

theorem transportedComparison_quasiIso (K : RSheafComplex R T) :
    QuasiIso (transportedComparison U K) := by
  have := sourceEmbedding_isIso K
  have := comparison_total_quasiIso U K
  unfold transportedComparison
  infer_instance

end GodementRestriction
theorem godementRestriction_isQIso (U : FinOpenCover T I) (K : RSheafComplex R T) :
    QuasiIso (godementRestriction U K) := by
  rw [← GodementRestriction.transportedComparison_eq U K]
  exact GodementRestriction.transportedComparison_quasiIso U K

end Projective.GeometricCohomology
