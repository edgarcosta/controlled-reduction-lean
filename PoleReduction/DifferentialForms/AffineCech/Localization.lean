import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Category.ModuleCat.Localization
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.CategoryTheory.Limits.FormalCoproducts.ExtraDegeneracy
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Principal-cover Cech complexes

The terms retain every tuple, including repeated labels.
The augmentation uses restriction of sections of the tilde module.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry PrimeSpectrum

namespace Projective.GeometricCohomology.AffineCech

universe u
variable {A : CommRingCat.{u}} {n : Nat}

abbrev principalPresheaf (V : ModuleCat.{u} A) :
    (TopologicalSpace.Opens (PrimeSpectrum A))ᵒᵖ ⥤ ModuleCat.{u} A :=
  (modulesSpecToSheaf.obj (tilde V)).obj

def principalCech (V : ModuleCat.{u} A) (f : Fin n → A) :
    CochainComplex (ModuleCat.{u} A) ℕ :=
  (cechComplexFunctor (fun i => basicOpen (f i))).obj (principalPresheaf V)

abbrev principalTupleOpen (f : Fin n → A) {q : Nat} (t : Fin (q + 1) → Fin n) :=
  ∏ᶜ (fun j => basicOpen (f (t j)))

def principalCechAugmentation (V : ModuleCat.{u} A) (g : A) (f : Fin n → A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    (principalPresheaf V).obj (op (basicOpen g)) ⟶ (principalCech V f).X 0 :=
  Pi.lift fun t => (principalPresheaf V).map
    (homOfLE ((leOfHom (Pi.π (fun j => basicOpen (f (t j))) 0)).trans (hle (t 0)))).op

lemma principalCechAugmentation_π (V : ModuleCat.{u} A) (g : A) (f : Fin n → A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) (t : Fin 1 → Fin n) :
    principalCechAugmentation V g f hle ≫
      Pi.π (fun t : Fin 1 → Fin n =>
        (principalPresheaf V).obj (op (principalTupleOpen f t))) t =
    (principalPresheaf V).map
      (homOfLE ((leOfHom (Pi.π (fun j => basicOpen (f (t j))) 0)).trans (hle (t 0)))).op :=
  Pi.lift_comp_π _ _

def principalCechCoface (V : ModuleCat.{u} A) (f : Fin n → A) (q : Nat)
    (k : Fin (q + 2)) : (principalCech V f).X q ⟶ (principalCech V f).X (q + 1) :=
  Pi.lift fun t => Pi.π _ (t ∘ k.succAbove) ≫
    (principalPresheaf V).map (Pi.lift fun j =>
      Pi.π (fun j => basicOpen (f (t j))) (k.succAbove j)).op

set_option backward.isDefEq.respectTransparency false in
lemma principalCech_d (V : ModuleCat.{u} A) (f : Fin n → A) (q : Nat) :
    (principalCech V f).d q (q + 1) =
      ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val • principalCechCoface V f q k := by
  unfold principalCech cechComplexFunctor Limits.FormalCoproduct.cochainComplexFunctor
  dsimp only [Functor.comp_obj, AlgebraicTopology.alternatingCofaceMapComplex,
    AlgebraicTopology.AlternatingCofaceMapComplex.obj]
  rw [CochainComplex.of_d]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma principalCechAugmentation_d (V : ModuleCat.{u} A) (g : A) (f : Fin n → A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    principalCechAugmentation V g f hle ≫ (principalCech V f).d 0 1 = 0 := by
  rw [principalCech_d]
  apply Pi.hom_ext
  intro t
  simp only [principalCechCoface, principalCechAugmentation]
  simp only [Functor.rightOp_obj, FormalCoproduct.cech_obj, Nat.reduceAdd, Int.reduceNeg,
    Fin.sum_univ_two, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero,
    one_smul, Nat.mod_succ, pow_one, neg_smul, Preadditive.comp_add,
    Preadditive.comp_neg, Preadditive.add_comp, Category.assoc, Preadditive.neg_comp,
    zero_comp, Pi.lift_comp_π, Pi.lift_comp_π_assoc, ← Functor.map_comp, ← op_comp]
  exact add_neg_eq_zero.mpr (congrArg (principalPresheaf V).map (Subsingleton.elim _ _))

def principalAugmentedCech (V : ModuleCat.{u} A) (g : A) (f : Fin n → A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    CochainComplex (ModuleCat.{u} A) ℕ :=
  (principalCech V f).augment (principalCechAugmentation V g f hle)
    (principalCechAugmentation_d V g f hle)

def principalTupleProduct (f : Fin n → A) {q : Nat} (t : Fin (q + 1) → Fin n) : A :=
  Finset.univ.prod fun j => f (t j)

lemma basicOpen_principalTupleProduct (f : Fin n → A) {q : Nat}
    (t : Fin (q + 1) → Fin n) :
    basicOpen (principalTupleProduct f t) = ⨅ j, basicOpen (f (t j)) := by
  classical
  have h (s : Finset (Fin (q + 1))) :
      basicOpen (s.prod fun j => f (t j)) = ⨅ j ∈ s, basicOpen (f (t j)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, basicOpen_mul, ih, Finset.iInf_insert]
  simpa [principalTupleProduct] using h Finset.univ

def principalTupleOpenIso (f : Fin n → A) {q : Nat} (t : Fin (q + 1) → Fin n) :
    principalTupleOpen f t ≅ basicOpen (principalTupleProduct f t) :=
  limit.isoLimitCone ⟨_, Preorder.isLimitIInf (fun j => basicOpen (f (t j)))⟩ ≪≫
    eqToIso (basicOpen_principalTupleProduct f t).symm

def principalSectionLocalizationIso (V : ModuleCat.{u} A) (a : A) :
    (principalPresheaf V).obj (op (basicOpen a)) ≅
      ModuleCat.of A (LocalizedModule (Submonoid.powers a) V) :=
  (IsLocalizedModule.linearEquiv (Submonoid.powers a)
    (tilde.toOpen V (basicOpen a)).hom (LocalizedModule.mkLinearMap _ V)).toModuleIso

lemma principalSectionLocalizationIso_toOpen (V : ModuleCat.{u} A) (a : A) :
    tilde.toOpen V (basicOpen a) ≫ (principalSectionLocalizationIso V a).hom =
      ModuleCat.ofHom (LocalizedModule.mkLinearMap (Submonoid.powers a) V) := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext (IsLocalizedModule.linearEquiv_apply (Submonoid.powers a)
    (tilde.toOpen V (basicOpen a)).hom (LocalizedModule.mkLinearMap _ V))

def principalTupleLocalizationIso (V : ModuleCat.{u} A) (f : Fin n → A)
    {q : Nat} (t : Fin (q + 1) → Fin n) :
    (principalPresheaf V).obj (op (principalTupleOpen f t)) ≅
      ModuleCat.of A (LocalizedModule (Submonoid.powers (principalTupleProduct f t)) V) :=
  (principalPresheaf V).mapIso (principalTupleOpenIso f t).symm.op ≪≫
    principalSectionLocalizationIso V (principalTupleProduct f t)

def principalCechDegreeIso (V : ModuleCat.{u} A) (f : Fin n → A) (q : Nat) :
    (principalCech V f).X q ≅
      ModuleCat.of A (∀ t : Fin (q + 1) → Fin n,
        LocalizedModule (Submonoid.powers (Finset.univ.prod fun j => f (t j))) V) :=
  Pi.mapIso (principalTupleLocalizationIso V f) ≪≫ ModuleCat.piIsoPi _

set_option backward.isDefEq.respectTransparency false in
lemma principalTupleLocalizationIso_toOpen (V : ModuleCat.{u} A) (f : Fin n → A)
    {q : Nat} (t : Fin (q + 1) → Fin n) :
    tilde.toOpen V (principalTupleOpen f t) ≫ (principalTupleLocalizationIso V f t).hom =
      ModuleCat.ofHom
        (LocalizedModule.mkLinearMap (Submonoid.powers (principalTupleProduct f t)) V) := by
  change tilde.toOpen V (principalTupleOpen f t) ≫
    ((principalPresheaf V).map (principalTupleOpenIso f t).inv.op ≫
      (principalSectionLocalizationIso V (principalTupleProduct f t)).hom) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun h => h ≫ (principalSectionLocalizationIso V
      (principalTupleProduct f t)).hom)
      (tilde.toOpen_res V (principalTupleOpen f t)
        (basicOpen (principalTupleProduct f t)) (principalTupleOpenIso f t).inv)).trans
      (principalSectionLocalizationIso_toOpen V (principalTupleProduct f t)))

abbrev principalCechTupleProjection (V : ModuleCat.{u} A) (f : Fin n → A) (q : Nat)
    (t : Fin (q + 1) → Fin n) :
    (principalCech V f).X q ⟶ (principalPresheaf V).obj (op (principalTupleOpen f t)) :=
  Pi.π _ t

set_option backward.isDefEq.respectTransparency false in
lemma principalCechDegreeIso_projection (V : ModuleCat.{u} A) (f : Fin n → A) (q : Nat)
    (t : Fin (q + 1) → Fin n) :
    (principalCechDegreeIso V f q).hom ≫ ModuleCat.ofHom (LinearMap.proj t) =
      principalCechTupleProjection V f q t ≫ (principalTupleLocalizationIso V f t).hom := by
  change (Pi.mapIso (principalTupleLocalizationIso V f) ≪≫ ModuleCat.piIsoPi _).hom ≫
    ModuleCat.ofHom (LinearMap.proj t) = _
  dsimp only [Iso.trans_hom]
  rw [Category.assoc, ModuleCat.piIsoPi_hom_ker_subtype]
  exact Pi.map_π (fun t => (principalTupleLocalizationIso V f t).hom) t

def principalCechSource (V : ModuleCat.{u} A) (f : Fin n → A) (q : Nat) :
    V ⟶ (principalCech V f).X q :=
  Pi.lift fun t => tilde.toOpen V (principalTupleOpen f t)

set_option backward.isDefEq.respectTransparency false in
lemma principalCechSource_degree (V : ModuleCat.{u} A) (f : Fin n → A) (q : Nat)
    (t : Fin (q + 1) → Fin n) :
    principalCechSource V f q ≫ (principalCechDegreeIso V f q).hom ≫
      ModuleCat.ofHom (LinearMap.proj t) =
    ModuleCat.ofHom
      (LocalizedModule.mkLinearMap (Submonoid.powers (principalTupleProduct f t)) V) := by
  rw [principalCechDegreeIso_projection]
  change (Pi.lift fun t => tilde.toOpen V (principalTupleOpen f t)) ≫
    Pi.π _ t ≫ (principalTupleLocalizationIso V f t).hom = _
  simpa only [principalCechSource, principalCechTupleProjection, Pi.lift_comp_π_assoc] using
    principalTupleLocalizationIso_toOpen V f t

def principalGlobalSectionsIso (V : ModuleCat.{u} A) :
    V ≅ (principalPresheaf V).obj (op (basicOpen (1 : A))) :=
  tilde.isoTop V ≪≫ (principalPresheaf V).mapIso (eqToIso (basicOpen_one (R := A))).op

lemma principalGlobalSectionsIso_hom (V : ModuleCat.{u} A) :
    (principalGlobalSectionsIso V).hom = tilde.toOpen V (basicOpen (1 : A)) :=
  tilde.toOpen_res V ⊤ (basicOpen 1) (eqToHom basicOpen_one)

set_option backward.isDefEq.respectTransparency false in
lemma principalCechAugmentation_source (V : ModuleCat.{u} A) (g : A) (f : Fin n → A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    tilde.toOpen V (basicOpen g) ≫ principalCechAugmentation V g f hle =
      principalCechSource V f 0 := by
  change tilde.toOpen V (basicOpen g) ≫
    (Pi.lift fun t : Fin 1 → Fin n => (principalPresheaf V).map
      (homOfLE ((leOfHom (Pi.π (fun j => basicOpen (f (t j))) 0)).trans (hle (t 0)))).op) =
    Pi.lift (fun t : Fin 1 → Fin n => tilde.toOpen V (principalTupleOpen f t))
  apply Pi.hom_ext
  intro t
  simp only [Category.assoc, Pi.lift_comp_π]
  exact tilde.toOpen_res V _ _ _

lemma principalCechAugmentation_global (V : ModuleCat.{u} A) (f : Fin n → A) :
    (principalGlobalSectionsIso V).hom ≫
      principalCechAugmentation V 1 f (fun _ => by simp) = principalCechSource V f 0 := by
  rw [principalGlobalSectionsIso_hom]
  exact principalCechAugmentation_source V 1 f _

lemma principalCechAugmentation_global_degree (V : ModuleCat.{u} A) (f : Fin n → A)
    (t : Fin 1 → Fin n) (v : V) :
    (principalCechDegreeIso V f 0).hom
      (principalCechAugmentation V 1 f (fun _ => by simp)
        ((principalGlobalSectionsIso V).hom v)) t =
      LocalizedModule.mkLinearMap (Submonoid.powers (principalTupleProduct f t)) V v := by
  have h := principalCechSource_degree V f 0 t
  rw [← principalCechAugmentation_global] at h
  exact congrArg (fun k => k.hom v) h

lemma principalLocalizationUnits (V : ModuleCat.{u} A) {a b : A} (h : a ∣ b)
    (s : Submonoid.powers a) :
    IsUnit (algebraMap A (Module.End A (LocalizedModule (Submonoid.powers b) V)) s) := by
  obtain ⟨_, k, rfl⟩ := s
  rw [map_pow]
  apply IsUnit.pow
  rw [← (Algebra.lsmul A (A := Localization (Submonoid.powers b)) A
    (LocalizedModule (Submonoid.powers b) V)).commutes]
  exact (IsLocalization.Away.isUnit_of_dvd b
    (S := Localization (Submonoid.powers b)) h).map _

def principalLocalizationMap (V : ModuleCat.{u} A) {a b : A} (h : a ∣ b) :
    LocalizedModule (Submonoid.powers a) V →ₗ[A]
      LocalizedModule (Submonoid.powers b) V :=
  LocalizedModule.lift (Submonoid.powers a) (LocalizedModule.mkLinearMap _ V)
    (principalLocalizationUnits V h)

lemma principalLocalizationMap_source (V : ModuleCat.{u} A) {a b : A} (h : a ∣ b) :
    (principalLocalizationMap V h).comp (LocalizedModule.mkLinearMap _ V) =
      LocalizedModule.mkLinearMap _ V :=
  LocalizedModule.lift_comp _ _ _

lemma principalLocalizationMap_fraction (V : ModuleCat.{u} A) {a b : A} (h : a ∣ b)
    (v : V) (s : Submonoid.powers a) :
    principalLocalizationMap V h (LocalizedModule.mk v s) =
      (principalLocalizationUnits V h s).unit⁻¹.val
        (LocalizedModule.mkLinearMap (Submonoid.powers b) V v) :=
  LocalizedModule.lift_mk _ _ _ _ _

lemma principalLocalizationMap_unique (V : ModuleCat.{u} A) {a b : A} (h : a ∣ b)
    (l : LocalizedModule (Submonoid.powers a) V →ₗ[A]
      LocalizedModule (Submonoid.powers b) V)
    (hl : l.comp (LocalizedModule.mkLinearMap _ V) = LocalizedModule.mkLinearMap _ V) :
    principalLocalizationMap V h = l :=
  LocalizedModule.lift_unique _ _ _ _ hl

lemma principalLocalizationMap_comp (V : ModuleCat.{u} A) {a b c : A}
    (hab : a ∣ b) (hbc : b ∣ c) :
    (principalLocalizationMap V hbc).comp (principalLocalizationMap V hab) =
      principalLocalizationMap V (hab.trans hbc) := by
  symm
  apply principalLocalizationMap_unique
  rw [LinearMap.comp_assoc, principalLocalizationMap_source, principalLocalizationMap_source]

lemma principalTupleProduct_delete_dvd (f : Fin n → A) {q : Nat}
    (t : Fin (q + 2) → Fin n) (k : Fin (q + 2)) :
    principalTupleProduct f (t ∘ k.succAbove) ∣ principalTupleProduct f t := by
  dsimp [principalTupleProduct]
  rw [Fin.prod_univ_succAbove (fun j => f (t j)) k]
  exact dvd_mul_left _ _

set_option backward.isDefEq.respectTransparency false in
lemma principalSectionLocalizationIso_restriction (V : ModuleCat.{u} A)
    {a b : A} (h : a ∣ b) (hle : basicOpen b ≤ basicOpen a) :
    (principalPresheaf V).map (homOfLE hle).op ≫
      (principalSectionLocalizationIso V b).hom =
      (principalSectionLocalizationIso V a).hom ≫
        ModuleCat.ofHom (principalLocalizationMap V h) := by
  apply ModuleCat.hom_ext
  apply IsLocalizedModule.ext (Submonoid.powers a) (tilde.toOpen V (basicOpen a)).hom
    (principalLocalizationUnits V h)
  change ((tilde.toOpen V (basicOpen a) ≫
    (principalPresheaf V).map (homOfLE hle).op) ≫
      (principalSectionLocalizationIso V b).hom).hom =
    ((tilde.toOpen V (basicOpen a) ≫ (principalSectionLocalizationIso V a).hom) ≫
      ModuleCat.ofHom (principalLocalizationMap V h)).hom
  rw [tilde.toOpen_res, principalSectionLocalizationIso_toOpen,
    principalSectionLocalizationIso_toOpen]
  exact (principalLocalizationMap_source V h).symm

lemma principalBasicOpen_le_of_dvd {a b : A} (h : a ∣ b) :
    basicOpen b ≤ basicOpen a := by
  obtain ⟨c, rfl⟩ := h
  exact basicOpen_mul_le_left _ _

set_option backward.isDefEq.respectTransparency false in
lemma principalTupleLocalizationIso_coface (V : ModuleCat.{u} A) (f : Fin n → A)
    {q : Nat} (t : Fin (q + 2) → Fin n) (k : Fin (q + 2)) :
    (principalPresheaf V).map (Pi.lift (fun j =>
      Pi.π (fun j => basicOpen (f (t j))) (k.succAbove j))).op ≫
        (principalTupleLocalizationIso V f t).hom =
    (principalTupleLocalizationIso V f (t ∘ k.succAbove)).hom ≫
      ModuleCat.ofHom (principalLocalizationMap V (principalTupleProduct_delete_dvd f t k)) := by
  let a := principalTupleProduct f (t ∘ k.succAbove)
  let b := principalTupleProduct f t
  let h : a ∣ b := principalTupleProduct_delete_dvd f t k
  let r : basicOpen b ⟶ basicOpen a := homOfLE (principalBasicOpen_le_of_dvd h)
  let c : principalTupleOpen f t ⟶ principalTupleOpen f (t ∘ k.succAbove) :=
    Pi.lift fun j => Pi.π (fun j => basicOpen (f (t j))) (k.succAbove j)
  let P := principalPresheaf V
  change P.map c.op ≫ (P.map (principalTupleOpenIso f t).inv.op ≫
    (principalSectionLocalizationIso V b).hom) =
    (P.map (principalTupleOpenIso f (t ∘ k.succAbove)).inv.op ≫
      (principalSectionLocalizationIso V a).hom) ≫ ModuleCat.ofHom (principalLocalizationMap V h)
  rw [Category.assoc, ← principalSectionLocalizationIso_restriction V h
    (principalBasicOpen_le_of_dvd h), ← Category.assoc, ← Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun l => P.map l ≫ (principalSectionLocalizationIso V b).hom)
    (Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
lemma principalCech_d_localization (V : ModuleCat.{u} A) (f : Fin n → A) (q : Nat)
    (t : Fin (q + 2) → Fin n) :
    (principalCech V f).d q (q + 1) ≫ (principalCechDegreeIso V f (q + 1)).hom ≫
      ModuleCat.ofHom (LinearMap.proj t) =
    ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
      ((principalCechDegreeIso V f q).hom ≫
        ModuleCat.ofHom (LinearMap.proj (t ∘ k.succAbove)) ≫
        ModuleCat.ofHom (principalLocalizationMap V (principalTupleProduct_delete_dvd f t k))) := by
  simp only [principalCechDegreeIso_projection, principalCech_d, Preadditive.sum_comp,
    Preadditive.zsmul_comp]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  change (Pi.lift (fun t : Fin (q + 2) → Fin n => _)) ≫ Pi.π _ t ≫ _ = _
  rw [Pi.lift_comp_π_assoc, Category.assoc, principalTupleLocalizationIso_coface]
  rw [← Category.assoc, ← principalCechDegreeIso_projection, Category.assoc]

def principalCechMap {V W : ModuleCat.{u} A} (l : V ⟶ W) (f : Fin n → A) :
    principalCech V f ⟶ principalCech W f :=
  (cechComplexFunctor (fun i => basicOpen (f i))).map
    (modulesSpecToSheaf.map (tilde.map l)).hom

lemma principalCechMap_d {V W : ModuleCat.{u} A} (l : V ⟶ W) (f : Fin n → A)
    (q : Nat) :
    (principalCechMap l f).f q ≫ (principalCech W f).d q (q + 1) =
      (principalCech V f).d q (q + 1) ≫ (principalCechMap l f).f (q + 1) :=
  (principalCechMap l f).comm q (q + 1)

set_option backward.isDefEq.respectTransparency false in
lemma principalSectionLocalizationIso_naturality {V W : ModuleCat.{u} A} (l : V ⟶ W)
    (a : A) :
    (modulesSpecToSheaf.map (tilde.map l)).hom.app (op (basicOpen a)) ≫
        (principalSectionLocalizationIso W a).hom =
      (principalSectionLocalizationIso V a).hom ≫ ModuleCat.ofHom
        (IsLocalizedModule.map (Submonoid.powers a) (LocalizedModule.mkLinearMap _ V)
          (LocalizedModule.mkLinearMap _ W) l.hom) := by
  apply ModuleCat.hom_ext
  apply IsLocalizedModule.ext (Submonoid.powers a) (tilde.toOpen V (basicOpen a)).hom
    (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap (Submonoid.powers a) W))
  change ((tilde.toOpen V (basicOpen a) ≫
    (modulesSpecToSheaf.map (tilde.map l)).hom.app _) ≫
      (principalSectionLocalizationIso W a).hom).hom =
    ((tilde.toOpen V (basicOpen a) ≫ (principalSectionLocalizationIso V a).hom) ≫
      ModuleCat.ofHom (IsLocalizedModule.map (Submonoid.powers a)
        (LocalizedModule.mkLinearMap _ V) (LocalizedModule.mkLinearMap _ W) l.hom)).hom
  rw [tilde.toOpen_map_app, Category.assoc, principalSectionLocalizationIso_toOpen,
    principalSectionLocalizationIso_toOpen]
  exact (IsLocalizedModule.map_comp (Submonoid.powers a)
    (LocalizedModule.mkLinearMap _ V) (LocalizedModule.mkLinearMap _ W) l.hom).symm

set_option backward.isDefEq.respectTransparency false in
lemma principalTupleLocalizationIso_naturality {V W : ModuleCat.{u} A} (l : V ⟶ W)
    (f : Fin n → A) {q : Nat} (t : Fin (q + 1) → Fin n) :
    (modulesSpecToSheaf.map (tilde.map l)).hom.app (op (principalTupleOpen f t)) ≫
        (principalTupleLocalizationIso W f t).hom =
      (principalTupleLocalizationIso V f t).hom ≫ ModuleCat.ofHom
        (IsLocalizedModule.map (Submonoid.powers (principalTupleProduct f t))
          (LocalizedModule.mkLinearMap _ V) (LocalizedModule.mkLinearMap _ W) l.hom) := by
  let e := (modulesSpecToSheaf.map (tilde.map l)).hom
  let r := (principalTupleOpenIso f t).inv.op
  change e.app _ ≫ ((principalPresheaf W).map r ≫ _) =
    ((principalPresheaf V).map r ≫ _) ≫ _
  rw [← Category.assoc, ← e.naturality r, Category.assoc,
    principalSectionLocalizationIso_naturality, ← Category.assoc]

lemma principalCechMap_f {V W : ModuleCat.{u} A} (l : V ⟶ W) (f : Fin n → A)
    (q : Nat) :
    (principalCechMap l f).f q = Limits.Pi.map (fun t : Fin (q + 1) → Fin n =>
      (modulesSpecToSheaf.map (tilde.map l)).hom.app (op (principalTupleOpen f t))) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma principalCechAugmentation_naturality {V W : ModuleCat.{u} A} (l : V ⟶ W)
    (g : A) (f : Fin n → A) (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    (modulesSpecToSheaf.map (tilde.map l)).hom.app (op (basicOpen g)) ≫
      principalCechAugmentation W g f hle =
    principalCechAugmentation V g f hle ≫ (principalCechMap l f).f 0 := by
  let P := principalPresheaf V
  let Q := principalPresheaf W
  let e : P ⟶ Q := (modulesSpecToSheaf.map (tilde.map l)).hom
  let r (t : Fin 1 → Fin n) : principalTupleOpen f t ⟶ basicOpen g :=
    homOfLE ((leOfHom (Pi.π (fun j => basicOpen (f (t j))) 0)).trans (hle (t 0)))
  change e.app _ ≫ Pi.lift (fun t => Q.map (r t).op) =
    Pi.lift (fun t => P.map (r t).op) ≫ Limits.Pi.map (fun t => e.app _)
  apply Pi.hom_ext
  intro t
  simp only [Category.assoc, Pi.lift_comp_π, Pi.map_π, Pi.lift_comp_π_assoc]
  exact (e.naturality (r t).op).symm

def principalLocalizationProductIso (g : A) {ι : Type} [Finite ι]
    (W : ι → ModuleCat.{u} A) :
    (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).obj (∏ᶜ W) ≅
      ∏ᶜ (fun i => (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).obj (W i)) :=
  PreservesProduct.iso (ModuleCat.localizedModuleFunctor (Submonoid.powers g)) W

lemma exact_of_unitIdeal_localizations (f : Fin n → A)
    (hcover : Ideal.span (Set.range f) = ⊤) (S : ShortComplex (ModuleCat.{u} A))
    (hlocal : ∀ i,
      (S.map (ModuleCat.localizedModuleFunctor (Submonoid.powers (f i)))).Exact) :
    S.Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  apply exact_of_isLocalized_span (Set.range f) hcover
    (fun r => S.X₁.localizedModule (Submonoid.powers r.1))
    (fun r => S.X₁.localizedModuleMkLinearMap (Submonoid.powers r.1))
    (fun r => S.X₂.localizedModule (Submonoid.powers r.1))
    (fun r => S.X₂.localizedModuleMkLinearMap (Submonoid.powers r.1))
    (fun r => S.X₃.localizedModule (Submonoid.powers r.1))
    (fun r => S.X₃.localizedModuleMkLinearMap (Submonoid.powers r.1))
  intro r
  obtain ⟨i, hi⟩ := r.2
  rw [← hi]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hlocal i)

def principalIteratedLocalizationRawEquiv (V : ModuleCat.{u} A) (a g : A) :
    LocalizedModule (Submonoid.powers g) (LocalizedModule (Submonoid.powers a) V) ≃ₗ[A]
      LocalizedModule (Submonoid.powers (algebraMap A (Localization (Submonoid.powers g)) a))
        (V.localizedModule (Submonoid.powers g)) := by
  let e₁ := (LocalizedModule.equivTensorProduct (Submonoid.powers g)
    (LocalizedModule (Submonoid.powers a) V)).restrictScalars A
  let e₂ := LinearEquiv.lTensor (Localization (Submonoid.powers g))
    ((LocalizedModule.equivTensorProduct (Submonoid.powers a) V).restrictScalars A)
  let e₃ := (TensorProduct.assoc A (Localization (Submonoid.powers g)) (Localization
    (Submonoid.powers a)) V).symm
  let e₄ := LinearEquiv.rTensor V
    ((IsLocalization.Away.tensorEquiv (Localization (Submonoid.powers g)) a (Localization
      (Submonoid.powers a))).toLinearEquiv.restrictScalars A)
  let hg := IsLocalizedModule.isBaseChange (Submonoid.powers g) (Localization (Submonoid.powers g))
    (V.localizedModuleMkLinearMap (Submonoid.powers g))
  let e₅ := (hg.tensorEquiv (Localization.Away (algebraMap A (Localization (Submonoid.powers g))
    a))).symm.restrictScalars A
  let e₆ := ((LocalizedModule.equivTensorProduct
    (Submonoid.powers (algebraMap A (Localization (Submonoid.powers g)) a))
    (V.localizedModule (Submonoid.powers g))).symm).restrictScalars A
  exact e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans e₆))))

set_option backward.isDefEq.respectTransparency false in
lemma principalIteratedLocalizationRawEquiv_source (V : ModuleCat.{u} A) (a g : A) (v : V) :
    principalIteratedLocalizationRawEquiv V a g (LocalizedModule.mk (LocalizedModule.mk v 1) 1) =
      LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap A (Localization
        (Submonoid.powers g)) a))
        (V.localizedModule (Submonoid.powers g))
        (V.localizedModuleMkLinearMap (Submonoid.powers g) v) := by
  simp only [principalIteratedLocalizationRawEquiv, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply,
    LocalizedModule.equivTensorProduct_apply_mk, Localization.mk_one,
    LinearEquiv.lTensor_tmul, TensorProduct.assoc_symm_tmul, LinearEquiv.rTensor_tmul]
  have hone : (1 : Localization (Submonoid.powers g)) ⊗ₜ[A] (1 : Localization (Submonoid.powers
    a)) = 1 := rfl
  have hone' : (IsLocalization.Away.tensorEquiv (Localization (Submonoid.powers g)) a
    (Localization (Submonoid.powers a))).toLinearEquiv 1 = 1 :=
    (IsLocalization.Away.tensorEquiv (Localization (Submonoid.powers g)) a (Localization
      (Submonoid.powers a))).map_one
  rw [hone, hone']
  simp only [IsBaseChange.tensorEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_lTensor,
    LinearEquiv.symm_symm,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearEquiv.lTensor_tmul, IsBaseChange.equiv_tmul, one_smul,
    LocalizedModule.equivTensorProduct_symm_apply_tmul_one,
    LocalizedModule.mkLinearMap_apply]

def principalLocalizationPower (a g : A) (s : Submonoid.powers a) :
    Submonoid.powers (algebraMap A (Localization (Submonoid.powers g)) a) :=
  ⟨algebraMap A (Localization (Submonoid.powers g)) s, by
    obtain ⟨k, hk⟩ := s.property
    change a ^ k = (s : A) at hk
    exact ⟨k, by change (algebraMap A (Localization (Submonoid.powers g)) a) ^ k = _; rw [←
      map_pow, hk]⟩⟩

set_option backward.isDefEq.respectTransparency false in
lemma principalIteratedLocalizationRawEquiv_fraction (V : ModuleCat.{u} A) (a g : A) (v : V) (s
  : Submonoid.powers a) (t : Submonoid.powers g) :
    principalIteratedLocalizationRawEquiv V a g (LocalizedModule.mk (LocalizedModule.mk v s) t) =
      LocalizedModule.mk
        (IsLocalizedModule.mk' (V.localizedModuleMkLinearMap (Submonoid.powers g)) v t)
        (principalLocalizationPower a g s) := by
  apply IsLocalizedModule.smul_injective
    (LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap A (Localization (Submonoid.powers
      g)) a))
      (V.localizedModule (Submonoid.powers g))) (principalLocalizationPower a g s)
  change (algebraMap A (Localization (Submonoid.powers g)) (s : A)) •
    principalIteratedLocalizationRawEquiv V a g (LocalizedModule.mk (LocalizedModule.mk v s) t) =
    (principalLocalizationPower a g s) • LocalizedModule.mk
      (IsLocalizedModule.mk' (V.localizedModuleMkLinearMap (Submonoid.powers g)) v t)
      (principalLocalizationPower a g s)
  rw [Submonoid.smul_def, LocalizedModule.smul'_mk, ← Submonoid.smul_def,
    LocalizedModule.mk_cancel]
  rw [algebraMap_smul, ← map_smul]
  rw [LocalizedModule.smul'_mk, LocalizedModule.smul'_mk,
    ← Submonoid.smul_def, LocalizedModule.mk_cancel]
  let T := LocalizedModule (Submonoid.powers (algebraMap A (Localization (Submonoid.powers g)) a))
    (V.localizedModule (Submonoid.powers g))
  have ht : IsUnit (algebraMap A (Module.End A T) (t : A)) := by
    rw [← (Algebra.lsmul A (A := Localization (Submonoid.powers g)) A T).commutes]
    exact (IsLocalization.map_units (Localization (Submonoid.powers g)) t).map _
  apply ((Module.End.isUnit_iff _).mp ht).injective
  change (t : A) • principalIteratedLocalizationRawEquiv V a g (LocalizedModule.mk
    (LocalizedModule.mk v 1) t) =
    (t : A) • LocalizedModule.mk
      (IsLocalizedModule.mk' (V.localizedModuleMkLinearMap (Submonoid.powers g)) v t) 1
  rw [← map_smul, LocalizedModule.smul'_mk, ← Submonoid.smul_def,
    LocalizedModule.mk_cancel, principalIteratedLocalizationRawEquiv_source]
  rw [LocalizedModule.smul'_mk, ← Submonoid.smul_def,
    IsLocalizedModule.mk'_cancel']
  rfl

set_option backward.isDefEq.respectTransparency false in
def principalIteratedLocalizationEquiv (V : ModuleCat.{u} A) (a g : A) :
    ((ModuleCat.of A (LocalizedModule (Submonoid.powers a) V)).localizedModule
      (Submonoid.powers g)) ≃ₗ[Localization (Submonoid.powers g)]
      LocalizedModule (Submonoid.powers (algebraMap A (Localization (Submonoid.powers g)) a))
        (V.localizedModule (Submonoid.powers g)) := by
  letI : IsScalarTower A (Localization (Submonoid.powers g))
      (Shrink.{u} (LocalizedModule (Submonoid.powers g)
        (LocalizedModule (Submonoid.powers a) V))) :=
    inferInstanceAs (IsScalarTower A (Localization (Submonoid.powers g))
      ((ModuleCat.of A (LocalizedModule (Submonoid.powers a) V)).localizedModule
        (Submonoid.powers g)))
  exact ((Shrink.linearEquiv.{u} A _).trans (principalIteratedLocalizationRawEquiv V a
    g)).extendScalarsOfIsLocalization
    (Submonoid.powers g) (Localization (Submonoid.powers g))

set_option backward.isDefEq.respectTransparency false in
lemma principalIteratedLocalizationEquiv_fraction (V : ModuleCat.{u} A) (a g : A) (v : V) (s :
  Submonoid.powers a) (t : Submonoid.powers g) :
    principalIteratedLocalizationEquiv V a g
      ((Shrink.linearEquiv.{u} A
        (LocalizedModule (Submonoid.powers g) (LocalizedModule (Submonoid.powers a) V))).symm
        (LocalizedModule.mk (LocalizedModule.mk v s) t)) =
      LocalizedModule.mk
        (IsLocalizedModule.mk' (V.localizedModuleMkLinearMap (Submonoid.powers g)) v t)
        (principalLocalizationPower a g s) := by
  exact (congrArg (principalIteratedLocalizationRawEquiv V a g)
    ((Shrink.linearEquiv.{u} A _).apply_symm_apply _)).trans
      (principalIteratedLocalizationRawEquiv_fraction V a g v s t)

set_option backward.isDefEq.respectTransparency false in
lemma principalIteratedLocalizationEquiv_source (V : ModuleCat.{u} A) (a g : A) (v : V) :
    principalIteratedLocalizationEquiv V a g
      ((ModuleCat.of A (LocalizedModule (Submonoid.powers a) V)).localizedModuleMkLinearMap
        (Submonoid.powers g) (LocalizedModule.mkLinearMap (Submonoid.powers a) V v)) =
    LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap A (Localization (Submonoid.powers
      g)) a))
      (V.localizedModule (Submonoid.powers g))
      (V.localizedModuleMkLinearMap (Submonoid.powers g) v) := by
  exact (congrArg (principalIteratedLocalizationRawEquiv V a g)
    ((Shrink.linearEquiv.{u} A _).apply_symm_apply _)).trans
      (principalIteratedLocalizationRawEquiv_source V a g v)

section LocalizationComparison

variable (V : ModuleCat.{u} A) (a g : A)

set_option backward.isDefEq.respectTransparency false in
lemma principalIteratedLocalization_hom_ext (W : ModuleCat.{u} (Localization (Submonoid.powers g)))
    [Module A W] [IsScalarTower A (Localization (Submonoid.powers g)) W]
    (ha : ∀ s : Submonoid.powers a, IsUnit (algebraMap A (Module.End A W) s))
    (l₁ l₂ : (ModuleCat.of A (LocalizedModule (Submonoid.powers a) V)).localizedModule
      (Submonoid.powers g) ⟶ W)
    (h : ∀ v : V, l₁
      ((ModuleCat.of A (LocalizedModule (Submonoid.powers a) V)).localizedModuleMkLinearMap
        (Submonoid.powers g) (LocalizedModule.mkLinearMap (Submonoid.powers a) V v)) =
      l₂ ((ModuleCat.of A (LocalizedModule (Submonoid.powers a) V)).localizedModuleMkLinearMap
        (Submonoid.powers g) (LocalizedModule.mkLinearMap (Submonoid.powers a) V v))) : l₁ = l₂
          := by
  have := ModuleCat.localizedModule_isLocalizedModule
    (ModuleCat.of A (LocalizedModule (Submonoid.powers a) V)) (Submonoid.powers g)
  apply ModuleCat.hom_ext
  apply LinearMap.restrictScalars_injective A
  apply IsLocalizedModule.ext (Submonoid.powers g)
    ((ModuleCat.of A (LocalizedModule (Submonoid.powers a) V)).localizedModuleMkLinearMap
      (Submonoid.powers g))
    (fun s => by
      rw [← (Algebra.lsmul A (A := Localization (Submonoid.powers g)) A W).commutes]
      exact (IsLocalization.map_units (Localization (Submonoid.powers g)) s).map _)
  apply IsLocalizedModule.ext (Submonoid.powers a)
    (LocalizedModule.mkLinearMap (Submonoid.powers a) V) ha
  exact LinearMap.ext h

set_option backward.isDefEq.respectTransparency false in
lemma principalIteratedLocalizationEquiv_restriction {b : A} (hab : a ∣ b) :
    (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map
      (ModuleCat.ofHom (principalLocalizationMap V hab)) ≫
      (principalIteratedLocalizationEquiv V b g).toModuleIso.hom =
    (principalIteratedLocalizationEquiv V a g).toModuleIso.hom ≫
      ModuleCat.ofHom (principalLocalizationMap (A := CommRingCat.of
        (Localization (Submonoid.powers g))) (V.localizedModule (Submonoid.powers g))
        (map_dvd (algebraMap A (Localization (Submonoid.powers g))) hab)) := by
  have := ModuleCat.localizedModule_isLocalizedModule
    (ModuleCat.of A (LocalizedModule (Submonoid.powers a) V)) (Submonoid.powers g)
  have := ModuleCat.localizedModule_isLocalizedModule
    (ModuleCat.of A (LocalizedModule (Submonoid.powers b) V)) (Submonoid.powers g)
  let W := V.localizedModule (Submonoid.powers g)
  let φ := algebraMap A (Localization (Submonoid.powers g))
  let T := LocalizedModule (Submonoid.powers (φ b)) W
  apply principalIteratedLocalization_hom_ext V a g (ModuleCat.of _ T)
    (fun s => by
      obtain ⟨k, hk⟩ := s.property
      change a ^ k = (s : A) at hk
      rw [← hk, map_pow]
      apply IsUnit.pow
      rw [← (Algebra.lsmul A (A := Localization (Submonoid.powers (φ b))) A T).commutes]
      exact (IsLocalization.Away.isUnit_of_dvd (φ b)
        (S := Localization (Submonoid.powers (φ b))) (map_dvd φ hab)).map _)
  intro v
  change principalIteratedLocalizationEquiv V b g
    (ModuleCat.localizedModuleMap (Submonoid.powers g)
      (ModuleCat.ofHom (principalLocalizationMap V hab))
      ((ModuleCat.of A (LocalizedModule (Submonoid.powers a) V)).localizedModuleMkLinearMap
        (Submonoid.powers g) (LocalizedModule.mkLinearMap _ V v))) = _
  change principalIteratedLocalizationEquiv V b g
    (IsLocalizedModule.map (Submonoid.powers g)
      ((ModuleCat.of A (LocalizedModule (Submonoid.powers a) V)).localizedModuleMkLinearMap
        (Submonoid.powers g))
      ((ModuleCat.of A (LocalizedModule (Submonoid.powers b) V)).localizedModuleMkLinearMap
        (Submonoid.powers g))
      (principalLocalizationMap V hab)
      ((ModuleCat.of A (LocalizedModule (Submonoid.powers a) V)).localizedModuleMkLinearMap
        (Submonoid.powers g)
        (LocalizedModule.mkLinearMap _ V v))) = _
  rw [IsLocalizedModule.map_apply]
  rw [show principalLocalizationMap V hab (LocalizedModule.mkLinearMap _ V v) =
    LocalizedModule.mkLinearMap _ V v from
      DFunLike.congr_fun (principalLocalizationMap_source V hab) v,
    principalIteratedLocalizationEquiv_source]
  change _ = principalLocalizationMap (A := CommRingCat.of (Localization (Submonoid.powers g)))
    W (map_dvd φ hab) (principalIteratedLocalizationEquiv V a g
      ((ModuleCat.of A (LocalizedModule (Submonoid.powers a) V)).localizedModuleMkLinearMap
        (Submonoid.powers g) (LocalizedModule.mkLinearMap _ V v)))
  rw [principalIteratedLocalizationEquiv_source]
  exact (DFunLike.congr_fun (principalLocalizationMap_source
    (A := CommRingCat.of (Localization (Submonoid.powers g))) W (map_dvd φ hab))
    (V.localizedModuleMkLinearMap (Submonoid.powers g) v)).symm

lemma principalTupleProduct_map (f : Fin n → A) {q : Nat} (t : Fin (q + 1) → Fin n) :
    algebraMap A (Localization (Submonoid.powers g)) (principalTupleProduct f t) =
      principalTupleProduct (A := CommRingCat.of (Localization (Submonoid.powers g)))
        (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) t :=
  _root_.map_prod _ _ _

def principalLocalizedModuleCongr {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    {a b : R} (h : a = b) :
    ModuleCat.of R (LocalizedModule (Submonoid.powers a) M) ≅
      ModuleCat.of R (LocalizedModule (Submonoid.powers b) M) :=
  eqToIso (congrArg (fun a => ModuleCat.of R (LocalizedModule (Submonoid.powers a) M)) h)

lemma principalLocalizedModuleCongr_source {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    {a b : R} (h : a = b) (v : M) :
    (principalLocalizedModuleCongr M h).hom (LocalizedModule.mkLinearMap _ M v) =
      LocalizedModule.mkLinearMap _ M v := by
  subst b
  rfl

set_option backward.isDefEq.respectTransparency false in
def principalTupleIteratedLocalizationIso (f : Fin n → A) {q : Nat} (t : Fin (q + 1) → Fin n) :
    ((ModuleCat.of A (LocalizedModule (Submonoid.powers (principalTupleProduct f t))
      V)).localizedModule
      (Submonoid.powers g)) ≅
    ModuleCat.of (Localization (Submonoid.powers g))
      (LocalizedModule (Submonoid.powers (principalTupleProduct
        (A := CommRingCat.of (Localization (Submonoid.powers g)))
        (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) t))
        (V.localizedModule (Submonoid.powers g))) :=
  (principalIteratedLocalizationEquiv V (principalTupleProduct f t) g).toModuleIso ≪≫
    principalLocalizedModuleCongr (R := CommRingCat.of (Localization (Submonoid.powers g)))
      (V.localizedModule (Submonoid.powers g)) (principalTupleProduct_map g f t)

set_option backward.isDefEq.respectTransparency false in
lemma principalTupleIteratedLocalizationIso_source (f : Fin n → A) {q : Nat}
    (t : Fin (q + 1) → Fin n) (v : V) :
    (principalTupleIteratedLocalizationIso V g f t).hom
      ((ModuleCat.of A (LocalizedModule (Submonoid.powers (principalTupleProduct f t))
        V)).localizedModuleMkLinearMap
        (Submonoid.powers g) (LocalizedModule.mkLinearMap _ V v)) =
      LocalizedModule.mkLinearMap
        (Submonoid.powers (principalTupleProduct
          (A := CommRingCat.of (Localization (Submonoid.powers g)))
          (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) t))
        (V.localizedModule (Submonoid.powers g))
        (V.localizedModuleMkLinearMap (Submonoid.powers g) v) := by
  change (principalLocalizedModuleCongr (R := CommRingCat.of (Localization (Submonoid.powers g)))
    (V.localizedModule (Submonoid.powers g)) (principalTupleProduct_map g f t)).hom
      (principalIteratedLocalizationEquiv V (principalTupleProduct f t) g
        ((ModuleCat.of A (LocalizedModule (Submonoid.powers (principalTupleProduct f t))
          V)).localizedModuleMkLinearMap
          (Submonoid.powers g) (LocalizedModule.mkLinearMap _ V v))) = _
  rw [principalIteratedLocalizationEquiv_source, principalLocalizedModuleCongr_source]

set_option backward.isDefEq.respectTransparency false in
def principalTupleBaseChangeIso (f : Fin n → A) {q : Nat} (t : Fin (q + 1) → Fin n) :
    (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).obj
      ((principalPresheaf V).obj (op (principalTupleOpen f t))) ≅
      (principalPresheaf (A := CommRingCat.of (Localization (Submonoid.powers g)))
        (V.localizedModule (Submonoid.powers g))).obj
          (op (principalTupleOpen
            (A := CommRingCat.of (Localization (Submonoid.powers g)))
            (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) t)) :=
  (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).mapIso
    (principalTupleLocalizationIso V f t) ≪≫ principalTupleIteratedLocalizationIso V g f t ≪≫
      (principalTupleLocalizationIso (A := CommRingCat.of (Localization (Submonoid.powers g)))
        (V.localizedModule (Submonoid.powers g))
        (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) t).symm

set_option backward.isDefEq.respectTransparency false in
lemma principalLocalizedModuleMap_source {X Y : ModuleCat.{u} A} (l : X ⟶ Y) (x : X) :
    (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map l
      (X.localizedModuleMkLinearMap (Submonoid.powers g) x) =
    Y.localizedModuleMkLinearMap (Submonoid.powers g) (l x) := by
  have := X.localizedModule_isLocalizedModule (Submonoid.powers g)
  have := Y.localizedModule_isLocalizedModule (Submonoid.powers g)
  exact IsLocalizedModule.map_apply (Submonoid.powers g)
    (X.localizedModuleMkLinearMap (Submonoid.powers g))
    (Y.localizedModuleMkLinearMap (Submonoid.powers g)) l.hom x

set_option backward.isDefEq.respectTransparency false in
lemma principalTupleBaseChangeIso_source (f : Fin n → A) {q : Nat}
    (t : Fin (q + 1) → Fin n) (v : V) :
    (principalTupleBaseChangeIso V g f t).hom
      (((principalPresheaf V).obj (op (principalTupleOpen f t))).localizedModuleMkLinearMap
        (Submonoid.powers g) (tilde.toOpen V (principalTupleOpen f t) v)) =
      tilde.toOpen (R := CommRingCat.of (Localization (Submonoid.powers g)))
        (V.localizedModule (Submonoid.powers g))
        (principalTupleOpen (A := CommRingCat.of (Localization (Submonoid.powers g)))
          (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) t)
        (V.localizedModuleMkLinearMap (Submonoid.powers g) v) := by
  let W := V.localizedModule (Submonoid.powers g)
  let fg := fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)
  change (principalTupleLocalizationIso (A := CommRingCat.of (Localization (Submonoid.powers g)))
    W fg t).inv
    ((principalTupleIteratedLocalizationIso V g f t).hom
      ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map
        (principalTupleLocalizationIso V f t).hom
        (((principalPresheaf V).obj (op (principalTupleOpen f t))).localizedModuleMkLinearMap
          (Submonoid.powers g) (tilde.toOpen V (principalTupleOpen f t) v)))) = _
  rw [principalLocalizedModuleMap_source]
  rw [show (principalTupleLocalizationIso V f t).hom (tilde.toOpen V _ v) =
    LocalizedModule.mkLinearMap _ V v from
      congrArg (fun l => l v) (principalTupleLocalizationIso_toOpen V f t)]
  rw [principalTupleIteratedLocalizationIso_source]
  apply (principalTupleLocalizationIso (A := CommRingCat.of (Localization (Submonoid.powers g)))
    W fg t).toLinearEquiv.symm_apply_eq.mpr
  have ht := principalTupleLocalizationIso_toOpen
    (A := CommRingCat.of (Localization (Submonoid.powers g))) W fg t
  exact (congrArg (fun l => l.hom (V.localizedModuleMkLinearMap (Submonoid.powers g) v)) ht).symm

set_option backward.isDefEq.respectTransparency false in
lemma principalTupleLocalizationIso_inv_source (f : Fin n → A) {q : Nat}
    (t : Fin (q + 1) → Fin n) (v : V) :
    (principalTupleLocalizationIso V f t).inv (LocalizedModule.mkLinearMap _ V v) =
      tilde.toOpen V (principalTupleOpen f t) v := by
  apply (principalTupleLocalizationIso V f t).toLinearEquiv.symm_apply_eq.mpr
  exact (congrArg (fun l => l.hom v) (principalTupleLocalizationIso_toOpen V f t)).symm

set_option backward.isDefEq.respectTransparency false in
lemma principalToOpen_restriction_apply (U U' : (Spec A).Opens) (i : U' ⟶ U) (v : V) :
    (principalPresheaf V).map i.op (tilde.toOpen V U v) = tilde.toOpen V U' v :=
  congrArg (fun l => l.hom v) (tilde.toOpen_res V U U' i)

set_option backward.isDefEq.respectTransparency false in
lemma principalTupleBaseChangeIso_coface (f : Fin n → A) {q : Nat}
    (t : Fin (q + 2) → Fin n) (k : Fin (q + 2)) :
    (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map
      ((principalPresheaf V).map (Pi.lift (fun j =>
        Pi.π (fun j => basicOpen (f (t j))) (k.succAbove j))).op) ≫
      (principalTupleBaseChangeIso V g f t).hom =
    (principalTupleBaseChangeIso V g f (t ∘ k.succAbove)).hom ≫
      (principalPresheaf (A := CommRingCat.of (Localization (Submonoid.powers g)))
        (V.localizedModule (Submonoid.powers g))).map
        (Pi.lift (fun j => Pi.π (fun j => basicOpen
          (algebraMap A (Localization (Submonoid.powers g)) (f (t j)) :
            Localization (Submonoid.powers g))) (k.succAbove j))).op := by
  let Ag := CommRingCat.of (Localization (Submonoid.powers g))
  let W := V.localizedModule (Submonoid.powers g)
  let fg : Fin n → Ag := fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)
  let L := ModuleCat.localizedModuleFunctor (Submonoid.powers g)
  let a := principalTupleProduct f (t ∘ k.succAbove)
  let b := principalTupleProduct fg t
  apply (cancel_epi (L.map (principalTupleLocalizationIso V f (t ∘ k.succAbove)).inv)).mp
  apply (cancel_mono (principalTupleLocalizationIso W fg t).hom).mp
  apply principalIteratedLocalization_hom_ext V a g (ModuleCat.of _ (LocalizedModule
    (Submonoid.powers b) W))
    (fun s => by
      obtain ⟨m, hm⟩ := s.property
      change a ^ m = (s : A) at hm
      rw [← hm, map_pow]
      apply IsUnit.pow
      rw [← (Algebra.lsmul A (A := Localization (Submonoid.powers b)) A
        (LocalizedModule (Submonoid.powers b) W)).commutes]
      have h : algebraMap A (Localization (Submonoid.powers g)) a ∣ b := by
        rw [principalTupleProduct_map]
        exact principalTupleProduct_delete_dvd fg t k
      exact (IsLocalization.Away.isUnit_of_dvd b
        (S := Localization (Submonoid.powers b)) h).map _)
  intro v
  let r : principalTupleOpen f t ⟶ principalTupleOpen f (t ∘ k.succAbove) :=
    Pi.lift (fun j => Pi.π (fun j => basicOpen (f (t j))) (k.succAbove j))
  let rg : principalTupleOpen fg t ⟶ principalTupleOpen fg (t ∘ k.succAbove) :=
    Pi.lift (fun j => Pi.π (fun j => basicOpen (fg (t j))) (k.succAbove j))
  let x := (ModuleCat.of A (LocalizedModule (Submonoid.powers a) V)).localizedModuleMkLinearMap
    (Submonoid.powers g) (LocalizedModule.mkLinearMap (Submonoid.powers a) V v)
  change (principalTupleLocalizationIso W fg t).hom
    ((principalTupleBaseChangeIso V g f t).hom
      ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map
        ((principalPresheaf V).map r.op)
        ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map
          (principalTupleLocalizationIso V f (t ∘ k.succAbove)).inv x))) =
    (principalTupleLocalizationIso W fg t).hom
      ((principalPresheaf W).map rg.op
        ((principalTupleBaseChangeIso V g f (t ∘ k.succAbove)).hom
          ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map
            (principalTupleLocalizationIso V f (t ∘ k.succAbove)).inv x)))
  dsimp only [x, a]
  rw [principalLocalizedModuleMap_source, principalTupleLocalizationIso_inv_source,
    principalLocalizedModuleMap_source, principalToOpen_restriction_apply,
      principalTupleBaseChangeIso_source,
    principalTupleBaseChangeIso_source, principalToOpen_restriction_apply]

set_option backward.isDefEq.respectTransparency false in
def principalCechDegreeBaseChangeIso (f : Fin n → A) (q : Nat) :
    (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).obj ((principalCech V f).X q) ≅
      (principalCech (A := CommRingCat.of (Localization (Submonoid.powers g)))
        (V.localizedModule (Submonoid.powers g))
        (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i))).X q :=
  principalLocalizationProductIso g (fun t : Fin (q + 1) → Fin n =>
    (principalPresheaf V).obj (op (principalTupleOpen f t))) ≪≫
      Pi.mapIso (principalTupleBaseChangeIso V g f)

set_option backward.isDefEq.respectTransparency false in
lemma principalCechDegreeBaseChangeIso_projection (f : Fin n → A) (q : Nat)
    (t : Fin (q + 1) → Fin n) :
    (principalCechDegreeBaseChangeIso V g f q).hom ≫
      principalCechTupleProjection (A := CommRingCat.of (Localization (Submonoid.powers g)))
        (V.localizedModule (Submonoid.powers g))
        (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) q t =
    (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map
      (principalCechTupleProjection V f q t) ≫ (principalTupleBaseChangeIso V g f t).hom := by
  change piComparison (ModuleCat.localizedModuleFunctor (Submonoid.powers g))
    (fun t : Fin (q + 1) → Fin n => (principalPresheaf V).obj (op (principalTupleOpen f t))) ≫
      Limits.Pi.map (fun t : Fin (q + 1) → Fin n => (principalTupleBaseChangeIso V g f t).hom) ≫
        Pi.π _ t = _
  rw [Pi.map_π, piComparison_comp_π_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma principalCechDegreeBaseChangeIso_coface (f : Fin n → A) (q : Nat) (k : Fin (q + 2)) :
    (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map
      (principalCechCoface V f q k) ≫ (principalCechDegreeBaseChangeIso V g f (q + 1)).hom =
    (principalCechDegreeBaseChangeIso V g f q).hom ≫
      principalCechCoface (A := CommRingCat.of (Localization (Submonoid.powers g)))
        (V.localizedModule (Submonoid.powers g))
        (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) q k := by
  apply Pi.hom_ext
  intro t
  change _ ≫ principalCechTupleProjection
    (A := CommRingCat.of (Localization (Submonoid.powers g)))
    (V.localizedModule (Submonoid.powers g))
    (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) (q + 1) t = _
  rw [Category.assoc, principalCechDegreeBaseChangeIso_projection, ← Category.assoc, ←
    Functor.map_comp]
  simp only [principalCechCoface, principalCechTupleProjection, Pi.lift_comp_π,
    Functor.map_comp, Category.assoc]
  rw [principalTupleBaseChangeIso_coface, ← Category.assoc,
    ← principalCechDegreeBaseChangeIso_projection V g f q (t ∘ k.succAbove)]
  simp only [principalCechTupleProjection, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
lemma principalCechDegreeBaseChangeIso_d (f : Fin n → A) (q : Nat) :
    (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map
      ((principalCech V f).d q (q + 1)) ≫ (principalCechDegreeBaseChangeIso V g f (q + 1)).hom =
    (principalCechDegreeBaseChangeIso V g f q).hom ≫
      (principalCech (A := CommRingCat.of (Localization (Submonoid.powers g)))
        (V.localizedModule (Submonoid.powers g))
        (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i))).d q (q + 1) := by
  rw [principalCech_d, principalCech_d]
  simp only [Functor.map_sum, Functor.map_zsmul, Preadditive.sum_comp,
    Preadditive.zsmul_comp, Preadditive.comp_sum, Preadditive.comp_zsmul,
    principalCechDegreeBaseChangeIso_coface]

set_option backward.isDefEq.respectTransparency false in
def principalCechLocalizationIso (V : ModuleCat.{u} A) (f : Fin n → A) (g : A) :
    (((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj (principalCech V f)) ≅
    principalCech (A := CommRingCat.of (Localization (Submonoid.powers g)))
      (V.localizedModule (Submonoid.powers g))
      (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) :=
  HomologicalComplex.Hom.isoOfComponents (principalCechDegreeBaseChangeIso V g f) (fun i j hij => by
    obtain rfl : i + 1 = j := hij
    exact (principalCechDegreeBaseChangeIso_d V g f i).symm)

set_option backward.isDefEq.respectTransparency false in
lemma principalLocalizedModuleMap_hom_ext {X : ModuleCat.{u} A}
    (W : ModuleCat.{u} (Localization (Submonoid.powers g)))
    (l₁ l₂ : X.localizedModule (Submonoid.powers g) ⟶ W)
    (h : ∀ x : X, l₁ (X.localizedModuleMkLinearMap (Submonoid.powers g) x) =
      l₂ (X.localizedModuleMkLinearMap (Submonoid.powers g) x)) : l₁ = l₂ := by
  let : Module A W := Module.compHom W (algebraMap A (Localization (Submonoid.powers g)))
  let : IsScalarTower A (Localization (Submonoid.powers g)) W :=
    IsScalarTower.of_compHom A (Localization (Submonoid.powers g)) W
  have := X.localizedModule_isLocalizedModule (Submonoid.powers g)
  apply ModuleCat.hom_ext
  apply LinearMap.restrictScalars_injective A
  apply IsLocalizedModule.ext (Submonoid.powers g)
    (X.localizedModuleMkLinearMap (Submonoid.powers g))
    (fun s => by
      rw [← (Algebra.lsmul A (A := Localization (Submonoid.powers g)) A W).commutes]
      exact (IsLocalization.map_units (Localization (Submonoid.powers g)) s).map _)
  exact LinearMap.ext h

set_option backward.isDefEq.respectTransparency false in
def principalAugmentationBaseChangeIso :
    (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).obj
      ((principalPresheaf V).obj (op (basicOpen 1))) ≅
      (principalPresheaf (A := CommRingCat.of (Localization (Submonoid.powers g)))
        (V.localizedModule (Submonoid.powers g))).obj (op (basicOpen 1)) :=
  (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).mapIso
    (principalGlobalSectionsIso V).symm ≪≫
      principalGlobalSectionsIso (A := CommRingCat.of (Localization (Submonoid.powers g)))
        (V.localizedModule (Submonoid.powers g))

set_option backward.isDefEq.respectTransparency false in
lemma principalAugmentationBaseChangeIso_comm (f : Fin n → A) :
    (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map
      (principalCechAugmentation V 1 f (fun _ => by simp)) ≫
      (principalCechDegreeBaseChangeIso V g f 0).hom =
    (principalAugmentationBaseChangeIso V g).hom ≫
      principalCechAugmentation (A := CommRingCat.of (Localization (Submonoid.powers g)))
        (V.localizedModule (Submonoid.powers g)) 1
        (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i))
        (fun _ => by simp) := by
  let L := ModuleCat.localizedModuleFunctor (Submonoid.powers g)
  let Ag := CommRingCat.of (Localization (Submonoid.powers g))
  let W := V.localizedModule (Submonoid.powers g)
  let fg : Fin n → Ag := fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)
  apply (cancel_epi (L.map (principalGlobalSectionsIso V).hom)).mp
  apply Pi.hom_ext
  intro t
  change Fin 1 → Fin n at t
  change L.map (principalGlobalSectionsIso V).hom ≫
    (L.map (principalCechAugmentation V 1 f (fun _ => by simp)) ≫
      (principalCechDegreeBaseChangeIso V g f 0).hom) ≫
      principalCechTupleProjection (A := Ag) W fg 0 t = _
  rw [Category.assoc, Category.assoc, principalCechDegreeBaseChangeIso_projection,
    ← Category.assoc, ← Functor.map_comp, ← Category.assoc, ← Functor.map_comp,
    principalCechAugmentation_global]
  simp only [principalCechSource, principalCechTupleProjection, Pi.lift_comp_π]
  dsimp only [principalAugmentationBaseChangeIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    ← Category.assoc]
  erw [principalCechAugmentation_global (A := Ag) W fg]
  dsimp only [principalCechSource]
  erw [Pi.lift_comp_π]
  change L.map (tilde.toOpen V (principalTupleOpen f t)) ≫ (principalTupleBaseChangeIso V g f
    t).hom =
    tilde.toOpen (R := Ag) W (principalTupleOpen (A := Ag) fg t)
  apply principalLocalizedModuleMap_hom_ext g _
  intro v
  change (principalTupleBaseChangeIso V g f t).hom
    (L.map (tilde.toOpen V (principalTupleOpen f t))
      (V.localizedModuleMkLinearMap (Submonoid.powers g) v)) = _
  rw [principalLocalizedModuleMap_source]
  exact principalTupleBaseChangeIso_source V g f t v

set_option backward.isDefEq.respectTransparency false in
def principalAugmentedCechLocalizationIso (V : ModuleCat.{u} A) (f : Fin n → A) (g : A) :
    (((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj (principalAugmentedCech V 1 f (fun _ => by simp))) ≅
    principalAugmentedCech (A := CommRingCat.of (Localization (Submonoid.powers g)))
      (V.localizedModule (Submonoid.powers g)) 1
      (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i))
      (fun _ => by simp) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun
      | 0 => principalAugmentationBaseChangeIso V g
      | q + 1 => principalCechDegreeBaseChangeIso V g f q)
    (fun i j hij => by
      obtain rfl : i + 1 = j := hij
      cases i with
      | zero => exact (principalAugmentationBaseChangeIso_comm V g f).symm
      | succ q => exact (principalCechDegreeBaseChangeIso_d V g f q).symm)

lemma principalAugmentedCechLocalizationIso_f_zero (f : Fin n → A) :
    (principalAugmentedCechLocalizationIso V f g).hom.f 0 =
      (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map
        (principalGlobalSectionsIso V).inv ≫
      (principalGlobalSectionsIso (A := CommRingCat.of (Localization (Submonoid.powers g)))
        (V.localizedModule (Submonoid.powers g))).hom := rfl

lemma principalAugmentedCechLocalizationIso_f_succ (f : Fin n → A) (q : Nat) :
    (principalAugmentedCechLocalizationIso V f g).hom.f (q + 1) =
      (principalCechLocalizationIso V f g).hom.f q := rfl

set_option backward.isDefEq.respectTransparency false in
lemma principalAugmentedCechLocalizationIso_augmentation (V : ModuleCat.{u} A)
    (f : Fin n → A) (g : A) :
    (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map
      (principalCechAugmentation V 1 f (fun _ => by simp)) ≫
      (principalCechLocalizationIso V f g).hom.f 0 =
    (principalAugmentedCechLocalizationIso V f g).hom.f 0 ≫
      principalCechAugmentation (A := CommRingCat.of (Localization (Submonoid.powers g)))
        (V.localizedModule (Submonoid.powers g)) 1
        (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i))
        (fun _ => by simp) := principalAugmentationBaseChangeIso_comm V g f

end LocalizationComparison

section BasicOpenComparison

variable (g : A)

set_option backward.isDefEq.respectTransparency false in
def principalLocalizationUnit (X : ModuleCat.{u} A) :
    X ⟶ (ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))).obj
      (X.localizedModule (Submonoid.powers g)) :=
  ModuleCat.semilinearMapAddEquiv _ X _
    { __ := (X.localizedModuleMkLinearMap (Submonoid.powers g)).toAddHom
      map_smul' r x := by
        change X.localizedModuleMkLinearMap (Submonoid.powers g) (r • x) =
          algebraMap A (Localization (Submonoid.powers g)) r •
            X.localizedModuleMkLinearMap (Submonoid.powers g) x
        rw [map_smul, algebraMap_smul] }

set_option backward.isDefEq.respectTransparency false in
lemma principalLocalizationUnit_naturality {X Y : ModuleCat.{u} A} (l : X ⟶ Y) :
    l ≫ principalLocalizationUnit g Y = principalLocalizationUnit g X ≫
      (ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))).map
        ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map l) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (principalLocalizedModuleMap_source g l x).symm

set_option backward.isDefEq.respectTransparency false in
def principalLocalizationUnitIso (X : ModuleCat.{u} A)
    (hu : ∀ s : Submonoid.powers g, IsUnit (algebraMap A (Module.End A X) s)) :
    X ≅ (ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))).obj
      (X.localizedModule (Submonoid.powers g)) := by
  have : IsLocalizedModule (Submonoid.powers g) (LinearMap.id : X →ₗ[A] X) :=
    { map_units := hu
      surj x := ⟨(x, 1), one_smul _ _⟩
      exists_of_eq h := ⟨1, by simpa using h⟩ }
  have := X.localizedModule_isLocalizedModule (Submonoid.powers g)
  let e := IsLocalizedModule.linearEquiv (Submonoid.powers g)
    (LinearMap.id : X →ₗ[A] X) (X.localizedModuleMkLinearMap (Submonoid.powers g))
  have he (x : X) : e x = X.localizedModuleMkLinearMap (Submonoid.powers g) x :=
    IsLocalizedModule.linearEquiv_apply (Submonoid.powers g) _ _ x
  have : IsIso (principalLocalizationUnit g X) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective (X.localizedModuleMkLinearMap (Submonoid.powers g))
    have he' : (e : X → X.localizedModule (Submonoid.powers g)) =
        X.localizedModuleMkLinearMap (Submonoid.powers g) := funext he
    rw [← he']
    exact e.bijective
  exact asIso (principalLocalizationUnit g X)

set_option backward.isDefEq.respectTransparency false in
lemma principalScalarUnit_transport {X Y : ModuleCat.{u} A} (e : X ≅ Y) (r : A)
    (h : IsUnit (algebraMap A (Module.End A X) r)) :
    IsUnit (algebraMap A (Module.End A Y) r) := by
  simpa only [AlgEquiv.commutes] using h.map (e.toLinearEquiv.conjAlgEquiv A)

set_option backward.isDefEq.respectTransparency false in
lemma principalScalarUnit_product {ι : Type} (X : ι → ModuleCat.{u} A) (r : A)
    (h : ∀ i, IsUnit (algebraMap A (Module.End A (X i)) r)) :
    IsUnit (algebraMap A (Module.End A (∏ᶜ X : ModuleCat.{u} A)) r) := by
  apply principalScalarUnit_transport (ModuleCat.piIsoPi X).symm r
  rw [Module.End.isUnit_iff]
  exact Function.Bijective.piMap (fun i => (Module.End.isUnit_iff _).mp (h i))

set_option backward.isDefEq.respectTransparency false in
lemma principalSectionLocalizationUnits (V : ModuleCat.{u} A) (a : A) (h : basicOpen a ≤
  basicOpen g)
    (s : Submonoid.powers g) :
    IsUnit (algebraMap A
      (Module.End A ((principalPresheaf V).obj (op (basicOpen a)))) s) := by
  apply principalScalarUnit_transport (principalSectionLocalizationIso V a).symm
  obtain ⟨m, hm⟩ := s.property
  change g ^ m = (s : A) at hm
  rw [← hm, map_pow]
  apply IsUnit.pow
  rw [← (Algebra.lsmul A (A := Localization (Submonoid.powers a)) A
    (LocalizedModule (Submonoid.powers a) V)).commutes]
  exact ((basicOpen_le_basicOpen_iff_algebraMap_isUnit
    (S := Localization (Submonoid.powers a))).mp h).map _

set_option backward.isDefEq.respectTransparency false in
lemma principalTupleLocalizationUnits (V : ModuleCat.{u} A) {n q : Nat} (f : Fin n → A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) (t : Fin (q + 1) → Fin n)
    (s : Submonoid.powers g) :
    IsUnit (algebraMap A
      (Module.End A ((principalPresheaf V).obj (op (principalTupleOpen f t)))) s) := by
  apply principalScalarUnit_transport ((principalPresheaf V).mapIso (principalTupleOpenIso f t).op)
  apply principalSectionLocalizationUnits g V (principalTupleProduct f t) _ s
  rw [basicOpen_principalTupleProduct]
  exact (iInf_le (fun j => basicOpen (f (t j))) 0).trans (hle (t 0))

set_option backward.isDefEq.respectTransparency false in
lemma principalAugmentedCechLocalizationUnits (V : ModuleCat.{u} A) {n : Nat} (f : Fin n → A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) (q : Nat) (s : Submonoid.powers g) :
    IsUnit (algebraMap A (Module.End A ((principalAugmentedCech V g f hle).X q)) s) := by
  cases q with
  | zero => exact principalSectionLocalizationUnits g V g le_rfl s
  | succ q =>
    exact principalScalarUnit_product (A := A)
      (fun t : Fin (q + 1) → Fin n => (principalPresheaf V).obj (op (principalTupleOpen f t)))
      (s : A) (fun t => principalTupleLocalizationUnits g V f hle t s)

set_option backward.isDefEq.respectTransparency false in
lemma principalLocalizationUnit_isLocalizedModule (V : ModuleCat.{u} A) :
    IsLocalizedModule (Submonoid.powers g) (principalLocalizationUnit g V).hom := by
  let W := V.localizedModule (Submonoid.powers g)
  let R := ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))
  have := V.localizedModule_isLocalizedModule (Submonoid.powers g)
  let : IsScalarTower A (Localization (Submonoid.powers g)) (R.obj W) :=
    IsScalarTower.of_compHom A (Localization (Submonoid.powers g)) W
  refine
    { map_units := fun s => ?_
      surj := fun y => ?_
      exists_of_eq := fun h => ?_ }
  · rw [← (Algebra.lsmul A (A := Localization (Submonoid.powers g)) A (R.obj W)).commutes]
    exact (IsLocalization.map_units (Localization (Submonoid.powers g)) s).map _
  · obtain ⟨⟨v, s⟩, hv⟩ := IsLocalizedModule.surj (Submonoid.powers g)
      (V.localizedModuleMkLinearMap (Submonoid.powers g)) (show W from y)
    refine ⟨(v, s), ?_⟩
    change algebraMap A (Localization (Submonoid.powers g)) (s : A) • (show W from y) =
      V.localizedModuleMkLinearMap (Submonoid.powers g) v
    rwa [algebraMap_smul]
  · exact IsLocalizedModule.exists_of_eq
      (S := Submonoid.powers g) (f := V.localizedModuleMkLinearMap (Submonoid.powers g)) h

set_option backward.isDefEq.respectTransparency false in
def principalBasicOpenAugmentationIso (V : ModuleCat.{u} A) :
    (principalPresheaf V).obj (op (basicOpen g)) ≅
      (ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))).obj
        ((principalPresheaf (A := CommRingCat.of (Localization (Submonoid.powers g)))
          (V.localizedModule (Submonoid.powers g))).obj (op (basicOpen 1))) := by
  have := principalLocalizationUnit_isLocalizedModule g V
  exact (IsLocalizedModule.linearEquiv (Submonoid.powers g)
    (tilde.toOpen V (basicOpen g)).hom (principalLocalizationUnit g V).hom).toModuleIso ≪≫
      (ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))).mapIso
        (principalGlobalSectionsIso (A := CommRingCat.of (Localization (Submonoid.powers g)))
          (V.localizedModule (Submonoid.powers g)))

set_option backward.isDefEq.respectTransparency false in
lemma principalBasicOpenAugmentationIso_source (V : ModuleCat.{u} A) (v : V) :
    (principalBasicOpenAugmentationIso g V).hom (tilde.toOpen V (basicOpen g) v) =
      (principalGlobalSectionsIso (A := CommRingCat.of (Localization (Submonoid.powers g)))
        (V.localizedModule (Submonoid.powers g))).hom
        (V.localizedModuleMkLinearMap (Submonoid.powers g) v) := by
  have := principalLocalizationUnit_isLocalizedModule g V
  change (principalGlobalSectionsIso (A := CommRingCat.of (Localization (Submonoid.powers g)))
    (V.localizedModule (Submonoid.powers g))).hom
    ((IsLocalizedModule.linearEquiv (Submonoid.powers g)
      (tilde.toOpen V (basicOpen g)).hom (principalLocalizationUnit g V).hom)
      ((tilde.toOpen V (basicOpen g)).hom v)) = _
  rw [IsLocalizedModule.linearEquiv_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
def principalCechBasicOpenDegreeIso (V : ModuleCat.{u} A) {n : Nat} (f : Fin n → A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) (q : Nat) :
    (principalCech V f).X q ≅
      (ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))).obj
        ((principalCech (A := CommRingCat.of (Localization (Submonoid.powers g)))
          (V.localizedModule (Submonoid.powers g))
          (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i))).X q) :=
  principalLocalizationUnitIso g _ (principalAugmentedCechLocalizationUnits g V f hle (q + 1)) ≪≫
    (ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))).mapIso
      (principalCechDegreeBaseChangeIso V g f q)

set_option backward.isDefEq.respectTransparency false in
lemma principalCechBasicOpenDegreeIso_d (V : ModuleCat.{u} A) {n : Nat} (f : Fin n → A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) (q : Nat) :
    (principalCech V f).d q (q + 1) ≫ (principalCechBasicOpenDegreeIso g V f hle (q + 1)).hom =
    (principalCechBasicOpenDegreeIso g V f hle q).hom ≫
      (ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))).map
        ((principalCech (A := CommRingCat.of (Localization (Submonoid.powers g)))
          (V.localizedModule (Submonoid.powers g))
          (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i))).d q (q + 1)) := by
  let R := ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))
  change (principalCech V f).d q (q + 1) ≫ principalLocalizationUnit g _ ≫
    R.map (principalCechDegreeBaseChangeIso V g f (q + 1)).hom =
    (principalLocalizationUnit g _ ≫ R.map (principalCechDegreeBaseChangeIso V g f q).hom) ≫ _
  rw [← Category.assoc, principalLocalizationUnit_naturality, Category.assoc, ← Functor.map_comp,
    principalCechDegreeBaseChangeIso_d, Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
lemma principalBasicOpen_hom_ext (V : ModuleCat.{u} A)
    (W : ModuleCat.{u} (Localization (Submonoid.powers g)))
    (l₁ l₂ : (principalPresheaf V).obj (op (basicOpen g)) ⟶
      (ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))).obj W)
    (h : tilde.toOpen V (basicOpen g) ≫ l₁ = tilde.toOpen V (basicOpen g) ≫ l₂) :
    l₁ = l₂ := by
  let R := ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))
  let : IsScalarTower A (Localization (Submonoid.powers g)) (R.obj W) :=
    IsScalarTower.of_compHom A (Localization (Submonoid.powers g)) W
  apply ModuleCat.hom_ext
  apply IsLocalizedModule.ext (Submonoid.powers g) (tilde.toOpen V (basicOpen g)).hom
    (fun s => by
      rw [← (Algebra.lsmul A (A := Localization (Submonoid.powers g)) A (R.obj W)).commutes]
      exact (IsLocalization.map_units (Localization (Submonoid.powers g)) s).map _)
  exact congrArg ModuleCat.Hom.hom h

set_option backward.isDefEq.respectTransparency false in
lemma principalProduct_projection_apply {B : CommRingCat.{u}} {ι : Type} (X : ι → ModuleCat.{u} B)
    (x : (∏ᶜ X : ModuleCat.{u} B)) (i : ι) :
    (ModuleCat.piIsoPi X).toLinearEquiv x i = Pi.π X i x :=
  congrArg (fun l => l.hom x) (ModuleCat.piIsoPi_hom_ker_subtype X i)

set_option backward.isDefEq.respectTransparency false in
lemma principalCechSource_projection_apply (V : ModuleCat.{u} A) {n : Nat} (f : Fin n → A) (q : Nat)
    (t : Fin (q + 1) → Fin n) (v : V) :
    principalCechTupleProjection V f q t (principalCechSource V f q v) =
      tilde.toOpen V (principalTupleOpen f t) v := by
  have h : principalCechSource V f q ≫ principalCechTupleProjection V f q t =
      tilde.toOpen V (principalTupleOpen f t) := Pi.lift_comp_π _ t
  exact congrArg (fun l => l.hom v) h

set_option backward.isDefEq.respectTransparency false in
lemma principalBasicOpenAugmentationIso_comm (V : ModuleCat.{u} A) {n : Nat} (f : Fin n → A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    principalCechAugmentation V g f hle ≫ (principalCechBasicOpenDegreeIso g V f hle 0).hom =
    (principalBasicOpenAugmentationIso g V).hom ≫
      (ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))).map
        (principalCechAugmentation (A := CommRingCat.of (Localization (Submonoid.powers g)))
          (V.localizedModule (Submonoid.powers g)) 1
          (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) (fun _ => by simp))
            := by
  let Ag := CommRingCat.of (Localization (Submonoid.powers g))
  let W := V.localizedModule (Submonoid.powers g)
  let fg : Fin n → Ag := fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)
  let R := ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))
  apply principalBasicOpen_hom_ext g V ((principalCech (A := Ag) W fg).X 0)
  rw [← Category.assoc, principalCechAugmentation_source]
  change principalCechSource V f 0 ≫ principalLocalizationUnit g _ ≫
      R.map (principalCechDegreeBaseChangeIso V g f 0).hom = _
  rw [← Category.assoc, principalLocalizationUnit_naturality, Category.assoc, ← Functor.map_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change (principalCechDegreeBaseChangeIso V g f 0).hom
    ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map (principalCechSource V f 0)
      (V.localizedModuleMkLinearMap (Submonoid.powers g) v)) =
    principalCechAugmentation (A := Ag) W 1 fg (fun _ => by simp)
      ((principalBasicOpenAugmentationIso g V).hom (tilde.toOpen V (basicOpen g) v))
  rw [principalLocalizedModuleMap_source, principalBasicOpenAugmentationIso_source]
  apply (ModuleCat.piIsoPi (fun t : Fin 1 → Fin n =>
    (principalPresheaf (A := Ag) W).obj (op (principalTupleOpen fg t)))).toLinearEquiv.injective
  funext t
  rw [principalProduct_projection_apply, principalProduct_projection_apply]
  have hd := principalCechDegreeBaseChangeIso_projection V g f 0 t
  have hdv := congrArg (fun l => l.hom
    (((principalCech V f).X 0).localizedModuleMkLinearMap (Submonoid.powers g)
      (principalCechSource V f 0 v))) hd
  change principalCechTupleProjection (A := Ag) W fg 0 t
    ((principalCechDegreeBaseChangeIso V g f 0).hom _) =
    principalCechTupleProjection (A := Ag) W fg 0 t _
  dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hdv
  erw [hdv]
  rw [principalLocalizedModuleMap_source, principalCechSource_projection_apply,
    principalTupleBaseChangeIso_source]
  have hg := principalCechAugmentation_global (A := Ag) W fg
  have hgv := congrArg (fun l => l.hom
    (V.localizedModuleMkLinearMap (Submonoid.powers g) v)) hg
  change _ = principalCechTupleProjection (A := Ag) W fg 0 t _
  dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hgv
  erw [hgv]
  exact (principalCechSource_projection_apply (A := Ag) W fg 0 t _).symm

set_option backward.isDefEq.respectTransparency false in
def principalAugmentedCechBasicOpenIso (V : ModuleCat.{u} A) (g : A) {n : Nat}
    (f : Fin n → A) (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    principalAugmentedCech V g f hle ≅
      (((ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers
        g)))).mapHomologicalComplex
        (ComplexShape.up Nat)).obj
        (principalAugmentedCech (A := CommRingCat.of (Localization (Submonoid.powers g)))
          (V.localizedModule (Submonoid.powers g)) 1
          (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) (fun _ => by simp))) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun
      | 0 => principalBasicOpenAugmentationIso g V
      | q + 1 => principalCechBasicOpenDegreeIso g V f hle q)
    (fun i j hij => by
      obtain rfl : i + 1 = j := hij
      cases i with
      | zero => exact (principalBasicOpenAugmentationIso_comm g V f hle).symm
      | succ q => exact (principalCechBasicOpenDegreeIso_d g V f hle q).symm)

set_option backward.isDefEq.respectTransparency false in
lemma principalAugmentedCechBasicOpenIso_augmentation (V : ModuleCat.{u} A) (g : A) {n : Nat}
    (f : Fin n → A) (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    principalCechAugmentation V g f hle ≫
      (principalAugmentedCechBasicOpenIso V g f hle).hom.f 1 =
    (principalAugmentedCechBasicOpenIso V g f hle).hom.f 0 ≫
      (ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))).map
        (principalCechAugmentation (A := CommRingCat.of (Localization (Submonoid.powers g)))
          (V.localizedModule (Submonoid.powers g)) 1
          (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) (fun _ => by simp)) :=
  principalBasicOpenAugmentationIso_comm g V f hle

end BasicOpenComparison

section LocalExactness

open scoped Simplicial

variable (V : ModuleCat.{u} A) (f : Fin n → A)

abbrev principalCechFormalCover := FormalCoproduct.mk (Fin n) (fun i => basicOpen (f i))

def principalBasicOpenOneIsTerminal : IsTerminal (basicOpen (1 : A)) := by
  simpa only [basicOpen_one] using
    (_root_.Preorder.isTerminalTop (TopologicalSpace.Opens (PrimeSpectrum A)))

def principalCechExtraDegeneracy (j : Fin n) (hj : IsUnit (f j)) :
    ((principalCechFormalCover f).cech.augmentOfIsTerminal (FormalCoproduct.isTerminalIncl _
      (principalBasicOpenOneIsTerminal (A := A)))).ExtraDegeneracy :=
  (principalCechFormalCover f).extraDegeneracyCech (principalBasicOpenOneIsTerminal (A := A))
    (i₀ := j)
    (homOfLE (by
      change basicOpen (1 : A) ≤ basicOpen (f j)
      rw [← hj.unit_spec]
      calc
        basicOpen (1 : A) = basicOpen ((hj.unit : A) * ↑hj.unit⁻¹) := by simp
        _ ≤ basicOpen (hj.unit : A) := basicOpen_mul_le_left _ _))

abbrev principalCechFormalEvaluation := (FormalCoproduct.evalOp.{0} (TopologicalSpace.Opens
  (PrimeSpectrum A)) (ModuleCat.{u} A)).obj (principalPresheaf V)

def principalCechLocalContract (j : Fin n) (hj : IsUnit (f j)) (q : Nat) :
    (principalCech V f).X (q + 1) ⟶ (principalCech V f).X q :=
  (principalCechFormalEvaluation V).map ((principalCechExtraDegeneracy f j hj).s q).op

set_option backward.isDefEq.respectTransparency false in
lemma principalCechLocalContract_first_coface (j : Fin n) (hj : IsUnit (f j)) (q : Nat) :
    principalCechCoface V f q 0 ≫ principalCechLocalContract V f j hj q = 𝟙 _ := by
  change (principalCechFormalEvaluation V).map (((principalCechFormalCover f).cech.δ 0).op) ≫
    (principalCechFormalEvaluation V).map ((principalCechExtraDegeneracy f j hj).s q).op = _
  rw [← Functor.map_comp, ← op_comp]
  erw [(principalCechExtraDegeneracy f j hj).s_comp_δ₀]
  rw [op_id]
  erw [CategoryTheory.Functor.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma principalCechLocalContract_coface (j : Fin n) (hj : IsUnit (f j)) (q : Nat) (k : Fin (q +
  2)) :
    principalCechCoface V f (q + 1) k.succ ≫ principalCechLocalContract V f j hj (q + 1) =
    principalCechLocalContract V f j hj q ≫ principalCechCoface V f q k := by
  change (principalCechFormalEvaluation V).map (((principalCechFormalCover f).cech.δ k.succ).op)
    ≫ (principalCechFormalEvaluation V).map ((principalCechExtraDegeneracy f j hj).s (q + 1)).op =
    (principalCechFormalEvaluation V).map ((principalCechExtraDegeneracy f j hj).s q).op ≫
      (principalCechFormalEvaluation V).map (((principalCechFormalCover f).cech.δ k).op)
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
  erw [(principalCechExtraDegeneracy f j hj).s_comp_δ]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma principalCechLocalContract_d (j : Fin n) (hj : IsUnit (f j)) (q : Nat) :
    (principalCech V f).d (q + 1) (q + 2) ≫ principalCechLocalContract V f j hj (q + 1) =
      𝟙 _ - principalCechLocalContract V f j hj q ≫ (principalCech V f).d q (q + 1) := by
  rw [principalCech_d, principalCech_d, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Preadditive.add_comp,
    Preadditive.sum_comp, Preadditive.zsmul_comp, Fin.val_succ, pow_succ,
    principalCechLocalContract_first_coface, principalCechLocalContract_coface]
  simp only [mul_neg_one, neg_smul, Preadditive.comp_sum, Preadditive.comp_zsmul,
    Finset.sum_neg_distrib, sub_eq_add_neg]

def principalCechFormalPointIso :
    (principalCechFormalEvaluation V).obj (op ((FormalCoproduct.incl _).obj (basicOpen (1 : A)))) ≅
      (principalPresheaf V).obj (op (basicOpen 1)) :=
  ((FormalCoproduct.evalOpCompInlIsoId _ (ModuleCat.{u} A)).app (principalPresheaf V)).app
    (op (basicOpen 1))

def principalCechFormalAugmentation :
    (principalCechFormalEvaluation V).obj (op ((FormalCoproduct.incl _).obj (basicOpen (1 : A)))) ⟶
      (principalCech V f).X 0 :=
  (principalCechFormalEvaluation V).map ((((principalCechFormalCover f).cech.augmentOfIsTerminal
    (FormalCoproduct.isTerminalIncl _ (principalBasicOpenOneIsTerminal (A := A)))).hom.app (op
      ⦋0⦌)).op)

set_option backward.isDefEq.respectTransparency false in
lemma principalCechFormalAugmentation_eq :
    (principalCechFormalPointIso V).inv ≫ principalCechFormalAugmentation V f =
      principalCechAugmentation V 1 f (fun _ => by simp) := by
  apply Pi.hom_ext
  intro t
  change Fin 1 → Fin n at t
  dsimp only [principalCechFormalAugmentation, principalCechFormalEvaluation,
    principalCechFormalPointIso]
  simp only [Category.assoc, FormalCoproduct.evalOp_obj_map, Pi.lift_comp_π,
    ]
  dsimp only [FormalCoproduct.evalOpCompInlIsoId, Iso.app, NatIso.ofComponents]
  rw [← Category.assoc]
  erw [Pi.lift_comp_π, Category.id_comp]
  erw [principalCechAugmentation_π]
  exact congrArg (principalPresheaf V).map (Subsingleton.elim _ _)

def principalCechLocalContractAugmentation (j : Fin n) (hj : IsUnit (f j)) :
    (principalCech V f).X 0 ⟶ (principalPresheaf V).obj (op (basicOpen 1)) :=
  (principalCechFormalEvaluation V).map ((principalCechExtraDegeneracy f j hj).s').op ≫
    (principalCechFormalPointIso V).hom

set_option backward.isDefEq.respectTransparency false in
lemma principalCechLocalContractAugmentation_left (j : Fin n) (hj : IsUnit (f j)) :
    principalCechAugmentation V 1 f (fun _ => by simp) ≫
      principalCechLocalContractAugmentation V f j hj = 𝟙 _ := by
  rw [← principalCechFormalAugmentation_eq]
  change (principalCechFormalPointIso V).inv ≫
    ((principalCechFormalEvaluation V).map ((((principalCechFormalCover f).cech.augmentOfIsTerminal
      (FormalCoproduct.isTerminalIncl _ (principalBasicOpenOneIsTerminal (A := A)))).hom.app (op
        ⦋0⦌)).op) ≫
      (principalCechFormalEvaluation V).map ((principalCechExtraDegeneracy f j hj).s').op) ≫
        (principalCechFormalPointIso V).hom = _
  rw [← Functor.map_comp, ← op_comp]
  erw [(principalCechExtraDegeneracy f j hj).s'_comp_ε]
  rw [op_id]
  erw [CategoryTheory.Functor.map_id]
  simp

set_option backward.isDefEq.respectTransparency false in
lemma principalCechLocalContractAugmentation_coface (j : Fin n) (hj : IsUnit (f j)) :
    principalCechCoface V f 0 1 ≫ principalCechLocalContract V f j hj 0 =
      principalCechLocalContractAugmentation V f j hj ≫ principalCechAugmentation V 1 f (fun _
        => by simp) := by
  rw [← principalCechFormalAugmentation_eq]
  dsimp only [principalCechLocalContractAugmentation]
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  change (principalCechFormalEvaluation V).map (((principalCechFormalCover f).cech.δ 1).op) ≫
    (principalCechFormalEvaluation V).map ((principalCechExtraDegeneracy f j hj).s 0).op =
    (principalCechFormalEvaluation V).map ((principalCechExtraDegeneracy f j hj).s').op ≫
      (principalCechFormalEvaluation V).map ((((principalCechFormalCover f).cech.augmentOfIsTerminal
        (FormalCoproduct.isTerminalIncl _ (principalBasicOpenOneIsTerminal (A := A)))).hom.app
          (op ⦋0⦌)).op)
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
  erw [(principalCechExtraDegeneracy f j hj).s₀_comp_δ₁]

lemma principalCechLocalContract_d_zero (j : Fin n) (hj : IsUnit (f j)) :
    (principalCech V f).d 0 1 ≫ principalCechLocalContract V f j hj 0 =
      𝟙 _ - principalCechLocalContractAugmentation V f j hj ≫
        principalCechAugmentation V 1 f (fun _ => by simp) := by
  rw [principalCech_d, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Preadditive.add_comp, Preadditive.neg_comp, principalCechLocalContract_first_coface,
    principalCechLocalContractAugmentation_coface, sub_eq_add_neg]

set_option backward.isDefEq.respectTransparency false in
lemma principalExactAt_of_contraction (K : CochainComplex (ModuleCat.{u} A) Nat)
    (h : ∀ q, K.X (q + 1) ⟶ K.X q)
    (h0 : K.d 0 1 ≫ h 0 = 𝟙 _)
    (hs : ∀ q, h q ≫ K.d q (q + 1) + K.d (q + 1) (q + 2) ≫ h (q + 1) = 𝟙 _)
    (q : Nat) : K.ExactAt q := by
  cases q with
  | zero =>
    rw [K.exactAt_iff' 0 0 1 (CochainComplex.prev_nat_zero) (CochainComplex.next Nat 0),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact (K.d 0 0).hom (K.d 0 1).hom
    rw [K.shape 0 0 (by decide)]
    rw [ModuleCat.hom_zero, LinearMap.exact_zero_iff_injective]
    have hi : Function.LeftInverse (h 0) (K.d 0 1) := fun x =>
      congrArg (fun l => l.hom x) h0
    exact hi.injective
  | succ q =>
    rw [K.exactAt_iff' q (q + 1) (q + 2) (CochainComplex.prev_nat_succ q) (CochainComplex.next
      Nat (q + 1)),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro x
    constructor
    · intro hx
      change (K.d (q + 1) (q + 2)).hom x = 0 at hx
      refine ⟨h q x, ?_⟩
      change (K.d q (q + 1)).hom (h q x) = x
      have hh := congrArg (fun l => l.hom x) (hs q)
      simpa only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
        LinearMap.comp_apply, hx, map_zero, add_zero, ModuleCat.hom_id, LinearMap.id_apply] using hh
    · rintro ⟨y, rfl⟩
      exact congrArg (fun l => l.hom y) (K.d_comp_d q (q + 1) (q + 2))

set_option backward.isDefEq.respectTransparency false in
lemma principalAugmentedCech_exact_of_isUnit (j : Fin n) (hj : IsUnit (f j)) (q : Nat) :
    (principalAugmentedCech V 1 f (fun _ => by simp)).ExactAt q := by
  let K := principalAugmentedCech V 1 f (fun _ => by simp)
  let h : ∀ q, K.X (q + 1) ⟶ K.X q
    | 0 => principalCechLocalContractAugmentation V f j hj
    | q + 1 => principalCechLocalContract V f j hj q
  apply principalExactAt_of_contraction K h (principalCechLocalContractAugmentation_left V f j
    hj) _ q
  intro q
  cases q with
  | zero =>
    change principalCechLocalContractAugmentation V f j hj ≫ principalCechAugmentation V 1 f
      (fun _ => by simp) +
      (principalCech V f).d 0 1 ≫ principalCechLocalContract V f j hj 0 = 𝟙 _
    rw [principalCechLocalContract_d_zero]
    exact add_sub_cancel _ _
  | succ q =>
    change principalCechLocalContract V f j hj q ≫ (principalCech V f).d q (q + 1) +
      (principalCech V f).d (q + 1) (q + 2) ≫ principalCechLocalContract V f j hj (q + 1) = 𝟙 _
    rw [principalCechLocalContract_d]
    exact add_sub_cancel _ _

set_option backward.isDefEq.respectTransparency false in
lemma principalAugmentedCech_exact_of_unitIdeal (V : ModuleCat.{u} A) (f : Fin n → A)
    (hcover : Ideal.span (Set.range f) = ⊤) (q : Nat) :
    (principalAugmentedCech V 1 f (fun _ => by simp)).ExactAt q := by
  apply exact_of_unitIdeal_localizations f hcover
    ((principalAugmentedCech V 1 f (fun _ => by simp)).sc q)
  intro j
  have hj := principalAugmentedCech_exact_of_isUnit (A := CommRingCat.of (Localization
    (Submonoid.powers (f j))))
    (V.localizedModule (Submonoid.powers (f j)))
    (fun i => algebraMap A (Localization (Submonoid.powers (f j))) (f i)) j
    (IsLocalization.Away.algebraMap_isUnit (f j)) q
  exact hj.of_iso (principalAugmentedCechLocalizationIso V f (f j)).symm

set_option backward.isDefEq.respectTransparency false in
lemma principalBasicOpenCover_unitIdeal (g : A)
    (hcover : iSup (fun i => basicOpen (f i)) = basicOpen g) :
    Ideal.span (Set.range (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i))) = ⊤
      := by
  apply iSup_basicOpen_eq_top_iff.mp
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro p
  constructor
  · intro _
    trivial
  · intro _
    have hg : PrimeSpectrum.comap (algebraMap A (Localization (Submonoid.powers g))) p ∈
        basicOpen g := by
      change algebraMap A (Localization (Submonoid.powers g)) g ∉ p.asIdeal
      exact Ideal.notMem_of_isUnit p.asIdeal (IsLocalization.Away.algebraMap_isUnit g)
    rw [← hcover] at hg
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hg
    apply TopologicalSpace.Opens.mem_iSup.mpr
    exact ⟨i, hi⟩

set_option backward.isDefEq.respectTransparency false in
lemma principalAugmentedCech_exact_on_basicOpen (V : ModuleCat.{u} A) (g : A)
    (f : Fin n → A) (hle : ∀ i, basicOpen (f i) ≤ basicOpen g)
    (hcover : iSup (fun i => basicOpen (f i)) = basicOpen g) (q : Nat) :
    (principalAugmentedCech V g f hle).ExactAt q := by
  let Ag := CommRingCat.of (Localization (Submonoid.powers g))
  let W := V.localizedModule (Submonoid.powers g)
  let fg : Fin n → Ag := fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)
  let R := ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))
  have h := principalAugmentedCech_exact_of_unitIdeal (A := Ag) W fg
    (principalBasicOpenCover_unitIdeal f g hcover) q
  have hR : ((R.mapHomologicalComplex (ComplexShape.up Nat)).obj
      (principalAugmentedCech (A := Ag) W 1 fg (fun _ => by simp))).ExactAt q := by
    apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      ((principalAugmentedCech (A := Ag) W 1 fg (fun _ => by simp)).sc q)).mp h
  exact hR.of_iso (principalAugmentedCechBasicOpenIso V g f hle).symm

end LocalExactness

section Naturality

variable {V W : ModuleCat.{u} A} (l : V ⟶ W) (g : A)

abbrev principalSectionMap (U : (Spec A).Opens) :=
  (modulesSpecToSheaf.map (tilde.map l)).hom.app (op U)

set_option backward.isDefEq.respectTransparency false in
lemma principalToOpen_map_apply (U : (Spec A).Opens) (v : V) :
    principalSectionMap l U (tilde.toOpen V U v) = tilde.toOpen W U (l v) :=
  congrArg (fun k => k.hom v) (tilde.toOpen_map_app l U)

set_option backward.isDefEq.respectTransparency false in
lemma principalTupleBaseChangeIso_naturality (f : Fin n → A) {q : Nat} (t : Fin (q + 1) → Fin n) :
    (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map
      (principalSectionMap l (principalTupleOpen f t)) ≫ (principalTupleBaseChangeIso W g f t).hom =
    (principalTupleBaseChangeIso V g f t).hom ≫
      principalSectionMap (A := CommRingCat.of (Localization (Submonoid.powers g)))
        ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map l)
        (principalTupleOpen (A := CommRingCat.of (Localization (Submonoid.powers g)))
          (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) t) := by
  let Ag := CommRingCat.of (Localization (Submonoid.powers g))
  let L := ModuleCat.localizedModuleFunctor (Submonoid.powers g)
  let fg : Fin n → Ag := fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)
  let a := principalTupleProduct f t
  let Wg := W.localizedModule (Submonoid.powers g)
  let b := principalTupleProduct fg t
  apply (cancel_epi (L.map (principalTupleLocalizationIso V f t).inv)).mp
  apply (cancel_mono (principalTupleLocalizationIso (A := Ag) Wg fg t).hom).mp
  apply principalIteratedLocalization_hom_ext V a g
    (ModuleCat.of _ (LocalizedModule (Submonoid.powers b) Wg))
    (fun s => by
      obtain ⟨m, hm⟩ := s.property
      change a ^ m = (s : A) at hm
      rw [← hm, map_pow]
      apply IsUnit.pow
      rw [← (Algebra.lsmul A (A := Localization (Submonoid.powers b)) A
        (LocalizedModule (Submonoid.powers b) Wg)).commutes]
      have hb : algebraMap A (Localization (Submonoid.powers g)) a = b :=
        principalTupleProduct_map g f t
      rw [IsScalarTower.algebraMap_apply A Ag (Localization (Submonoid.powers b)), hb]
      exact (IsLocalization.Away.algebraMap_isUnit b
        (S := Localization (Submonoid.powers b))).map _)
  intro v
  let x := (ModuleCat.of A (LocalizedModule (Submonoid.powers a) V)).localizedModuleMkLinearMap
    (Submonoid.powers g) (LocalizedModule.mkLinearMap _ V v)
  change (principalTupleLocalizationIso (A := Ag) Wg fg t).hom
    ((principalTupleBaseChangeIso W g f t).hom
      (L.map (principalSectionMap l (principalTupleOpen f t))
        (L.map (principalTupleLocalizationIso V f t).inv x))) =
    (principalTupleLocalizationIso (A := Ag) Wg fg t).hom
      (principalSectionMap (A := Ag) (L.map l) (principalTupleOpen fg t)
        ((principalTupleBaseChangeIso V g f t).hom
          (L.map (principalTupleLocalizationIso V f t).inv x)))
  dsimp only [x, a]
  rw [principalLocalizedModuleMap_source, principalTupleLocalizationIso_inv_source,
    principalLocalizedModuleMap_source, principalToOpen_map_apply,
      principalTupleBaseChangeIso_source,
    principalTupleBaseChangeIso_source]
  apply congrArg (principalTupleLocalizationIso (A := Ag) Wg fg t).hom
  have hm := principalToOpen_map_apply (A := Ag)
    (V := V.localizedModule (Submonoid.powers g)) (W := Wg) (L.map l)
    (principalTupleOpen (A := Ag) fg t) (V.localizedModuleMkLinearMap (Submonoid.powers g) v)
  erw [hm, principalLocalizedModuleMap_source]

set_option backward.isDefEq.respectTransparency false in
lemma principalCechMap_projection (f : Fin n → A) (q : Nat) (t : Fin (q + 1) → Fin n) :
    (principalCechMap l f).f q ≫ principalCechTupleProjection W f q t =
      principalCechTupleProjection V f q t ≫ principalSectionMap l (principalTupleOpen f t) := by
  change Limits.Pi.map (fun t : Fin (q + 1) → Fin n => principalSectionMap l (principalTupleOpen
    f t)) ≫
    Pi.π _ t = _
  exact Pi.map_π _ t

set_option backward.isDefEq.respectTransparency false in
lemma principalCechDegreeBaseChangeIso_naturality (f : Fin n → A) (q : Nat) :
    (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map ((principalCechMap l f).f q) ≫
      (principalCechDegreeBaseChangeIso W g f q).hom =
    (principalCechDegreeBaseChangeIso V g f q).hom ≫
      (principalCechMap (A := CommRingCat.of (Localization (Submonoid.powers g)))
        ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map l)
        (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i))).f q := by
  apply Pi.hom_ext
  intro t
  change Fin (q + 1) → Fin n at t
  change _ ≫ principalCechTupleProjection
    (A := CommRingCat.of (Localization (Submonoid.powers g)))
    (W.localizedModule (Submonoid.powers g))
    (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) q t = _
  rw [Category.assoc, principalCechDegreeBaseChangeIso_projection, ← Category.assoc,
    ← Functor.map_comp]
  rw [principalCechMap_projection, Functor.map_comp, Category.assoc,
    principalTupleBaseChangeIso_naturality,
    ← Category.assoc, ← principalCechDegreeBaseChangeIso_projection]
  simp only [Category.assoc]
  erw [principalCechMap_projection]
  rfl

lemma principalGlobalSectionsIso_naturality :
    l ≫ (principalGlobalSectionsIso W).hom =
      (principalGlobalSectionsIso V).hom ≫ principalSectionMap l (basicOpen 1) := by
  rw [principalGlobalSectionsIso_hom, principalGlobalSectionsIso_hom]
  exact (tilde.toOpen_map_app l (basicOpen 1)).symm

set_option backward.isDefEq.respectTransparency false in
lemma principalAugmentationBaseChangeIso_naturality :
    (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map (principalSectionMap l
      (basicOpen 1)) ≫
      (principalAugmentationBaseChangeIso W g).hom =
    (principalAugmentationBaseChangeIso V g).hom ≫
      principalSectionMap (A := CommRingCat.of (Localization (Submonoid.powers g)))
        ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map l) (basicOpen 1) := by
  let L := ModuleCat.localizedModuleFunctor (Submonoid.powers g)
  have h : principalSectionMap l (basicOpen 1) ≫ (principalGlobalSectionsIso W).inv =
      (principalGlobalSectionsIso V).inv ≫ l := by
    apply (cancel_epi (principalGlobalSectionsIso V).hom).mp
    rw [← Category.assoc, ← principalGlobalSectionsIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Iso.hom_inv_id_assoc]
  change L.map (principalSectionMap l (basicOpen 1)) ≫
    L.map (principalGlobalSectionsIso W).inv ≫
      (principalGlobalSectionsIso (A := CommRingCat.of (Localization (Submonoid.powers g)))
        (W.localizedModule (Submonoid.powers g))).hom = _
  rw [← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc]
  erw [principalGlobalSectionsIso_naturality (A := CommRingCat.of (Localization
    (Submonoid.powers g))) (L.map l)]
  rfl

set_option backward.isDefEq.respectTransparency false in
def principalAugmentedCechMap (a : A) (f : Fin n → A) (hle : ∀ i, basicOpen (f i) ≤ basicOpen a) :
    principalAugmentedCech V a f hle ⟶ principalAugmentedCech W a f hle where
  f | 0 => principalSectionMap l (basicOpen a)
    | q + 1 => (principalCechMap l f).f q
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    cases i with
    | zero => exact principalCechAugmentation_naturality l a f hle
    | succ q => exact (principalCechMap l f).comm q (q + 1)

set_option backward.isDefEq.respectTransparency false in
lemma principalAugmentedCechLocalizationIso_naturality (f : Fin n → A) :
    ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).mapHomologicalComplex
      (ComplexShape.up Nat)).map (principalAugmentedCechMap l 1 f (fun _ => by simp)) ≫
      (principalAugmentedCechLocalizationIso W f g).hom =
    (principalAugmentedCechLocalizationIso V f g).hom ≫
      principalAugmentedCechMap (A := CommRingCat.of (Localization (Submonoid.powers g)))
        ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map l) 1
        (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) (fun _ => by simp) := by
  ext q : 1
  cases q with
  | zero => exact principalAugmentationBaseChangeIso_naturality l g
  | succ q => exact principalCechDegreeBaseChangeIso_naturality l g f q

set_option backward.isDefEq.respectTransparency false in
lemma principalBasicOpenAugmentationIso_naturality :
    principalSectionMap l (basicOpen g) ≫ (principalBasicOpenAugmentationIso g W).hom =
    (principalBasicOpenAugmentationIso g V).hom ≫
      (ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))).map
        (principalSectionMap (A := CommRingCat.of (Localization (Submonoid.powers g)))
          ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map l) (basicOpen 1)) := by
  let Ag := CommRingCat.of (Localization (Submonoid.powers g))
  let L := ModuleCat.localizedModuleFunctor (Submonoid.powers g)
  apply principalBasicOpen_hom_ext g V
    ((principalPresheaf (A := Ag) (W.localizedModule (Submonoid.powers g))).obj (op (basicOpen 1)))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change (principalBasicOpenAugmentationIso g W).hom
    (principalSectionMap l (basicOpen g) (tilde.toOpen V (basicOpen g) v)) =
    principalSectionMap (A := Ag) (L.map l) (basicOpen 1)
      ((principalBasicOpenAugmentationIso g V).hom (tilde.toOpen V (basicOpen g) v))
  rw [principalToOpen_map_apply, principalBasicOpenAugmentationIso_source,
    principalBasicOpenAugmentationIso_source]
  have hm := congrArg (fun k => k.hom (V.localizedModuleMkLinearMap (Submonoid.powers g) v))
    (principalGlobalSectionsIso_naturality (A := Ag) (L.map l))
  dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hm
  rw [principalLocalizedModuleMap_source] at hm
  exact hm

set_option backward.isDefEq.respectTransparency false in
lemma principalCechBasicOpenDegreeIso_naturality (f : Fin n → A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) (q : Nat) :
    (principalCechMap l f).f q ≫ (principalCechBasicOpenDegreeIso g W f hle q).hom =
    (principalCechBasicOpenDegreeIso g V f hle q).hom ≫
      (ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))).map
        ((principalCechMap (A := CommRingCat.of (Localization (Submonoid.powers g)))
          ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map l)
          (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i))).f q) := by
  let R := ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))
  change (principalCechMap l f).f q ≫ principalLocalizationUnit g _ ≫
    R.map (principalCechDegreeBaseChangeIso W g f q).hom =
    (principalLocalizationUnit g _ ≫ R.map (principalCechDegreeBaseChangeIso V g f q).hom) ≫ _
  rw [← Category.assoc, principalLocalizationUnit_naturality, Category.assoc,
    ← Functor.map_comp, principalCechDegreeBaseChangeIso_naturality, Functor.map_comp,
      Category.assoc]

set_option backward.isDefEq.respectTransparency false in
lemma principalAugmentedCechBasicOpenIso_naturality (f : Fin n → A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    principalAugmentedCechMap l g f hle ≫ (principalAugmentedCechBasicOpenIso W g f hle).hom =
    (principalAugmentedCechBasicOpenIso V g f hle).hom ≫
      ((ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers
        g)))).mapHomologicalComplex
        (ComplexShape.up Nat)).map
        (principalAugmentedCechMap (A := CommRingCat.of (Localization (Submonoid.powers g)))
          ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map l) 1
          (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) (fun _ => by simp))
            := by
  ext q : 1
  cases q with
  | zero => exact principalBasicOpenAugmentationIso_naturality l g
  | succ q => exact principalCechBasicOpenDegreeIso_naturality l g f hle q

set_option backward.isDefEq.respectTransparency false in
lemma principalCechLocalizationIso_naturality (f : Fin n → A) :
    ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).mapHomologicalComplex
      (ComplexShape.up Nat)).map (principalCechMap l f) ≫
      (principalCechLocalizationIso W f g).hom =
    (principalCechLocalizationIso V f g).hom ≫
      principalCechMap (A := CommRingCat.of (Localization (Submonoid.powers g)))
        ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map l)
        (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) := by
  ext q : 1
  exact principalCechDegreeBaseChangeIso_naturality l g f q

end Naturality

section FractionCoordinates

variable (V : ModuleCat.{u} A) (g : A)

def principalLocalizationPowerCongr {R : CommRingCat.{u}} {a b : R} (h : a = b) (s :
  Submonoid.powers a) :
    Submonoid.powers b := ⟨s, by simpa only [← h] using s.property⟩

lemma principalLocalizedModuleCongr_fraction {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    {a b : R} (h : a = b) (v : M) (s : Submonoid.powers a) :
    (principalLocalizedModuleCongr M h).hom (LocalizedModule.mk v s) =
      LocalizedModule.mk v (principalLocalizationPowerCongr h s) := by
  subst b
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma principalTupleIteratedLocalizationIso_fraction (f : Fin n → A) {q : Nat} (t : Fin (q + 1)
  → Fin n)
    (v : V) (s : Submonoid.powers (principalTupleProduct f t)) (r : Submonoid.powers g) :
    (principalTupleIteratedLocalizationIso V g f t).hom
      ((Shrink.linearEquiv.{u} A
        (LocalizedModule (Submonoid.powers g)
          (LocalizedModule (Submonoid.powers (principalTupleProduct f t)) V))).symm
          (LocalizedModule.mk (LocalizedModule.mk v s) r)) =
      LocalizedModule.mk
        (IsLocalizedModule.mk' (V.localizedModuleMkLinearMap (Submonoid.powers g)) v r)
        (principalLocalizationPowerCongr (principalTupleProduct_map g f t)
          (principalLocalizationPower (principalTupleProduct f t) g s)) := by
  change (principalLocalizedModuleCongr
    (R := CommRingCat.of (Localization (Submonoid.powers g)))
    (V.localizedModule (Submonoid.powers g)) (principalTupleProduct_map g f t)).hom
    (principalIteratedLocalizationEquiv V (principalTupleProduct f t) g _) = _
  rw [principalIteratedLocalizationEquiv_fraction, principalLocalizedModuleCongr_fraction]

set_option backward.isDefEq.respectTransparency false in
lemma principalCechBasicOpenDegreeIso_projection (f : Fin n → A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) (q : Nat)
    (t : Fin (q + 1) → Fin n) :
    (principalCechBasicOpenDegreeIso g V f hle q).hom ≫
      (ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))).map
        (principalCechTupleProjection (A := CommRingCat.of (Localization (Submonoid.powers g)))
          (V.localizedModule (Submonoid.powers g))
          (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) q t) =
    principalCechTupleProjection V f q t ≫
      principalLocalizationUnit g ((principalPresheaf V).obj (op (principalTupleOpen f t))) ≫
      (ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))).map
        (principalTupleBaseChangeIso V g f t).hom := by
  let R := ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))
  change (principalLocalizationUnit g _ ≫
    R.map (principalCechDegreeBaseChangeIso V g f q).hom) ≫ _ = _
  rw [Category.assoc, ← Functor.map_comp, principalCechDegreeBaseChangeIso_projection,
    Functor.map_comp, ← Category.assoc, ← principalLocalizationUnit_naturality,
    Category.assoc]

set_option backward.isDefEq.respectTransparency false in
lemma principalTupleBaseChangeIso_fraction (f : Fin n → A) {q : Nat} (t : Fin (q + 1) → Fin n)
    (v : V) (s : Submonoid.powers (principalTupleProduct f t)) :
    (principalTupleLocalizationIso (A := CommRingCat.of (Localization (Submonoid.powers g)))
      (V.localizedModule (Submonoid.powers g))
      (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) t).hom
      ((principalTupleBaseChangeIso V g f t).hom
        (((principalPresheaf V).obj (op (principalTupleOpen f t))).localizedModuleMkLinearMap
          (Submonoid.powers g) ((principalTupleLocalizationIso V f t).inv
            (LocalizedModule.mk v s)))) =
    LocalizedModule.mk (V.localizedModuleMkLinearMap (Submonoid.powers g) v)
      (principalLocalizationPowerCongr (principalTupleProduct_map g f t)
        (principalLocalizationPower (principalTupleProduct f t) g s)) := by
  let Ag := CommRingCat.of (Localization (Submonoid.powers g))
  let Vg := V.localizedModule (Submonoid.powers g)
  let fg : Fin n → Ag := fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)
  let x := ((principalPresheaf V).obj (op (principalTupleOpen f t))).localizedModuleMkLinearMap
    (Submonoid.powers g) ((principalTupleLocalizationIso V f t).inv (LocalizedModule.mk v s))
  change (principalTupleLocalizationIso (A := Ag) Vg fg t).toLinearEquiv
    ((principalTupleLocalizationIso (A := Ag) Vg fg t).toLinearEquiv.symm
      ((principalTupleIteratedLocalizationIso V g f t).hom
        ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).map
          (principalTupleLocalizationIso V f t).hom x))) = _
  rw [LinearEquiv.apply_symm_apply]
  dsimp only [x]
  rw [principalLocalizedModuleMap_source]
  rw [show (principalTupleLocalizationIso V f t).hom
    ((principalTupleLocalizationIso V f t).inv (LocalizedModule.mk v s)) = LocalizedModule.mk v
      s from
      (principalTupleLocalizationIso V f t).toLinearEquiv.apply_symm_apply _]
  exact (principalTupleIteratedLocalizationIso_fraction V g f t v s 1).trans
    (congrArg (fun x => LocalizedModule.mk x _)
      (IsLocalizedModule.mk'_one (Submonoid.powers g)
        (V.localizedModuleMkLinearMap (Submonoid.powers g)) v))

end FractionCoordinates

end Projective.GeometricCohomology.AffineCech
