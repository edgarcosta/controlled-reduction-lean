import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Category.ModuleCat.Localization
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.RingTheory.LocalProperties.Exactness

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

end Projective.GeometricCohomology.AffineCech
