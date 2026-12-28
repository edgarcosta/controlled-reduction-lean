import PoleReduction.DifferentialForms.AffineCech.Localization

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PrimeSpectrum Opposite
open Projective.GeometricCohomology.AffineCech

universe u
variable {A : CommRingCat.{u}} {n : Nat} (V : ModuleCat.{u} A) (f : Fin n → A)

example : CochainComplex (ModuleCat.{u} A) Nat := principalCech V f

example (q : Nat) :
    (principalCech V f).X q ≅ ModuleCat.of A
      (∀ t : Fin (q + 1) → Fin n,
        LocalizedModule (Submonoid.powers (Finset.univ.prod fun j => f (t j))) V) :=
  principalCechDegreeIso V f q

example (g : A) (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    (principalAugmentedCech V g f hle).X 0 =
      (modulesSpecToSheaf.obj (tilde V)).obj.obj (op (basicOpen g)) := rfl

example (g : A) (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    (principalAugmentedCech V g f hle).d 0 1 = principalCechAugmentation V g f hle := rfl

example (g : A) (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) (q : Nat) :
    (principalAugmentedCech V g f hle).X (q + 1) = (principalCech V f).X q := rfl

example (t : Fin 1 → Fin n) (v : V) :
    (principalCechDegreeIso V f 0).hom
      (principalCechAugmentation V 1 f (fun _ => by simp)
        ((principalGlobalSectionsIso V).hom v)) t =
      LocalizedModule.mkLinearMap (Submonoid.powers (principalTupleProduct f t)) V v :=
  principalCechAugmentation_global_degree V f t v

example (q : Nat) (t : Fin (q + 2) → Fin n) :
    (principalCech V f).d q (q + 1) ≫ (principalCechDegreeIso V f (q + 1)).hom ≫
        ModuleCat.ofHom (LinearMap.proj t) =
      ∑ k : Fin (q + 2), (-1 : Int) ^ k.val •
        ((principalCechDegreeIso V f q).hom ≫
          ModuleCat.ofHom (LinearMap.proj (t ∘ k.succAbove)) ≫
          ModuleCat.ofHom (principalLocalizationMap V (principalTupleProduct_delete_dvd f t k))) :=
  principalCech_d_localization V f q t

example {W : ModuleCat.{u} A} (l : V ⟶ W) (g : A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    (modulesSpecToSheaf.map (tilde.map l)).hom.app (op (basicOpen g)) ≫
      principalCechAugmentation W g f hle =
    principalCechAugmentation V g f hle ≫ (principalCechMap l f).f 0 :=
  principalCechAugmentation_naturality l g f hle

example (hcover : Ideal.span (Set.range f) = ⊤) (S : ShortComplex (ModuleCat.{u} A))
    (hlocal : ∀ i,
      (S.map (ModuleCat.localizedModuleFunctor (Submonoid.powers (f i)))).Exact) :
    S.Exact := exact_of_unitIdeal_localizations f hcover S hlocal

example (q : Nat) : IsZero ((principalCech V (Fin.elim0 : Fin 0 → A)).X q) := by
  let _ : IsEmpty (Fin (q + 1) → Fin 0) := ⟨fun t => Fin.elim0 (t 0)⟩
  exact IsZero.of_iso (ModuleCat.isZero_of_subsingleton _)
    (principalCechDegreeIso V Fin.elim0 q)

example (g : A) (hg : IsNilpotent g) :
    IsZero ((principalPresheaf V).obj (op (basicOpen g))) := by
  have hz : (0 : A) ∈ Submonoid.powers g := hg
  let _ := LocalizedModule.subsingleton (S := Submonoid.powers g) (M := V) hz
  exact IsZero.of_iso (ModuleCat.isZero_of_subsingleton _) (principalSectionLocalizationIso V g)

example (a : A) :
    principalTupleProduct (fun _ : Fin 1 => a) (fun _ : Fin 2 => (0 : Fin 1)) = a * a := by
  simp [principalTupleProduct, pow_two]

example (V₀ : ModuleCat.{u} (CommRingCat.of PUnit)) :
    CochainComplex (ModuleCat.{u} (CommRingCat.of PUnit)) Nat :=
  principalAugmentedCech V₀ 1 (Fin.elim0 : Fin 0 → PUnit) (fun i => i.elim0)

section LocalizationComparisons

variable (g : A)
local notation "Ag" => CommRingCat.of (Localization (Submonoid.powers g))
local notation "L" => ModuleCat.localizedModuleFunctor (Submonoid.powers g)
local notation "Res" => ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))
local notation "Vg" => V.localizedModule (Submonoid.powers g)
local notation "fg" => (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i))

example :
    (((L).mapHomologicalComplex (ComplexShape.up Nat)).obj (principalCech V f)) ≅
      principalCech (A := Ag) Vg fg := principalCechLocalizationIso V f g

example :
    (((L).mapHomologicalComplex (ComplexShape.up Nat)).obj
      (principalAugmentedCech V 1 f (fun _ => by simp))) ≅
      principalAugmentedCech (A := Ag) Vg 1 fg (fun _ => by simp) :=
  principalAugmentedCechLocalizationIso V f g

example (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    principalAugmentedCech V g f hle ≅
      (((Res).mapHomologicalComplex (ComplexShape.up Nat)).obj
        (principalAugmentedCech (A := Ag) Vg 1 fg (fun _ => by simp))) :=
  principalAugmentedCechBasicOpenIso V g f hle

example :
    (L).map (principalCechAugmentation V 1 f (fun _ => by simp)) ≫
        (principalCechLocalizationIso V f g).hom.f 0 =
      (principalAugmentedCechLocalizationIso V f g).hom.f 0 ≫
        principalCechAugmentation (A := Ag) Vg 1 fg (fun _ => by simp) :=
  principalAugmentedCechLocalizationIso_augmentation V f g

example (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    principalCechAugmentation V g f hle ≫
        (principalAugmentedCechBasicOpenIso V g f hle).hom.f 1 =
      (principalAugmentedCechBasicOpenIso V g f hle).hom.f 0 ≫
        (Res).map (principalCechAugmentation (A := Ag) Vg 1 fg (fun _ => by simp)) :=
  principalAugmentedCechBasicOpenIso_augmentation V g f hle

example :
    (principalAugmentedCechLocalizationIso V f g).hom.f 0 =
      (L).map (principalGlobalSectionsIso V).inv ≫
        (principalGlobalSectionsIso (A := Ag) Vg).hom :=
  principalAugmentedCechLocalizationIso_f_zero V g f

example (q : Nat) :
    (principalAugmentedCechLocalizationIso V f g).hom.f (q + 1) =
      (principalCechLocalizationIso V f g).hom.f q :=
  principalAugmentedCechLocalizationIso_f_succ V g f q

example (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) (v : V) :
    (principalAugmentedCechBasicOpenIso V g f hle).hom.f 0
      (tilde.toOpen V (basicOpen g) v) =
    (principalGlobalSectionsIso (A := Ag) Vg).hom
      (V.localizedModuleMkLinearMap (Submonoid.powers g) v) := by
  exact principalBasicOpenAugmentationIso_source g V v

example (a : A) (v : V) (s : Submonoid.powers a) (t : Submonoid.powers g) :
    principalIteratedLocalizationEquiv V a g
      ((Shrink.linearEquiv.{u} A
        (LocalizedModule (Submonoid.powers g) (LocalizedModule (Submonoid.powers a) V))).symm
        (LocalizedModule.mk (LocalizedModule.mk v s) t)) =
      LocalizedModule.mk
        (IsLocalizedModule.mk' (V.localizedModuleMkLinearMap (Submonoid.powers g)) v t)
        (principalLocalizationPower a g s) :=
  principalIteratedLocalizationEquiv_fraction V a g v s t

example {W : ModuleCat.{u} A} (l : V ⟶ W) :
    (((L).mapHomologicalComplex (ComplexShape.up Nat)).map
      (principalAugmentedCechMap l 1 f (fun _ => by simp))) ≫
      (principalAugmentedCechLocalizationIso W f g).hom =
    (principalAugmentedCechLocalizationIso V f g).hom ≫
      principalAugmentedCechMap (A := Ag) ((L).map l) 1 fg (fun _ => by simp) :=
  principalAugmentedCechLocalizationIso_naturality l g f

example {W : ModuleCat.{u} A} (l : V ⟶ W)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    principalAugmentedCechMap l g f hle ≫
      (principalAugmentedCechBasicOpenIso W g f hle).hom =
    (principalAugmentedCechBasicOpenIso V g f hle).hom ≫
      (((Res).mapHomologicalComplex (ComplexShape.up Nat)).map
        (principalAugmentedCechMap (A := Ag) ((L).map l) 1 fg (fun _ => by simp))) :=
  principalAugmentedCechBasicOpenIso_naturality l g f hle

end LocalizationComparisons

example (j : Fin n) (hj : IsUnit (f j)) (q : Nat) :
    (principalAugmentedCech V 1 f (fun _ => by simp)).ExactAt q :=
  principalAugmentedCech_exact_of_isUnit V f j hj q

example (hcover : Ideal.span (Set.range f) = ⊤) (q : Nat) :
    (principalAugmentedCech V 1 f (fun _ => by simp)).ExactAt q := by
  apply exact_of_unitIdeal_localizations f hcover
    ((principalAugmentedCech V 1 f (fun _ => by simp)).sc q)
  intro j
  have h := principalAugmentedCech_exact_of_isUnit
    (A := CommRingCat.of (Localization (Submonoid.powers (f j))))
    (V.localizedModule (Submonoid.powers (f j)))
    (fun i => algebraMap A (Localization (Submonoid.powers (f j))) (f i)) j
    (IsLocalization.Away.algebraMap_isUnit (f j)) q
  exact h.of_iso (principalAugmentedCechLocalizationIso V f (f j)).symm

example (g : A) (hle : ∀ i, basicOpen (f i) ≤ basicOpen g)
    (hcover : iSup (fun i => basicOpen (f i)) = basicOpen g) (q : Nat) :
    (principalAugmentedCech V g f hle).ExactAt q := by
  let Ag := CommRingCat.of (Localization (Submonoid.powers g))
  let W := V.localizedModule (Submonoid.powers g)
  let fg : Fin n → Ag := fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)
  let Res := ModuleCat.restrictScalars (algebraMap A (Localization (Submonoid.powers g)))
  have h := principalAugmentedCech_exact_of_unitIdeal (A := Ag) W fg
    (principalBasicOpenCover_unitIdeal f g hcover) q
  have hRes : (((Res).mapHomologicalComplex (ComplexShape.up Nat)).obj
      (principalAugmentedCech (A := Ag) W 1 fg (fun _ => by simp))).ExactAt q := by
    apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      ((principalAugmentedCech (A := Ag) W 1 fg (fun _ => by simp)).sc q)).mp h
  exact hRes.of_iso (principalAugmentedCechBasicOpenIso V g f hle).symm

example (hcover : Ideal.span (Set.range f) = ⊤) (q : Nat) :
    (principalAugmentedCech V 1 f (fun _ => by simp)).ExactAt q :=
  principalAugmentedCech_exact_of_unitIdeal V f hcover q

example (g : A) (hle : ∀ i, basicOpen (f i) ≤ basicOpen g)
    (hcover : iSup (fun i => basicOpen (f i)) = basicOpen g) (q : Nat) :
    (principalAugmentedCech V g f hle).ExactAt q :=
  principalAugmentedCech_exact_on_basicOpen V g f hle hcover q

example (V₀ : ModuleCat.{u} (CommRingCat.of PUnit)) (q : Nat) :
    (principalAugmentedCech V₀ 1 (Fin.elim0 : Fin 0 → PUnit) (fun i => i.elim0)).ExactAt q :=
  principalAugmentedCech_exact_of_unitIdeal V₀ Fin.elim0 (by exact Subsingleton.elim _ _) q

example (g : A) (hg : IsNilpotent g) (q : Nat) :
    (principalAugmentedCech V g (Fin.elim0 : Fin 0 → A) (fun i => i.elim0)).ExactAt q :=
  principalAugmentedCech_exact_on_basicOpen V g Fin.elim0 (fun i => i.elim0)
    (by simp [(basicOpen_eq_bot_iff g).mpr hg]) q

example (a g : A) (r : Localization (Submonoid.powers g))
    (x : (ModuleCat.of A (LocalizedModule (Submonoid.powers a) V)).localizedModule
      (Submonoid.powers g)) :
    principalIteratedLocalizationEquiv V a g (r • x) =
      r • principalIteratedLocalizationEquiv V a g x :=
  map_smul (principalIteratedLocalizationEquiv V a g) r x

example (g : A) (q : Nat) (t : Fin (q + 1) → Fin n) (v : V)
    (s : Submonoid.powers (principalTupleProduct f t)) (r : Submonoid.powers g) :
    (principalTupleIteratedLocalizationIso V g f t).hom
      ((Shrink.linearEquiv.{u} A
        (LocalizedModule (Submonoid.powers g)
          (LocalizedModule (Submonoid.powers (principalTupleProduct f t)) V))).symm
            (LocalizedModule.mk (LocalizedModule.mk v s) r)) =
      LocalizedModule.mk
        (IsLocalizedModule.mk' (V.localizedModuleMkLinearMap (Submonoid.powers g)) v r)
        (principalLocalizationPowerCongr (principalTupleProduct_map g f t)
          (principalLocalizationPower (principalTupleProduct f t) g s)) :=
  principalTupleIteratedLocalizationIso_fraction V g f t v s r

example (g : A) (q : Nat) (t : Fin (q + 1) → Fin n) (v : V)
    (s : Submonoid.powers (principalTupleProduct f t)) :
    (principalTupleLocalizationIso (A := CommRingCat.of (Localization (Submonoid.powers g)))
      (V.localizedModule (Submonoid.powers g))
      (fun i => algebraMap A (Localization (Submonoid.powers g)) (f i)) t).hom
      ((principalTupleBaseChangeIso V g f t).hom
        (((principalPresheaf V).obj (op (principalTupleOpen f t))).localizedModuleMkLinearMap
          (Submonoid.powers g) ((principalTupleLocalizationIso V f t).inv
            (LocalizedModule.mk v s)))) =
    LocalizedModule.mk (V.localizedModuleMkLinearMap (Submonoid.powers g) v)
      (principalLocalizationPowerCongr (principalTupleProduct_map g f t)
        (principalLocalizationPower (principalTupleProduct f t) g s)) :=
  principalTupleBaseChangeIso_fraction V g f t v s
