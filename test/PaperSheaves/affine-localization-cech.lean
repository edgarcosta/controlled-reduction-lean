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
