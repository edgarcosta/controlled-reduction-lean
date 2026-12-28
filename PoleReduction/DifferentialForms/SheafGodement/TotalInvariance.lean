import PoleReduction.DifferentialForms.SheafGodement.Core
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.Pi
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.Refinements

/-!
# Exact stalk-product section functors

Stalk exactness and exact products make stalk-product sections exact.
These functors preserve the vertical quasi-isomorphisms of the Godement bicomplex.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite TopologicalSpace
  TopCat.Presheaf

attribute [local instance] Classical.propDecidable

namespace Projective.GeometricCohomology.Godement

variable (R : Type) [CommRing R] (T : TopCat.{0})

instance stalkProduct_additive : (stalkProduct (ModuleCat R) T).Additive :=
  inferInstanceAs (stalkMonad (ModuleCat R) T).toFunctor.Additive

instance stalkFamily_preservesFiniteLimits :
    PreservesFiniteLimits (stalkFamily (ModuleCat R) T) where
  preservesFiniteLimits J _ _ :=
    { preservesLimit := fun {F} =>
        { preserves := fun {c} hc =>
            ⟨by
              let c' := fun x => CategoryTheory.pi.coneCompEval
                ((stalkFamily (ModuleCat R) T).mapCone c) x
              let h := CategoryTheory.pi.coneOfConeEvalIsLimit
                (F := F ⋙ stalkFamily (ModuleCat R) T) (c := c') (fun x => by
                  change IsLimit
                    ((TopCat.Sheaf.forget (ModuleCat R) T ⋙ stalkFunctor (ModuleCat R) x).mapCone c)
                  exact isLimitOfPreserves _ hc)
              exact h.ofIsoLimit (Cone.ext (Iso.refl _) (by intro j; rfl))⟩ } }

instance stalkProduct_preservesFiniteLimits :
    PreservesFiniteLimits (stalkProduct (ModuleCat R) T) := by
  have := (adjunction (ModuleCat R) T).rightAdjoint_preservesLimits
  exact comp_preservesFiniteLimits _ _

private theorem skyscraper_map_epi {A B : ModuleCat R} (f : A ⟶ B) [Epi f]
    (x : T) (U : (Opens T)ᵒᵖ) :
    Epi (((skyscraperSheafFunctor x).map f).hom.app U) := by
  classical
  dsimp [skyscraperSheafFunctor, skyscraperPresheafFunctor,
    SkyscraperPresheafFunctor.map', ObjectProperty.homMk]
  split_ifs with h
  · infer_instance
  · have hA : IsTerminal ((skyscraperPresheaf x A).obj U) := by
      simpa only [skyscraperPresheaf_obj, h, ↓reduceIte] using
        (terminalIsTerminal (C := ModuleCat R))
    have hB : IsTerminal ((skyscraperPresheaf x B).obj U) := by
      simpa only [skyscraperPresheaf_obj, h, ↓reduceIte] using
        (terminalIsTerminal (C := ModuleCat R))
    exact @IsIso.epi_of_iso _ _ _ _ _ (isIso_of_isTerminal hA hB _)

private theorem stalkProduct_map_app_epi {M N : RSheaf R T} (f : M ⟶ N) [Epi f]
    (U : (Opens T)ᵒᵖ) : Epi (((stalkProduct (ModuleCat R) T).map f).hom.app U) := by
  classical
  let ev := TopCat.Sheaf.forget (ModuleCat R) T ⋙ (evaluation _ (ModuleCat R)).obj U
  have : PreservesLimitsOfShape (Discrete T) ev := by
    dsimp [ev]
    have : PreservesLimitsOfShape (Discrete T) ((evaluation _ (ModuleCat R)).obj U) :=
      evaluation_preservesLimitsOfShape U
    exact comp_preservesLimitsOfShape _ _
  let F := fun x : T => skyscraperSheaf x ((stalkFunctor (ModuleCat R) x).obj M.obj)
  let G := fun x : T => skyscraperSheaf x ((stalkFunctor (ModuleCat R) x).obj N.obj)
  let a : ∀ x : T, F x ⟶ G x := fun x => (skyscraperSheafFunctor x).map
    ((stalkFunctor (ModuleCat R) x).map f.hom)
  have : ∀ x, Epi (ev.map (a x)) := fun x => by
    have : Epi ((stalkFunctor (ModuleCat R) x).map f.hom) :=
      inferInstanceAs (Epi ((TopCat.Sheaf.forget (ModuleCat R) T ⋙
        stalkFunctor (ModuleCat R) x).map f))
    exact skyscraper_map_epi R T ((stalkFunctor (ModuleCat R) x).map f.hom) x U
  let α : Discrete.functor (fun x => ev.obj (F x)) ⟶
      Discrete.functor (fun x => ev.obj (G x)) :=
    Discrete.natTrans fun x => ev.map (a x.as)
  have : ∀ x, Epi (α.app x) := fun x => ‹∀ x, Epi (ev.map (a x))› x.as
  have : Epi α := NatTrans.epi_of_epi_app _
  have : Epi (Limits.Pi.map (fun x => ev.map (a x))) :=
    Functor.map_epi (lim : (Discrete T ⥤ ModuleCat R) ⥤ ModuleCat R) α
  have eq : ev.map (Limits.Pi.map a) ≫ piComparison ev G =
      piComparison ev F ≫ Limits.Pi.map (fun x => ev.map (a x)) := by
    apply Pi.hom_ext
    intro x
    rw [Category.assoc, piComparison_comp_π, ← ev.map_comp, Limits.Pi.map_π]
    rw [Category.assoc, Limits.Pi.map_π, piComparison_comp_π_assoc, ev.map_comp]
  have : Epi (ev.map (Limits.Pi.map a) ≫ piComparison ev G) := by
    rw [eq]
    infer_instance
  change Epi (ev.map (Limits.Pi.map a))
  exact (epi_comp_iff_of_isIso _ (piComparison ev G)).mp inferInstance

instance stalkProduct_preservesEpimorphisms :
    (stalkProduct (ModuleCat R) T).PreservesEpimorphisms where
  preserves f _ := by
    have : ∀ U, Epi (((stalkProduct (ModuleCat R) T).map f).hom.app U) :=
      stalkProduct_map_app_epi R T f
    have : Epi (((stalkProduct (ModuleCat R) T).map f).hom) := NatTrans.epi_of_epi_app _
    exact (TopCat.Sheaf.forget (ModuleCat R) T).epi_of_epi_map this

instance stalkProduct_preservesHomology :
    (stalkProduct (ModuleCat R) T).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

def skyscraperSectionsIso (x : T) (A : ModuleCat R) :
    (rSections R T).obj (skyscraperSheaf x A) ≅ A :=
  eqToIso (by
    change (if x ∈ (⊤ : Opens T) then _ else _) = _
    simp)

@[reassoc] theorem skyscraperSectionsIso_naturality (x : T) {A B : ModuleCat R}
    (f : A ⟶ B) :
    (rSections R T).map ((skyscraperSheafFunctor x).map f) ≫
        (skyscraperSectionsIso R T x B).hom =
      (skyscraperSectionsIso R T x A).hom ≫ f := by
  change (SkyscraperPresheafFunctor.map' x f).app (op ⊤) ≫ _ = _
  rw [SkyscraperPresheafFunctor.map'_app]
  simp [skyscraperSectionsIso]

def stalkProductSectionsIso (M : RSheaf R T) :
    (rSections R T).obj ((stalkProduct (ModuleCat R) T).obj M) ≅
      ModuleCat.of R (∀ x : T, (stalkFunctor (ModuleCat R) x).obj M.obj) := by
  classical
  let F := fun x : T => skyscraperSheaf x ((stalkFunctor (ModuleCat R) x).obj M.obj)
  have : PreservesLimitsOfShape (Discrete T) (rSections R T) := by
    unfold rSections
    have : PreservesLimitsOfShape (Discrete T)
        ((evaluation _ (ModuleCat R)).obj (op (⊤ : Opens T))) :=
      evaluation_preservesLimitsOfShape _
    exact comp_preservesLimitsOfShape _ _
  exact PreservesProduct.iso (rSections R T) F ≪≫
    Limits.Pi.mapIso (fun x => skyscraperSectionsIso R T x _) ≪≫
    ModuleCat.piIsoPi _

@[reassoc] theorem stalkProductSectionsIso_hom_comp_proj (M : RSheaf R T) (x : T) :
    (stalkProductSectionsIso R T M).hom ≫ ModuleCat.ofHom (LinearMap.proj x) =
      (rSections R T).map
        (Pi.π (fun y : T => skyscraperSheaf y ((stalkFunctor (ModuleCat R) y).obj M.obj)) x) ≫
          (skyscraperSectionsIso R T x _).hom := by
  simp [stalkProductSectionsIso]

@[reassoc] theorem stalkProductSectionsIso_naturality {M N : RSheaf R T} (f : M ⟶ N) :
    (rSections R T).map ((stalkProduct (ModuleCat R) T).map f) ≫
        (stalkProductSectionsIso R T N).hom =
      (stalkProductSectionsIso R T M).hom ≫ ModuleCat.ofHom
        (LinearMap.pi (fun x : T =>
          ((stalkFunctor (ModuleCat R) x).map f.hom).hom.comp (LinearMap.proj x))) := by
  apply (cancel_mono (ModuleCat.piIsoPi _).inv).mp
  apply Pi.hom_ext
  intro x
  simp only [Category.assoc, ModuleCat.piIsoPi_inv_kernel_ι,
    stalkProductSectionsIso_hom_comp_proj]
  rw [← Category.assoc, ← (rSections R T).map_comp]
  change (rSections R T).map (Limits.Pi.map _ ≫ Pi.π _ x) ≫ _ = _
  rw [Limits.Pi.map_π, (rSections R T).map_comp, Category.assoc,
    skyscraperSectionsIso_naturality]
  rw [← Category.assoc]
  erw [← stalkProductSectionsIso_hom_comp_proj R T M x]
  ext s
  rfl

private theorem comp_preservesHomology {C D E : Type*} [Category* C] [Category* D]
    [Category* E] [Abelian C] [Abelian D] [Abelian E]
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [F.PreservesHomology] [G.PreservesHomology] : (F ⋙ G).PreservesHomology := by
  have := F.preservesFiniteLimits_of_preservesHomology
  have := F.preservesFiniteColimits_of_preservesHomology
  have := G.preservesFiniteLimits_of_preservesHomology
  have := G.preservesFiniteColimits_of_preservesHomology
  infer_instance

instance iterate_preservesHomology (k : Nat) :
    (MonadResolution.iterate (stalkMonad (ModuleCat R) T) k).PreservesHomology := by
  induction k with
  | zero => exact inferInstanceAs (𝟭 (RSheaf R T)).PreservesHomology
  | succ k ih =>
    have : (stalkMonad (ModuleCat R) T).toFunctor.PreservesHomology :=
      stalkProduct_preservesHomology R T
    exact comp_preservesHomology _ _

instance stalkProductSections_preservesHomology :
    (stalkProduct (ModuleCat R) T ⋙ rSections R T).PreservesHomology := by
  have : PreservesFiniteLimits (rSections R T) := by
    unfold rSections
    have : PreservesLimits ((evaluation _ (ModuleCat R)).obj (op (⊤ : Opens T))) :=
      evaluationPreservesLimits _
    exact comp_preservesFiniteLimits _ _
  have : (stalkProduct (ModuleCat R) T ⋙ rSections R T).PreservesEpimorphisms :=
    ⟨fun f _ => stalkProduct_map_app_epi R T f (op ⊤)⟩
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

instance sectionIterate_preservesHomology (r : Nat) :
    (MonadResolution.iterate (stalkMonad (ModuleCat R) T) (r + 1) ⋙
      rSections R T).PreservesHomology :=
  comp_preservesHomology (MonadResolution.iterate (stalkMonad (ModuleCat R) T) r)
    (stalkProduct (ModuleCat R) T ⋙ rSections R T)

theorem godementBicomplex_map_column {K L : RSheafComplex R T} (f : K ⟶ L) (r : Nat) :
    ((HomologicalComplex₂.flipFunctor _ _ _).map
      (((sectionResolutionFunctor R T).mapHomologicalComplex _).map f)).f r =
    ((MonadResolution.iterate (stalkMonad (ModuleCat R) T) (r + 1) ⋙
      rSections R T).mapHomologicalComplex _).map f := rfl

theorem godementBicomplex_map_column_quasiIso {K L : RSheafComplex R T}
    (f : K ⟶ L) [QuasiIso f] (r : Nat) :
    QuasiIso (((HomologicalComplex₂.flipFunctor _ _ _).map
      (((sectionResolutionFunctor R T).mapHomologicalComplex _).map f)).f r) := by
  rw [godementBicomplex_map_column]
  infer_instance

variable {R T}

open HomologicalComplex HomologicalComplex₂

private abbrev ModuleBicomplex :=
  HomologicalComplex₂ (ModuleCat R) (ComplexShape.up Nat) (ComplexShape.up Nat)

private abbrev TotalDiagonal (n : Nat) := {p : Nat × Nat // p.1 + p.2 = n}

private noncomputable instance (n : Nat) : Fintype (TotalDiagonal n) := Fintype.ofFinite _

private abbrev diagonalTerm (B : ModuleBicomplex (R := R)) (n : Nat) (p : TotalDiagonal n) :=
  (B.X p.val.1).X p.val.2

private def totalInclusion (B : ModuleBicomplex (R := R))
    (n : Nat) (p : TotalDiagonal n)
    : diagonalTerm B n p ⟶ (B.total (ComplexShape.up Nat)).X n :=
  B.ιTotal _ _ _ _ p.property

private def totalProjection (B : ModuleBicomplex (R := R))
    (n : Nat) (p : TotalDiagonal n)
    : (B.total (ComplexShape.up Nat)).X n ⟶ diagonalTerm B n p :=
  (biproduct.isoCoproduct (diagonalTerm B n)).inv ≫ biproduct.π (diagonalTerm B n) p

private lemma totalInclusion_projection (B : ModuleBicomplex (R := R))
    (n : Nat) (p p' : TotalDiagonal n) :
    totalInclusion B n p ≫ totalProjection B n p'
      = if h : p = p' then eqToHom (by rw [h]) else 0 := by
  change Sigma.ι (diagonalTerm B n) p ≫ (biproduct.isoCoproduct _).inv ≫ _ = _
  rw [← Category.assoc]
  simp only [biproduct.isoCoproduct_inv, colimit.ι_desc, Cofan.mk_ι_app]
  split_ifs with h
  · subst h; simp
  · exact biproduct.ι_π_ne _ h

private lemma totalInclusion_projection_self (B : ModuleBicomplex (R := R))
    (n : Nat) (p : TotalDiagonal n) :
    totalInclusion B n p ≫ totalProjection B n p = 𝟙 _ := by simp [totalInclusion_projection]

private lemma total_decomposition (B : ModuleBicomplex (R := R)) (n : Nat) :
    ∑ p : TotalDiagonal n, totalProjection B n p ≫ totalInclusion B n p = 𝟙 _ := by
  classical
  apply HomologicalComplex₂.total.hom_ext
  intro r q h
  change totalInclusion B n ⟨(r, q), h⟩ ≫ _ = _
  rw [Preadditive.comp_sum, Finset.sum_eq_single ⟨(r, q), h⟩]
  · rw [← Category.assoc, totalInclusion_projection_self, Category.id_comp]
    rfl
  · intro b _ hb
    rw [← Category.assoc, totalInclusion_projection, dite_eq_right (Ne.symm hb), zero_comp]
  · simp

private lemma total_ext {B : ModuleBicomplex (R := R)} {n : Nat} {A : ModuleCat R}
    (x y : A ⟶ (B.total (ComplexShape.up Nat)).X n)
    (h : ∀ p, x ≫ totalProjection B n p = y ≫ totalProjection B n p) : x = y := by
  classical
  calc
    x = x ≫ ∑ p : TotalDiagonal n, totalProjection B n p ≫ totalInclusion B n p := by
      rw [total_decomposition, Category.comp_id]
    _ = y ≫ ∑ p : TotalDiagonal n, totalProjection B n p ≫ totalInclusion B n p := by
      simp only [Preadditive.comp_sum, ← Category.assoc, h]
    _ = y := by
      rw [total_decomposition, Category.comp_id]

/-- A map to the total complex has no component in columns strictly before `r`. -/
private def SupportedFrom (B : ModuleBicomplex (R := R)) {A : ModuleCat R} {n : Nat}
    (x : A ⟶ (B.total (ComplexShape.up Nat)).X n) (r : Nat) : Prop :=
  ∀ p : TotalDiagonal n, p.val.1 < r → x ≫ totalProjection B n p = 0

private lemma supported_zero {B : ModuleBicomplex (R := R)} {A : ModuleCat R} {n r : Nat}
    (x : A ⟶ (B.total (ComplexShape.up Nat)).X n) (h : SupportedFrom B x r)
    (hr : n < r) : x = 0 := by
  apply total_ext x 0
  intro p
  simpa using h p (by have := p.property; omega)

private lemma totalProjection_map {B C : ModuleBicomplex (R := R)} (phi : B ⟶ C)
    (n : Nat) (p : TotalDiagonal n) :
    (HomologicalComplex₂.total.map phi (ComplexShape.up Nat)).f n ≫ totalProjection C n p =
      totalProjection B n p ≫ (phi.f p.val.1).f p.val.2 := by
  apply HomologicalComplex₂.total.hom_ext
  intro r q h
  change totalInclusion B n ⟨(r, q), h⟩ ≫ _ = _
  change B.ιTotal _ r q n h ≫ _ = _
  rw [← Category.assoc, HomologicalComplex₂.ιTotal_map]
  change (phi.f r).f q ≫ totalInclusion C n ⟨(r, q), h⟩ ≫ totalProjection C n p =
    totalInclusion B n ⟨(r, q), h⟩ ≫ totalProjection B n p ≫ (phi.f p.val.1).f p.val.2
  simp only [totalInclusion_projection]
  split_ifs with hp
  · subst hp; simp [← Category.assoc, totalInclusion_projection_self]
  · simp [← Category.assoc, totalInclusion_projection, hp]

private lemma totalInclusion_d (B : ModuleBicomplex (R := R))
    (n : Nat) (p : TotalDiagonal n) :
    totalInclusion B n p ≫ (B.total (ComplexShape.up Nat)).d n (n + 1) =
      (B.d p.val.1 (p.val.1 + 1)).f p.val.2 ≫
        totalInclusion B (n + 1) ⟨(p.val.1 + 1, p.val.2), by have := p.property; omega⟩ +
      (-1 : Intˣ) ^ p.val.1 • ((B.X p.val.1).d p.val.2 (p.val.2 + 1) ≫
        totalInclusion B (n + 1) ⟨(p.val.1, p.val.2 + 1), by have := p.property; omega⟩) := by
  change _ ≫ (B.D₁ _ _ _ + B.D₂ _ _ _) = _
  dsimp only [totalInclusion]
  rw [Preadditive.comp_add, ι_D₁, ι_D₂,
    d₁_eq _ _ (show (ComplexShape.up Nat).Rel p.val.1 (p.val.1 + 1) from rfl) _ _
      (by change p.val.1 + 1 + p.val.2 = n + 1; have := p.property; omega),
    d₂_eq _ _ _ (show (ComplexShape.up Nat).Rel p.val.2 (p.val.2 + 1) from rfl) _
      (by change p.val.1 + (p.val.2 + 1) = n + 1; have := p.property; omega)]
  change (1 : Intˣ) • _ + _ = _
  rw [one_smul]
  rfl

private lemma totalInclusion_projection_ne (B : ModuleBicomplex (R := R))
    (n : Nat) (p p' : TotalDiagonal n) (h : p ≠ p') :
    totalInclusion B n p ≫ totalProjection B n p' = 0 := by
  rw [totalInclusion_projection, dite_eq_right h]

private lemma supported_map {B C : ModuleBicomplex (R := R)} (phi : B ⟶ C) {A : ModuleCat R}
    {n r : Nat} (x : A ⟶ (B.total (ComplexShape.up Nat)).X n) (h : SupportedFrom B x r) :
    SupportedFrom C (x ≫ (total.map phi (ComplexShape.up Nat)).f n) r := by
  intro p hp
  rw [Category.assoc, totalProjection_map, ← Category.assoc, h p hp, zero_comp]

private lemma totalInclusion_d_projection_zero (B : ModuleBicomplex (R := R))
    (n : Nat) (p : TotalDiagonal n)
    (p' : TotalDiagonal (n + 1)) (h₁ : p'.val.1 ≠ p.val.1 + 1) (h₂ : p'.val.1 ≠ p.val.1) :
    totalInclusion B n p ≫ (B.total (ComplexShape.up Nat)).d n (n + 1) ≫
      totalProjection B (n + 1) p' = 0 := by
  rw [← Category.assoc, totalInclusion_d, Preadditive.add_comp, Linear.units_smul_comp,
    Category.assoc, Category.assoc, totalInclusion_projection_ne, totalInclusion_projection_ne]
  · simp
  · intro h; exact h₂ (congrArg (fun a : TotalDiagonal (n + 1) => a.val.1) h).symm
  · intro h; exact h₁ (congrArg (fun a : TotalDiagonal (n + 1) => a.val.1) h).symm

private lemma totalInclusion_d_projection_vertical (B : ModuleBicomplex (R := R))
    (n : Nat) (p : TotalDiagonal n) :
    totalInclusion B n p ≫ (B.total (ComplexShape.up Nat)).d n (n + 1) ≫
      totalProjection B (n + 1) ⟨(p.val.1, p.val.2 + 1), by have := p.property; omega⟩ =
    (-1 : Intˣ) ^ p.val.1 • (B.X p.val.1).d p.val.2 (p.val.2 + 1) := by
  rw [← Category.assoc, totalInclusion_d, Preadditive.add_comp, Linear.units_smul_comp,
    Category.assoc, Category.assoc, totalInclusion_projection_ne, totalInclusion_projection_self]
  · simp
  · intro h
    have := congrArg (fun a : TotalDiagonal (n + 1) => a.val.1) h
    dsimp at this
    omega

private lemma supported_d {B : ModuleBicomplex (R := R)} {A : ModuleCat R} {n r : Nat}
    (x : A ⟶ (B.total (ComplexShape.up Nat)).X n) (h : SupportedFrom B x r) :
    SupportedFrom B (x ≫ (B.total (ComplexShape.up Nat)).d n (n + 1)) r := by
  classical
  intro p' hp'
  conv_lhs => lhs; rw [← Category.comp_id x, ← total_decomposition B n]
  rw [Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : p.val.1 < r
  · simp [← Category.assoc, h p hp]
  · simp only [Category.assoc]
    rw [totalInclusion_d_projection_zero]
    · simp
    · omega
    · omega

private lemma supported_d_vertical {B : ModuleBicomplex (R := R)} {A : ModuleCat R} {n r q : Nat}
    (x : A ⟶ (B.total (ComplexShape.up Nat)).X n) (h : SupportedFrom B x r)
    (hrq : r + q = n) :
    x ≫ (B.total (ComplexShape.up Nat)).d n (n + 1) ≫
      totalProjection B (n + 1) ⟨(r, q + 1), by omega⟩ =
    (-1 : Intˣ) ^ r • (x ≫ totalProjection B n ⟨(r, q), hrq⟩ ≫ (B.X r).d q (q + 1)) := by
  classical
  conv_lhs => lhs; rw [← Category.comp_id x, ← total_decomposition B n]
  rw [Preadditive.comp_sum, Preadditive.sum_comp,
    Finset.sum_eq_single ⟨(r, q), hrq⟩]
  · simp only [Category.assoc]
    rw [totalInclusion_d_projection_vertical B n ⟨(r, q), hrq⟩]
    simp only [Linear.comp_units_smul]
  · intro p _ hp
    by_cases hp' : p.val.1 < r
    · simp [← Category.assoc, h p hp']
    · have hne : p.val.1 ≠ r := by
        intro hh
        apply hp
        apply Subtype.ext
        have := p.property
        dsimp at *
        exact Prod.ext hh (by omega)
      simp only [Category.assoc]
      rw [totalInclusion_d_projection_zero]
      · simp
      · dsimp; omega
      · dsimp; omega
  · simp

private lemma sign_square (r : Nat) : (-1 : Intˣ) ^ r * (-1 : Intˣ) ^ r = 1 := by
  rw [← mul_pow]
  simp

/-- Lift a cycle and a chosen boundary together, with the total's vertical sign. -/
private lemma column_relative {B C : CochainComplex (ModuleCat R) Nat}
    (phi : B ⟶ C) [QuasiIso phi] {A : ModuleCat R} (r q : Nat)
    (x : A ⟶ B.X (q + 1)) (y : A ⟶ C.X q)
    (hx : x ≫ B.d (q + 1) (q + 2) = 0)
    (hy : x ≫ phi.f (q + 1) = (-1 : Intˣ) ^ r • (y ≫ C.d q (q + 1))) :
    ∃ (A' : ModuleCat R) (π : A' ⟶ A) (_ : Epi π)
      (u : A' ⟶ B.X q) (v : A' ⟶ C.X (q - 1)),
      π ≫ x = (-1 : Intˣ) ^ r • (u ≫ B.d q (q + 1)) ∧
      π ≫ y = u ≫ phi.f q + (-1 : Intˣ) ^ r • (v ≫ C.d (q - 1) q) := by
  obtain ⟨A₁, π₁, hπ₁, u, hu⟩ :=
    (mono_homologyMap_iff_up_to_refinements phi q (q + 1) (q + 2) (by simp) (by simp)).mp
      inferInstance x hx ((-1 : Intˣ) ^ r • y) (by simpa [Linear.units_smul_comp] using hy)
  let a := (-1 : Intˣ) ^ r • u
  have ha : π₁ ≫ x = (-1 : Intˣ) ^ r • (a ≫ B.d q (q + 1)) := by
    simp only [a, Linear.units_smul_comp, smul_smul, sign_square, one_smul]
    exact hu
  have hz : (π₁ ≫ y - a ≫ phi.f q) ≫ C.d q (q + 1) = 0 := by
    rw [Preadditive.sub_comp]
    simp only [Category.assoc]
    rw [HomologicalComplex.Hom.comm, ← Category.assoc a]
    rw [show a ≫ B.d q (q + 1) = (-1 : Intˣ) ^ r • (π₁ ≫ x) by
      dsimp only [a]
      rw [Linear.units_smul_comp, ← hu]]
    simp only [Linear.units_smul_comp, Category.assoc, hy, Linear.comp_units_smul,
      smul_smul, sign_square, one_smul, sub_self]
  obtain ⟨A₂, π₂, hπ₂, z, hz', v, hv⟩ :=
    (epi_homologyMap_iff_up_to_refinements phi (q - 1) q (q + 1) (by cases q <;> simp) (by simp)).mp
      inferInstance _ hz
  refine ⟨A₂, π₂ ≫ π₁, inferInstance, π₂ ≫ a + z, (-1 : Intˣ) ^ r • v, ?_, ?_⟩
  · simp only [Category.assoc, ha, Linear.comp_units_smul, Preadditive.add_comp, hz',
      add_zero]
  · simp only [Preadditive.comp_sub, Preadditive.add_comp, Linear.units_smul_comp,
      smul_smul, sign_square, one_smul, Category.assoc] at hv ⊢
    exact (sub_eq_iff_eq_add.mp hv).trans (by abel)

private lemma sign_cancel (r : Nat) {A B : ModuleCat R} {f : A ⟶ B}
    (h : (-1 : Intˣ) ^ r • f = 0) : f = 0 := by
  have := congrArg (fun t => (-1 : Intˣ) ^ r • t) h
  simpa only [smul_smul, sign_square, one_smul, smul_zero] using this

private lemma supported_precomp {B : ModuleBicomplex (R := R)} {A A' : ModuleCat R} {n r : Nat}
    (π : A' ⟶ A) (x : A ⟶ (B.total (ComplexShape.up Nat)).X n) (h : SupportedFrom B x r) :
    SupportedFrom B (π ≫ x) r := by
  intro p hp
  rw [Category.assoc, h p hp, comp_zero]

private lemma supported_sub {B : ModuleBicomplex (R := R)} {A : ModuleCat R} {n r : Nat}
    (x y : A ⟶ (B.total (ComplexShape.up Nat)).X n)
    (hx : SupportedFrom B x r) (hy : SupportedFrom B y r) : SupportedFrom B (x - y) r := by
  intro p hp
  rw [Preadditive.sub_comp, hx p hp, hy p hp, sub_self]

private lemma supported_add {B : ModuleBicomplex (R := R)} {A : ModuleCat R} {n r : Nat}
    (x y : A ⟶ (B.total (ComplexShape.up Nat)).X n)
    (hx : SupportedFrom B x r) (hy : SupportedFrom B y r) : SupportedFrom B (x + y) r := by
  intro p hp
  rw [Preadditive.add_comp, hx p hp, hy p hp, add_zero]

private lemma supported_inclusion {B : ModuleBicomplex (R := R)} {A : ModuleCat R} {n : Nat}
    (p : TotalDiagonal n) (u : A ⟶ diagonalTerm B n p) :
    SupportedFrom B (u ≫ totalInclusion B n p) p.val.1 := by
  intro p' hp'
  rw [Category.assoc, totalInclusion_projection_ne, comp_zero]
  intro he
  have := congrArg (fun t : TotalDiagonal n => t.val.1) he
  omega

private lemma supported_succ {B : ModuleBicomplex (R := R)} {A : ModuleCat R} {n r q : Nat}
    (x : A ⟶ (B.total (ComplexShape.up Nat)).X n) (h : SupportedFrom B x r)
    (hrq : r + q = n) (hx : x ≫ totalProjection B n ⟨(r, q), hrq⟩ = 0) :
    SupportedFrom B x (r + 1) := by
  intro p hp
  by_cases hp' : p.val.1 < r
  · exact h p hp'
  · have he : p = ⟨(r, q), hrq⟩ := by
      apply Subtype.ext
      have := p.property
      dsimp at *
      exact Prod.ext (by omega) (by omega)
    subst p
    exact hx

private lemma column_zero {B C : CochainComplex (ModuleCat R) Nat}
    (phi : B ⟶ C) [QuasiIso phi] {A : ModuleCat R} (x : A ⟶ B.X 0)
    (hx : x ≫ B.d 0 1 = 0) (hf : x ≫ phi.f 0 = 0) : x = 0 := by
  obtain ⟨A', π, hπ, u, hu⟩ :=
    (mono_homologyMap_iff_up_to_refinements phi 0 0 1 (by simp) (by simp)).mp
      inferInstance x hx 0 (by simpa using hf)
  apply (cancel_epi π).mp
  simpa using hu

private lemma boundary_lift (C : ModuleBicomplex (R := R)) {A : ModuleCat R} {n r q : Nat}
    (hrq : r + q = n) (v : A ⟶ (C.X r).X (q - 1)) :
    ∃ V : A ⟶ (C.total (ComplexShape.up Nat)).X (n - 1),
      SupportedFrom C (V ≫ (C.total (ComplexShape.up Nat)).d (n - 1) n) r ∧
      V ≫ (C.total (ComplexShape.up Nat)).d (n - 1) n ≫ totalProjection C n ⟨(r, q), hrq⟩ =
        (-1 : Intˣ) ^ r • (v ≫ (C.X r).d (q - 1) q) := by
  cases q with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · intro p hp; simp
    · simp
  | succ q =>
    cases n with
    | zero => omega
    | succ n =>
      have hp : r + q = n := by omega
      change A ⟶ (C.X r).X q at v
      change ∃ V : A ⟶ (C.total (ComplexShape.up Nat)).X n,
        SupportedFrom C (V ≫ (C.total (ComplexShape.up Nat)).d n (n + 1)) r ∧
        V ≫ (C.total (ComplexShape.up Nat)).d n (n + 1) ≫
          totalProjection C (n + 1) ⟨(r, q + 1), hrq⟩ =
          (-1 : Intˣ) ^ r • (v ≫ (C.X r).d q (q + 1))
      refine ⟨v ≫ totalInclusion C n ⟨(r, q), hp⟩,
        supported_d _ (supported_inclusion ⟨(r, q), hp⟩ v), ?_⟩
      have hh := congrArg (fun t => v ≫ t) (totalInclusion_d_projection_vertical C n ⟨(r, q), hp⟩)
      simpa only [Category.assoc, Linear.comp_units_smul] using hh

private lemma staircase_step {B C : ModuleBicomplex (R := R)} (phi : B ⟶ C)
    (hphi : ∀ r : Nat, QuasiIso (phi.f r)) {A : ModuleCat R} {n r q : Nat}
    (hrq : r + q = n)
    (x : A ⟶ (B.total (ComplexShape.up Nat)).X (n + 1))
    (y : A ⟶ (C.total (ComplexShape.up Nat)).X n)
    (hx : x ≫ (B.total (ComplexShape.up Nat)).d (n + 1) (n + 2) = 0)
    (hy : x ≫ (total.map phi (ComplexShape.up Nat)).f (n + 1) =
      y ≫ (C.total (ComplexShape.up Nat)).d n (n + 1))
    (hsx : SupportedFrom B x r) (hsy : SupportedFrom C y r) :
    ∃ (A' : ModuleCat R) (π : A' ⟶ A) (_ : Epi π)
      (u : A' ⟶ (B.total (ComplexShape.up Nat)).X n)
      (v : A' ⟶ (C.total (ComplexShape.up Nat)).X (n - 1)),
      SupportedFrom B (π ≫ x - u ≫ (B.total (ComplexShape.up Nat)).d n (n + 1)) (r + 1) ∧
      SupportedFrom C (π ≫ y - (u ≫ (total.map phi (ComplexShape.up Nat)).f n +
        v ≫ (C.total (ComplexShape.up Nat)).d (n - 1) n)) (r + 1) := by
  have := hphi r
  let px : TotalDiagonal (n + 1) := ⟨(r, q + 1), by omega⟩
  let py : TotalDiagonal n := ⟨(r, q), hrq⟩
  have hxc : (x ≫ totalProjection B (n + 1) px) ≫ (B.X r).d (q + 1) (q + 2) = 0 := by
    apply sign_cancel r
    have hh := supported_d_vertical x hsx (show r + (q + 1) = n + 1 by omega)
    simpa only [← Category.assoc, hx, zero_comp, Nat.add_assoc] using hh.symm
  have hyc : (x ≫ totalProjection B (n + 1) px) ≫ (phi.f r).f (q + 1) =
      (-1 : Intˣ) ^ r • ((y ≫ totalProjection C n py) ≫ (C.X r).d q (q + 1)) := by
    have hh := congrArg (fun t => t ≫ totalProjection C (n + 1) px) hy
    simp only [Category.assoc, totalProjection_map] at hh
    dsimp only [px, py] at hh ⊢
    rw [supported_d_vertical y hsy hrq] at hh
    exact hh
  obtain ⟨A', π, hπ, u, v, hu, hv⟩ := column_relative (phi.f r) r q _ _ hxc hyc
  obtain ⟨V, hsV, hV⟩ := boundary_lift C hrq v
  refine ⟨A', π, hπ, u ≫ totalInclusion B n py, V, ?_, ?_⟩
  · apply supported_succ _ (supported_sub _ _ (supported_precomp π x hsx)
        (supported_d _ (supported_inclusion py u))) (show r + (q + 1) = n + 1 by omega)
    simp only [Preadditive.sub_comp, Category.assoc]
    rw [totalInclusion_d_projection_vertical B n py, Linear.comp_units_smul]
    exact sub_eq_zero.mpr hu
  · apply supported_succ _ (supported_sub _ _ (supported_precomp π y hsy)
        (supported_add _ _ (supported_map phi _ (supported_inclusion py u)) hsV)) hrq
    simp only [Preadditive.sub_comp, Preadditive.add_comp, Category.assoc]
    rw [totalProjection_map, ← Category.assoc (totalInclusion B n py),
      totalInclusion_projection_self, Category.id_comp]
    change π ≫ y ≫ totalProjection C n py - (u ≫ (phi.f r).f q +
      V ≫ (C.total (ComplexShape.up Nat)).d (n - 1) n ≫ totalProjection C n py) = 0
    rw [hV]
    exact sub_eq_zero.mpr hv

private lemma residual_closed {B C : ModuleBicomplex (R := R)} (phi : B ⟶ C)
    {A A' : ModuleCat R} {n : Nat} (π : A' ⟶ A)
    (x : A ⟶ (B.total (ComplexShape.up Nat)).X (n + 1))
    (y : A ⟶ (C.total (ComplexShape.up Nat)).X n)
    (hx : x ≫ (B.total (ComplexShape.up Nat)).d (n + 1) (n + 2) = 0)
    (hy : x ≫ (total.map phi (ComplexShape.up Nat)).f (n + 1) =
      y ≫ (C.total (ComplexShape.up Nat)).d n (n + 1))
    (u : A' ⟶ (B.total (ComplexShape.up Nat)).X n)
    (v : A' ⟶ (C.total (ComplexShape.up Nat)).X (n - 1)) :
    (π ≫ x - u ≫ (B.total (ComplexShape.up Nat)).d n (n + 1)) ≫
      (B.total (ComplexShape.up Nat)).d (n + 1) (n + 2) = 0 ∧
    (π ≫ x - u ≫ (B.total (ComplexShape.up Nat)).d n (n + 1)) ≫
      (total.map phi (ComplexShape.up Nat)).f (n + 1) =
    (π ≫ y - (u ≫ (total.map phi (ComplexShape.up Nat)).f n +
      v ≫ (C.total (ComplexShape.up Nat)).d (n - 1) n)) ≫
        (C.total (ComplexShape.up Nat)).d n (n + 1) := by
  constructor
  · simp only [Preadditive.sub_comp, Category.assoc, hx, HomologicalComplex.d_comp_d,
      comp_zero, sub_self]
  · simp only [Preadditive.sub_comp, Preadditive.add_comp, Category.assoc,
      HomologicalComplex.Hom.comm, HomologicalComplex.d_comp_d, comp_zero, add_zero, hy]

private lemma staircase_induction {B C : ModuleBicomplex (R := R)} (phi : B ⟶ C)
    (hphi : ∀ r : Nat, QuasiIso (phi.f r)) {A : ModuleCat R} (n : Nat)
    (x : A ⟶ (B.total (ComplexShape.up Nat)).X (n + 1))
    (y : A ⟶ (C.total (ComplexShape.up Nat)).X n)
    (hx : x ≫ (B.total (ComplexShape.up Nat)).d (n + 1) (n + 2) = 0)
    (hy : x ≫ (total.map phi (ComplexShape.up Nat)).f (n + 1) =
      y ≫ (C.total (ComplexShape.up Nat)).d n (n + 1)) :
    ∀ r ≤ n + 1, ∃ (A' : ModuleCat R) (π : A' ⟶ A) (_ : Epi π)
      (u : A' ⟶ (B.total (ComplexShape.up Nat)).X n)
      (v : A' ⟶ (C.total (ComplexShape.up Nat)).X (n - 1)),
      SupportedFrom B (π ≫ x - u ≫ (B.total (ComplexShape.up Nat)).d n (n + 1)) r ∧
      SupportedFrom C (π ≫ y - (u ≫ (total.map phi (ComplexShape.up Nat)).f n +
        v ≫ (C.total (ComplexShape.up Nat)).d (n - 1) n)) r := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨A, 𝟙 A, inferInstance, 0, 0, by intro p hp; omega, by intro p hp; omega⟩
  | succ r ih =>
    intro hr
    obtain ⟨A₁, π₁, hπ₁, u₁, v₁, hsx, hsy⟩ := ih (by omega)
    obtain ⟨hxc, hyc⟩ := residual_closed phi π₁ x y hx hy u₁ v₁
    obtain ⟨A₂, π₂, hπ₂, u₂, v₂, hsx', hsy'⟩ :=
      staircase_step phi hphi (show r + (n - r) = n by omega) _ _ hxc hyc hsx hsy
    refine ⟨A₂, π₂ ≫ π₁, inferInstance, π₂ ≫ u₁ + u₂, π₂ ≫ v₁ + v₂, ?_, ?_⟩
    · have he : (π₂ ≫ π₁) ≫ x - (π₂ ≫ u₁ + u₂) ≫ (B.total (ComplexShape.up Nat)).d n (n + 1) =
          π₂ ≫ (π₁ ≫ x - u₁ ≫ (B.total (ComplexShape.up Nat)).d n (n + 1)) -
            u₂ ≫ (B.total (ComplexShape.up Nat)).d n (n + 1) := by
        simp only [Preadditive.add_comp, Preadditive.comp_sub, Category.assoc]
        abel
      rw [he]
      exact hsx'
    · have he : (π₂ ≫ π₁) ≫ y - ((π₂ ≫ u₁ + u₂) ≫ (total.map phi (ComplexShape.up Nat)).f n +
          (π₂ ≫ v₁ + v₂) ≫ (C.total (ComplexShape.up Nat)).d (n - 1) n) =
          π₂ ≫ (π₁ ≫ y - (u₁ ≫ (total.map phi (ComplexShape.up Nat)).f n +
            v₁ ≫ (C.total (ComplexShape.up Nat)).d (n - 1) n)) -
          (u₂ ≫ (total.map phi (ComplexShape.up Nat)).f n +
            v₂ ≫ (C.total (ComplexShape.up Nat)).d (n - 1) n) := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_sub, Category.assoc]
        abel
      rw [he]
      exact hsy'

private lemma supported_top_zero {B C : ModuleBicomplex (R := R)} (phi : B ⟶ C)
    (hphi : ∀ r : Nat, QuasiIso (phi.f r)) {A : ModuleCat R} (n : Nat)
    (x : A ⟶ (B.total (ComplexShape.up Nat)).X n)
    (hx : x ≫ (B.total (ComplexShape.up Nat)).d n (n + 1) = 0)
    (hy : x ≫ (total.map phi (ComplexShape.up Nat)).f n = 0)
    (hs : SupportedFrom B x n) : x = 0 := by
  have := hphi n
  have hxc : (x ≫ totalProjection B n ⟨(n, 0), by omega⟩) ≫ (B.X n).d 0 1 = 0 := by
    apply sign_cancel n
    have hh := supported_d_vertical x hs (show n + 0 = n by omega)
    simpa only [← Category.assoc, hx, zero_comp] using hh.symm
  have hyc : (x ≫ totalProjection B n ⟨(n, 0), by omega⟩) ≫ (phi.f n).f 0 = 0 := by
    have hh := congrArg (fun t => t ≫ totalProjection C n ⟨(n, 0), by omega⟩) hy
    simpa only [Category.assoc, totalProjection_map, zero_comp] using hh
  have hh := column_zero (phi.f n) _ hxc hyc
  exact supported_zero x (supported_succ x hs (show n + 0 = n by omega) hh) (by omega)

private lemma total_relative {B C : ModuleBicomplex (R := R)} (phi : B ⟶ C)
    (hphi : ∀ r : Nat, QuasiIso (phi.f r)) {A : ModuleCat R} (n : Nat)
    (x : A ⟶ (B.total (ComplexShape.up Nat)).X (n + 1))
    (y : A ⟶ (C.total (ComplexShape.up Nat)).X n)
    (hx : x ≫ (B.total (ComplexShape.up Nat)).d (n + 1) (n + 2) = 0)
    (hy : x ≫ (total.map phi (ComplexShape.up Nat)).f (n + 1) =
      y ≫ (C.total (ComplexShape.up Nat)).d n (n + 1)) :
    ∃ (A' : ModuleCat R) (π : A' ⟶ A) (_ : Epi π)
      (u : A' ⟶ (B.total (ComplexShape.up Nat)).X n)
      (v : A' ⟶ (C.total (ComplexShape.up Nat)).X (n - 1)),
      π ≫ x = u ≫ (B.total (ComplexShape.up Nat)).d n (n + 1) ∧
      π ≫ y = u ≫ (total.map phi (ComplexShape.up Nat)).f n +
        v ≫ (C.total (ComplexShape.up Nat)).d (n - 1) n := by
  obtain ⟨A', π, hπ, u, v, hsx, hsy⟩ := staircase_induction phi hphi n x y hx hy (n + 1) le_rfl
  have hys := supported_zero _ hsy (by omega)
  obtain ⟨hxc, hyc⟩ := residual_closed phi π x y hx hy u v
  rw [hys, zero_comp] at hyc
  have hxs := supported_top_zero phi hphi (n + 1) _ (by simpa [Nat.add_assoc] using hxc) hyc hsx
  exact ⟨A', π, hπ, u, v, sub_eq_zero.mp hxs, sub_eq_zero.mp hys⟩

/-- Column quasi-isomorphisms induce a quasi-isomorphism on the finite-diagonal total.
A finite staircase lifts a cycle and its boundary together, and degree-zero injectivity
removes the final column. -/
theorem totalMap_quasiIso_of_vertical
    (B C : HomologicalComplex₂ (ModuleCat R) (ComplexShape.up Nat) (ComplexShape.up Nat))
    (phi : B ⟶ C) (hphi : ∀ r : Nat, QuasiIso (phi.f r)) :
    QuasiIso (HomologicalComplex₂.total.map phi (ComplexShape.up Nat)) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, isIso_iff_mono_and_epi]
  constructor
  · cases n with
    | zero =>
      apply (mono_homologyMap_iff_up_to_refinements _ 0 0 1 (by simp) (by simp)).mpr
      intro A x hx y hy
      have hxf : x ≫ (total.map phi (ComplexShape.up Nat)).f 0 = 0 := by simpa using hy
      have hz := supported_top_zero phi hphi 0 x hx hxf (by intro p hp; omega)
      exact ⟨A, 𝟙 A, inferInstance, 0, by simp [hz]⟩
    | succ n =>
      apply (mono_homologyMap_iff_up_to_refinements _ n (n + 1) (n + 2) (by simp) (by simp)).mpr
      intro A x hx y hy
      obtain ⟨A', π, hπ, u, v, hu, hv⟩ := total_relative phi hphi n x y hx hy
      exact ⟨A', π, hπ, u, hu⟩
  · apply (epi_homologyMap_iff_up_to_refinements _ (n - 1) n (n + 1)
      (by cases n <;> simp) (by simp)).mpr
    intro A y hy
    obtain ⟨A', π, hπ, u, v, hu, hv⟩ :=
      total_relative phi hphi n 0 y (by simp) (by simpa using hy.symm)
    exact ⟨A', π, hπ, u, by simpa using hu.symm, v, hv⟩

end Projective.GeometricCohomology.Godement

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}

/-- Derived sections preserve quasi-isomorphisms of nonnegative sheaf complexes. -/
theorem RGamma_map_quasiIso {K L : RSheafComplex R T} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((RGammaFunctor R T).map f) :=
  Godement.totalMap_quasiIso_of_vertical _ _ _
    (Godement.godementBicomplex_map_column_quasiIso R T f)

/-- The actual map on hypercohomology induced by a quasi-isomorphism is an isomorphism. -/
theorem hyperHMap_isIso {K L : RSheafComplex R T} (f : K ⟶ L) [QuasiIso f] (n : Nat) :
    IsIso (HomologicalComplex.homologyMap ((RGammaFunctor R T).map f) n) := by
  have := RGamma_map_quasiIso f
  infer_instance

end Projective.GeometricCohomology
