import Mathlib.CategoryTheory.Limits.FormalCoproducts.ExtraDegeneracy
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Abelian.Injective.Basic
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.Algebra.Homology.Augment
import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.LocallySurjective

/-!
# Finite Cech exactness on a compact basis

`BasisCechExact` requires positive-degree exactness for every finite basis cover
of every basis open. The complex retains all tuples, including repetitions.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

open scoped Simplicial

namespace Projective.GeometricCohomology.AffineCech

universe u

variable {T : TopCat.{u}}

/-- Positive-degree Cech exactness for finite basis covers of every basis open. -/
def BasisCechExact (B : Set (Opens T)) (F : TopCat.Sheaf AddCommGrpCat.{u} T) : Prop :=
  ∀ W ∈ B, ∀ (n : ℕ) (U : Fin n → Opens T),
    (∀ i, U i ∈ B) → (∀ i, U i ≤ W) → iSup U = W →
    ∀ q : ℕ, ((cechComplexFunctor U).obj F.obj).ExactAt (q + 1)

private def freeOpenSheaf : Opens T ⥤ TopCat.Sheaf AddCommGrpCat.{u} T :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
    presheafToSheaf _ _

private def freeOpenSheafHomEquiv (V : Opens T)
    (F : TopCat.Sheaf AddCommGrpCat.{u} T) :
    ((freeOpenSheaf.obj V) ⟶ F) ≃ F.obj.obj (op V) :=
  ((sheafificationAdjunction _ _).homEquiv _ F).trans
    (((AddCommGrpCat.adj.whiskerRight (Opens T)ᵒᵖ).homEquiv _ F.obj).trans
      yonedaEquiv)

set_option backward.isDefEq.respectTransparency false in
private def freeOpenSheafHomAddEquiv (V : Opens T)
    (F : TopCat.Sheaf AddCommGrpCat.{u} T) :
    ((freeOpenSheaf.obj V) ⟶ F) ≃+ F.obj.obj (op V) :=
  { freeOpenSheafHomEquiv V F with
    map_add' := by
      intro f g
      simp only [freeOpenSheafHomEquiv]
      change (((sheafificationAdjunction _ _).homEquiv _ F) (f + g)).app (op V)
          (FreeAbelianGroup.of (𝟙 V)) = _
      rw [Adjunction.homAddEquiv_add]
      rfl }

set_option backward.isDefEq.respectTransparency false in
private lemma freeOpenSheafHomAddEquiv_comp (V : Opens T)
    {F G : TopCat.Sheaf AddCommGrpCat.{u} T}
    (f : freeOpenSheaf.obj V ⟶ F) (g : F ⟶ G) :
    freeOpenSheafHomAddEquiv V G (f ≫ g) =
      g.hom.app (op V) (freeOpenSheafHomAddEquiv V F f) := by
  change freeOpenSheafHomEquiv V G (f ≫ g) =
    g.hom.app (op V) (freeOpenSheafHomEquiv V F f)
  simp only [freeOpenSheafHomEquiv, Equiv.trans_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma freeOpenSheafHomAddEquiv_map {V W : Opens T} (i : V ⟶ W)
    (F : TopCat.Sheaf AddCommGrpCat.{u} T) (f : freeOpenSheaf.obj W ⟶ F) :
    freeOpenSheafHomAddEquiv V F (freeOpenSheaf.map i ≫ f) =
      F.obj.map i.op (freeOpenSheafHomAddEquiv W F f) := by
  let adj₁ := sheafificationAdjunction (Opens.grothendieckTopology T) AddCommGrpCat.{u}
  let adj₂ := AddCommGrpCat.adj.whiskerRight (Opens T)ᵒᵖ
  have h₁ := adj₁.homEquiv_naturality_left
    (((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free).map (yoneda.map i)) f
  have h₂ := adj₂.homEquiv_naturality_left (yoneda.map i) (adj₁.homEquiv _ _ f)
  have h₃ := congrArg (fun y ↦ yonedaEquiv (adj₂.homEquiv (yoneda.obj V) F.obj y)) h₁
  exact h₃.trans ((congrArg yonedaEquiv h₂).trans (yonedaEquiv_naturality _ i).symm)

set_option backward.isDefEq.respectTransparency false in
private lemma freeOpenSheaf_stalk_isZero_of_not_mem (V : Opens T) (x : T)
    (hx : x ∉ V) : IsZero (TopCat.Presheaf.stalk (freeOpenSheaf.obj V).obj x) := by
  let P : TopCat.Presheaf AddCommGrpCat.{u} T :=
    ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free).obj (yoneda.obj V)
  have hzero : ∀ z : P.stalk x, z = 0 := by
    intro z
    obtain ⟨N, hxN, s, rfl⟩ := P.exists_germ_eq z
    have : IsEmpty (N ⟶ V) := ⟨fun i ↦ hx (i.le hxN)⟩
    have : Subsingleton (P.obj (op N)) := by dsimp [P]; infer_instance
    rw [Subsingleton.elim s 0]
    exact map_zero _
  have : Subsingleton (P.stalk x) := subsingleton_of_forall_eq 0 hzero
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat P
  exact (AddCommGrpCat.isZero_of_subsingleton (P.stalk x)).of_iso
    (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (toSheafify (Opens.grothendieckTopology T) P))).symm

private def freeCoverSimplicial {n : ℕ} (U : Fin n → Opens T) :
    SimplicialObject (TopCat.Sheaf AddCommGrpCat.{u} T) :=
  (Limits.FormalCoproduct.mk _ U).cech ⋙
    ((Limits.FormalCoproduct.eval _ _).obj freeOpenSheaf)

set_option backward.isDefEq.respectTransparency false in
private def freeCoverAugmented (W : Opens T) {n : ℕ} (U : Fin n → Opens T)
    (hle : ∀ i, U i ≤ W) :
    SimplicialObject.Augmented (TopCat.Sheaf AddCommGrpCat.{u} T) where
  left := freeCoverSimplicial U
  right := freeOpenSheaf.obj W
  hom :=
    { app q := Sigma.desc fun t ↦
        freeOpenSheaf.map (Pi.π (U ∘ t) 0 ≫ homOfLE (hle (t 0)))
      naturality := by
        intro q r f
        change (freeCoverSimplicial U).map f ≫ _ = _ ≫ 𝟙 _
        dsimp only [freeCoverSimplicial, Functor.comp_map,
          Limits.FormalCoproduct.eval]
        apply Sigma.hom_ext
        intro t
        simp only [Category.comp_id]
        rw [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc,
          ← Functor.map_comp, Sigma.ι_comp_desc]
        congr 1 }

private def freeCoverChain {n : ℕ} (U : Fin n → Opens T) :
    ChainComplex (TopCat.Sheaf AddCommGrpCat.{u} T) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj (freeCoverSimplicial U)

private def freeCoverAugmentation (W : Opens T) {n : ℕ} (U : Fin n → Opens T)
    (hle : ∀ i, U i ≤ W) : (freeCoverChain U).X 0 ⟶ freeOpenSheaf.obj W :=
  (freeCoverAugmented W U hle).hom.app (op ⦋0⦌)

private lemma freeCoverAugmentation_condition (W : Opens T) {n : ℕ}
    (U : Fin n → Opens T) (hle : ∀ i, U i ≤ W) :
    (freeCoverChain U).d 1 0 ≫ freeCoverAugmentation W U hle = 0 := by
  let X := freeCoverAugmented W U hle
  change AlgebraicTopology.AlternatingFaceMapComplex.objD X.left 0 ≫
    X.hom.app (op ⦋0⦌) = 0
  simp [AlgebraicTopology.AlternatingFaceMapComplex.objD, Fin.sum_univ_two,
    Preadditive.add_comp, Preadditive.neg_comp,
    SimplicialObject.δ, SimplicialObject.const]

private def freeAugmentedCoverChain (W : Opens T) {n : ℕ} (U : Fin n → Opens T)
    (hle : ∀ i, U i ≤ W) :
    ChainComplex (TopCat.Sheaf AddCommGrpCat.{u} T) ℕ :=
  (freeCoverChain U).augment (freeCoverAugmentation W U hle)
    (freeCoverAugmentation_condition W U hle)

set_option backward.isDefEq.respectTransparency false in
private lemma freeCoverChain_stalk_isZero_of_not_mem
    (W : Opens T) {n : ℕ} (U : Fin n → Opens T) (hle : ∀ i, U i ≤ W)
    (x : T) (hx : x ∉ W) (q : ℕ) :
    IsZero (((TopCat.Sheaf.forget AddCommGrpCat.{u} T) ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj ((freeCoverChain U).X q)) := by
  let G := TopCat.Sheaf.forget AddCommGrpCat.{u} T ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  let a := fun t : Fin (q + 1) → Fin n ↦ freeOpenSheaf.obj (∏ᶜ (U ∘ t))
  have hz (t : Fin (q + 1) → Fin n) : IsZero (G.obj (a t)) := by
    apply freeOpenSheaf_stalk_isZero_of_not_mem
    intro h
    exact hx (hle (t 0) ((Pi.π (U ∘ t) 0).le h))
  change IsZero (G.obj (∐ a))
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (isColimitOfHasCoproductOfPreservesColimit G a).hom_ext
  intro i
  exact (hz i.as).eq_of_src _ _

private lemma freeAugmentedCoverChain_stalk_isZero_of_not_mem
    (W : Opens T) {n : ℕ} (U : Fin n → Opens T) (hle : ∀ i, U i ≤ W)
    (x : T) (hx : x ∉ W) (q : ℕ) :
    IsZero (((TopCat.Sheaf.forget AddCommGrpCat.{u} T) ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj
        ((freeAugmentedCoverChain W U hle).X q)) := by
  cases q with
  | zero => exact freeOpenSheaf_stalk_isZero_of_not_mem W x hx
  | succ q => exact freeCoverChain_stalk_isZero_of_not_mem W U hle x hx q

set_option backward.isDefEq.respectTransparency false in
private def freeFormalHomAddEquiv (E : Limits.FormalCoproduct.{0} (Opens T))
    (F : TopCat.Sheaf AddCommGrpCat.{u} T) :
    ((((Limits.FormalCoproduct.eval _ _).obj freeOpenSheaf).obj E) ⟶ F) ≃+
      ∀ i : E.I, F.obj.obj (op (E.obj i)) where
  toFun f i := freeOpenSheafHomAddEquiv _ F
    (Sigma.ι (fun i ↦ freeOpenSheaf.obj (E.obj i)) i ≫ f)
  invFun s := Sigma.desc fun i ↦ (freeOpenSheafHomAddEquiv _ F).symm (s i)
  left_inv f := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc]
    exact (freeOpenSheafHomAddEquiv _ F).symm_apply_apply _
  right_inv s := by
    funext i
    simp only [Sigma.ι_comp_desc]
    exact (freeOpenSheafHomAddEquiv _ F).apply_symm_apply _
  map_add' f g := by
    funext i
    simp only [Preadditive.comp_add, map_add, Pi.add_apply]

set_option backward.isDefEq.respectTransparency false in
private lemma freeFormalHomAddEquiv_map
    {E E' : Limits.FormalCoproduct.{0} (Opens T)} (f : E ⟶ E')
    (F : TopCat.Sheaf AddCommGrpCat.{u} T)
    (s : (((Limits.FormalCoproduct.eval _ _).obj freeOpenSheaf).obj E') ⟶ F)
    (i : E.I) :
    freeFormalHomAddEquiv E F
        (((Limits.FormalCoproduct.eval _ _).obj freeOpenSheaf).map f ≫ s) i =
      F.obj.map (f.φ i).op (freeFormalHomAddEquiv E' F s (f.f i)) := by
  change freeOpenSheafHomAddEquiv _ F
    (Sigma.ι (fun j ↦ freeOpenSheaf.obj (E.obj j)) i ≫ (_ ≫ s)) = _
  dsimp only [Limits.FormalCoproduct.eval]
  rw [Sigma.ι_comp_desc_assoc, Category.assoc]
  exact freeOpenSheafHomAddEquiv_map _ F _

private def formalSectionProductIso
    (E : Limits.FormalCoproduct.{0} (Opens T)) (F : TopCat.Sheaf AddCommGrpCat.{u} T) :
    ((Limits.FormalCoproduct.evalOp _ _).obj F.obj).obj (op E) ≅
      AddCommGrpCat.of (∀ i : E.I, F.obj.obj (op (E.obj i))) :=
  (limit.isLimit _).conePointUniqueUpToIso
    (AddCommGrpCat.HasLimit.productLimitCone _).isLimit

private def freeFormalHomIso (E : Limits.FormalCoproduct.{0} (Opens T))
    (F : TopCat.Sheaf AddCommGrpCat.{u} T) :
    AddCommGrpCat.of ((((Limits.FormalCoproduct.eval _ _).obj freeOpenSheaf).obj E) ⟶ F) ≅
      ((Limits.FormalCoproduct.evalOp _ _).obj F.obj).obj (op E) :=
  (freeFormalHomAddEquiv E F).toAddCommGrpIso ≪≫ (formalSectionProductIso E F).symm

set_option backward.isDefEq.respectTransparency false in
private lemma freeFormalHomIso_hom_π
    (E : Limits.FormalCoproduct.{0} (Opens T)) (F : TopCat.Sheaf AddCommGrpCat.{u} T)
    (i : E.I) :
    (freeFormalHomIso E F).hom ≫ Pi.π (fun j ↦ F.obj.obj (op (E.obj j))) i =
      AddCommGrpCat.ofHom ((Pi.evalAddMonoidHom _ i).comp
        (freeFormalHomAddEquiv E F).toAddMonoidHom) := by
  change (AddCommGrpCat.ofHom (freeFormalHomAddEquiv E F).toAddMonoidHom ≫
    (formalSectionProductIso E F).inv) ≫ _ = _
  rw [Category.assoc]
  have h := IsLimit.conePointUniqueUpToIso_inv_comp (limit.isLimit _)
    (AddCommGrpCat.HasLimit.productLimitCone (fun j ↦ F.obj.obj (op (E.obj j)))).isLimit
    (Discrete.mk i)
  rw [show (formalSectionProductIso E F).inv ≫ Pi.π _ i = _ from h]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def freeFormalHomNatIso (F : TopCat.Sheaf AddCommGrpCat.{u} T) :
    (((Limits.FormalCoproduct.eval (Opens T) _).obj freeOpenSheaf).op ⋙
      preadditiveYoneda.obj F) ≅
      (Limits.FormalCoproduct.evalOp (Opens T) AddCommGrpCat.{u}).obj F.obj :=
  NatIso.ofComponents (fun E ↦ freeFormalHomIso E.unop F) (by
    intro E E' f
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, freeFormalHomIso_hom_π]
    dsimp only [Functor.comp_map, Functor.op_map, Limits.FormalCoproduct.evalOp]
    erw [Pi.lift_comp_π]
    rw [← Category.assoc, freeFormalHomIso_hom_π]
    ext s
    exact freeFormalHomAddEquiv_map f.unop F s i)

private def freeCoverHomCechIso {n : ℕ} (U : Fin n → Opens T)
    (F : TopCat.Sheaf AddCommGrpCat.{u} T) :
    (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}).obj
      ((freeCoverSimplicial U).rightOp ⋙ preadditiveYoneda.obj F) ≅
      (cechComplexFunctor U).obj F.obj :=
  (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}).mapIso
    (Functor.isoWhiskerLeft (Limits.FormalCoproduct.mk _ U).cech.rightOp (freeFormalHomNatIso F))

set_option backward.isDefEq.respectTransparency false in
private lemma freeCoverAugmentation_hom
    (W : Opens T) {n : ℕ} (U : Fin n → Opens T) (hle : ∀ i, U i ≤ W)
    (F : TopCat.Sheaf AddCommGrpCat.{u} T) (f : freeOpenSheaf.obj W ⟶ F)
    (t : Fin 1 → Fin n) :
    freeFormalHomAddEquiv ((Limits.FormalCoproduct.mk _ U).cech.obj (op ⦋0⦌)) F
        (freeCoverAugmentation W U hle ≫ f) t =
      F.obj.map (Pi.π (U ∘ t) 0 ≫ homOfLE (hle (t 0))).op
        (freeOpenSheafHomAddEquiv W F f) := by
  change freeOpenSheafHomAddEquiv _ F
    (Sigma.ι (fun t : Fin 1 → Fin n ↦ freeOpenSheaf.obj (∏ᶜ (U ∘ t))) t ≫
      ((Sigma.desc fun t ↦ freeOpenSheaf.map
        (Pi.π (U ∘ t) 0 ≫ homOfLE (hle (t 0)))) ≫ f)) = _
  rw [Sigma.ι_comp_desc_assoc]
  exact freeOpenSheafHomAddEquiv_map _ F f

set_option backward.isDefEq.respectTransparency false in
private lemma finiteBasisLifts (B : Set (Opens T)) (hB : Opens.IsBasis B)
    {F G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}} (g : F ⟶ G) [Epi g]
    (W : Opens T) (hcompact : IsCompact (W : Set T)) (t : G.obj.obj (op W)) :
    ∃ (n : ℕ) (U : Fin n → Opens T) (_ : ∀ i, U i ∈ B)
      (hle : ∀ i, U i ≤ W), iSup U = W ∧
      ∀ i, ∃ s : F.obj.obj (op (U i)),
        g.hom.app (op (U i)) s = G.obj.map (homOfLE (hle i)).op t := by
  classical
  have hg : CategoryTheory.Sheaf.IsLocallySurjective g :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat g).mpr inferInstance
  have hlift (x : W) : ∃ V ∈ B, ∃ hVW : V ≤ W, x.1 ∈ V ∧
      ∃ s : F.obj.obj (op V), g.hom.app (op V) s = G.obj.map (homOfLE hVW).op t := by
    obtain ⟨V, i, ⟨s, hs⟩, hxV⟩ := hg.imageSieve_mem t x.1 x.2
    obtain ⟨V', hV', hxV', hVV⟩ := Opens.isBasis_iff_nbhd.mp hB hxV
    refine ⟨V', hV', hVV.trans i.le, hxV', F.obj.map (homOfLE hVV).op s, ?_⟩
    rw [NatTrans.naturality_apply, hs, ← ConcreteCategory.comp_apply,
      ← G.obj.map_comp]
    rfl
  choose V hVB hVW hxV s hs using hlift
  obtain ⟨a, ha⟩ := hcompact.elim_finite_subcover (fun x : W ↦ (V x : Set T))
    (fun x ↦ (V x).isOpen) (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let e : Fin (Fintype.card a) ≃ a := (Fintype.equivFin a).symm
  refine ⟨Fintype.card a, fun i ↦ V (e i).1, fun i ↦ hVB _,
    fun i ↦ hVW _, le_antisymm (iSup_le fun i ↦ hVW _) ?_, fun i ↦ ⟨s _, hs _⟩⟩
  intro x hx
  obtain ⟨y, hxy⟩ := Set.mem_iUnion.mp (ha hx)
  obtain ⟨hy, hxy⟩ := Set.mem_iUnion.mp hxy
  exact Opens.mem_iSup.mpr ⟨e.symm ⟨y, hy⟩, by simpa using hxy⟩

set_option backward.isDefEq.respectTransparency false in
private lemma freeOpenSheaf_stalk_map_isIso {V W : Opens T} (i : V ⟶ W)
    (x : T) (hx : x ∈ V) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (freeOpenSheaf.map i).hom) := by
  let P : Opens T ⥤ TopCat.Presheaf AddCommGrpCat.{u} T :=
    yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free
  let G := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have hm : Function.Injective (G.map (P.map i)) := by
    apply TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
    intro N
    have : Mono ((yoneda.map i).app (op N)) :=
      (mono_iff_injective _).mpr (by
        change Function.Injective (fun f : N ⟶ V ↦ f ≫ i)
        exact Function.injective_of_subsingleton _)
    exact (AddCommGrpCat.mono_iff_injective _).mp
      (Functor.map_mono AddCommGrpCat.free ((yoneda.map i).app (op N)))
  have he : Function.Surjective (G.map (P.map i)) := by
    intro z
    obtain ⟨N, hNV, hxN, s, rfl⟩ := (P.obj W).exists_le_germ_eq z hx
    have heq : Function.Bijective ((yoneda.map i).app (op N)) :=
      by
        change Function.Bijective (fun f : N ⟶ V ↦ f ≫ i)
        exact ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨homOfLE hNV, Subsingleton.elim _ _⟩⟩
    have : IsIso ((yoneda.map i).app (op N)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr heq
    have hs : Function.Surjective ((P.map i).app (op N)) :=
      ((ConcreteCategory.isIso_iff_bijective _).mp
        (Functor.map_isIso AddCommGrpCat.free ((yoneda.map i).app (op N)))).surjective
    obtain ⟨t, rfl⟩ := hs s
    exact ⟨(P.obj V).germ N x hxN t,
      TopCat.Presheaf.stalkFunctor_map_germ_apply N x hxN (P.map i) t⟩
  have : IsIso (G.map (P.map i)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hm, he⟩
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat (P.obj V)
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat (P.obj W)
  have hn := congrArg G.map (toSheafify_naturality (Opens.grothendieckTopology T) (P.map i))
  simp only [Functor.map_comp] at hn
  have hiso : IsIso (G.map (toSheafify (Opens.grothendieckTopology T) (P.obj V)) ≫
      G.map (sheafifyMap (Opens.grothendieckTopology T) (P.map i))) := by
    rw [← hn]
    infer_instance
  exact (isIso_comp_left_iff _ _).mp hiso

private lemma freeOpenSheaf_stalk_map_isIso_of_mem_iff {V W : Opens T} (i : V ⟶ W)
    (x : T) (hx : x ∈ W → x ∈ V) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (freeOpenSheaf.map i).hom) := by
  by_cases hxW : x ∈ W
  · exact freeOpenSheaf_stalk_map_isIso i x (hx hxW)
  · exact (freeOpenSheaf_stalk_isZero_of_not_mem V x (fun h ↦ hxW (i.le h))).isIso
      (freeOpenSheaf_stalk_isZero_of_not_mem W x hxW) _

private lemma productOpens_eq_iInf {a : Type} [Finite a] (U : a → Opens T) :
    (∏ᶜ U) = iInf U :=
  le_antisymm (le_iInf fun a ↦ (Pi.π U a).le)
    (Pi.lift fun a ↦ homOfLE (iInf_le U a)).le

private def localCoverAugmented (V : Opens T) {n : ℕ} (U : Fin n → Opens T) :
    SimplicialObject.Augmented (TopCat.Sheaf AddCommGrpCat.{u} T) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj
    ((Limits.FormalCoproduct.eval _ _).obj (V.isOpenEmbedding.functor ⋙ freeOpenSheaf))).obj
    ((Limits.FormalCoproduct.mk _
      (fun i ↦ (Opens.map V.inclusion').obj (U i))).cech.augmentOfIsTerminal
      (Limits.FormalCoproduct.isTerminalIncl _
        (Preorder.isTerminalTop (Opens ((Opens.toTopCat T).obj V)))))

private def formalMap {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) :
    Limits.FormalCoproduct.{0} C ⥤ Limits.FormalCoproduct.{0} D where
  obj E := ⟨E.I, F.obj ∘ E.obj⟩
  map f := ⟨f.f, fun i ↦ F.map (f.φ i)⟩
  map_id E := by ext <;> simp
  map_comp f g := by ext <;> simp

private def localFormalCechComparison (V : Opens T) {n : ℕ} (U : Fin n → Opens T) :
    (Limits.FormalCoproduct.mk _ (fun i ↦ (Opens.map V.inclusion').obj (U i))).cech ⋙
      formalMap V.isOpenEmbedding.functor ⟶ (Limits.FormalCoproduct.mk _ U).cech where
  app q :=
    { f := id
      φ t := Pi.lift fun a ↦ V.isOpenEmbedding.functor.map (Pi.π _ a) ≫
        V.isOpenEmbedding.isOpenMap.adjunction.counit.app (U (t a)) }
  naturality q r f := by
    apply Limits.FormalCoproduct.hom_ext rfl
    intro t
    exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
private def localCoverComparison (W V : Opens T) (hVW : V ≤ W) {n : ℕ}
    (U : Fin n → Opens T) (hle : ∀ i, U i ≤ W) :
    localCoverAugmented V U ⟶ freeCoverAugmented W U hle where
  left := Functor.whiskerRight (localFormalCechComparison V U)
    ((Limits.FormalCoproduct.eval _ _).obj freeOpenSheaf)
  right := Sigma.desc fun _ ↦ freeOpenSheaf.map
    (homOfLE (by simpa using hVW) : V.isOpenEmbedding.functor.obj ⊤ ⟶ W)
  w := by
    ext q : 1
    dsimp only [NatTrans.comp_app]
    apply Sigma.hom_ext
    intro t
    erw [Sigma.ι_comp_desc_assoc]
    simp only [Category.assoc]
    erw [Sigma.ι_comp_desc]
    change _ = (Sigma.ι _ t ≫ Sigma.desc (fun (s : Fin (q.unop.len + 1) → Fin n) ↦
      freeOpenSheaf.map (V.isOpenEmbedding.functor.map
        (homOfLE le_top : (∏ᶜ (fun a ↦ (Opens.map V.inclusion').obj (U (s a)))) ⟶ ⊤)) ≫
      Sigma.ι (fun _ : PUnit ↦ freeOpenSheaf.obj (V.isOpenEmbedding.functor.obj ⊤))
        PUnit.unit)) ≫ Sigma.desc _
    erw [Sigma.ι_comp_desc]
    simp only [Category.assoc]
    erw [Sigma.ι_comp_desc]
    simp only [← Functor.map_comp]
    congr 1

set_option backward.isDefEq.respectTransparency false in
private lemma stalk_map_coproduct_isIso {a : Type} (x : T)
    {A B : a → TopCat.Sheaf AddCommGrpCat.{u} T} (f : ∀ i, A i ⟶ B i)
    [∀ i, IsIso (((TopCat.Sheaf.forget AddCommGrpCat.{u} T) ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (f i))] :
    IsIso (((TopCat.Sheaf.forget AddCommGrpCat.{u} T) ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Limits.Sigma.map f)) := by
  let G := TopCat.Sheaf.forget AddCommGrpCat.{u} T ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have h : sigmaComparison G A ≫ G.map (Limits.Sigma.map f) =
      Limits.Sigma.map (fun i ↦ G.map (f i)) ≫ sigmaComparison G B := by
    apply Sigma.hom_ext
    intro i
    simp only [sigmaComparison, Sigma.ι_map_assoc, Sigma.ι_map, Sigma.ι_comp_desc_assoc,
      Sigma.ι_comp_desc, ← Functor.map_comp]
  have he : IsIso (sigmaComparison G A ≫ G.map (Limits.Sigma.map f)) := by
    rw [h]
    infer_instance
  exact (isIso_comp_left_iff _ _).mp he

set_option backward.isDefEq.respectTransparency false in
private lemma localCoverComparison_stalk_left_isIso (W V : Opens T) (hVW : V ≤ W)
    {n : ℕ} (U : Fin n → Opens T) (hle : ∀ i, U i ≤ W) (x : T) (hx : x ∈ V)
    (q : SimplexCategoryᵒᵖ) :
    IsIso (((TopCat.Sheaf.forget AddCommGrpCat.{u} T) ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((localCoverComparison W V hVW U hle).left.app q)) := by
  have he : (localCoverComparison W V hVW U hle).left.app q = Limits.Sigma.map
      (fun t ↦ freeOpenSheaf.map ((localFormalCechComparison V U).app q |>.φ t)) := by
    apply Sigma.hom_ext
    intro t
    change Sigma.ι _ t ≫ (Sigma.desc _) = Sigma.ι _ t ≫ Limits.Sigma.map _
    erw [Sigma.ι_comp_desc]
  rw [he]
  refine @stalk_map_coproduct_isIso T _ x _ _ _ (fun t ↦ ?_)
  apply freeOpenSheaf_stalk_map_isIso_of_mem_iff
  intro ht
  change x ∈ V.isOpenEmbedding.functor.obj (∏ᶜ (fun a ↦ (Opens.map V.inclusion').obj (U (t a))))
  rw [productOpens_eq_iInf, V.isOpenEmbedding.functor_obj_iInf]
  simp only [Opens.functor_map_eq_inf]
  simp only [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
  intro a
  exact ⟨(Pi.π (U ∘ t) a).le ht, hx⟩

set_option backward.isDefEq.respectTransparency false in
private lemma localCoverComparison_stalk_right_isIso (W V : Opens T) (hVW : V ≤ W)
    {n : ℕ} (U : Fin n → Opens T) (hle : ∀ i, U i ≤ W) (x : T) (hx : x ∈ V) :
    IsIso (((TopCat.Sheaf.forget AddCommGrpCat.{u} T) ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (localCoverComparison W V hVW U hle).right) := by
  let A := freeOpenSheaf.obj (V.isOpenEmbedding.functor.obj ⊤)
  let f : A ⟶ freeOpenSheaf.obj W := freeOpenSheaf.map
    (homOfLE (by simpa using hVW) : V.isOpenEmbedding.functor.obj ⊤ ⟶ W)
  let G := TopCat.Sheaf.forget AddCommGrpCat.{u} T ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have : IsIso (G.map f) := freeOpenSheaf_stalk_map_isIso _ x (by simpa using hx)
  have h : (localCoverComparison W V hVW U hle).right =
      (coproductUniqueIso (fun _ : PUnit ↦ A)).hom ≫ f := by
    apply Sigma.hom_ext
    intro i
    change (Sigma.ι (fun _ : PUnit ↦ A) i ≫ Sigma.desc (fun _ : PUnit ↦ f)) =
      Sigma.ι (fun _ : PUnit ↦ A) i ≫ (coproductUniqueIso (fun _ : PUnit ↦ A)).hom ≫ f
    rw [Sigma.ι_comp_desc]
    simp only [ι_coproductUniqueIso_hom_assoc, eqToHom_refl, Category.id_comp]
  rw [h, Functor.map_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private def localCover_stalk_extraDegeneracy (W : Opens T) {n : ℕ}
    (U : Fin n → Opens T) (hle : ∀ i, U i ≤ W) (j : Fin n)
    (x : T) (hx : x ∈ U j) :
    (((SimplicialObject.Augmented.whiskering _ _).obj
      (TopCat.Sheaf.forget AddCommGrpCat.{u} T ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)).obj
      (freeCoverAugmented W U hle)).ExtraDegeneracy := by
  let V := U j
  let L := localCoverAugmented V U
  let G := TopCat.Sheaf.forget AddCommGrpCat.{u} T ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  let e := ((SimplicialObject.Augmented.whiskering _ _).obj G).map
    (localCoverComparison W V (hle j) U hle)
  have : IsIso e.left := by
    have : ∀ q, IsIso (e.left.app q) := fun q ↦
      localCoverComparison_stalk_left_isIso W V (hle j) U hle x hx q
    exact NatIso.isIso_of_isIso_app e.left
  have : IsIso e.right := localCoverComparison_stalk_right_isIso W V (hle j) U hle x hx
  let ei := Comma.isoMk (asIso e.left) (asIso e.right) e.w
  let C := Limits.FormalCoproduct.mk _ (fun i ↦ (Opens.map V.inclusion').obj (U i))
  let ed := C.extraDegeneracyCech (Preorder.isTerminalTop (Opens ((Opens.toTopCat T).obj V)))
    (i₀ := j) (homOfLE (by intro y _; exact y.2))
  exact .ofIso ei ((ed.map
    ((Limits.FormalCoproduct.eval _ _).obj (V.isOpenEmbedding.functor ⋙ freeOpenSheaf))).map G)

private lemma extraDegeneracy_positive_exact
    (X : SimplicialObject.Augmented AddCommGrpCat.{u}) (ed : X.ExtraDegeneracy) (q : ℕ) :
    (AlgebraicTopology.AlternatingFaceMapComplex.obj X.left).ExactAt (q + 1) := by
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
  exact (ChainComplex.exactAt_succ_single_obj X.right q).isZero_homology.of_iso
    (ed.homotopyEquiv.toHomologyIso (q + 1))

set_option backward.isDefEq.respectTransparency false in
private lemma freeCoverChain_exactAt_succ (W : Opens T) {n : ℕ}
    (U : Fin n → Opens T) (hle : ∀ i, U i ≤ W) (hcover : iSup U = W) (q : ℕ) :
    (freeCoverChain U).ExactAt (q + 1) := by
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro x
  by_cases hx : x ∈ W
  · obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hcover.symm ▸ hx)
    let G := TopCat.Sheaf.forget AddCommGrpCat.{u} T ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
    let X := ((SimplicialObject.Augmented.whiskering _ _).obj G).obj
      (freeCoverAugmented W U hle)
    let ed : X.ExtraDegeneracy := localCover_stalk_extraDegeneracy W U hle j x hj
    let e := (AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso G).app
      (freeCoverSimplicial U)
    exact (extraDegeneracy_positive_exact X ed q).of_iso e.symm
  · exact ShortComplex.exact_of_isZero_X₂ _
      (freeCoverChain_stalk_isZero_of_not_mem W U hle x hx (q + 1))

set_option backward.isDefEq.respectTransparency false in
private lemma freeCoverHom_d {n : ℕ} (U : Fin n → Opens T)
    (F : TopCat.Sheaf AddCommGrpCat.{u} T) (q : ℕ) :
    ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}).obj
      ((freeCoverSimplicial U).rightOp ⋙ preadditiveYoneda.obj F)).d q (q + 1) =
      (preadditiveYoneda.obj F).map ((freeCoverChain U).d (q + 1) q).op := by
  simp only [AlgebraicTopology.alternatingCofaceMapComplex,
    AlgebraicTopology.AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
    freeCoverChain, AlgebraicTopology.alternatingFaceMapComplex_obj_d,
    AlgebraicTopology.AlternatingFaceMapComplex.objD,
    AlgebraicTopology.AlternatingCofaceMapComplex.objD,
    op_sum, op_zsmul, Functor.map_sum, Functor.map_zsmul]
  rfl

/-- Injective abelian sheaves have exact positive-degree finite Cech complexes. -/
theorem injective_finiteCech_exact (I : TopCat.Sheaf AddCommGrpCat.{u} T) [Injective I]
    (W : Opens T) (n : ℕ) (U : Fin n → Opens T)
    (hle : ∀ i, U i ≤ W) (hcover : iSup U = W) (q : ℕ) :
    ((cechComplexFunctor U).obj I.obj).ExactAt (q + 1) := by
  let D := (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}).obj
    ((freeCoverSimplicial U).rightOp ⋙ preadditiveYoneda.obj I)
  have hd : D.ExactAt (q + 1) := by
    rw [HomologicalComplex.exactAt_iff' D (j := q + 1) (i := q) (k := q + 2) (by simp) (by simp)]
    apply (ShortComplex.ab_exact_iff _).mpr
    intro f hf
    have hf' : (freeCoverChain U).d (q + 2) (q + 1) ≫ f = 0 := by
      change (D.d (q + 1) (q + 2)) f = 0 at hf
      rw [freeCoverHom_d] at hf
      exact hf
    have he := (HomologicalComplex.exactAt_iff' (freeCoverChain U)
      (j := q + 1) (i := q + 2) (k := q) (by simp) (by simp)).mp
        (freeCoverChain_exactAt_succ W U hle hcover q)
    refine ⟨he.descToInjective f hf', ?_⟩
    change (D.d q (q + 1)) _ = f
    rw [freeCoverHom_d]
    exact he.comp_descToInjective f hf'
  exact hd.of_iso (freeCoverHomCechIso U I)

set_option backward.isDefEq.respectTransparency false in
private lemma freeAugmentedCoverChain_stalk_exact (W : Opens T) {n : ℕ}
    (U : Fin n → Opens T) (hle : ∀ i, U i ≤ W) (hcover : iSup U = W)
    (x : T) (q : ℕ) :
    (((freeAugmentedCoverChain W U hle).sc q).map
      (TopCat.Sheaf.forget AddCommGrpCat.{u} T ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)).Exact := by
  let G := TopCat.Sheaf.forget AddCommGrpCat.{u} T ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  apply (ShortComplex.exact_iff_of_iso ((G.mapShortComplex).mapIso
    ((freeAugmentedCoverChain W U hle).isoSc' (q + 1) q (q - 1)
      (by simp) (by cases q <;> simp)))).mpr
  by_cases hx : x ∈ W
  · obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hcover.symm ▸ hx)
    let X := ((SimplicialObject.Augmented.whiskering _ _).obj G).obj
      (freeCoverAugmented W U hle)
    let ed : X.ExtraDegeneracy := localCover_stalk_extraDegeneracy W U hle j x hj
    cases q with
    | zero =>
      apply (ShortComplex.ab_exact_iff _).mpr
      intro z _
      refine ⟨ed.s' z, ?_⟩
      exact ConcreteCategory.congr_hom ed.s'_comp_ε z
    | succ q =>
      cases q with
      | zero =>
        apply (ShortComplex.ab_exact_iff _).mpr
        intro z hz
        refine ⟨ed.s 0 z, ?_⟩
        let e := (AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso G).app
          (freeCoverSimplicial U)
        have hd := e.hom.comm 1 0
        change 𝟙 _ ≫ AlgebraicTopology.AlternatingFaceMapComplex.objD X.left 0 =
          G.map ((freeCoverChain U).d 1 0) ≫ 𝟙 _ at hd
        simp only [Category.comp_id, Category.id_comp] at hd
        have hh : ed.s 0 ≫ AlgebraicTopology.AlternatingFaceMapComplex.objD X.left 0 =
            𝟙 _ - X.hom.app (op ⦋0⦌) ≫ ed.s' := by
          simp [AlgebraicTopology.AlternatingFaceMapComplex.objD, Fin.sum_univ_two,
            Preadditive.comp_add, Preadditive.comp_neg,
            ed.s_comp_δ₀, ed.s₀_comp_δ₁, sub_eq_add_neg]
        change G.map ((freeCoverChain U).d 1 0) (ed.s 0 z) = z
        rw [← hd]
        have hz' : X.hom.app (op ⦋0⦌) z = 0 := hz
        have he := ConcreteCategory.congr_hom hh z
        change AlgebraicTopology.AlternatingFaceMapComplex.objD X.left 0 (ed.s 0 z) =
          (show X.left _⦋0⦌ from z) - ed.s' (X.hom.app (op ⦋0⦌) z) at he
        rw [hz', map_zero, sub_zero] at he
        exact he
      | succ q =>
        have he := (HomologicalComplex.exactAt_iff' (freeCoverChain U)
          (j := q + 1) (i := q + 2) (k := q) (by simp) (by simp)).mp
            (freeCoverChain_exactAt_succ W U hle hcover q)
        exact he.map G
  · exact ShortComplex.exact_of_isZero_X₂ _
      (freeAugmentedCoverChain_stalk_isZero_of_not_mem W U hle x hx q)

private lemma freeAugmentedCoverChain_exactAt (W : Opens T) {n : ℕ}
    (U : Fin n → Opens T) (hle : ∀ i, U i ≤ W) (hcover : iSup U = W) (q : ℕ) :
    (freeAugmentedCoverChain W U hle).ExactAt q :=
  (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
    (fun x ↦ freeAugmentedCoverChain_stalk_exact W U hle hcover x q)

private lemma freeCoverAugmentation_epi (W : Opens T) {n : ℕ}
    (U : Fin n → Opens T) (hle : ∀ i, U i ≤ W) (hcover : iSup U = W) :
    Epi (freeCoverAugmentation W U hle) := by
  let K := freeAugmentedCoverChain W U hle
  have he := (HomologicalComplex.exactAt_iff' K (i := 1) (j := 0) (k := 0)
    (by simp) (by simp)).mp (freeAugmentedCoverChain_exactAt W U hle hcover 0)
  exact ((K.sc' 1 0 0).exact_iff_epi (by rfl)).mp he

private lemma freeCoverAugmentation_exact (W : Opens T) {n : ℕ}
    (U : Fin n → Opens T) (hle : ∀ i, U i ≤ W) (hcover : iSup U = W) :
    (ShortComplex.mk ((freeCoverChain U).d 1 0) (freeCoverAugmentation W U hle)
      (freeCoverAugmentation_condition W U hle)).Exact :=
  (HomologicalComplex.exactAt_iff' (freeAugmentedCoverChain W U hle)
    (i := 2) (j := 1) (k := 0) (by simp) (by simp)).mp
      (freeAugmentedCoverChain_exactAt W U hle hcover 1)

set_option backward.isDefEq.respectTransparency false in
private lemma finiteBasisLiftHom (B : Set (Opens T)) (hB : Opens.IsBasis B)
    {F G : TopCat.Sheaf AddCommGrpCat.{u} T} (g : F ⟶ G) [Epi g]
    (W : Opens T) (hcompact : IsCompact (W : Set T)) (t : freeOpenSheaf.obj W ⟶ G) :
    ∃ (n : ℕ) (U : Fin n → Opens T) (_ : ∀ i, U i ∈ B)
      (hle : ∀ i, U i ≤ W), iSup U = W ∧
      ∃ l : (freeCoverChain U).X 0 ⟶ F,
        l ≫ g = freeCoverAugmentation W U hle ≫ t := by
  classical
  obtain ⟨n, U, hUB, hle, hc, hs⟩ := finiteBasisLifts B hB g W hcompact
    (freeOpenSheafHomAddEquiv W G t)
  choose s hs using hs
  let l (i : Fin n) := (freeOpenSheafHomAddEquiv (U i) F).symm (s i)
  have hl (i : Fin n) : l i ≫ g = freeOpenSheaf.map (homOfLE (hle i)) ≫ t := by
    apply (freeOpenSheafHomAddEquiv (U i) G).injective
    rw [freeOpenSheafHomAddEquiv_comp, freeOpenSheafHomAddEquiv_map,
      show freeOpenSheafHomAddEquiv (U i) F (l i) = s i from
        (freeOpenSheafHomAddEquiv _ F).apply_symm_apply _]
    exact hs i
  refine ⟨n, U, hUB, hle, hc,
    Sigma.desc (fun a : Fin 1 → Fin n ↦ freeOpenSheaf.map (Pi.π (U ∘ a) 0) ≫ l (a 0)), ?_⟩
  apply Sigma.hom_ext
  intro a
  erw [Sigma.ι_comp_desc_assoc]
  rw [Category.assoc, hl, ← Category.assoc, ← Functor.map_comp]
  change _ = Sigma.ι _ a ≫ freeCoverAugmentation W U hle ≫ t
  erw [Sigma.ι_comp_desc_assoc]


/-- Finite lifts are corrected by a degree-one coboundary and glued over the basis open. -/
theorem basisCech_section_surjective
    (B : Set (Opens T)) (hB : Opens.IsBasis B)
    (hcompact : ∀ W ∈ B, IsCompact (W : Set T))
    (_hinf : ∀ W ∈ B, ∀ V ∈ B, W ⊓ V ∈ B)
    (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} T)) (hS : S.ShortExact)
    (hF : BasisCechExact B S.X₁) (W : Opens T) (hW : W ∈ B) :
    Function.Surjective (S.g.hom.app (op W)) := by
  classical
  have := hS.mono_f
  have := hS.epi_g
  intro t
  let τ := (freeOpenSheafHomAddEquiv W S.X₃).symm t
  obtain ⟨n, U, hUB, hle, hc, l, hl⟩ := finiteBasisLiftHom B hB S.g W (hcompact W hW) τ
  let K := freeCoverChain U
  have hz : (K.d 1 0 ≫ l) ≫ S.g = 0 := by
    rw [Category.assoc, hl, ← Category.assoc, freeCoverAugmentation_condition, zero_comp]
  let a := hS.exact.lift (K.d 1 0 ≫ l) hz
  have ha : K.d 2 1 ≫ a = 0 := by
    apply (cancel_mono S.f).mp
    rw [Category.assoc, show a ≫ S.f = K.d 1 0 ≫ l from hS.exact.lift_f _ _,
      ← Category.assoc, K.d_comp_d, zero_comp, zero_comp]
  let D := (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}).obj
    ((freeCoverSimplicial U).rightOp ⋙ preadditiveYoneda.obj S.X₁)
  have he := (hF W hW n U hUB hle hc 0).of_iso (freeCoverHomCechIso U S.X₁).symm
  have he' := (HomologicalComplex.exactAt_iff' D (i := 0) (j := 1) (k := 2)
    (by simp) (by simp)).mp he
  have ha' : D.d 1 2 a = 0 := by rw [freeCoverHom_d]; exact ha
  obtain ⟨b₀, hb₀⟩ := (ShortComplex.ab_exact_iff _).mp he' a ha'
  change D.d 0 1 b₀ = a at hb₀
  rw [freeCoverHom_d] at hb₀
  let b : K.X 0 ⟶ S.X₁ := b₀
  have hb : K.d 1 0 ≫ b = a := hb₀
  let v := l - b ≫ S.f
  have hv : K.d 1 0 ≫ v = 0 := by
    simp only [v, Preadditive.comp_sub, ← Category.assoc, hb, a,
      ShortComplex.Exact.lift_f, sub_self]
  have := freeCoverAugmentation_epi W U hle hc
  let haug := freeCoverAugmentation_exact W U hle hc
  let s := haug.desc v hv
  have hs : s ≫ S.g = τ := by
    apply (cancel_epi (freeCoverAugmentation W U hle)).mp
    rw [← Category.assoc, show freeCoverAugmentation W U hle ≫ s = v from haug.g_desc v hv]
    simp only [v, Preadditive.sub_comp, Category.assoc, S.zero, comp_zero, sub_zero, hl]
  refine ⟨freeOpenSheafHomAddEquiv W S.X₂ s, ?_⟩
  rw [← freeOpenSheafHomAddEquiv_comp, hs]
  exact (freeOpenSheafHomAddEquiv W S.X₃).apply_symm_apply t

set_option backward.isDefEq.respectTransparency false in
private lemma basisCechHom_coboundary (B : Set (Opens T))
    (F : TopCat.Sheaf AddCommGrpCat.{u} T) (hF : BasisCechExact B F)
    (W : Opens T) (hW : W ∈ B) {n : ℕ} (U : Fin n → Opens T)
    (hUB : ∀ i, U i ∈ B) (hle : ∀ i, U i ≤ W) (hc : iSup U = W)
    (q : ℕ) (a : (freeCoverChain U).X (q + 1) ⟶ F)
    (ha : (freeCoverChain U).d (q + 2) (q + 1) ≫ a = 0) :
    ∃ b : (freeCoverChain U).X q ⟶ F, (freeCoverChain U).d (q + 1) q ≫ b = a := by
  let D := (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}).obj
    ((freeCoverSimplicial U).rightOp ⋙ preadditiveYoneda.obj F)
  have he := (hF W hW n U hUB hle hc q).of_iso (freeCoverHomCechIso U F).symm
  have he' := (HomologicalComplex.exactAt_iff' D (i := q) (j := q + 1) (k := q + 2)
    (by simp) (by simp)).mp he
  have ha' : D.d (q + 1) (q + 2) a = 0 := by rw [freeCoverHom_d]; exact ha
  obtain ⟨b, hb⟩ := (ShortComplex.ab_exact_iff _).mp he' a ha'
  refine ⟨b, ?_⟩
  change D.d q (q + 1) b = a at hb
  rw [freeCoverHom_d] at hb
  exact hb

private lemma basisTupleOpen_mem (B : Set (Opens T))
    (hinf : ∀ W ∈ B, ∀ V ∈ B, W ⊓ V ∈ B) {n : ℕ}
    (U : Fin n → Opens T) (hUB : ∀ i, U i ∈ B) (q : ℕ) (t : Fin (q + 1) → Fin n) :
    (∏ᶜ (U ∘ t)) ∈ B := by
  rw [productOpens_eq_iInf]
  induction q with
  | zero => simpa using hUB (t 0)
  | succ q ih =>
    have he : (⨅ i, U (t i)) = U (t 0) ⊓ ⨅ i : Fin (q + 1), U (t i.succ) := by
      apply le_antisymm
      · exact le_inf (iInf_le _ 0) (le_iInf fun i ↦ iInf_le _ i.succ)
      · apply le_iInf
        exact Fin.cases inf_le_left (fun i ↦ inf_le_right.trans (iInf_le _ i))
    change (⨅ i, U (t i)) ∈ B
    rw [he]
    exact hinf _ (hUB (t 0)) _ (ih (fun i ↦ t i.succ))

set_option backward.isDefEq.respectTransparency false in
private lemma basisCech_termHom_surjective
    (B : Set (Opens T)) (hB : Opens.IsBasis B)
    (hcompact : ∀ W ∈ B, IsCompact (W : Set T))
    (hinf : ∀ W ∈ B, ∀ V ∈ B, W ⊓ V ∈ B)
    (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} T)) (hS : S.ShortExact)
    (hF : BasisCechExact B S.X₁) {n : ℕ} (U : Fin n → Opens T)
    (hUB : ∀ i, U i ∈ B) (q : ℕ) :
    Function.Surjective (fun l : (freeCoverChain U).X q ⟶ S.X₂ ↦ l ≫ S.g) := by
  classical
  intro t
  have hl (a : Fin (q + 1) → Fin n) :
      ∃ l : freeOpenSheaf.obj (∏ᶜ (U ∘ a)) ⟶ S.X₂,
        l ≫ S.g = Sigma.ι (fun a : Fin (q + 1) → Fin n ↦ freeOpenSheaf.obj (∏ᶜ (U ∘ a))) a ≫ t := by
    obtain ⟨s, hs⟩ := basisCech_section_surjective B hB hcompact hinf S hS hF _
      (basisTupleOpen_mem B hinf U hUB q a)
        (freeOpenSheafHomAddEquiv _ S.X₃
          (Sigma.ι (fun a : Fin (q + 1) → Fin n ↦ freeOpenSheaf.obj (∏ᶜ (U ∘ a))) a ≫ t))
    refine ⟨(freeOpenSheafHomAddEquiv _ S.X₂).symm s, ?_⟩
    apply (freeOpenSheafHomAddEquiv _ S.X₃).injective
    rw [freeOpenSheafHomAddEquiv_comp,
      (freeOpenSheafHomAddEquiv _ S.X₂).apply_symm_apply]
    exact hs
  choose l hl using hl
  refine ⟨Sigma.desc l, ?_⟩
  apply Sigma.hom_ext
  intro a
  rw [Sigma.ι_comp_desc_assoc, hl]
  rfl

/-- Positive-degree finite Cech exactness is preserved by these cokernels. -/
theorem basisCech_cokernel
    (B : Set (Opens T)) (hB : Opens.IsBasis B)
    (hcompact : ∀ W ∈ B, IsCompact (W : Set T))
    (hinf : ∀ W ∈ B, ∀ V ∈ B, W ⊓ V ∈ B)
    (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} T)) (hS : S.ShortExact)
    (hF : BasisCechExact B S.X₁) (hG : BasisCechExact B S.X₂) :
    BasisCechExact B S.X₃ := by
  have := hS.mono_f
  intro W hW n U hUB hle hc q
  let K := freeCoverChain U
  let D := (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}).obj
    ((freeCoverSimplicial U).rightOp ⋙ preadditiveYoneda.obj S.X₃)
  have he : D.ExactAt (q + 1) := by
    rw [HomologicalComplex.exactAt_iff' D (i := q) (j := q + 1) (k := q + 2)
      (by simp) (by simp)]
    apply (ShortComplex.ab_exact_iff _).mpr
    intro c hc'
    have hc'' : K.d (q + 2) (q + 1) ≫ c = 0 := by
      change D.d (q + 1) (q + 2) c = 0 at hc'
      rw [freeCoverHom_d] at hc'
      exact hc'
    obtain ⟨l, hl⟩ := basisCech_termHom_surjective B hB hcompact hinf S hS hF U hUB (q + 1) c
    change l ≫ S.g = c at hl
    have hz : (K.d (q + 2) (q + 1) ≫ l) ≫ S.g = 0 := by
      rw [Category.assoc, hl]
      exact hc''
    let a := hS.exact.lift (K.d (q + 2) (q + 1) ≫ l) hz
    have ha : K.d (q + 3) (q + 2) ≫ a = 0 := by
      apply (cancel_mono S.f).mp
      rw [Category.assoc, show a ≫ S.f = K.d (q + 2) (q + 1) ≫ l from hS.exact.lift_f _ _,
        ← Category.assoc, K.d_comp_d, zero_comp, zero_comp]
    obtain ⟨b, hb⟩ := basisCechHom_coboundary B S.X₁ hF W hW U hUB hle hc (q + 1) a ha
    change K.d (q + 2) (q + 1) ≫ b = a at hb
    let v := l - b ≫ S.f
    have hv : K.d (q + 2) (q + 1) ≫ v = 0 := by
      simp only [v, Preadditive.comp_sub, ← Category.assoc, hb, a,
        ShortComplex.Exact.lift_f, sub_self]
    obtain ⟨s, hs⟩ := basisCechHom_coboundary B S.X₂ hG W hW U hUB hle hc q v hv
    refine ⟨s ≫ S.g, ?_⟩
    change D.d q (q + 1) (s ≫ S.g) = c
    rw [freeCoverHom_d]
    change K.d (q + 1) q ≫ (s ≫ S.g) = c
    rw [← Category.assoc, hs]
    simp only [v, Preadditive.sub_comp, Category.assoc, S.zero, comp_zero, hl]
    exact sub_zero _
  exact he.of_iso (freeCoverHomCechIso U S.X₃)

universe w

private lemma sheafH_one_zero_of_section_surjective
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})]
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}))
    (hS : S.ShortExact) [Injective S.X₂]
    (hsurj : Function.Surjective (S.g.hom.app (op ⊤))) :
    Subsingleton (Sheaf.H.{w} S.X₁ 1) := by
  apply subsingleton_of_forall_eq 0
  intro x
  have hx : Sheaf.H.map S.f 1 x = 0 := Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := Sheaf.H.longSequence_exact₁ hS x hx rfl
  let hT := Preorder.isTerminalTop (Opens T)
  obtain ⟨s, hs⟩ := hsurj (Sheaf.H.equiv₀ S.X₃ hT y)
  let z := (Sheaf.H.equiv₀ S.X₂ hT).symm s
  have hz : Sheaf.H.map S.g 0 z = y := by
    dsimp only [z]
    rw [Sheaf.H.equiv₀_symm_naturality, hs]
    exact (Sheaf.H.equiv₀ S.X₃ hT).symm_apply_apply y
  rw [← hy, ← hz]
  have he : Function.Exact (Sheaf.H.map S.g 0) (Sheaf.H.δ hS 0 1 rfl) :=
    (ShortComplex.ab_exact_iff_function_exact _).mp
      (Sheaf.H.longSequence_exact₃' hS 0 1 rfl)
  exact he.apply_apply_eq_zero z

private lemma sheafH_succ_zero_of_cokernel
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})]
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}))
    (hS : S.ShortExact) [Injective S.X₂] (q : ℕ)
    [Subsingleton (Sheaf.H.{w} S.X₃ (q + 1))] :
    Subsingleton (Sheaf.H.{w} S.X₁ (q + 2)) := by
  apply subsingleton_of_forall_eq 0
  intro x
  have hx : Sheaf.H.map S.f (q + 2) x = 0 := Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := Sheaf.H.longSequence_exact₁ hS x hx rfl
  rw [← hy, Subsingleton.elim y 0, map_zero]

private theorem basisCech_acyclic_site
    (B : Set (Opens T)) (hB : Opens.IsBasis B) (htop : ⊤ ∈ B)
    (hcompact : ∀ W ∈ B, IsCompact (W : Set T))
    (hinf : ∀ W ∈ B, ∀ V ∈ B, W ⊓ V ∈ B)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})]
    (hF : BasisCechExact B F) (r : ℕ) (hr : 0 < r) :
    Subsingleton (Sheaf.H.{w} F r) := by
  induction r using Nat.strong_induction_on generalizing F with
  | h r ih =>
    cases r with
    | zero => omega
    | succ q =>
      let S : ShortComplex (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) :=
        ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
          (cokernel.condition (Injective.ι F))
      have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι F) }
      have hI : BasisCechExact B S.X₂ := by
        intro W _ n U _ hle hc p
        exact @injective_finiteCech_exact T (Injective.under F)
          (Injective.injective_under F) W n U hle hc p
      have hQ : BasisCechExact B S.X₃ := basisCech_cokernel B hB hcompact hinf S hS hF hI
      cases q with
      | zero =>
        exact sheafH_one_zero_of_section_surjective S hS
          (basisCech_section_surjective B hB hcompact hinf S hS hF ⊤ htop)
      | succ q =>
        have : Subsingleton (Sheaf.H.{w} S.X₃ (q + 1)) :=
          ih (q + 1) (by omega) S.X₃ hQ (by omega)
        exact sheafH_succ_zero_of_cokernel S hS q

/-- Finite Cech exactness on a compact basis implies positive-degree sheaf cohomology vanishing. -/
theorem basisCech_acyclic
    (B : Set (Opens T)) (hB : Opens.IsBasis B) (htop : ⊤ ∈ B)
    (hcompact : ∀ W ∈ B, IsCompact (W : Set T))
    (hinf : ∀ W ∈ B, ∀ V ∈ B, W ⊓ V ∈ B)
    (F : TopCat.Sheaf AddCommGrpCat.{u} T)
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})]
    (hF : BasisCechExact B F) (r : ℕ) (hr : 0 < r) :
    Subsingleton (Sheaf.H.{w} F r) :=
  basisCech_acyclic_site B hB htop hcompact hinf F hF r hr

private def openImageCechComparison (W : Opens T) {n : ℕ} (U : Fin n → Opens W) :
    (Limits.FormalCoproduct.mk _ U).cech ⋙ formalMap W.isOpenEmbedding.functor ⟶
      (Limits.FormalCoproduct.mk _ (fun i ↦ W.isOpenEmbedding.functor.obj (U i))).cech where
  app q :=
    { f := id
      φ t := Pi.lift fun a ↦ W.isOpenEmbedding.functor.map (Pi.π (U ∘ t) a) }
  naturality q r f := by
    apply Limits.FormalCoproduct.hom_ext rfl
    intro t
    exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
private lemma openImageCechComparison_isIso (W : Opens T) {n : ℕ} (U : Fin n → Opens W) :
    IsIso (openImageCechComparison W U) := by
  have h (q : SimplexCategoryᵒᵖ) (t : Fin (q.unop.len + 1) → Fin n) :
      IsIso (((openImageCechComparison W U).app q).φ t) := by
    have he : W.isOpenEmbedding.functor.obj (∏ᶜ (U ∘ t)) =
        (∏ᶜ ((fun i ↦ W.isOpenEmbedding.functor.obj (U i)) ∘ t)) := by
      rw [productOpens_eq_iInf, W.isOpenEmbedding.functor_obj_iInf, productOpens_eq_iInf]
      rfl
    have he' : ((openImageCechComparison W U).app q).φ t = eqToHom he :=
      Subsingleton.elim _ _
    rw [he']
    infer_instance
  have hq (q : SimplexCategoryᵒᵖ) : IsIso ((openImageCechComparison W U).app q) := by
    have := h q
    exact inferInstanceAs (IsIso (Limits.FormalCoproduct.isoOfComponents
      (X := ((Limits.FormalCoproduct.mk _ U).cech ⋙ formalMap W.isOpenEmbedding.functor).obj q)
      (Y := (Limits.FormalCoproduct.mk _ (fun i ↦ W.isOpenEmbedding.functor.obj (U i))).cech.obj q)
      (Equiv.refl (Fin (q.unop.len + 1) → Fin n))
      (fun t ↦ asIso (((openImageCechComparison W U).app q).φ t))).hom)
  exact NatIso.isIso_of_isIso_app _

set_option backward.isDefEq.respectTransparency false in
private def restrictedCechIso (W : Opens T) {n : ℕ} (U : Fin n → Opens W)
    (F : TopCat.Sheaf AddCommGrpCat.{u} T) :
    (cechComplexFunctor U).obj (W.sheafRestrict.obj F).obj ≅
      (cechComplexFunctor (fun i ↦ W.isOpenEmbedding.functor.obj (U i))).obj F.obj := by
  have := openImageCechComparison_isIso W U
  let e := asIso (openImageCechComparison W U)
  let er : ((Limits.FormalCoproduct.mk _ U).cech ⋙
        formalMap W.isOpenEmbedding.functor).rightOp ≅
      (Limits.FormalCoproduct.mk _ (fun i ↦ W.isOpenEmbedding.functor.obj (U i))).cech.rightOp :=
    { hom := e.inv.rightOp
      inv := e.hom.rightOp
      hom_inv_id := by rw [← NatTrans.rightOp_comp, e.hom_inv_id, NatTrans.rightOp_id]
      inv_hom_id := by rw [← NatTrans.rightOp_comp, e.inv_hom_id, NatTrans.rightOp_id] }
  let r : (Limits.FormalCoproduct.mk _ U).cech.rightOp ⋙
        (Limits.FormalCoproduct.evalOp _ _).obj (W.sheafRestrict.obj F).obj ≅
      ((Limits.FormalCoproduct.mk _ U).cech ⋙ formalMap W.isOpenEmbedding.functor).rightOp ⋙
        (Limits.FormalCoproduct.evalOp _ _).obj F.obj :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intro q r f; simp; rfl)
  exact (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}).mapIso
    (r ≪≫ Functor.isoWhiskerRight er ((Limits.FormalCoproduct.evalOp _ _).obj F.obj))

private def restrictedBasis (B : Set (Opens T)) (W : Opens T) : Set (Opens W) :=
  {V | W.isOpenEmbedding.functor.obj V ∈ B}

set_option backward.isDefEq.respectTransparency false in
private lemma restrictedBasis_isBasis (B : Set (Opens T)) (hB : Opens.IsBasis B)
    (W : Opens T) : Opens.IsBasis (restrictedBasis B W) := by
  rw [Opens.isBasis_iff_nbhd]
  intro V x hx
  obtain ⟨V', hV', hxV', hle⟩ := Opens.isBasis_iff_nbhd.mp hB
    (U := W.isOpenEmbedding.functor.obj V) (x := x.1) (by exact ⟨x, hx, rfl⟩)
  have himage : W.isOpenEmbedding.functor.obj V ≤ W := by
    rintro y ⟨z, hz, rfl⟩
    exact z.2
  refine ⟨(Opens.map W.inclusion').obj V', ?_, hxV', ?_⟩
  · change W.isOpenEmbedding.functor.obj ((Opens.map W.inclusion').obj V') ∈ B
    rw [Opens.functor_map_eq_inf, inf_eq_left.mpr (hle.trans himage)]
    exact hV'
  · have h := (Opens.map W.inclusion').map (homOfLE hle)
    have hle' := h.le
    rw [Opens.map_functor_eq] at hle'
    exact hle'

private lemma restrictedBasis_compact (B : Set (Opens T))
    (hcompact : ∀ V ∈ B, IsCompact (V : Set T)) (W : Opens T) :
    ∀ V ∈ restrictedBasis B W, IsCompact (V : Set W) := by
  intro V hV
  exact W.isOpenEmbedding.isEmbedding.isCompact_iff.mpr (hcompact _ hV)

private lemma restrictedBasis_inf (B : Set (Opens T))
    (hinf : ∀ V ∈ B, ∀ V' ∈ B, V ⊓ V' ∈ B) (W : Opens T) :
    ∀ V ∈ restrictedBasis B W, ∀ V' ∈ restrictedBasis B W, V ⊓ V' ∈ restrictedBasis B W := by
  intro V hV V' hV'
  change W.isOpenEmbedding.functor.obj (V ⊓ V') ∈ B
  have he : W.isOpenEmbedding.functor.obj (V ⊓ V') =
      W.isOpenEmbedding.functor.obj V ⊓ W.isOpenEmbedding.functor.obj V' := by
    ext x
    simp only [IsOpenMap.coe_functor_obj, Opens.coe_inf, Set.mem_image,
      Set.mem_inter_iff]
    constructor
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, ⟨y, hy', rfl⟩⟩
    · rintro ⟨⟨y, hy, rfl⟩, z, hz, he⟩
      have : z = y := Subtype.ext he
      subst z
      exact ⟨y, ⟨hy, hz⟩, rfl⟩
  rw [he]
  exact hinf _ hV _ hV'

private lemma basisCech_restrict_exact (B : Set (Opens T))
    (F : TopCat.Sheaf AddCommGrpCat.{u} T) (hF : BasisCechExact B F) (W : Opens T) :
    BasisCechExact (T := TopCat.of W) (restrictedBasis B W) (W.sheafRestrict.obj F) := by
  intro V hV n U hUB hle hc q
  let image := W.isOpenEmbedding.functor
  have hcover : iSup (fun i ↦ image.obj (U i)) = image.obj V := by
    apply le_antisymm
    · exact iSup_le fun i ↦ (image.map (homOfLE (hle i))).le
    · rintro x ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hc.symm ▸ hy)
      exact Opens.mem_iSup.mpr ⟨i, ⟨y, hi, rfl⟩⟩
  exact (hF (image.obj V) hV n (fun i ↦ image.obj (U i)) hUB
    (fun i ↦ (image.map (homOfLE (hle i))).le) hcover q).of_iso
      (restrictedCechIso W U F).symm

/-- The compact-basis criterion also applies on every basis open with its own sheaf category. -/
theorem basisCech_restrict_acyclic
    (B : Set (Opens T)) (hB : Opens.IsBasis B) (_htop : ⊤ ∈ B)
    (hcompact : ∀ V ∈ B, IsCompact (V : Set T))
    (hinf : ∀ V ∈ B, ∀ V' ∈ B, V ⊓ V' ∈ B)
    (F : TopCat.Sheaf AddCommGrpCat.{u} T) (hF : BasisCechExact B F)
    (W : Opens T) (hW : W ∈ B)
    [inst : HasExt.{w} (Sheaf (Opens.grothendieckTopology W) AddCommGrpCat.{u})]
    (r : ℕ) (hr : 0 < r) :
    Subsingleton (Sheaf.H.{w} (W.sheafRestrict.obj F) r) := by
  have htop : ⊤ ∈ restrictedBasis B W := by
    change W.isOpenEmbedding.functor.obj ⊤ ∈ B
    simpa using hW
  exact @basisCech_acyclic (TopCat.of W) (restrictedBasis B W)
    (restrictedBasis_isBasis B hB W) htop (restrictedBasis_compact B hcompact W)
    (restrictedBasis_inf B hinf W) (W.sheafRestrict.obj F) inst
    (basisCech_restrict_exact B F hF W) r hr

end Projective.GeometricCohomology.AffineCech
