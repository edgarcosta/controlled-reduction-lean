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

end Projective.GeometricCohomology.AffineCech
