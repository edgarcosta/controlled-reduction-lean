import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms
import Mathlib.CategoryTheory.Equivalence
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

/-!
# The ordinary simplex category and its generator presentation

Codegeneracy normal forms determine their words from repeated adjacent values.
Coface words factor uniquely through any omitted vertex, so induction determines them too.
The existing epi-mono factorization then makes the presentation functor fully faithful.
Its inverse uses the same objects and sends ordinary generators to presented generators.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace Projective.GeometricCohomology.Godement.SimplexPresentation

open SimplexCategoryGenRel

lemma standardσ_unique {m n : Nat} {L K : List Nat}
    (hL : IsAdmissible m L) (hK : IsAdmissible m K)
    (hl : m + L.length = n) (hk : m + K.length = n)
    (h : toSimplexCategory.map (standardσ L hl) =
      toSimplexCategory.map (standardσ K hk)) : L = K := by
  apply hL.sortedLT.eq_of_mem_iff hK.sortedLT
  intro j
  rw [mem_isAdmissible_iff L hL, mem_isAdmissible_iff K hK]
  by_cases hj : j < n
  · have he (a : Nat) (ha : a < n + 1) : simplicialEvalσ L a = simplicialEvalσ K a := by
      rw [← simplicialEvalσ_of_isAdmissible L n m hL hl a ha,
        ← simplicialEvalσ_of_isAdmissible K n m hK hk a ha, h]
    rw [hl, hk, he j (by omega), he (j + 1) (by omega)]
  · simp only [hl, hk, hj, false_and]

lemma faithful_P_σ {x y : SimplexCategoryGenRel} {f g : x ⟶ y}
    (hf : P_σ f) (hg : P_σ g) (h : toSimplexCategory.map f = toSimplexCategory.map g) :
    f = g := by
  obtain ⟨L, m, b, rfl, rfl, rfl, hL, rfl⟩ := exists_normal_form_P_σ f hf
  obtain ⟨K, m', b', hm, hn, hk, hK, rfl⟩ := exists_normal_form_P_σ g hg
  have hm' : m' = m := congrArg SimplexCategoryGenRel.len hm
  subst m'
  have hlen : m + K.length = m + L.length := by
    have := congrArg SimplexCategoryGenRel.len hn
    simp only [mk_len] at this
    omega
  have hLK := standardσ_unique hL hK rfl hlen h
  subst K
  rfl

lemma coface_exchange {n : Nat} (j : Fin (n + 3)) (k : Fin (n + 2)) :
    ∃ l : Fin (n + 2), δ k ≫ δ j = δ l ≫ δ (j.succAbove k) := by
  by_cases h : k.castSucc < j
  · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
    have hkj : k ≤ j := Fin.castSucc_lt_succ_iff.mp h
    refine ⟨j, ?_⟩
    rw [Fin.succAbove_of_castSucc_lt _ _ h]
    exact δ_comp_δ hkj
  · have hjk : j ≤ k.castSucc := le_of_not_gt h
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt
      (lt_of_le_of_lt hjk k.castSucc_lt_last))
    have hjk' : j ≤ k := Fin.castSucc_le_castSucc_iff.mp hjk
    refine ⟨j, ?_⟩
    rw [Fin.succAbove_of_le_castSucc _ _ hjk]
    exact (δ_comp_δ hjk').symm

lemma P_δ_last {x : SimplexCategoryGenRel} {n : Nat} (f : x ⟶ mk (n + 1))
    (hf : P_δ f) :
    (∃ e : x = mk (n + 1), f = eqToHom e) ∨
      ∃ (j : Fin (n + 2)) (g : x ⟶ mk n), P_δ g ∧ f = g ≫ δ j := by
  cases hf with
  | of _ h =>
    cases h with
    | δ j => exact .inr ⟨j, 𝟙 _, P_δ.id_mem _, by simp⟩
  | id => exact .inl ⟨rfl, rfl⟩
  | comp_of f g hf hg =>
    cases hg with
    | δ j => exact .inr ⟨j, f, hf, rfl⟩

lemma factor_coface_of_missing {x : SimplexCategoryGenRel} {n : Nat}
    (f : x ⟶ mk (n + 1)) (hf : P_δ f) (i : Fin (n + 2))
    (hi : ∀ a, (toSimplexCategory.map f).toOrderHom a ≠ i) :
    ∃ (g : x ⟶ mk n), P_δ g ∧ f = g ≫ δ i := by
  induction n generalizing x with
  | zero =>
    rcases P_δ_last f hf with ⟨rfl, rfl⟩ | ⟨j, g, hg, rfl⟩
    · exact False.elim (hi i rfl)
    · rcases eq_or_len_le_of_P_δ hg with ⟨rfl, rfl⟩ | h
      · have hij : i = j := by
          by_contra h
          obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq h
          exact hi a ha
        subst j
        exact ⟨𝟙 _, P_δ.id_mem _, rfl⟩
      · simp only [mk_len] at h
        omega
  | succ n ih =>
    rcases P_δ_last f hf with ⟨rfl, rfl⟩ | ⟨j, g, hg, rfl⟩
    · exact False.elim (hi i rfl)
    · by_cases hij : i = j
      · subst j
        exact ⟨g, hg, rfl⟩
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
        have hgk : ∀ a, (toSimplexCategory.map g).toOrderHom a ≠ k := by
          intro a ha
          apply hi a
          simp only [Functor.map_comp, toSimplexCategory_map_δ,
            SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
          change j.succAbove ((toSimplexCategory.map g).toOrderHom a) = i
          rw [ha, hk]
        obtain ⟨g', hg', rfl⟩ := ih g hg k hgk
        obtain ⟨l, hl⟩ := coface_exchange j k
        exact ⟨g' ≫ δ l, P_δ.comp_mem _ _ hg' (P_δ.δ l), by
          rw [Category.assoc, hl, hk, Category.assoc]⟩

lemma coface_factor_unique {x : SimplexCategoryGenRel} {n : Nat}
    (f : x ⟶ mk (n + 1)) (hf : P_δ f) (i : Fin (n + 2))
    (hi : ∀ a, (toSimplexCategory.map f).toOrderHom a ≠ i) :
    ∃! g : x ⟶ mk n, P_δ g ∧ f = g ≫ δ i := by
  obtain ⟨g, hg, hfg⟩ := factor_coface_of_missing f hf i hi
  exact ⟨g, ⟨hg, hfg⟩, fun g' hg' =>
    (cancel_mono (δ i)).mp (hg'.2.symm.trans hfg)⟩

lemma faithful_P_δ {x y : SimplexCategoryGenRel} {f g : x ⟶ y}
    (hf : P_δ f) (hg : P_δ g) (h : toSimplexCategory.map f = toSimplexCategory.map g) :
    f = g := by
  induction hg with
  | id =>
    rcases eq_or_len_le_of_P_δ hf with ⟨e, he⟩ | hlen
    · simpa using he
    · exact False.elim (lt_irrefl _ hlen)
  | of g hg =>
    cases hg with
    | @δ n i =>
      have hi : ∀ a, (toSimplexCategory.map f).toOrderHom a ≠ i := by
        rw [h]
        exact Fin.succAbove_ne i
      obtain ⟨f', hf', hff'⟩ := factor_coface_of_missing f hf i hi
      rcases eq_or_len_le_of_P_δ hf' with ⟨e, he⟩ | hlen
      · simpa [he] using hff'
      · simp only [mk_len] at hlen
        omega
  | @comp_of x y z g g' hg hg' ih =>
    cases hg' with
    | @δ n i =>
      have hi : ∀ a, (toSimplexCategory.map f).toOrderHom a ≠ i := by
        rw [h]
        simp only [Functor.map_comp, toSimplexCategory_map_δ,
          SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
        exact fun a => Fin.succAbove_ne i _
      obtain ⟨f', hf', rfl⟩ := factor_coface_of_missing f hf i hi
      have hh : toSimplexCategory.map f' = toSimplexCategory.map g := by
        apply (cancel_mono (SimplexCategory.δ i)).mp
        simpa only [Functor.map_comp, toSimplexCategory_map_δ] using h
      rw [ih hf' hh]

lemma map_injective {x y : SimplexCategoryGenRel} (f g : x ⟶ y)
    (h : toSimplexCategory.map f = toSimplexCategory.map g) : f = g := by
  obtain ⟨z, e, m, he, hm, hf⟩ := exists_P_σ_P_δ_factorization f
  obtain ⟨z', e', m', he', hm', hg⟩ := exists_P_σ_P_δ_factorization g
  have := isSplitEpi_toSimplexCategory_map_of_P_σ he
  have := isSplitEpi_toSimplexCategory_map_of_P_σ he'
  have := isSplitMono_toSimplexCategory_map_of_P_δ hm
  have := isSplitMono_toSimplexCategory_map_of_P_δ hm'
  have fac : toSimplexCategory.map e ≫ toSimplexCategory.map m =
      toSimplexCategory.map f := by rw [← Functor.map_comp, ← hf]
  have fac' : toSimplexCategory.map e' ≫ toSimplexCategory.map m' =
      toSimplexCategory.map f := by rw [← Functor.map_comp, ← hg, h]
  have hz : z = z' := by
    apply SimplexCategoryGenRel.ext
    have eq := (SimplexCategory.image_eq fac).symm.trans (SimplexCategory.image_eq fac')
    exact congrArg SimplexCategory.len eq
  subst z'
  let a := image.isoStrongEpiMono _ _ fac
  let b := image.isoStrongEpiMono _ _ fac'
  let c := a ≪≫ b.symm
  have hc : c.hom = 𝟙 _ := SimplexCategory.eq_id_of_isIso c.hom
  have hmap : toSimplexCategory.map m = toSimplexCategory.map m' := by
    have eq : c.hom ≫ toSimplexCategory.map m' = toSimplexCategory.map m := by
      simp [c, a, b]
    simpa only [hc, Category.id_comp] using eq.symm
  have hmm' := faithful_P_δ hm hm' hmap
  subst m'
  have hee' : toSimplexCategory.map e = toSimplexCategory.map e' := by
    apply (cancel_mono (toSimplexCategory.map m)).mp
    exact fac.trans fac'.symm
  rw [hf, hg, faithful_P_σ he he' hee']

instance toSimplexCategory_faithful : toSimplexCategory.Faithful where
  map_injective := map_injective _ _

private def liftable : MorphismProperty SimplexCategory := fun x y f =>
  ∃ g : mk x.len ⟶ mk y.len, toSimplexCategory.map g = f

private instance : liftable.IsMultiplicative where
  id_mem x := ⟨𝟙 _, toSimplexCategory.map_id _⟩
  comp_mem f g hf hg := by
    obtain ⟨f', rfl⟩ := hf
    obtain ⟨g', rfl⟩ := hg
    exact ⟨f' ≫ g', toSimplexCategory.map_comp _ _⟩

instance toSimplexCategory_full : toSimplexCategory.Full where
  map_surjective {x y} f := by
    have htop := SimplexCategory.morphismProperty_eq_top liftable
      (fun i => ⟨δ i, rfl⟩) (fun i => ⟨σ i, rfl⟩)
    have hf : liftable f := by rw [htop]; trivial
    exact hf

def fromSimplex : SimplexCategory ⥤ SimplexCategoryGenRel where
  obj x := mk x.len
  map f := toSimplexCategory.preimage f
  map_id _ := toSimplexCategory.preimage_id
  map_comp {X Y Z} f g := toSimplexCategory.preimage_comp
    (X := mk X.len) (Y := mk Y.len) (Z := mk Z.len) f g

@[simp] lemma fromSimplex_obj (n : Nat) : fromSimplex.obj ⦋n⦌ = mk n := rfl

@[simp] lemma fromSimplex_map_δ {n : Nat} (i : Fin (n + 2)) :
    fromSimplex.map (SimplexCategory.δ i) = δ i :=
  toSimplexCategory.preimage_map (δ i)

@[simp] lemma fromSimplex_map_σ {n : Nat} (i : Fin (n + 1)) :
    fromSimplex.map (SimplexCategory.σ i) = σ i :=
  toSimplexCategory.preimage_map (σ i)

@[simp] lemma map_fromSimplex {x y : SimplexCategory} (f : x ⟶ y) :
    toSimplexCategory.map (fromSimplex.map f) = f :=
  toSimplexCategory.map_preimage (X := mk x.len) (Y := mk y.len) f

@[simp] lemma fromSimplex_map {x y : SimplexCategoryGenRel} (f : x ⟶ y) :
    fromSimplex.map (toSimplexCategory.map f) = f := toSimplexCategory.preimage_map f

def equivalence : SimplexCategoryGenRel ≌ SimplexCategory where
  functor := toSimplexCategory
  inverse := fromSimplex
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by simp)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by simp)

end Projective.GeometricCohomology.Godement.SimplexPresentation
