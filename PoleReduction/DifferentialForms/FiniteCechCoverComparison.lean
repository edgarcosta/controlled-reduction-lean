import PoleReduction.Projective.FiniteOrderedCechZeroCompatibility

/-!
# Comparison of two finite ordered Cech covers

Sections on both covers lie in a common module. Gluing and positive-degree
exactness on mixed intersections identify global sections and transfer Cech
exactness between the covers, with primitives remaining in the section modules.
-/

noncomputable section
open scoped BigOperators

namespace Projective.FiniteOrderedCech.CoverComparison

universe u v w z
variable (R : Type u) [CommRing R] (V : Type v) [AddCommGroup V] [Module R V]
variable {ι : Type w} [LinearOrder ι]

/-- Positive-degree exactness for sections embedded in one common module. -/
def PositiveExact (A : NonemptySet ι → Submodule R V) : Prop :=
  ∀ (a : ℕ) (x : CommonCochains (ι := ι) V (a + 1)),
    commonDelta R V (a + 1) x = 0 → (∀ I, x I ∈ A I.val) →
      ∃ y : CommonCochains (ι := ι) V a,
        commonDelta R V a y = x ∧ ∀ I, y I ∈ A I.val

/-- Restriction is inclusion when all sections embed in a common module. -/
def Restricts (A : NonemptySet ι → Submodule R V) : Prop :=
  ∀ {I J : NonemptySet ι}, I.val ⊆ J.val → A I ≤ A J

variable {κ : Type z} [LinearOrder κ]
variable [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

/-- Mixed intersections compare two covers through ordinary local Cech exactness. -/
structure MixedCover (A : NonemptySet ι → Submodule R V)
    (B : NonemptySet κ → Submodule R V) where
  sectionModule : NonemptySet ι → NonemptySet κ → Submodule R V
  restrict_left : ∀ J, Restricts R V (fun I => sectionModule I J)
  restrict_right : ∀ I, Restricts R V (sectionModule I)
  glue_left : ∀ J (x : V), (∀ i, x ∈ sectionModule (Index.singleton i).val J) ↔ x ∈ B J
  glue_right : ∀ I (x : V), (∀ j, x ∈ sectionModule I (Index.singleton j).val) ↔ x ∈ A I
  exact_left : ∀ J, PositiveExact R V (fun I => sectionModule I J)
  exact_right : ∀ I, PositiveExact R V (sectionModule I)

private theorem index_one_pair (I : Index ι 1) :
    ∃ i j, ∃ hij : i < j, I = Index.pair i j hij := by
  obtain ⟨i, j, hne, hI⟩ := Finset.card_eq_two.mp I.property
  rcases lt_or_gt_of_ne hne with hij | hji
  · refine ⟨i, j, hij, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hI
  · refine ⟨j, i, hji, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hI.trans (Finset.pair_comm i j)

private theorem commonDelta_zero_const (v : V) :
    commonDelta R V 0 (fun _ : Index ι 0 => v) = 0 := by
  funext I
  obtain ⟨i, j, hij, rfl⟩ := index_one_pair I
  rw [commonDelta, delta_zero_pair]
  exact sub_self v

private theorem commonDelta_zero_eq (x : CommonCochains (ι := ι) V 0)
    (hx : commonDelta R V 0 x = 0) (I J : Index ι 0) :
    x I = x J := by
  exact embedded_zero_cocycle_values_eq R V (fun _ : NonemptySet ι => V)
    (fun _ => LinearMap.id) (fun _ => LinearMap.id) (by intros; rfl) x hx I J

/-- Horizontal primitives can be chosen vertically closed while preserving membership. -/
private theorem double_closed_lift_mem
    (C : ℕ → ℕ → Type u) [∀ p q, AddCommGroup (C p q)]
    (P : ∀ p q, C p q → Prop)
    (H : ∀ p q, C p q →+ C (p + 1) q)
    (D : ∀ p q, C p q →+ C p (q + 1))
    (sub_mem : ∀ p q {x y : C p q}, P p q x → P p q y → P p q (x - y))
    (H_mem : ∀ p q {x : C p q}, P p q x → P (p + 1) q (H p q x))
    (D_mem : ∀ p q {x : C p q}, P p q x → P p (q + 1) (D p q x))
    (HH : ∀ p q (x : C p q), H (p + 1) q (H p q x) = 0)
    (DD : ∀ p q (x : C p q), D p (q + 1) (D p q x) = 0)
    (HD : ∀ p q (x : C p q), H p (q + 1) (D p q x) = D (p + 1) q (H p q x))
    (exactH : ∀ p q (x : C (p + 1) q), H (p + 1) q x = 0 → P (p + 1) q x →
      ∃ y : C p q, H p q y = x ∧ P p q y)
    (exactD : ∀ p q (x : C p (q + 1)), D p (q + 1) x = 0 → P p (q + 1) x →
      ∃ y : C p q, D p q y = x ∧ P p q y)
    (base : ∀ p (x : C (p + 1) 0),
      H (p + 1) 0 x = 0 → D (p + 1) 0 x = 0 → P (p + 1) 0 x →
      ∃ y : C p 0, H p 0 y = x ∧ D p 0 y = 0 ∧ P p 0 y) :
    ∀ q p (x : C (p + 1) q),
      H (p + 1) q x = 0 → D (p + 1) q x = 0 → P (p + 1) q x →
      ∃ y : C p q, H p q y = x ∧ D p q y = 0 ∧ P p q y := by
  intro q
  induction q with
  | zero => exact base
  | succ q ih =>
      intro p x hxH hxD hxP
      obtain ⟨b, hb, hbP⟩ := exactD (p + 1) q x hxD hxP
      have hDb : D ((p + 1) + 1) q (H (p + 1) q b) = 0 := by
        rw [← HD (p + 1) q b, hb]
        exact hxH
      obtain ⟨e, heH, heD, heP⟩ :=
        ih (p + 1) (H (p + 1) q b) (HH (p + 1) q b) hDb (H_mem (p + 1) q hbP)
      have hbe : H (p + 1) q (b - e) = 0 := by
        rw [map_sub, heH, sub_self]
      obtain ⟨z, hz, hzP⟩ := exactH p q (b - e) hbe (sub_mem (p + 1) q hbP heP)
      refine ⟨D p q z, ?_, DD p q z, D_mem p q hzP⟩
      rw [HD, hz, map_sub, hb, heD, sub_zero]


private theorem commonDelta_apply_common (a : ℕ)
    (x : CommonCochains (ι := ι) V a) (I : Index ι (a + 1)) :
    commonDelta R V a x I =
      ∑ i : I.val.val, sign R I.val.val i.val • x (I.face i) := by
  exact delta_apply R (fun _ : NonemptySet ι => V) (fun _ => LinearMap.id) a x I

private theorem commonDelta_sq (a : ℕ) (x : CommonCochains (ι := ι) V a) :
    commonDelta R V (a + 1) (commonDelta R V a x) = 0 := by
  have h := delta_comp R (fun _ : NonemptySet ι => V)
    (fun _ => LinearMap.id)
    (by intros; rfl) a
  exact congrArg (fun f : CommonCochains (ι := ι) V a →ₗ[R]
    CommonCochains (ι := ι) V (a + 1 + 1) => f x) h

private abbrev DoubleCochains (p q : ℕ) :=
  CommonCochains (ι := ι) (CommonCochains (ι := κ) V q) p

private def dLeft (p q : ℕ) :
    DoubleCochains (ι := ι) (κ := κ) V p q →ₗ[R]
      DoubleCochains (ι := ι) (κ := κ) V (p + 1) q :=
  commonDelta R (CommonCochains (ι := κ) V q) p

private def dRight (p q : ℕ) :
    DoubleCochains (ι := ι) (κ := κ) V p q →ₗ[R]
      DoubleCochains (ι := ι) (κ := κ) V p (q + 1) where
  toFun x I := commonDelta R V q (x I)
  map_add' x y := by
    funext I
    exact (commonDelta R V q).map_add (x I) (y I)
  map_smul' r x := by
    funext I
    exact (commonDelta R V q).map_smul r (x I)

private theorem dLeft_apply (p q : ℕ)
    (x : DoubleCochains (ι := ι) (κ := κ) V p q)
    (I : Index ι (p + 1)) (J : Index κ q) :
    dLeft R V p q x I J = commonDelta R V p (fun I => x I J) I := by
  simp only [dLeft, commonDelta_apply_common, Finset.sum_apply, Pi.smul_apply]

private theorem dRight_apply (p q : ℕ)
    (x : DoubleCochains (ι := ι) (κ := κ) V p q)
    (I : Index ι p) (J : Index κ (q + 1)) :
    dRight R V p q x I J = commonDelta R V q (x I) J := rfl

private theorem dLeft_sq (p q : ℕ)
    (x : DoubleCochains (ι := ι) (κ := κ) V p q) :
    dLeft R V (p + 1) q (dLeft R V p q x) = 0 :=
  commonDelta_sq R (CommonCochains (ι := κ) V q) p x

private theorem dRight_sq (p q : ℕ)
    (x : DoubleCochains (ι := ι) (κ := κ) V p q) :
    dRight R V p (q + 1) (dRight R V p q x) = 0 := by
  funext I
  exact commonDelta_sq R V q (x I)

private theorem dLeft_dRight (p q : ℕ)
    (x : DoubleCochains (ι := ι) (κ := κ) V p q) :
    dLeft R V p (q + 1) (dRight R V p q x) =
      dRight R V (p + 1) q (dLeft R V p q x) := by
  funext I J
  simp only [dLeft_apply, dRight_apply, commonDelta_apply_common,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm]

private def MixedMem {A : NonemptySet ι → Submodule R V}
    {B : NonemptySet κ → Submodule R V} (M : MixedCover R V A B)
    {p q : ℕ} (x : DoubleCochains (ι := ι) (κ := κ) V p q) : Prop :=
  ∀ I J, x I J ∈ M.sectionModule I.val J.val

private theorem mixedMem_sub {A : NonemptySet ι → Submodule R V}
    {B : NonemptySet κ → Submodule R V} (M : MixedCover R V A B)
    (p q : ℕ) {x y : DoubleCochains (ι := ι) (κ := κ) V p q}
    (hx : MixedMem R V M x) (hy : MixedMem R V M y) :
    MixedMem R V M (x - y) := by
  intro I J
  exact (M.sectionModule I.val J.val).sub_mem (hx I J) (hy I J)

private theorem mixedMem_dLeft {A : NonemptySet ι → Submodule R V}
    {B : NonemptySet κ → Submodule R V} (M : MixedCover R V A B)
    (p q : ℕ) {x : DoubleCochains (ι := ι) (κ := κ) V p q}
    (hx : MixedMem R V M x) : MixedMem R V M (dLeft R V p q x) := by
  intro I J
  rw [dLeft_apply, commonDelta_apply_common]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  exact M.restrict_left J.val (I.face_subset i) (hx (I.face i) J)

private theorem mixedMem_dRight {A : NonemptySet ι → Submodule R V}
    {B : NonemptySet κ → Submodule R V} (M : MixedCover R V A B)
    (p q : ℕ) {x : DoubleCochains (ι := ι) (κ := κ) V p q}
    (hx : MixedMem R V M x) : MixedMem R V M (dRight R V p q x) := by
  intro I J
  rw [dRight_apply, commonDelta_apply_common]
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  exact M.restrict_right I.val (J.face_subset j) (hx I (J.face j))

private theorem mixed_exact_left {A : NonemptySet ι → Submodule R V}
    {B : NonemptySet κ → Submodule R V} (M : MixedCover R V A B)
    (p q : ℕ) (x : DoubleCochains (ι := ι) (κ := κ) V (p + 1) q)
    (hx : dLeft R V (p + 1) q x = 0) (hm : MixedMem R V M x) :
    ∃ y : DoubleCochains (ι := ι) (κ := κ) V p q,
      dLeft R V p q y = x ∧ MixedMem R V M y := by
  classical
  have h : ∀ J : Index κ q,
      ∃ y : CommonCochains (ι := ι) V p,
        commonDelta R V p y = (fun I => x I J) ∧
          ∀ I, y I ∈ M.sectionModule I.val J.val := by
    intro J
    apply M.exact_left J.val p (fun I => x I J)
    · funext I
      have hI := congrFun (congrFun hx I) J
      simpa only [dLeft_apply, Pi.zero_apply] using hI
    · intro I
      exact hm I J
  let y := fun J => Classical.choose (h J)
  have hy := fun J => (Classical.choose_spec (h J)).1
  have hym := fun J => (Classical.choose_spec (h J)).2
  refine ⟨fun I J => y J I, ?_, ?_⟩
  · funext I J
    rw [dLeft_apply]
    exact congrFun (hy J) I
  · intro I J
    exact hym J I

private theorem mixed_exact_right {A : NonemptySet ι → Submodule R V}
    {B : NonemptySet κ → Submodule R V} (M : MixedCover R V A B)
    (p q : ℕ) (x : DoubleCochains (ι := ι) (κ := κ) V p (q + 1))
    (hx : dRight R V p (q + 1) x = 0) (hm : MixedMem R V M x) :
    ∃ y : DoubleCochains (ι := ι) (κ := κ) V p q,
      dRight R V p q y = x ∧ MixedMem R V M y := by
  classical
  have h : ∀ I : Index ι p,
      ∃ y : CommonCochains (ι := κ) V q,
        commonDelta R V q y = x I ∧
          ∀ J, y J ∈ M.sectionModule I.val J.val := by
    intro I
    exact M.exact_right I.val q (x I) (congrFun hx I) (hm I)
  let y := fun I => Classical.choose (h I)
  have hy := fun I => (Classical.choose_spec (h I)).1
  have hym := fun I => (Classical.choose_spec (h I)).2
  exact ⟨y, funext hy, hym⟩

/-- At vertical degree zero, gluing identifies the lifting problem with A. -/
private theorem mixed_base {A : NonemptySet ι → Submodule R V}
    {B : NonemptySet κ → Submodule R V} (M : MixedCover R V A B)
    (hexact : PositiveExact R V A) (p : ℕ)
    (x : DoubleCochains (ι := ι) (κ := κ) V (p + 1) 0)
    (hxH : dLeft R V (p + 1) 0 x = 0)
    (hxD : dRight R V (p + 1) 0 x = 0) (hm : MixedMem R V M x) :
    ∃ y : DoubleCochains (ι := ι) (κ := κ) V p 0,
      dLeft R V p 0 y = x ∧ dRight R V p 0 y = 0 ∧ MixedMem R V M y := by
  classical
  let J₀ : Index κ 0 := Index.singleton (Classical.choice ‹Nonempty κ›)
  let a : CommonCochains (ι := ι) V (p + 1) := fun I => x I J₀
  have haeq : ∀ I J, x I J = a I := by
    intro I J
    exact commonDelta_zero_eq R V (x I) (congrFun hxD I) J J₀
  have ha : ∀ I, a I ∈ A I.val := by
    intro I
    apply (M.glue_right I.val (a I)).mp
    intro j
    rw [← haeq I (Index.singleton j)]
    exact hm I (Index.singleton j)
  have hac : commonDelta R V (p + 1) a = 0 := by
    funext I
    have hI := congrFun (congrFun hxH I) J₀
    simpa only [dLeft_apply, Pi.zero_apply] using hI
  obtain ⟨b, hb, hbm⟩ := hexact p a hac ha
  refine ⟨fun I _ => b I, ?_, ?_, ?_⟩
  · funext I J
    rw [dLeft_apply]
    change commonDelta R V p b I = x I J
    rw [hb]
    exact (haeq I J).symm
  · funext I
    exact commonDelta_zero_const R V (b I)
  · intro I J
    obtain ⟨j, hj⟩ := J.val.property
    rw [Index.eq_singleton_of_mem J j hj]
    exact (M.glue_right I.val (b I)).mpr (hbm I) j

/-- The finite zigzag preserves membership in every mixed intersection. -/
private theorem mixed_closed_lift {A : NonemptySet ι → Submodule R V}
    {B : NonemptySet κ → Submodule R V} (M : MixedCover R V A B)
    (hexact : PositiveExact R V A) (q p : ℕ)
    (x : DoubleCochains (ι := ι) (κ := κ) V (p + 1) q)
    (hxH : dLeft R V (p + 1) q x = 0)
    (hxD : dRight R V (p + 1) q x = 0) (hm : MixedMem R V M x) :
    ∃ y : DoubleCochains (ι := ι) (κ := κ) V p q,
      dLeft R V p q y = x ∧ dRight R V p q y = 0 ∧ MixedMem R V M y := by
  exact double_closed_lift_mem
    (DoubleCochains (ι := ι) (κ := κ) V)
    (fun _ _ x => MixedMem R V M x)
    (fun p q => (dLeft R V p q).toAddMonoidHom)
    (fun p q => (dRight R V p q).toAddMonoidHom)
    (mixedMem_sub R V M) (mixedMem_dLeft R V M) (mixedMem_dRight R V M)
    (dLeft_sq R V) (dRight_sq R V) (dLeft_dRight R V)
    (mixed_exact_left R V M) (mixed_exact_right R V M) (mixed_base R V M hexact)
    q p x hxH hxD hm

private theorem transfer_positiveExact {A : NonemptySet ι → Submodule R V}
    {B : NonemptySet κ → Submodule R V} (M : MixedCover R V A B)
    (hexact : PositiveExact R V A) : PositiveExact R V B := by
  classical
  intro a x hx hxB
  let xx : DoubleCochains (ι := ι) (κ := κ) V 0 (a + 1) := fun _ => x
  have hxxH : dLeft R V 0 (a + 1) xx = 0 :=
    commonDelta_zero_const R (CommonCochains (ι := κ) V (a + 1)) x
  have hxxD : dRight R V 0 (a + 1) xx = 0 := by
    funext I
    exact hx
  have hxxm : MixedMem R V M xx := by
    intro I J
    obtain ⟨i, hi⟩ := I.val.property
    rw [Index.eq_singleton_of_mem I i hi]
    exact (M.glue_left J.val (x J)).mpr (hxB J) i
  obtain ⟨b, hb, hbm⟩ := mixed_exact_right R V M 0 a xx hxxD hxxm
  have hDb : dRight R V 1 a (dLeft R V 0 a b) = 0 := by
    rw [← dLeft_dRight, hb]
    exact hxxH
  obtain ⟨e, heH, heD, hem⟩ := mixed_closed_lift R V M hexact a 0
    (dLeft R V 0 a b) (dLeft_sq R V 0 a b) hDb (mixedMem_dLeft R V M 0 a hbm)
  let c := b - e
  have hcH : dLeft R V 0 a c = 0 := by
    dsimp [c]
    rw [map_sub, heH, sub_self]
  have hcD : dRight R V 0 a c = xx := by
    dsimp [c]
    rw [map_sub, hb, heD, sub_zero]
  have hcm : MixedMem R V M c := mixedMem_sub R V M 0 a hbm hem
  let I₀ : Index ι 0 := Index.singleton (Classical.choice ‹Nonempty ι›)
  let y : CommonCochains (ι := κ) V a := c I₀
  have hceq : ∀ I J, c I J = y J := by
    intro I J
    have hcJ : commonDelta R V 0 (fun I => c I J) = 0 := by
      funext L
      have hL := congrFun (congrFun hcH L) J
      simpa only [dLeft_apply, Pi.zero_apply] using hL
    exact commonDelta_zero_eq R V (fun I => c I J) hcJ I I₀
  refine ⟨y, ?_, ?_⟩
  · exact congrFun hcD I₀
  · intro J
    apply (M.glue_left J.val (y J)).mp
    intro i
    rw [← hceq (Index.singleton i) J]
    exact hcm (Index.singleton i) J

/-- The two descriptions of global sections agree inside the common module. -/
theorem global_sections_eq {A : NonemptySet ι → Submodule R V}
    {B : NonemptySet κ → Submodule R V} (M : MixedCover R V A B) :
    (⨅ i, A (Index.singleton i).val) = ⨅ j, B (Index.singleton j).val := by
  ext x
  simp only [Submodule.mem_iInf]
  constructor
  · intro hx j
    apply (M.glue_left (Index.singleton j).val x).mp
    intro i
    exact (M.glue_right (Index.singleton i).val x).mpr (hx i) j
  · intro hx i
    apply (M.glue_right (Index.singleton i).val x).mp
    intro j
    exact (M.glue_left (Index.singleton j).val x).mpr (hx j) i

/-- A mixed double-Cech descent transfers positive exactness between the covers. -/
theorem positiveExact_iff {A : NonemptySet ι → Submodule R V}
    {B : NonemptySet κ → Submodule R V} (hA : Restricts R V A) (hB : Restricts R V B)
    (M : MixedCover R V A B) :
    PositiveExact R V A ↔ PositiveExact R V B := by
  let N : MixedCover R V B A :=
    { sectionModule := fun J I => M.sectionModule I J
      restrict_left := M.restrict_right
      restrict_right := M.restrict_left
      glue_left := M.glue_right
      glue_right := M.glue_left
      exact_left := M.exact_right
      exact_right := M.exact_left }
  exact ⟨transfer_positiveExact R V M, transfer_positiveExact R V N⟩

/-- The transferred primitive remains a section on each intersection of the second cover. -/
theorem exists_primitive_on_second_cover {A : NonemptySet ι → Submodule R V}
    {B : NonemptySet κ → Submodule R V} (hA : Restricts R V A) (hB : Restricts R V B)
    (M : MixedCover R V A B) (hexact : PositiveExact R V A)
    (a : ℕ) (x : CommonCochains (ι := κ) V (a + 1))
    (hx : commonDelta R V (a + 1) x = 0) (hxB : ∀ I, x I ∈ B I.val) :
    ∃ y : CommonCochains (ι := κ) V a,
      commonDelta R V a y = x ∧ ∀ I, y I ∈ B I.val := by
  exact ((positiveExact_iff R V hA hB M).mp hexact) a x hx hxB

end Projective.FiniteOrderedCech.CoverComparison
