import PoleReduction.DifferentialForms.FiniteOrderedCech

/-!
# Signed chart insertion in an ordered Cech complex

This combinatorial contraction is used after actual intersection forms have
been embedded in a common localization. Its membership statement keeps the
specified submodules of that common module, so application still requires
the geometric extension criterion for the inserted chart.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace Projective.FiniteOrderedCech

universe u v w
variable {ι : Type v} [LinearOrder ι]

namespace Index

/-- Adjoin a previously absent chart, retaining the inherited increasing order. -/
def insert {a : Nat} (I : Index ι a) (j : ι) (hj : j ∉ I.val.val) : Index ι (a + 1) :=
  ⟨⟨Insert.insert j I.val.val, Finset.insert_nonempty _ _⟩,
    by rw [Finset.card_insert_of_notMem hj, I.property]⟩

@[simp]
theorem insert_val {a : Nat} (I : Index ι a) (j : ι) (hj : j ∉ I.val.val) :
    (I.insert j hj).val.val = Insert.insert j I.val.val := rfl

/-- The original intersection is a face of the enlarged intersection. -/
theorem subset_insert {a : Nat} (I : Index ι a) (j : ι) (hj : j ∉ I.val.val) :
    I.val.val ⊆ (I.insert j hj).val.val := Finset.subset_insert _ _

/-- Deleting the newly inserted chart recovers the original intersection. -/
theorem face_insert_self {a : Nat} (I : Index ι a) (j : ι) (hj : j ∉ I.val.val) :
    (I.insert j hj).face ⟨j, Finset.mem_insert_self _ _⟩ = I := by
  apply Subtype.ext
  apply Subtype.ext
  exact Finset.erase_insert hj

/-- Inserting the chart just deleted from a positive-degree intersection recovers it. -/
theorem insert_face_self {a : Nat} (I : Index ι (a + 1)) (j : I.val.val) :
    (I.face j).insert j.val (Finset.notMem_erase _ _) = I := by
  apply Subtype.ext
  apply Subtype.ext
  exact Finset.insert_erase j.property

/-- Distinct deletion and insertion operations commute on the ordered indices. -/
theorem face_insert_ne {a : Nat} (I : Index ι (a + 1)) (j : ι)
    (hj : j ∉ I.val.val) (i : I.val.val) :
    (I.insert j hj).face ⟨i.val, Finset.mem_insert_of_mem i.property⟩ =
      (I.face i).insert j (fun h => hj (Finset.mem_of_mem_erase h)) := by
  apply Subtype.ext
  apply Subtype.ext
  exact Finset.erase_insert_of_ne (fun h => hj (h ▸ i.property))

end Index

variable (K : Type u) [CommRing K]

/-- Every ordered face sign is its own inverse. -/
theorem sign_mul_self (s : Finset ι) (j : ι) : sign K s j * sign K s j = 1 := by
  unfold sign
  rw [← mul_pow]
  simp

/-- The two signs of insertion and a distinct deletion cancel in the contraction. -/
theorem sign_insert_erase_cancel (s : Finset ι) (j i : ι)
    (hj : j ∉ s) (hi : i ∈ s) :
    sign K s i * sign K (Insert.insert j (s.erase i)) j +
      sign K (Insert.insert j s) j * sign K (Insert.insert j s) i = 0 := by
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  have hjs : j ∈ Insert.insert j s := Finset.mem_insert_self _ _
  have his : i ∈ Insert.insert j s := Finset.mem_insert_of_mem hi
  have he : (Insert.insert j s).erase i = Insert.insert j (s.erase i) :=
    Finset.erase_insert_of_ne hij.symm
  have hes : (Insert.insert j s).erase j = s := Finset.erase_insert hj
  rcases lt_or_gt_of_ne hij with hil | hli
  · have h₁ := sign_erase_of_le K (Insert.insert j s) j i hil.le
    have h₂ := sign_erase_of_lt K (Insert.insert j s) i j his hil
    rw [hes] at h₁
    rw [he] at h₂
    rw [h₁, h₂]
    ring
  · have h₁ := sign_erase_of_lt K (Insert.insert j s) j i hjs hli
    have h₂ := sign_erase_of_le K (Insert.insert j s) i j hli.le
    rw [hes] at h₁
    rw [he] at h₂
    rw [h₁, h₂]
    ring

variable (V : Type w) [AddCommGroup V] [Module K V]

/-- Cech cochains already embedded in one common coefficient module. -/
abbrev CommonCochains (a : Nat) := Cochains (fun _ : NonemptySet ι => V) a

/-- Alternating restriction in the common module is the ordered alternating sum. -/
def commonDelta (a : Nat) : CommonCochains (ι := ι) V a →ₗ[K]
    CommonCochains (ι := ι) V (a + 1) :=
  delta K (fun _ : NonemptySet ι => V) (fun _ => LinearMap.id) a

/-- Signed insertion of a fixed chart in cochains with a common target. -/
def starPrimitive (j : ι) (a : Nat) : CommonCochains (ι := ι) V (a + 1) →ₗ[K]
    CommonCochains (ι := ι) V a where
  toFun x I := if hj : j ∈ I.val.val then 0
    else sign K (Insert.insert j I.val.val) j • x (I.insert j hj)
  map_add' x y := by
    funext I
    by_cases hj : j ∈ I.val.val <;> simp [hj, smul_add]
  map_smul' c x := by
    funext I
    by_cases hj : j ∈ I.val.val
    · simp [hj]
    · simp only [Pi.smul_apply, hj, reduceDIte]
      exact smul_comm _ _ _

@[simp]
theorem starPrimitive_of_mem (j : ι) (a : Nat) (x : CommonCochains (ι := ι) V (a + 1))
    (I : Index ι a) (hj : j ∈ I.val.val) : starPrimitive K V j a x I = 0 := by
  simp [starPrimitive, hj]

@[simp]
theorem starPrimitive_of_notMem (j : ι) (a : Nat) (x : CommonCochains (ι := ι) V (a + 1))
    (I : Index ι a) (hj : j ∉ I.val.val) :
    starPrimitive K V j a x I = sign K (Insert.insert j I.val.val) j • x (I.insert j hj) := by
  simp [starPrimitive, hj]


/-- On an intersection already containing the chosen chart, signed insertion is a right inverse. -/
theorem commonDelta_starPrimitive_of_mem (j : ι) (a : Nat)
    (x : CommonCochains (ι := ι) V (a + 1)) (I : Index ι (a + 1))
    (hj : j ∈ I.val.val) :
    commonDelta K V a (starPrimitive K V j a x) I = x I := by
  let jI : I.val.val := ⟨j, hj⟩
  change (∑ i : I.val.val,
    sign K I.val.val i.val • starPrimitive K V j a x (I.face i)) = x I
  rw [Finset.sum_eq_single jI]
  · rw [starPrimitive_of_notMem K V j a x (I.face jI) (Finset.notMem_erase _ _)]
    have hidx : (I.face jI).insert j (Finset.notMem_erase _ _) = I :=
      Index.insert_face_self I jI
    rw [hidx]
    change sign K I.val.val j •
      (sign K (Insert.insert j (I.val.val.erase j)) j • x I) = x I
    rw [Finset.insert_erase hj, smul_smul, sign_mul_self, one_smul]
  · intro i _ hij
    have hji : j ≠ i.val := fun he => hij (Subtype.ext he.symm)
    have hm : j ∈ (I.face i).val.val := Finset.mem_erase.mpr ⟨hji, hj⟩
    rw [starPrimitive_of_mem K V j a x (I.face i) hm, smul_zero]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Off the chosen chart, the cocycle equation supplies the missing insertion term. -/
theorem commonDelta_starPrimitive_of_notMem (j : ι) (a : Nat)
    (x : CommonCochains (ι := ι) V (a + 1))
    (hx : commonDelta K V (a + 1) x = 0)
    (I : Index ι (a + 1)) (hj : j ∉ I.val.val) :
    commonDelta K V a (starPrimitive K V j a x) I = x I := by
  let J := I.insert j hj
  let jJ : J.val.val := ⟨j, Finset.mem_insert_self _ _⟩
  have hJ := congrFun hx J
  change (∑ i : J.val.val, sign K J.val.val i.val • x (J.face i)) = 0 at hJ
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ jJ)] at hJ
  have hsum :
      (∑ i : I.val.val, sign K J.val.val i.val •
        x ((I.face i).insert j (fun h => hj (Finset.mem_of_mem_erase h)))) =
      ∑ i ∈ (Finset.univ : Finset J.val.val).erase jJ,
        sign K J.val.val i.val • x (J.face i) := by
    apply Finset.sum_bij
      (fun i _ => (⟨i.val, Finset.mem_insert_of_mem i.property⟩ : J.val.val))
    · intro i _
      exact Finset.mem_erase.mpr
        ⟨by
          intro he
          have he' : i.val = j := congrArg (fun z : J.val.val => z.val) he
          exact hj (he' ▸ i.property), Finset.mem_univ _⟩
    · intro i₁ _ i₂ _ he
      exact Subtype.ext (congrArg (fun z : J.val.val => z.val) he)
    · intro i hi
      have hne : i.val ≠ j := by
        intro he
        exact (Finset.mem_erase.mp hi).1 (Subtype.ext he)
      have hm : i.val ∈ I.val.val := (Finset.mem_insert.mp i.property).resolve_left hne
      exact ⟨⟨i.val, hm⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      rw [Index.face_insert_ne]
  rw [← hsum] at hJ
  change (∑ i : I.val.val, sign K J.val.val i.val •
    x ((I.face i).insert j (fun h => hj (Finset.mem_of_mem_erase h)))) +
      sign K J.val.val j • x ((I.insert j hj).face ⟨j, Finset.mem_insert_self _ _⟩) = 0 at hJ
  rw [Index.face_insert_self] at hJ
  have hs := congrArg (fun z : V => sign K J.val.val j • z) hJ
  simp only [smul_add, Finset.smul_sum, smul_smul, sign_mul_self, one_smul,
    smul_zero] at hs
  change (∑ i : I.val.val,
    sign K I.val.val i.val • starPrimitive K V j a x (I.face i)) = x I
  calc
    _ = -(∑ i : I.val.val, (sign K J.val.val j * sign K J.val.val i.val) •
          x ((I.face i).insert j (fun h => hj (Finset.mem_of_mem_erase h)))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [starPrimitive_of_notMem K V j a x (I.face i)
        (fun h => hj (Finset.mem_of_mem_erase h)), smul_smul]
      have he := eq_neg_of_add_eq_zero_left
        (sign_insert_erase_cancel K I.val.val j i.val hj i.property)
      simpa only [Index.face_val, J, Index.insert_val, neg_smul] using
        congrArg (fun c : K => c •
          x ((I.face i).insert j (fun h => hj (Finset.mem_of_mem_erase h)))) he
    _ = x I := (eq_neg_of_add_eq_zero_right hs).symm

/-- Positive-degree cocycles in the common module have the explicit insertion primitive. -/
theorem commonDelta_starPrimitive_of_cocycle (j : ι) (a : Nat)
    (x : CommonCochains (ι := ι) V (a + 1))
    (hx : commonDelta K V (a + 1) x = 0) :
    commonDelta K V a (starPrimitive K V j a x) = x := by
  funext I
  by_cases hj : j ∈ I.val.val
  · exact commonDelta_starPrimitive_of_mem K V j a x I hj
  · exact commonDelta_starPrimitive_of_notMem K V j a x hx I hj

/-- A literal extension criterion on the chosen chart keeps the primitive in the given modules. -/
theorem starPrimitive_mem (P : NonemptySet ι → Submodule K V) (j : ι) (a : Nat)
    (hP : ∀ (I : Index ι a) (hj : j ∉ I.val.val), P (I.insert j hj).val ≤ P I.val)
    (x : CommonCochains (ι := ι) V (a + 1))
    (hx : ∀ I, x I ∈ P I.val) :
    ∀ I, starPrimitive K V j a x I ∈ P I.val := by
  intro I
  by_cases hj : j ∈ I.val.val
  · rw [starPrimitive_of_mem K V j a x I hj]
    exact (P I.val).zero_mem
  · rw [starPrimitive_of_notMem K V j a x I hj]
    exact (P I.val).smul_mem _ (hP I hj (hx (I.insert j hj)))


section EmbeddedCoefficients

variable (M : NonemptySet ι → Type*)
  [∀ I, AddCommGroup (M I)] [∀ I, Module K (M I)]
  (res : ∀ {I J : NonemptySet ι}, I.val ⊆ J.val → M I →ₗ[K] M J)
  (E : ∀ I, M I →ₗ[K] V)

/-- Literal extension through compatible injective embeddings supplies an actual Cech primitive. -/
theorem exists_primitive_of_insert_extendable
    (hE : ∀ {I J : NonemptySet ι} (hIJ : I.val ⊆ J.val) (x : M I),
      E J (res hIJ x) = E I x)
    (hEinj : ∀ I, Function.Injective (E I))
    (j : ι) (a : Nat) (x : Cochains M (a + 1))
    (hx : delta K M res (a + 1) x = 0)
    (hExtend : ∀ (I : Index ι a) (hj : j ∉ I.val.val),
      E (I.insert j hj).val (x (I.insert j hj)) ∈ LinearMap.range (E I.val)) :
    ∃ y : Cochains M a, delta K M res a y = x := by
  let xb : CommonCochains (ι := ι) V (a + 1) :=
    map K M (fun _ : NonemptySet ι => V) E (a + 1) x
  have hxb : commonDelta K V (a + 1) xb = 0 := by
    have h := LinearMap.congr_fun (delta_map K M res
      (fun _ : NonemptySet ι => V) (fun _ => LinearMap.id) E
      (fun hIJ z => (hE hIJ z).symm) (a + 1)) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hx, map_zero] at h
    exact h
  have hmem : ∀ I : Index ι a,
      starPrimitive K V j a xb I ∈ LinearMap.range (E I.val) := by
    intro I
    by_cases hj : j ∈ I.val.val
    · rw [starPrimitive_of_mem K V j a xb I hj]
      exact (LinearMap.range (E I.val)).zero_mem
    · rw [starPrimitive_of_notMem K V j a xb I hj]
      exact (LinearMap.range (E I.val)).smul_mem _ (hExtend I hj)
  choose y hy using hmem
  refine ⟨y, ?_⟩
  have hmap : map K M (fun _ : NonemptySet ι => V) E a y = starPrimitive K V j a xb := by
    funext I
    exact hy I
  have h := LinearMap.congr_fun (delta_map K M res
    (fun _ : NonemptySet ι => V) (fun _ => LinearMap.id) E
    (fun hIJ z => (hE hIJ z).symm) a) y
  rw [LinearMap.comp_apply, hmap] at h
  change commonDelta K V a (starPrimitive K V j a xb) =
    map K M (fun _ : NonemptySet ι => V) E (a + 1) (delta K M res a y) at h
  rw [commonDelta_starPrimitive_of_cocycle K V j a xb hxb] at h
  funext I
  apply hEinj I.val
  exact (congrFun h I).symm

end EmbeddedCoefficients

end Projective.FiniteOrderedCech
