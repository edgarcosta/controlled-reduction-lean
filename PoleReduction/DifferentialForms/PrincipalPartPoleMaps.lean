import PoleReduction.DifferentialForms.LocalizedPrincipalParts

/-! # Increasing the pole bound of actual principal parts

The maps in this file preserve the original localized form. Raising a pole
bound from `m` to `n` multiplies a regular numerator by `f ^ (n - m)`.
Consequently these maps go in the opposite direction to adic truncation.
All actual principal-part inclusions are injective without a hypothesis on
restriction of regular forms. Injectivity of restriction is used only to
identify these inclusions with the corresponding numerator-jet maps.
-/

noncomputable section

namespace Projective.DifferentialForms

universe u v
variable (R : Type u) (P A : Type v) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
variable (f : P) [IsLocalization.Away f A]
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

/-- A larger denominator represents the same localized form after multiplying
the numerator by the corresponding equation power. -/
theorem localizedPoleFormMap_raise_pow (q m k : ℕ) (w : Forms R P q) :
    localizedPoleFormMap R P A f q (m + k) (f ^ k • w) =
      localizedPoleFormMap R P A f q m w := by
  induction k with
  | zero => simp only [Nat.add_zero, pow_zero, one_smul]
  | succ k ih =>
    rw [Nat.add_succ, pow_succ', mul_smul, localizedPoleFormMap_raise, ih]

/-- Numerator rescaling for arbitrary comparable pole bounds. -/
theorem localizedPoleFormMap_raise_le (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (w : Forms R P q) :
    localizedPoleFormMap R P A f q n (f ^ (n - m) • w) =
      localizedPoleFormMap R P A f q m w := by
  simpa only [Nat.add_sub_of_le h] using
    localizedPoleFormMap_raise_pow R P A f q m (n - m) w

/-- The original fraction has the same principal part at any larger pole bound. -/
theorem polePrincipalPartMap_raise_le (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (w : Forms R P q) :
    polePrincipalPartMap R P A f q n (f ^ (n - m) • w) =
      polePrincipalPartMap R P A f q m w := by
  simp only [polePrincipalPartMap_apply, localizedPoleFormMap_raise_le R P A f q h]

/-- The actual inclusion of bounded principal parts, retaining the ambient class. -/
def polePrincipalPartsInclusion (q : ℕ) {m n : ℕ} (h : m ≤ n) :
    polePrincipalParts R P A f q m →ₗ[P] polePrincipalParts R P A f q n where
  toFun x := ⟨x.1, polePrincipalParts_mono R P A f q h x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem polePrincipalPartsInclusion_coe (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (x : polePrincipalParts R P A f q m) :
    (polePrincipalPartsInclusion R P A f q h x : LocalizedPrincipalParts R P A q) =
      (x : LocalizedPrincipalParts R P A q) := rfl

/-- Actual stage inclusions are injective even before choosing numerator coordinates. -/
theorem polePrincipalPartsInclusion_injective (q : ℕ) {m n : ℕ} (h : m ≤ n) :
    Function.Injective (polePrincipalPartsInclusion R P A f q h) := by
  intro x y hxy
  exact Subtype.ext (congrArg
    (fun z : polePrincipalParts R P A f q n => (z : LocalizedPrincipalParts R P A q)) hxy)

@[simp]
theorem polePrincipalPartsInclusion_refl (q m : ℕ) :
    polePrincipalPartsInclusion R P A f q (le_refl m) = LinearMap.id := by
  ext x
  rfl

/-- Raising the bound twice is the same actual inclusion as raising it once. -/
theorem polePrincipalPartsInclusion_comp (q : ℕ) {m n l : ℕ}
    (hmn : m ≤ n) (hnl : n ≤ l) :
    (polePrincipalPartsInclusion R P A f q hnl).comp
        (polePrincipalPartsInclusion R P A f q hmn) =
      polePrincipalPartsInclusion R P A f q (hmn.trans hnl) := by
  ext x
  rfl

/-- Numerator-jet map for increasing a pole bound. It multiplies by the missing
denominator power and is not the adic truncation map. -/
def poleNumeratorJetPoleMap (q : ℕ) {m n : ℕ} (h : m ≤ n) :
    PoleNumeratorJet R P f q m →ₗ[P] PoleNumeratorJet R P f q n :=
  (poleNumeratorMultiples R P f q m).liftQ
    ((poleNumeratorMultiples R P f q n).mkQ.comp
      ((f ^ (n - m)) • (LinearMap.id : Forms R P q →ₗ[P] Forms R P q))) (by
        rintro w ⟨v, rfl⟩
        change (poleNumeratorMultiples R P f q n).mkQ
          (f ^ (n - m) • (f ^ m • v)) = 0
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        refine ⟨v, ?_⟩
        change f ^ n • v = f ^ (n - m) • (f ^ m • v)
        rw [smul_smul, ← pow_add, Nat.sub_add_cancel h])

@[simp]
theorem poleNumeratorJetPoleMap_mk (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (w : Forms R P q) :
    poleNumeratorJetPoleMap R P f q h ((poleNumeratorMultiples R P f q m).mkQ w) =
      (poleNumeratorMultiples R P f q n).mkQ (f ^ (n - m) • w) := rfl

/-- One step of the pole filtration multiplies the numerator by the equation. -/
theorem poleNumeratorJetPoleMap_succ_mk (q m : ℕ) (w : Forms R P q) :
    poleNumeratorJetPoleMap R P f q (Nat.le_succ m)
        ((poleNumeratorMultiples R P f q m).mkQ w) =
      (poleNumeratorMultiples R P f q (m + 1)).mkQ (f • w) := by
  simp only [poleNumeratorJetPoleMap_mk, Nat.succ_eq_add_one,
    Nat.add_sub_cancel_left, pow_one]

@[simp]
theorem poleNumeratorJetPoleMap_refl (q m : ℕ) :
    poleNumeratorJetPoleMap R P f q (le_refl m) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ := (poleNumeratorMultiples R P f q m).mkQ_surjective x
  simp only [poleNumeratorJetPoleMap_mk, Nat.sub_self, pow_zero, one_smul,
    LinearMap.id_coe, id_eq]

/-- Numerator rescaling is compatible with composition of pole inclusions. -/
theorem poleNumeratorJetPoleMap_comp (q : ℕ) {m n l : ℕ}
    (hmn : m ≤ n) (hnl : n ≤ l) :
    (poleNumeratorJetPoleMap R P f q hnl).comp
        (poleNumeratorJetPoleMap R P f q hmn) =
      poleNumeratorJetPoleMap R P f q (hmn.trans hnl) := by
  apply LinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ := (poleNumeratorMultiples R P f q m).mkQ_surjective x
  simp only [LinearMap.comp_apply, poleNumeratorJetPoleMap_mk, smul_smul, ← pow_add]
  have hsum : l - n + (n - m) = l - m := by omega
  rw [hsum]

/-- The established numerator/principal-part equivalence takes multiplication
by the missing denominator power to the actual pole-stage inclusion. -/
theorem poleNumeratorJetEquivPrincipalParts_poleMap (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (hinj : Function.Injective (formMapAlgebraLinear R P A q))
    (x : PoleNumeratorJet R P f q m) :
    poleNumeratorJetEquivPrincipalParts R P A f q n hinj
        (poleNumeratorJetPoleMap R P f q h x) =
      polePrincipalPartsInclusion R P A f q h
        (poleNumeratorJetEquivPrincipalParts R P A f q m hinj x) := by
  obtain ⟨w, rfl⟩ := (poleNumeratorMultiples R P f q m).mkQ_surjective x
  apply Subtype.ext
  simp only [poleNumeratorJetPoleMap_mk, poleNumeratorJetEquivPrincipalParts_mk,
    polePrincipalPartsInclusion_coe, polePrincipalPartMap_raise_le R P A f q h]

/-- Under injective regular restriction the numerator rescaling maps are injective. -/
theorem poleNumeratorJetPoleMap_injective (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (hinj : Function.Injective (formMapAlgebraLinear R P A q)) :
    Function.Injective (poleNumeratorJetPoleMap R P f q h) := by
  intro x y hxy
  apply (poleNumeratorJetEquivPrincipalParts R P A f q m hinj).injective
  apply polePrincipalPartsInclusion_injective R P A f q h
  rw [← poleNumeratorJetEquivPrincipalParts_poleMap,
    ← poleNumeratorJetEquivPrincipalParts_poleMap, hxy]

/-- The order-zero numerator quotient is zero in every exterior degree. -/
theorem poleNumeratorJet_zero_eq (q : ℕ) (x : PoleNumeratorJet R P f q 0) : x = 0 := by
  obtain ⟨w, rfl⟩ := (poleNumeratorMultiples R P f q 0).mkQ_surjective x
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨w, ?_⟩
  simp only [LinearMap.id_apply, pow_zero, one_smul]

/-- The order-zero actual stage has only its zero principal part. -/
theorem polePrincipalParts_zero_eq (q : ℕ) (x : polePrincipalParts R P A f q 0) :
    x = 0 := by
  apply Subtype.ext
  simpa only [pow_zero, one_smul, Submodule.coe_zero] using
    polePrincipalParts_annihilated R P A f q 0 x x.2

end Projective.DifferentialForms
