import PoleReduction.DifferentialForms.CommonResidue.LogFormTransport

/-! # Maps of logarithmic forms with fixed boundary equations

A boundary-preserving algebra map acts on logarithmic forms, and an algebra
equivalence gives an equivalence. Mixed wedges generate the form module over
the base ring when their scalar coefficients are included.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Projective.CommonResidue

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {I : Type*} (y : I → A)

theorem logDifferentialGenerator_span :
    Submodule.span A (Set.range (logDifferentialGenerator R A y)) = ⊤ := by
  let S := Submodule.span A (Set.range (logDifferentialGenerator R A y))
  have h : S.mkQ = 0 := by
    apply LogCotangent.linearMap_ext_d
    · intro a
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
    · intro i
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨Sum.inr i, rfl⟩)
  apply top_unique
  intro w _
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun h w)

/-- Weighted mixed wedges suffice for additive induction, in every degree. -/
theorem logForms_induction (q : ℕ) {p : LogForms R A y q → Prop}
    (hz : p 0) (ha : ∀ w z, p w → p z → p (w + z))
    (hv : ∀ a v, p (weightedLogWedge R A y q a v)) (w : LogForms R A y q) : p w := by
  have hs := exteriorPower.ιMulti_span_of_span A q (LogCotangent R A y)
    (logDifferentialGenerator_span R A y)
  have hw : w ∈ Submodule.span A (exteriorPower.ιMulti A q ''
      {v | Set.range v ⊆ Set.range (logDifferentialGenerator R A y)}) := by
    rw [hs]
    trivial
  have hp : ∀ a : A, p (a • w) := by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv', rfl⟩ := hx
      have hh : ∀ i, ∃ z, logDifferentialGenerator R A y z = v i :=
        fun i => hv' ⟨i, rfl⟩
      choose z hz' using hh
      intro a
      simpa only [weightedLogWedge, Function.comp_def, hz'] using hv a z
    | zero => intro a; simpa using hz
    | add x z _ _ hx hz' => intro a; simpa only [smul_add] using ha _ _ (hx a) (hz' a)
    | smul b x _ hx => intro a; simpa only [smul_smul] using hx (a * b)
  simpa using hp 1

namespace LogFormMaps

variable (B : Type*) [CommRing B] [Algebra R B] (z : I → B)
  (h : A →ₐ[R] B) (hy : ∀ i, h (y i) = z i)

/-- Pullback with both source and target boundary equations specified. -/
def map (q : ℕ) : LogForms R A y q →ₗ[R] LogForms R B z q :=
  ((logFormsBoundaryEquiv R B (fun i => h (y i)) (funext hy) q).restrictScalars R).toLinearMap.comp
    (logFormMapOfHom R A B y h q)

@[simp] theorem map_weightedLogWedge (q : ℕ) (a : A) (v : Fin q → Sum A I) :
    map R A y B z h hy q (weightedLogWedge R A y q a v) =
      weightedLogWedge R B z q (h a) (fun i => (v i).map h id) := by
  have he : (fun i => h (y i)) = z := funext hy
  subst z
  change exteriorPower.map q (LinearMap.id : LogCotangent R B (fun i => h (y i)) →ₗ[B] _)
    (logFormMapOfHom R A B y h q (weightedLogWedge R A y q a v)) = _
  rw [exteriorPower.map_id]
  exact logFormMapOfHom_weightedLogWedge R A B y h q a v

theorem map_smul (q : ℕ) (a : A) (w : LogForms R A y q) :
    map R A y B z h hy q (a • w) = h a • map R A y B z h hy q w := by
  change logFormsBoundaryEquiv R B _ (funext hy) q
    (logFormMapOfHom R A B y h q (a • w)) = _
  rw [logFormMapOfHom_smul]
  exact (logFormsBoundaryEquiv R B _ (funext hy) q).map_smul (h a) _

variable (C : Type*) [CommRing C] [Algebra R C] (u : I → C)
  (g : B →ₐ[R] C) (hz : ∀ i, g (z i) = u i)

theorem map_comp (q : ℕ) (w : LogForms R A y q) :
    map R B z C u g hz q (map R A y B z h hy q w) =
      map R A y C u (g.comp h) (fun i => by rw [AlgHom.comp_apply, hy, hz]) q w := by
  induction w using logForms_induction R A y q with
  | hz => simp
  | ha w v hw hv => simp only [map_add, hw, hv]
  | hv a v =>
    simp only [map_weightedLogWedge, AlgHom.comp_apply, Sum.map_map, Function.comp_def,
      id_eq]
    rfl

/-- An algebra equivalence preserving the boundary transports logarithmic forms. -/
def equiv (e : A ≃ₐ[R] B) (he : ∀ i, e (y i) = z i) (q : ℕ) :
    LogForms R A y q ≃ₗ[R] LogForms R B z q :=
  LinearEquiv.ofLinearMap (map R A y B z e.toAlgHom he q)
    (map R B z A y e.symm.toAlgHom (fun i => e.symm_apply_eq.mpr (he i).symm) q)
    (by
      apply LinearMap.ext
      intro w
      change map R A y B z e.toAlgHom he q
        (map R B z A y e.symm.toAlgHom (fun i => e.symm_apply_eq.mpr (he i).symm) q w) = w
      induction w using logForms_induction R B z q with
      | hz => simp
      | ha w v hw hv => simp only [map_add, hw, hv]
      | hv a v =>
        rw [map_weightedLogWedge R B z A y e.symm.toAlgHom
          (fun i => e.symm_apply_eq.mpr (he i).symm) q a v,
          map_weightedLogWedge]
        simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
        congr 1
        funext i
        cases v i <;> simp)
    (by
      apply LinearMap.ext
      intro w
      change map R B z A y e.symm.toAlgHom (fun i => e.symm_apply_eq.mpr (he i).symm) q
        (map R A y B z e.toAlgHom he q w) = w
      induction w using logForms_induction R A y q with
      | hz => simp
      | ha w v hw hv => simp only [map_add, hw, hv]
      | hv a v =>
        rw [map_weightedLogWedge R A y B z e.toAlgHom he q a v,
          map_weightedLogWedge]
        simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
        congr 1
        funext i
        cases v i <;> simp)

end LogFormMaps
end Projective.CommonResidue
