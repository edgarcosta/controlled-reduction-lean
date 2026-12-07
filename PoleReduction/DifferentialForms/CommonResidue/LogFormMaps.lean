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
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      induction w using logForms_induction R B z q with
      | hz => simp
      | ha w v hw hv => simp only [map_add, hw, hv]
      | hv a v =>
        simp only [map_weightedLogWedge, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
        congr 1
        funext i
        cases v i <;> simp)
    (by
      apply LinearMap.ext
      intro w
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      induction w using logForms_induction R A y q with
      | hz => simp
      | ha w v hw hv => simp only [map_add, hw, hv]
      | hv a v =>
        simp only [map_weightedLogWedge, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
        congr 1
        funext i
        cases v i <;> simp)

end LogFormMaps
end Projective.CommonResidue
