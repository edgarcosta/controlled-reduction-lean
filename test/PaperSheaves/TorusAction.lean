import PoleReduction.Toric.ToricTorusAction

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open scoped BigOperators TensorProduct

namespace Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

example : F.toricTorus = Spec (CommRingCat.of (AddMonoidAlgebra R (s → ℤ))) := rfl

example (c : F.Cone) :
    F.torusChart c = Spec.map (CommRingCat.ofHom (F.chartToLaurent c).toRingHom) := rfl

example (c : F.Cone) (p : MvPolynomial s R) :
    F.torusLocalizationEquiv c (algebraMap (MvPolynomial s R)
      (Localization.Away (boundaryEquation (R := R) (s := s))) p) = F.chartToLaurent c p :=
  F.torusLocalizationMap_algebraMap c p

example : IsOpenImmersion F.torusImmersion := inferInstance

example (c : F.Cone) :
    F.torusImmersion = F.torusChart c ≫ F.schemeGlueData.ι c :=
  F.torusImmersion_eq_chart c

example (c : F.Cone) :
    F.schemeGlueData.ι c ⁻¹ᵁ F.torusImmersion.opensRange =
      PrimeSpectrum.basicOpen (∏ i : s, (X i : MvPolynomial s R)) :=
  F.torusImmersion_chart_preimage c

example : F.torusImmersion ≫ F.schemeBase = F.torusBase := F.torusImmersion_comp_base

example (c : F.Cone) :
    F.toricBoundary.comap (F.schemeGlueData.ι c) =
      Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
        (Ideal.span {∏ i : s, (X i : MvPolynomial s R)}) :=
  F.toricBoundary_on_chart c

example : (F.toricBoundary.support : Set F.schemeGlueData.glued) =
    (Set.range F.torusImmersion)ᶜ := F.toricBoundary_support

example (c : F.Cone) (i : s) :
    F.torusChartCoaction c (X i) =
      AddMonoidAlgebra.single (F.dualCharacter c i) 1 ⊗ₜ[R] X i :=
  F.torusChartCoaction_X c i

example (c : F.Cone) :
    F.torusChartAction c =
      (pullbackSpecIso R (AddMonoidAlgebra R (s → ℤ)) (MvPolynomial s R)).hom ≫
        Spec.map (CommRingCat.ofHom (F.torusChartCoaction c).toRingHom) := rfl

example (c : F.Cone) :
    pullback.map F.torusBase
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial s R))))
      F.torusBase F.schemeBase (𝟙 _) (F.schemeGlueData.ι c) (𝟙 _)
      (by simp) (by simp) ≫ F.torusAction =
      F.torusChartAction c ≫ F.schemeGlueData.ι c := F.torusAction_on_chart c

example (w : s → ℤ) :
    F.torusMultiplicationCoaction (AddMonoidAlgebra.single w 1) =
      AddMonoidAlgebra.single w 1 ⊗ₜ[R] AddMonoidAlgebra.single w 1 :=
  F.torusMultiplicationCoaction_single w

example : F.torusMultiplication =
    (pullbackSpecIso R (AddMonoidAlgebra R (s → ℤ)) (AddMonoidAlgebra R (s → ℤ))).hom ≫
      Spec.map (CommRingCat.ofHom F.torusMultiplicationCoaction.toRingHom) :=
  F.torusMultiplication_eq_spec

example : F.torusAction ≫ F.schemeBase =
    pullback.snd F.torusBase F.schemeBase ≫ F.schemeBase := F.torusAction_comp_base

example {Y : Scheme} (x : Y ⟶ F.schemeGlueData.glued) :
    pullback.lift (x ≫ F.schemeBase ≫ F.torusUnit) x (by simp) ≫ F.torusAction = x :=
  F.torusAction_one x

example {Y : Scheme} (t u : Y ⟶ F.toricTorus) (x : Y ⟶ F.schemeGlueData.glued)
    (ht : t ≫ F.torusBase = x ≫ F.schemeBase)
    (hu : u ≫ F.torusBase = x ≫ F.schemeBase) :
    F.torusActOn (F.torusMulOn t u (ht.trans hu.symm)) x
      (by rw [F.torusMulOn_comp_base]; exact hu) =
      F.torusActOn t (F.torusActOn u x hu)
        (by rw [F.torusActOn_comp_base]; exact ht) := F.torusAction_mul t u x ht hu

example (c : F.Cone) :
    pullback.lift (𝟙 F.toricTorus) (F.torusBase ≫ F.originSection c)
      (by simp) ≫ F.torusAction = F.torusBase ≫ F.originSection c :=
  F.originSection_fixed c

example {Y : Scheme} (t : Y ⟶ F.toricTorus) :
    F.torusMulOn t (t ≫ F.torusInverse) (by simp) = t ≫ F.torusBase ≫ F.torusUnit :=
  F.torusMultiplication_inv_right t

example {Y : Scheme} (t u : Y ⟶ F.toricTorus)
    (h : t ≫ F.torusBase = u ≫ F.torusBase) :
    F.torusActOn t (u ≫ F.torusImmersion) (by simpa using h) =
      F.torusMulOn t u h ≫ F.torusImmersion := F.torusAction_on_torus t u h

end Projective.ToricChart.SmoothFan

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut names : Array Name := #[]
  for (name, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == `PoleReduction.Toric.ToricTorusAction then
        names := names.push name
  for name in names.qsort Name.lt do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
  logInfo m!"Checked {names.size} torus declarations; all use only standard axioms."
