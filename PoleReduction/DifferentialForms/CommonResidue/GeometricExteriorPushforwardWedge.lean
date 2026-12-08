import PoleReduction.DifferentialForms.SheafFormsPullback.BaseChange

/-! Exterior pushforward preserves the shared exterior product, including arbitrary sections. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

set_option backward.isDefEq.respectTransparency false

namespace Projective.CommonResidue.GeometricSNC

theorem nativeSheafDegreeCast_apply {X : Scheme} (F : Nat → X.Modules)
    {p q : Nat} (h : p = q) (U : X.Opensᵒᵖ) (a : (F p).val.obj U) :
    (eqToHom (congrArg F h)).val.app U a =
      Eq.mp (congrArg (fun k => ((F k).val.obj U : Type)) h) a := by
  subst q
  rfl

private theorem nativeExteriorPushforward_wedge {X Y : Scheme} (g : Y ⟶ X)
    {M : X.Modules} {N : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward g).obj N) (p q : Nat) :
    sheafExteriorWedge M p q ≫ sheafExteriorPushforward g a (p + q) =
      sheafTensorPushforward g (sheafExteriorPushforward g a p)
        (sheafExteriorPushforward g a q) ≫
          (Scheme.Modules.pushforward g).map (sheafExteriorWedge N p q) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  let f := (adj.homEquiv M N).symm a
  let F := fun k => sheafExteriorPullbackHom g M k ≫ sheafExteriorMap f k
  have hF (k : Nat) : adj.homEquiv _ _ (F k) = sheafExteriorPushforward g a k := by
    simpa only [F, f, adj, Equiv.apply_symm_apply] using
      homEquiv_sheafExteriorPullbackHom_comp g f k
  have hPB := sheafExteriorPullbackIso_wedge g M p q
  change (Scheme.Modules.pullback g).map (sheafExteriorWedge M p q) ≫
      sheafExteriorPullbackHom g M (p + q) =
    sheafTensorPullbackHom g (sheafExterior M p) (sheafExterior M q) ≫
      sheafTensorMap (sheafExteriorPullbackHom g M p) (sheafExteriorPullbackHom g M q) ≫
        sheafExteriorWedge ((Scheme.Modules.pullback g).obj M) p q at hPB
  have hw : (Scheme.Modules.pullback g).map (sheafExteriorWedge M p q) ≫ F (p + q) =
      sheafTensorPullbackHom g (sheafExterior M p) (sheafExterior M q) ≫
        sheafTensorMap (F p) (F q) ≫ sheafExteriorWedge N p q := by
    dsimp only [F]
    rw [← Category.assoc, hPB]
    simp only [Category.assoc]
    rw [← sheafExteriorWedge_naturality f p q]
    simp only [sheafTensorMap_comp, Category.assoc]
  have hh := congrArg (adj.homEquiv _ _) hw
  have hl := adj.homEquiv_naturality_left (sheafExteriorWedge M p q) (F (p + q))
  have ha := congrArg (adj.homEquiv _ _)
    (Category.assoc (sheafTensorPullbackHom g (sheafExterior M p) (sheafExterior M q))
      (sheafTensorMap (F p) (F q)) (sheafExteriorWedge N p q)).symm
  have hr := adj.homEquiv_naturality_right
    (sheafTensorPullbackHom g (sheafExterior M p) (sheafExterior M q) ≫
      sheafTensorMap (F p) (F q)) (sheafExteriorWedge N p q)
  have ht := congrArg (fun z => z ≫ (Scheme.Modules.pushforward g).map
    (sheafExteriorWedge N p q)) (homEquiv_sheafTensorPullbackHom_comp g (F p) (F q))
  have he := hl.symm.trans (hh.trans (ha.trans (hr.trans ht)))
  rw [hF, hF, hF] at he
  exact he

theorem nativeExteriorPushforward_wedge_section {X Y : Scheme} (g : Y ⟶ X)
    {M : X.Modules} {N : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward g).obj N) (p q : Nat) (U : X.Opensᵒᵖ)
    (x : (sheafExterior M p).val.obj U) (y : (sheafExterior M q).val.obj U) :
    (sheafExteriorPushforward g a (p + q)).val.app U
      ((sheafExteriorWedge M p q).val.app U
        (sheafTensorSection (sheafExterior M p) (sheafExterior M q) U x y)) =
      (sheafExteriorWedge N p q).val.app (op (g ⁻¹ᵁ U.unop))
        (sheafTensorSection (sheafExterior N p) (sheafExterior N q) (op (g ⁻¹ᵁ U.unop))
          ((sheafExteriorPushforward g a p).val.app U x)
          ((sheafExteriorPushforward g a q).val.app U y)) := by
  have h := congrArg (fun m => m.val.app U
    (sheafTensorSection (sheafExterior M p) (sheafExterior M q) U x y))
      (nativeExteriorPushforward_wedge g a p q)
  change (sheafExteriorPushforward g a (p + q)).val.app U
      ((sheafExteriorWedge M p q).val.app U
        (sheafTensorSection (sheafExterior M p) (sheafExterior M q) U x y)) =
    (sheafExteriorWedge N p q).val.app (op (g ⁻¹ᵁ U.unop))
      ((sheafTensorPushforward g (sheafExteriorPushforward g a p)
        (sheafExteriorPushforward g a q)).val.app U
          (sheafTensorSection (sheafExterior M p) (sheafExterior M q) U x y)) at h
  exact h.trans (congrArg ((sheafExteriorWedge N p q).val.app (op (g ⁻¹ᵁ U.unop)))
    (sheafTensorPushforward_section g (sheafExteriorPushforward g a p)
      (sheafExteriorPushforward g a q) U x y))

end Projective.CommonResidue.GeometricSNC
