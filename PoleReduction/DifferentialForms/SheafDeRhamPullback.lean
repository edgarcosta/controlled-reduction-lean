import PoleReduction.DifferentialForms.SheafDeRham

/-! Exterior differentiation under coefficient extension retains the coefficient derivative. -/

noncomputable section
open Projective.DifferentialForms KaehlerDifferential
namespace Projective.GeometricCohomology

section Coefficient
variable (R S A B : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]
  [Algebra.IsPushout R S A B]

theorem relativeFormsBaseChange_differential (q : Nat) (b : B) (w : Forms R A q) :
    generalExteriorDerivative S B q
      (relativeFormsBaseChangeEquiv R S A B q (TensorProduct.tmul A b w)) =
    wedgeLeft S B q (D S B b)
      (relativeFormsBaseChangeEquiv R S A B q (TensorProduct.tmul A 1 w)) +
      SMul.smul b (relativeFormsBaseChangeEquiv R S A B (q+1)
        (TensorProduct.tmul A 1 (generalExteriorDerivative R A q w))) := by
  simp only [relativeFormsBaseChangeEquiv_tmul_eq, one_smul]
  rw [generalExteriorDerivative_smul, generalExteriorDerivative_baseChange]
  rfl

theorem relativeFormsBaseChange_differential_unit (q : Nat) (w : Forms R A q) :
    generalExteriorDerivative S B q
      (relativeFormsBaseChangeEquiv R S A B q (TensorProduct.tmul A 1 w)) =
    relativeFormsBaseChangeEquiv R S A B (q+1)
      (TensorProduct.tmul A 1 (generalExteriorDerivative R A q w)) := by
  simp only [relativeFormsBaseChangeEquiv_tmul_eq, one_smul]
  exact (generalExteriorDerivative_baseChange R A S B q w).symm

theorem relativeFormsBaseChange_differential_scalar (q : Nat) (s : S) (w : Forms R A q) :
    generalExteriorDerivative S B q
      (relativeFormsBaseChangeEquiv R S A B q
        (TensorProduct.tmul A (algebraMap S B s) w)) =
    SMul.smul (algebraMap S B s) (relativeFormsBaseChangeEquiv R S A B (q+1)
      (TensorProduct.tmul A 1 (generalExteriorDerivative R A q w))) := by
  simpa only [Derivation.map_algebraMap, map_zero, LinearMap.zero_apply, zero_add] using
    relativeFormsBaseChange_differential R S A B q (algebraMap S B s) w

end Coefficient
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
variable {R : Type} [CommRing R] {X Y Z : Scheme}

private def pullbackComponent (pY : Y ⟶ Spec (CommRingCat.of R))
    (pX : X ⟶ Spec (CommRingCat.of R)) (g : X ⟶ Y) (h : g ≫ pY = pX) (q : Nat) :
    (baseLinear pY).obj (omega pY q) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat R) g.base).obj ((baseLinear pX).obj (omega pX q)) :=
  (baseLinear pY).map (omegaPushforward pY pX g h q) ≫
    (baseLinearPushforwardIso pY pX g h (omega pX q)).hom

set_option backward.isDefEq.respectTransparency true in
private theorem pullbackComponent_generator (pY : Y ⟶ Spec (CommRingCat.of R))
    (pX : X ⟶ Spec (CommRingCat.of R)) (g : X ⟶ Y) (h : g ≫ pY = pX)
    (q : Nat) (U : Y.Opens) (a : Y.ringCatSheaf.obj.obj (op U))
    (t : Fin q → Y.ringCatSheaf.obj.obj (op U)) :
    ((pullbackComponent pY pX g h q).hom.app (op U)).hom
      (show (sheafExterior (cotangentSheaf pY) q).val.obj (op U) from
        a • sheafExteriorSection (cotangentSheaf pY) q (op U)
          (fun k => (cotangentDerivation pY).d (t k))) =
    (show (sheafExterior (cotangentSheaf pX) q).val.obj (op (g ⁻¹ᵁ U)) from
      (show X.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ U)) from g.app U a) •
        sheafExteriorSection (cotangentSheaf pX) q (op (g ⁻¹ᵁ U))
          (fun k => (cotangentDerivation pX).d (g.app U (t k)))) := by
  change (omegaPushforward pY pX g h q).val.app (op U) _ = _
  exact omegaPushforward_generator pY pX g h q (op U) a t

set_option backward.isDefEq.respectTransparency true in
private theorem pullbackComponent_chain (pY : Y ⟶ Spec (CommRingCat.of R))
    (pX : X ⟶ Spec (CommRingCat.of R)) (g : X ⟶ Y) (h : g ≫ pY = pX) (q : Nat) :
    omegaDifferential pY q ≫ pullbackComponent pY pX g h (q+1) =
    pullbackComponent pY pX g h q ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g.base).map (omegaDifferential pX q) := by
  apply omegaRLinear_hom_ext pY q
  intro U a t
  change ((pullbackComponent pY pX g h (q+1)).hom.app (op U)).hom
      (((omegaDifferential pY q).hom.app (op U)).hom _) =
    ((omegaDifferential pX q).hom.app (op (g ⁻¹ᵁ U))).hom
      (((pullbackComponent pY pX g h q).hom.app (op U)).hom _)
  have hy := omegaDifferential_generator pY q U a t
  have h1 := congrArg ((pullbackComponent pY pX g h (q+1)).hom.app (op U)).hom hy
  have hp := pullbackComponent_generator pY pX g h (q+1) U 1 (Fin.cons a t)
  have hg1 : g.app U (1 : Y.ringCatSheaf.obj.obj (op U)) =
      (1 : X.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ U))) := (g.app U).hom.map_one
  simp only [one_smul, hg1] at hp
  have hx := omegaDifferential_generator pX q (g ⁻¹ᵁ U) (g.app U a)
    (fun k => g.app U (t k))
  have hq := pullbackComponent_generator pY pX g h q U a t
  have h2 := congrArg ((omegaDifferential pX q).hom.app (op (g ⁻¹ᵁ U))).hom hq
  have hf : (fun k : Fin (q+1) => (cotangentDerivation pX).d
      (g.app U ((Fin.cons a t : Fin (q+1) → _) k))) =
      (fun k : Fin (q+1) => (cotangentDerivation pX).d
        ((Fin.cons (g.app U a) (fun j => g.app U (t j)) : Fin (q+1) → _) k)) := by
    funext k
    exact Fin.cases rfl (fun _ => rfl) k
  have hv := congrArg
    (sheafExteriorSection (cotangentSheaf pX) (q+1) (op (g ⁻¹ᵁ U))) hf
  exact h1.trans (hp.trans (hv.trans (hx.symm.trans h2.symm)))

/-- Pullback of relative forms induces a map of the actual de Rham complexes. -/
def deRhamPullbackComplex {pY : Y ⟶ Spec (CommRingCat.of R)}
    {pX : X ⟶ Spec (CommRingCat.of R)} (g : X ⟶ Y) (h : g ≫ pY = pX) :
    deRham pY ⟶ (rSheafComplexPushforward R g.base).obj (deRham pX) :=
  CochainComplex.ofHom (fun q => pullbackComponent pY pX g h q) (fun q => by
    change pullbackComponent pY pX g h q ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g.base).map ((deRham pX).d q (q+1)) =
      (deRham pY).d q (q+1) ≫ pullbackComponent pY pX g h (q+1)
    rw [deRham_d, deRham_d]
    exact (pullbackComponent_chain pY pX g h q).symm)

section ScalarDifferential
variable {S : Type} [CommRing S] [Algebra R S]

private def coefficientComponent (pR : X ⟶ Spec (CommRingCat.of R))
    (pS : X ⟶ Spec (CommRingCat.of S))
    (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) (q : Nat) :
    (baseLinear pR).obj (omega pR q) ⟶
      (sheafCompose (Opens.grothendieckTopology (TopCat.of X))
        (ModuleCat.restrictScalars (algebraMap R S))).obj ((baseLinear pS).obj (omega pS q)) :=
  (baseLinear pR).map (omegaRestrictBase pR pS h q) ≫
    (baseLinearRestrictScalarsIso pR pS h (omega pS q)).hom

set_option backward.isDefEq.respectTransparency true in
private theorem coefficientComponent_generator (pR : X ⟶ Spec (CommRingCat.of R))
    (pS : X ⟶ Spec (CommRingCat.of S))
    (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (q : Nat) (U : X.Opens) (a : X.ringCatSheaf.obj.obj (op U))
    (t : Fin q → X.ringCatSheaf.obj.obj (op U)) :
    ((coefficientComponent pR pS h q).hom.app (op U)).hom
      (show (sheafExterior (cotangentSheaf pR) q).val.obj (op U) from
        a • sheafExteriorSection (cotangentSheaf pR) q (op U)
          (fun k => (cotangentDerivation pR).d (t k))) =
    (show (sheafExterior (cotangentSheaf pS) q).val.obj (op U) from
      a • sheafExteriorSection (cotangentSheaf pS) q (op U)
        (fun k => (cotangentDerivation pS).d (t k))) := by
  change (omegaRestrictBase pR pS h q).val.app (op U) _ = _
  exact omegaRestrictBase_generator pR pS h q (op U) a t

set_option backward.isDefEq.respectTransparency true in
private theorem coefficientComponent_chain (pR : X ⟶ Spec (CommRingCat.of R))
    (pS : X ⟶ Spec (CommRingCat.of S))
    (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) (q : Nat) :
    omegaDifferential pR q ≫ coefficientComponent pR pS h (q+1) =
    coefficientComponent pR pS h q ≫
      (sheafCompose (Opens.grothendieckTopology (TopCat.of X))
        (ModuleCat.restrictScalars (algebraMap R S))).map (omegaDifferential pS q) := by
  apply omegaRLinear_hom_ext pR q
  intro U a t
  change ((coefficientComponent pR pS h (q+1)).hom.app (op U)).hom
      (((omegaDifferential pR q).hom.app (op U)).hom _) =
    ((omegaDifferential pS q).hom.app (op U)).hom
      (((coefficientComponent pR pS h q).hom.app (op U)).hom _)
  have hr := omegaDifferential_generator pR q U a t
  have h1 := congrArg ((coefficientComponent pR pS h (q+1)).hom.app (op U)).hom hr
  have hp := coefficientComponent_generator pR pS h (q+1) U 1 (Fin.cons a t)
  simp only [one_smul] at hp
  have hs := omegaDifferential_generator pS q U a t
  have hq := coefficientComponent_generator pR pS h q U a t
  have h2 := congrArg ((omegaDifferential pS q).hom.app (op U)).hom hq
  exact h1.trans (hp.trans (hs.symm.trans h2.symm))

end ScalarDifferential

set_option backward.isDefEq.respectTransparency true in
private theorem flatComponent_factorization (pX : X ⟶ Spec (CommRingCat.of R))
    (S : Type) [CommRing S] [Algebra R S] (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    omegaBaseChangeScalarComponent pX S q =
      pullbackComponent pX (pr ≫ pX) pr rfl q ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) pr.base).map
          (coefficientComponent (pr ≫ pX) ps pullback.condition q) := by
  dsimp only
  simpa only [omegaBaseChangeScalarComponent, pullbackComponent, coefficientComponent,
    Category.assoc] using omegaBaseChangeScalar_factorization pX S q

set_option backward.isDefEq.respectTransparency true in
private theorem flatComponent_chain (pX : X ⟶ Spec (CommRingCat.of R))
    (S : Type) [CommRing S] [Algebra R S] (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    let C := sheafCompose (Opens.grothendieckTopology (TopCat.of (pullback pX f : Scheme)))
      (ModuleCat.restrictScalars (algebraMap R S))
    omegaDifferential pX q ≫ omegaBaseChangeScalarComponent pX S (q+1) =
      omegaBaseChangeScalarComponent pX S q ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) pr.base).map (C.map (omegaDifferential ps q)) := by
  dsimp only
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let pr := pullback.fst pX f
  let ps := pullback.snd pX f
  let P := TopCat.Sheaf.pushforward (ModuleCat R) pr.base
  let C := sheafCompose (Opens.grothendieckTopology (TopCat.of (pullback pX f : Scheme)))
    (ModuleCat.restrictScalars (algebraMap R S))
  have ha : CommSq (omegaDifferential pX q) (pullbackComponent pX (pr ≫ pX) pr rfl q)
      (pullbackComponent pX (pr ≫ pX) pr rfl (q+1)) (P.map (omegaDifferential (pr ≫ pX) q)) :=
    ⟨pullbackComponent_chain pX (pr ≫ pX) pr rfl q⟩
  have hb : CommSq (omegaDifferential (pr ≫ pX) q)
      (coefficientComponent (pr ≫ pX) ps pullback.condition q)
      (coefficientComponent (pr ≫ pX) ps pullback.condition (q+1))
      (C.map (omegaDifferential ps q)) :=
    ⟨coefficientComponent_chain (pr ≫ pX) ps pullback.condition q⟩
  rw [flatComponent_factorization pX S q, flatComponent_factorization pX S (q+1)]
  exact (ha.vert_comp (P.map_commSq hb)).w

/-- Flat coefficient extension induces the canonical map of relative de Rham complexes. -/
def deRhamFlatBaseChangeComplex (pX : X ⟶ Spec (CommRingCat.of R))
    (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S] :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    deRham pX ⟶ (rSheafComplexPushforward R pr.base).obj
      (((sheafCompose (Opens.grothendieckTopology (TopCat.of (pullback pX f : Scheme)))
        (ModuleCat.restrictScalars (algebraMap R S))).mapHomologicalComplex
          (ComplexShape.up Nat)).obj
          (deRham (pullback.snd pX f))) :=
  CochainComplex.ofHom (fun q => omegaBaseChangeScalarComponent pX S q) (fun q => by
    change omegaBaseChangeScalarComponent pX S q ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) _).map
        ((sheafCompose (Opens.grothendieckTopology (TopCat.of (pullback pX
          (Spec.map (CommRingCat.ofHom (algebraMap R S))) : Scheme)))
          (ModuleCat.restrictScalars (algebraMap R S))).map
            ((deRham (pullback.snd pX (Spec.map
              (CommRingCat.ofHom (algebraMap R S))))).d q (q+1))) =
      (deRham pX).d q (q+1) ≫ omegaBaseChangeScalarComponent pX S (q+1)
    rw [deRham_d, deRham_d]
    exact (flatComponent_chain pX S q).symm)

set_option backward.isDefEq.respectTransparency true in
theorem deRhamPullbackComplex_f {pY : Y ⟶ Spec (CommRingCat.of R)}
    {pX : X ⟶ Spec (CommRingCat.of R)} (g : X ⟶ Y) (h : g ≫ pY = pX) (q : Nat) :
    (deRhamPullbackComplex g h).f q =
      (baseLinear pY).map
        ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
          (omegaPullback pY pX g h q)) ≫
        (baseLinearPushforwardIso pY pX g h (omega pX q)).hom := by
  have he : (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (omegaPullback pY pX g h q) = omegaPushforward pY pX g h q :=
    omegaPullback_adjoint pY pX g h q
  rw [he]
  rfl

set_option backward.isDefEq.respectTransparency true in
theorem deRhamFlatBaseChangeComplex_f (pX : X ⟶ Spec (CommRingCat.of R))
    (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S] (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    (deRhamFlatBaseChangeComplex pX S).f q =
      (baseLinear pX).map
        ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
          (omegaFlatBaseChange pX S q).hom) ≫
        (baseLinearPushforwardIso pX (pr ≫ pX) pr rfl (omega ps q)).hom ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) pr.base).map
          (baseLinearRestrictScalarsIso (pr ≫ pX) ps pullback.condition (omega ps q)).hom := rfl

set_option backward.isDefEq.respectTransparency true in
theorem deRhamFlatBaseChangeComplex_comm (pX : X ⟶ Spec (CommRingCat.of R))
    (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S] (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    let C := sheafCompose (Opens.grothendieckTopology (TopCat.of (pullback pX f : Scheme)))
      (ModuleCat.restrictScalars (algebraMap R S))
    omegaDifferential pX q ≫ (deRhamFlatBaseChangeComplex pX S).f (q+1) =
      (deRhamFlatBaseChangeComplex pX S).f q ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) pr.base).map (C.map (omegaDifferential ps q)) :=
  flatComponent_chain pX S q

set_option backward.isDefEq.respectTransparency true in
theorem deRhamPullbackComplex_id (pX : X ⟶ Spec (CommRingCat.of R)) :
    deRhamPullbackComplex (pY := pX) (pX := pX) (𝟙 X) (by simp) = 𝟙 (deRham pX) := by
  apply HomologicalComplex.hom_ext
  intro q
  change pullbackComponent pX pX (𝟙 X) (by simp) q = 𝟙 _
  unfold pullbackComponent
  rw [omegaPushforward_id, baseLinearPushforwardIso_id]
  exact ((baseLinear pX).mapIso ((Scheme.Modules.pushforwardId X).app (omega pX q))).inv_hom_id

set_option backward.isDefEq.respectTransparency true in
theorem deRhamPullbackComplex_generator {pY : Y ⟶ Spec (CommRingCat.of R)}
    {pX : X ⟶ Spec (CommRingCat.of R)} (g : X ⟶ Y) (h : g ≫ pY = pX)
    (q : Nat) (U : Y.Opens) (a : Y.ringCatSheaf.obj.obj (op U))
    (t : Fin q → Y.ringCatSheaf.obj.obj (op U)) :
    (((deRhamPullbackComplex g h).f q).hom.app (op U)).hom
      (show (sheafExterior (cotangentSheaf pY) q).val.obj (op U) from
        a • sheafExteriorSection (cotangentSheaf pY) q (op U)
          (fun k => (cotangentDerivation pY).d (t k))) =
    (show (sheafExterior (cotangentSheaf pX) q).val.obj (op (g ⁻¹ᵁ U)) from
      (show X.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ U)) from g.app U a) •
        sheafExteriorSection (cotangentSheaf pX) q (op (g ⁻¹ᵁ U))
          (fun k => (cotangentDerivation pX).d (g.app U (t k)))) :=
  pullbackComponent_generator pY pX g h q U a t

set_option backward.isDefEq.respectTransparency true in
theorem deRhamFlatBaseChangeComplex_generator (pX : X ⟶ Spec (CommRingCat.of R))
    (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]
    (q : Nat) (U : X.Opens) (a : X.ringCatSheaf.obj.obj (op U))
    (t : Fin q → X.ringCatSheaf.obj.obj (op U)) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    (((deRhamFlatBaseChangeComplex pX S).f q).hom.app (op U)).hom
      (show (sheafExterior (cotangentSheaf pX) q).val.obj (op U) from
        a • sheafExteriorSection (cotangentSheaf pX) q (op U)
          (fun k => (cotangentDerivation pX).d (t k))) =
    (show (sheafExterior (cotangentSheaf ps) q).val.obj (op (pr ⁻¹ᵁ U)) from
      (show (pullback pX f : Scheme).ringCatSheaf.obj.obj (op (pr ⁻¹ᵁ U)) from pr.app U a) •
        sheafExteriorSection (cotangentSheaf ps) q (op (pr ⁻¹ᵁ U))
          (fun k => (cotangentDerivation ps).d (pr.app U (t k)))) := by
  dsimp only
  change ((Scheme.Modules.pullbackPushforwardAdjunction _).homEquiv _ _
    (omegaBaseChangeHom pX S q)).val.app (op U) _ = _
  exact omegaBaseChangeHom_adjoint_generator pX S q (op U) a t

set_option backward.isDefEq.respectTransparency true in
private theorem pullbackComponent_comp (pZ : Z ⟶ Spec (CommRingCat.of R))
    (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
    (g : X ⟶ Y) (f : Y ⟶ Z) (hg : g ≫ pY = pX) (hf : f ≫ pZ = pY) (q : Nat) :
    pullbackComponent pZ pX (g ≫ f) (by rw [Category.assoc, hf, hg]) q =
      pullbackComponent pZ pY f hf q ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f.base).map (pullbackComponent pY pX g hg q) := by
  apply omegaRLinear_hom_ext pZ q
  intro U a t
  change ((pullbackComponent pZ pX (g ≫ f) _ q).hom.app (op U)).hom _ =
    ((pullbackComponent pY pX g hg q).hom.app (op (f ⁻¹ᵁ U))).hom
      (((pullbackComponent pZ pY f hf q).hom.app (op U)).hom _)
  rewrite [pullbackComponent_generator pZ pX (g ≫ f) _ q U a t,
    pullbackComponent_generator pZ pY f hf q U a t,
    pullbackComponent_generator pY pX g hg q (f ⁻¹ᵁ U)
      (f.app U a) (fun k => f.app U (t k))]
  rfl

set_option backward.isDefEq.respectTransparency true in
theorem deRhamPullbackComplex_comp (pZ : Z ⟶ Spec (CommRingCat.of R))
    (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
    (g : X ⟶ Y) (f : Y ⟶ Z) (hg : g ≫ pY = pX) (hf : f ≫ pZ = pY) :
    deRhamPullbackComplex (g ≫ f) (by rw [Category.assoc, hf, hg]) =
      deRhamPullbackComplex f hf ≫
        (rSheafComplexPushforward R f.base).map (deRhamPullbackComplex g hg) ≫
          (Functor.mapHomologicalComplexCompIso
            (show TopCat.Sheaf.pushforward (ModuleCat R) g.base ⋙
                TopCat.Sheaf.pushforward (ModuleCat R) f.base ≅
                TopCat.Sheaf.pushforward (ModuleCat R) (g ≫ f).base from Iso.refl _)
            (ComplexShape.up Nat)).hom.app (deRham pX) := by
  apply HomologicalComplex.hom_ext
  intro q
  change pullbackComponent pZ pX (g ≫ f) _ q =
    pullbackComponent pZ pY f hf q ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) f.base).map (pullbackComponent pY pX g hg q) ≫ 𝟙 _
  rw [Category.comp_id]
  exact pullbackComponent_comp pZ pY pX g f hg hf q


set_option backward.isDefEq.respectTransparency true in
theorem deRhamPullbackComplex_open_f (pY : Y ⟶ Spec (CommRingCat.of R))
    (pX : X ⟶ Spec (CommRingCat.of R)) (j : X ⟶ Y) [IsOpenImmersion j]
    (h : j ≫ pY = pX) (q : Nat) :
    (deRhamPullbackComplex j h).f q =
      (baseLinear pY).map
        ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
          ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app (omega pY q) ≫
            (omegaRestrictIso pY j q).hom ≫ eqToHom (congrArg (fun p => omega p q) h))) ≫
        (baseLinearPushforwardIso pY pX j h (omega pX q)).hom := by
  rw [deRhamPullbackComplex_f, omegaPullback_open_transport]

set_option backward.isDefEq.respectTransparency true in
theorem deRhamPullbackComplex_affine (A B : Type) [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (phi : A →ₐ[R] B)
    (h : Spec.map (CommRingCat.ofHom phi.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) =
        Spec.map (CommRingCat.ofHom (algebraMap R B))) (q : Nat) (w : Forms R A q) :
    (((deRhamPullbackComplex (Spec.map (CommRingCat.ofHom phi.toRingHom)) h).f q).hom.app
      (op ⊤)).hom ((omega_affine_sections R A q).symm w) =
        (omega_affine_sections R B q).symm (formMapOfHom R A B phi q w) := by
  have hn := omega_affine_sections_inv_natural R A B phi h q w
  rw [omegaPullbackTopSections_apply] at hn
  exact hn

set_option backward.isDefEq.respectTransparency true
section
variable (S T : Type) [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
  [Algebra R T] [IsScalarTower R S T] [Module.Flat R S] [Module.Flat S T]
  (pX : X ⟶ Spec (CommRingCat.of R))
local notation "fRS" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "fST" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "fRT" => Spec.map (CommRingCat.ofHom (algebraMap R T))
local notation "prS" => pullback.fst pX fRS
local notation "psS" => pullback.snd pX fRS
local notation "prST" => pullback.fst psS fST
local notation "psST" => pullback.snd psS fST
local notation "prT" => pullback.fst pX fRT
local notation "psT" => pullback.snd pX fRT
local notation "e" => omegaBaseChangeCompSpecIso S T pX

theorem deRhamFlatBaseChangeComplex_comp_f (q : Nat) :
    (deRhamFlatBaseChangeComplex pX S).f q ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (prS).base).map
        ((sheafCompose (Opens.grothendieckTopology (TopCat.of (pullback pX fRS : Scheme)))
          (ModuleCat.restrictScalars (algebraMap R S))).map
            ((deRhamFlatBaseChangeComplex psS T).f q)) =
    (baseLinear pX).map
      ((Scheme.Modules.pullbackPushforwardAdjunction prT).homEquiv _ _
          (omegaBaseChangeHom pX T q) ≫
        (Scheme.Modules.pushforward prT).map
          (omegaPushforward psT psST (e).hom (omegaBaseChangeCompSpecIso_snd S T pX) q) ≫
        (Scheme.Modules.pushforwardComp (e).hom prT).hom.app (omega psST q) ≫
        (Scheme.Modules.pushforwardCongr (omegaBaseChangeCompSpecIso_fst S T pX)).hom.app
          (omega psST q)) ≫
      (baseLinearPushforwardIso pX ((prST ≫ prS) ≫ pX) (prST ≫ prS) rfl _).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (prST ≫ prS).base).map
        ((baseLinearRestrictScalarsIso ((prST ≫ prS) ≫ pX) psST (by
          rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
            Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            ← IsScalarTower.algebraMap_eq]) (omega psST q)).hom ≫
          (sheafCompose_map (Opens.grothendieckTopology (TopCat.of (pullback psS fST : Scheme)))
            (ModuleCat.restrictScalarsComp' (algebraMap R S) (algebraMap S T) (algebraMap R T)
              (IsScalarTower.algebraMap_eq R S T)).hom).app
                ((baseLinear psST).obj (omega psST q))) := by
  exact omegaBaseChangeScalar_comp S T pX q

end

theorem deRhamFlatBaseChangeComplex_self_f (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) :
    letI : Algebra R R := Algebra.id R
    let f := Spec.map (CommRingCat.ofHom (algebraMap R R))
    let pr := pullback.fst pX f
    let ps := pullback.snd pX f
    let e := omegaBaseChangeSelfSpecIso pX
    (deRhamFlatBaseChangeComplex pX R).f q ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) pr.base).map
        ((sheafCompose_map (Opens.grothendieckTopology (TopCat.of (pullback pX f : Scheme)))
          (ModuleCat.restrictScalarsId' (algebraMap R R) (by ext; simp)).hom).app
            ((baseLinear ps).obj (omega ps q))) ≫
      (baseLinearPushforwardIso pX ps pr (by
        have hf : f = 𝟙 (Spec (CommRingCat.of R)) := by
          change Spec.map (𝟙 (CommRingCat.of R)) = 𝟙 _
          exact Spec.map_id _
        simpa only [hf, Category.comp_id] using (pullback.condition (f := pX) (g := f)))
    (omega ps q)).inv ≫
      (baseLinear pX).map
        ((Scheme.Modules.pushforward pr).map
          (omegaPushforward ps pX e.inv (omegaBaseChangeSelfSpecIso_inv_snd pX) q) ≫
          (Scheme.Modules.pushforwardComp e.inv pr).hom.app (omega pX q) ≫
          (Scheme.Modules.pushforwardCongr e.inv_hom_id).hom.app (omega pX q) ≫
          (Scheme.Modules.pushforwardId X).hom.app (omega pX q)) = 𝟙 _ := by
  exact omegaBaseChangeScalar_self pX q

section DeRhamScalarNatural
variable {R : Type} [CommRing R] {X Y : Scheme}
    (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
    (g : X ⟶ Y) (h : g ≫ pY = pX) (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "prY" => pullback.fst pY f
local notation "prX" => pullback.fst pX f
local notation "psY" => pullback.snd pY f
local notation "psX" => pullback.snd pX f
local notation "gS" => pullback.lift (prX ≫ g) psX (Eq.trans (Category.assoc prX g pY)
    (Eq.trans (congrArg (fun k => prX ≫ k) h) pullback.condition))
local notation "hS" => pullback.lift_snd (prX ≫ g) psX (Eq.trans (Category.assoc prX g pY)
    (Eq.trans (congrArg (fun k => prX ≫ k) h) pullback.condition))
local notation "hp" => pullback.lift_fst (prX ≫ g) psX (Eq.trans (Category.assoc prX g pY)
    (Eq.trans (congrArg (fun k => prX ≫ k) h) pullback.condition))


theorem deRhamFlatBaseChangeComplex_natural_f (q : Nat) :
    (baseLinear pY).map
      ((Scheme.Modules.pullbackPushforwardAdjunction prY).homEquiv _ _
          (omegaBaseChangeHom pY S q) ≫
        (Scheme.Modules.pushforward prY).map (omegaPushforward psY psX (gS) hS q) ≫
        (Scheme.Modules.pushforwardComp (gS) prY).hom.app (omega psX q) ≫
        (Scheme.Modules.pushforwardCongr hp).hom.app (omega psX q)) ≫
      (baseLinearPushforwardIso pY ((prX ≫ g) ≫ pY) (prX ≫ g) rfl (omega psX q)).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (prX ≫ g).base).map
        (baseLinearRestrictScalarsIso ((prX ≫ g) ≫ pY) psX (by
          rw [Category.assoc, h, pullback.condition]) (omega psX q)).hom =
    ((baseLinear pY).map (omegaPushforward pY pX g h q) ≫
      (baseLinearPushforwardIso pY pX g h (omega pX q)).hom) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g.base).map
        ((deRhamFlatBaseChangeComplex pX S).f q) := by
  exact omegaBaseChangeScalar_natural pY pX g h S q
end DeRhamScalarNatural

theorem deRhamFlatBaseChangeComplex_open_f
    (pX : X ⟶ Spec (CommRingCat.of R)) (j : Y ⟶ X) [IsOpenImmersion j]
    (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S] (q : Nat) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let prX := pullback.fst pX f
    let prY := pullback.fst (j ≫ pX) f
    let psX := pullback.snd pX f
    let psY := pullback.snd (j ≫ pX) f
    let jS := pullback.lift (prY ≫ j) psY (by rw [Category.assoc]; exact pullback.condition)
    let sq : IsPullback jS prY prX j := by
      apply IsPullback.of_right (t := (IsPullback.of_hasPullback pX f).flip)
        (s := ?_) (pullback.lift_fst _ _ _)
      rw [pullback.lift_snd]
      exact (IsPullback.of_hasPullback (j ≫ pX) f).flip
    haveI : IsOpenImmersion jS := MorphismProperty.of_isPullback sq.flip inferInstance
    let hs : jS ≫ psX = psY := pullback.lift_snd _ _ _
    let hp : jS ≫ prX = prY ≫ j := pullback.lift_fst _ _ _
    (baseLinear pX).map
      ((Scheme.Modules.pullbackPushforwardAdjunction prX).homEquiv _ _
          (omegaBaseChangeHom pX S q) ≫
        (Scheme.Modules.pushforward prX).map
          ((Scheme.Modules.pullbackPushforwardAdjunction jS).homEquiv _ _
            ((Scheme.Modules.restrictFunctorIsoPullback jS).inv.app (omega psX q) ≫
              (omegaRestrictIso psX jS q).hom ≫
              eqToHom (congrArg (fun p => omega p q) hs))) ≫
        (Scheme.Modules.pushforwardComp jS prX).hom.app (omega psY q) ≫
        (Scheme.Modules.pushforwardCongr hp).hom.app (omega psY q)) ≫
      (baseLinearPushforwardIso pX ((prY ≫ j) ≫ pX) (prY ≫ j) rfl (omega psY q)).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (prY ≫ j).base).map
        (baseLinearRestrictScalarsIso ((prY ≫ j) ≫ pX) psY (by
          rw [Category.assoc, pullback.condition]) (omega psY q)).hom =
    ((baseLinear pX).map
      ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
        ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app (omega pX q) ≫
          (omegaRestrictIso pX j q).hom)) ≫
      (baseLinearPushforwardIso pX (j ≫ pX) j rfl (omega (j ≫ pX) q)).hom) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) j.base).map
        ((deRhamFlatBaseChangeComplex (j ≫ pX) S).f q) := by
  exact omegaBaseChangeScalar_open pX j S q

set_option backward.isDefEq.respectTransparency false in
theorem deRhamPullbackComplex_wedge {pY : Y ⟶ Spec (CommRingCat.of R)}
    {pX : X ⟶ Spec (CommRingCat.of R)} (g : X ⟶ Y) (h : g ≫ pY = pX) (p q : Nat) :
    (baseLinear pY).map (omegaWedge pY p q) ≫ (deRhamPullbackComplex g h).f (p+q) =
      (baseLinear pY).map
        ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
          ((sheafTensorPullbackIso g (omega pY p) (omega pY q)).hom ≫
            sheafTensorMap (omegaPullback pY pX g h p) (omegaPullback pY pX g h q) ≫
              omegaWedge pX p q)) ≫
        (baseLinearPushforwardIso pY pX g h (omega pX (p+q))).hom := by
  have hw := congrArg ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _)
    (omegaPullback_wedge pY pX g h p q)
  rw [Adjunction.homEquiv_naturality_left] at hw
  have he : (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (omegaPullback pY pX g h (p+q)) = omegaPushforward pY pX g h (p+q) :=
    omegaPullback_adjoint pY pX g h (p+q)
  rw [he] at hw
  have hm := congrArg (fun m => (baseLinear pY).map m ≫
    (baseLinearPushforwardIso pY pX g h (omega pX (p+q))).hom) hw
  change (baseLinear pY).map (omegaWedge pY p q) ≫
    ((baseLinear pY).map (omegaPushforward pY pX g h (p+q)) ≫
      (baseLinearPushforwardIso pY pX g h (omega pX (p+q))).hom) = _
  simpa only [Functor.map_comp, Category.assoc] using hm


section FlatAffine
variable (S A B : Type) [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]
  [Algebra.IsPushout R S A B] [Module.Flat R S]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap S B))
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => pullback.fst pA f
local notation "ps" => pullback.snd pA f
local notation "e" => omegaAffineBaseChangeSpecIso R S A B

set_option backward.isDefEq.respectTransparency true in
theorem deRhamFlatBaseChangeComplex_affine (q : Nat) (w : Forms R A q) :
    (((deRhamPullbackComplex (e).hom (omegaAffineBaseChangeSpecIso_snd R S A B)).f q).hom.app
      (op ⊤)).hom
        ((((deRhamFlatBaseChangeComplex pA S).f q).hom.app (op ⊤)).hom
          ((omega_affine_sections R A q).symm w)) =
    (omega_affine_sections S B q).symm
      (relativeFormsBaseChangeEquiv R S A B q (TensorProduct.tmul A 1 w)) := by
  change (omegaPushforward ps pB (e).hom
    (omegaAffineBaseChangeSpecIso_snd R S A B) q).val.app (op ⊤)
      (((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
        (omegaBaseChangeHom pA S q)).val.app (op ⊤)
          ((omega_affine_sections R A q).symm w)) = _
  let F := fun w : Forms R A q =>
    (omegaPushforward ps pB (e).hom
      (omegaAffineBaseChangeSpecIso_snd R S A B) q).val.app (op ⊤)
        (((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
          (omegaBaseChangeHom pA S q)).val.app (op ⊤)
            ((omega_affine_sections R A q).symm w))
  let G := fun w : Forms R A q => (omega_affine_sections S B q).symm
    (relativeFormsBaseChangeEquiv R S A B q (TensorProduct.tmul A 1 w))
  have hg (a : A) (t : Fin q → A) :
      F (a • exteriorPower.ιMulti A q (fun i => D R A (t i))) =
      G (a • exteriorPower.ιMulti A q (fun i => D R A (t i))) := by
    dsimp only [F, G]
    rw [omega_affine_sections_symm_top_generator]
    rw [omegaBaseChangeHom_adjoint_generator]
    erw [omegaPushforward_generator]
    have hn (x : A) : (e).hom.app ⊤
        ((pr).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv x)) =
        (Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap A B x) := by
      change (e).hom.appTop ((pr).appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv x)) = _
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        omegaAffineBaseChangeSpecIso_fst]
      exact ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap A B))).symm x
    simp only [Scheme.Hom.preimage_top] at *
    rewrite [hn]
    rw [relativeFormsBaseChangeEquiv_tmul, one_mul, omega_affine_sections_symm_top_generator]
    congr 2
    funext i
    exact congrArg (fun x => (cotangentDerivation pB).d x) (hn (t i))
  have hw : w ∈ Submodule.span A (Set.range (fun t : Fin q → A =>
      exteriorPower.ιMulti A q (fun i => D R A (t i)))) := by
    rw [span_exactWedges R A]
    trivial
  have heq : ∀ a : A, F (a • w) = G (a • w) := by
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨t, rfl⟩ := hx; exact fun a => hg a t
    | zero =>
      intro a
      simp only [F, G, smul_zero, TensorProduct.tmul_zero, map_zero]
      erw [map_zero, map_zero]
      rfl
    | add x y _ _ hx hy =>
      intro a
      simp only [F, G, smul_add, TensorProduct.tmul_add, map_add] at *
      erw [map_add, map_add]
      exact congrArg₂ (fun u v => u+v) (hx a) (hy a)
    | smul b x _ hx => intro a; simpa only [smul_smul] using hx (a*b)
  simpa only [one_smul] using heq 1
end FlatAffine


set_option backward.isDefEq.respectTransparency true in
theorem deRhamPullbackComplex_comm {pY : Y ⟶ Spec (CommRingCat.of R)}
    {pX : X ⟶ Spec (CommRingCat.of R)} (g : X ⟶ Y) (h : g ≫ pY = pX) (q : Nat) :
    omegaDifferential pY q ≫ (deRhamPullbackComplex g h).f (q+1) =
      (deRhamPullbackComplex g h).f q ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g.base).map (omegaDifferential pX q) :=
  pullbackComponent_chain pY pX g h q

set_option backward.isDefEq.respectTransparency false in
theorem deRhamPullbackComplex_unit {pY : Y ⟶ Spec (CommRingCat.of R)}
    {pX : X ⟶ Spec (CommRingCat.of R)} (g : X ⟶ Y) (h : g ≫ pY = pX) :
    (deRhamPullbackComplex g h).f 0 ≫
      (baseLinearPushforwardIso pY pX g h (omega pX 0)).inv ≫
      (baseLinear pY).map ((Scheme.Modules.pushforward g).map (omegaZeroIso pX).hom) =
    (baseLinear pY).map
      ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
        ((Scheme.Modules.pullback g).map (omegaZeroIso pY).hom ≫
          (sheafUnitPullbackIso g).hom)) := by
  have hu := congrArg ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _)
    (omegaPullback_zero pY pX g h)
  rw [Adjunction.homEquiv_naturality_right] at hu
  have he : (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (omegaPullback pY pX g h 0) = omegaPushforward pY pX g h 0 :=
    omegaPullback_adjoint pY pX g h 0
  rw [he] at hu
  change ((baseLinear pY).map (omegaPushforward pY pX g h 0) ≫
    (baseLinearPushforwardIso pY pX g h (omega pX 0)).hom) ≫
      (baseLinearPushforwardIso pY pX g h (omega pX 0)).inv ≫ _ = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hm := congrArg (fun m => (baseLinear pY).map m) hu
  simpa only [Functor.map_comp] using hm

end Projective.GeometricCohomology
