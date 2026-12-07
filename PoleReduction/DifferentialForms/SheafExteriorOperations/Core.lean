import PoleReduction.DifferentialForms.SheafDifferentialForms

/-! Exterior functoriality and the empty wedge on actual module sheaves. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

set_option backward.isDefEq.respectTransparency false

namespace Projective.GeometricCohomology

variable {X : Scheme} (M : X.Modules)

local instance (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

private def oneAlternating : SheafAlternating M (SheafOfModules.unit X.ringCatSheaf) 0 :=
  ⟨fun U => AlternatingMap.constOfIsEmpty (X.presheaf.obj U) (M.val.obj U) (Fin 0)
      (1 : X.presheaf.obj U),
    fun {_ _} i _ => PresheafOfModules.unit_map_one _ i⟩

private def extZeroToUnit : sheafExterior M 0 ⟶ SheafOfModules.unit X.ringCatSheaf :=
  (sheafExteriorAlternatingEquiv M _ 0).symm (oneAlternating M)

private def emptyWedge : (sheafExterior M 0).sections :=
  PresheafOfModules.sectionsMk (fun U => sheafExteriorSection M 0 U Fin.elim0)
    (fun U V i => by
      rw [sheafExteriorSection_restrict]
      congr 1
      funext j
      exact j.elim0)

private def unitToExtZero : SheafOfModules.unit X.ringCatSheaf ⟶ sheafExterior M 0 :=
  (SheafOfModules.unitHomEquiv _).symm (emptyWedge M)

private theorem extZeroToUnit_section (U : X.Opensᵒᵖ) (v : Fin 0 → M.val.obj U) :
    (extZeroToUnit M).val.app U (sheafExteriorSection M 0 U v) =
      (1 : X.ringCatSheaf.obj.obj U) := by
  rw [← sheafExteriorAlternatingEquiv_apply]
  unfold extZeroToUnit
  rw [Equiv.apply_symm_apply]
  exact congrFun (AlternatingMap.constOfIsEmpty_apply _ _ _ _) v

private theorem unitToExtZero_one (U : X.Opensᵒᵖ) :
    (unitToExtZero M).val.app U (1 : X.ringCatSheaf.obj.obj U) =
      sheafExteriorSection M 0 U Fin.elim0 := by
  have h := congrArg (fun s : (sheafExterior M 0).sections => s.val U)
    ((SheafOfModules.unitHomEquiv (sheafExterior M 0)).apply_symm_apply (emptyWedge M))
  exact h

theorem sheafExterior_hom_ext (q : Nat) {P : X.Modules} (f g : sheafExterior M q ⟶ P)
    (h : ∀ U v, f.val.app U (sheafExteriorSection M q U v) =
      g.val.app U (sheafExteriorSection M q U v)) : f = g := by
  apply (sheafExteriorAlternatingEquiv M P q).injective
  apply Subtype.ext
  funext U
  ext v
  rw [sheafExteriorAlternatingEquiv_apply, sheafExteriorAlternatingEquiv_apply]
  exact h U v

def sheafExteriorZeroIso : sheafExterior M 0 ≅ SheafOfModules.unit X.ringCatSheaf where
  hom := extZeroToUnit M
  inv := unitToExtZero M
  hom_inv_id := by
    apply sheafExterior_hom_ext M 0
    intro U v
    have hv : v = Fin.elim0 := funext fun j => j.elim0
    subst hv
    change (unitToExtZero M).val.app U ((extZeroToUnit M).val.app U _) = _
    rw [extZeroToUnit_section, unitToExtZero_one]
    rfl
  inv_hom_id := by
    apply (SheafOfModules.unitHomEquiv _).injective
    ext U
    change (extZeroToUnit M).val.app U ((unitToExtZero M).val.app U
      (1 : X.ringCatSheaf.obj.obj U)) = (1 : X.ringCatSheaf.obj.obj U)
    rw [unitToExtZero_one, extZeroToUnit_section]

theorem sheafExteriorZeroIso_section (U : X.Opensᵒᵖ) (v : Fin 0 → M.val.obj U) :
    (sheafExteriorZeroIso M).hom.val.app U (sheafExteriorSection M 0 U v) =
      (1 : X.presheaf.obj U) := extZeroToUnit_section M U v

theorem sheafExteriorZeroIso_inv_one (U : X.Opensᵒᵖ) :
    (sheafExteriorZeroIso M).inv.val.app U (1 : X.presheaf.obj U) =
      sheafExteriorSection M 0 U Fin.elim0 := unitToExtZero_one M U

variable {M} {N P : X.Modules}

def sheafExteriorMap (f : M ⟶ N) (q : Nat) : sheafExterior M q ⟶ sheafExterior N q :=
  (sheafExteriorAlternatingEquiv M (sheafExterior N q) q).symm
    ⟨fun U => ((sheafExteriorAlternatingEquiv N (sheafExterior N q) q (𝟙 _)).1 U).compLinearMap
      (f.val.app U).hom, fun {U V} i v => by
      change (sheafExterior N q).val.map i
          (sheafExteriorSection N q U (fun j => f.val.app U (v j))) = _
      rw [sheafExteriorSection_restrict]
      congr 1
      funext j
      exact (PresheafOfModules.naturality_apply f.val i (v j)).symm⟩

theorem sheafExteriorMap_section (f : M ⟶ N) (q : Nat) (U : X.Opensᵒᵖ)
    (v : Fin q → M.val.obj U) :
    (sheafExteriorMap f q).val.app U (sheafExteriorSection M q U v) =
      sheafExteriorSection N q U (fun j => f.val.app U (v j)) := by
  rw [← sheafExteriorAlternatingEquiv_apply]
  unfold sheafExteriorMap
  rw [Equiv.apply_symm_apply]
  rfl

theorem sheafExteriorMap_id (q : Nat) : sheafExteriorMap (𝟙 M) q = 𝟙 _ := by
  apply sheafExterior_hom_ext
  intro U v
  rw [sheafExteriorMap_section]
  rfl

theorem sheafExteriorMap_comp (f : M ⟶ N) (g : N ⟶ P) (q : Nat) :
    sheafExteriorMap (f ≫ g) q = sheafExteriorMap f q ≫ sheafExteriorMap g q := by
  apply sheafExterior_hom_ext
  intro U v
  change (sheafExteriorMap (f ≫ g) q).val.app U _ =
    (sheafExteriorMap g q).val.app U ((sheafExteriorMap f q).val.app U _)
  rw [sheafExteriorMap_section, sheafExteriorMap_section, sheafExteriorMap_section]
  rfl

def omegaZeroIso {R : Type} [CommRing R] (pX : X ⟶ Spec (CommRingCat.of R)) :
    omega pX 0 ≅ SheafOfModules.unit X.ringCatSheaf :=
  sheafExteriorZeroIso (cotangentSheaf pX)

variable (M)

theorem sheafExteriorOneIso_section (U : X.Opensᵒᵖ) (v : Fin 1 → M.val.obj U) :
    (sheafExteriorOneIso M).hom.val.app U (sheafExteriorSection M 1 U v) = v 0 := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  rw [← sheafExteriorAlternatingEquiv_apply]
  unfold sheafExteriorOneIso
  rw [Iso.trans_hom, Functor.mapIso_hom]
  erw [← Adjunction.homEquiv_counit adj]
  change ((adj.homEquiv (exteriorPresheaf M.val 1) M)
    ((adj.homEquiv (exteriorPresheaf M.val 1) M).symm _)).app U
    (exteriorPower.ιMulti (X.presheaf.obj U) 1 v) = v 0
  rw [Equiv.apply_symm_apply]
  change exteriorPower.oneEquiv (X.presheaf.obj U) (M.val.obj U)
    (exteriorPower.ιMulti (X.presheaf.obj U) 1 v) = v 0
  exact exteriorPower.oneEquiv_ιMulti v

theorem omegaDerivation_eq_wedge {R : Type} [CommRing R]
    (pX : X ⟶ Spec (CommRingCat.of R)) (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (omegaDerivation pX).d a =
      sheafExteriorSection (cotangentSheaf pX) 1 U (fun _ => (cotangentDerivation pX).d a) := by
  have h := sheafExteriorOneIso_section (cotangentSheaf pX) U
    (fun _ => (cotangentDerivation pX).d a)
  have h2 := congrArg ((sheafExteriorOneIso (cotangentSheaf pX)).inv.val.app U) h
  change (sheafExteriorOneIso (cotangentSheaf pX)).inv.val.app U
    ((cotangentDerivation pX).d a) = _
  rw [← h2]
  change ((sheafExteriorOneIso (cotangentSheaf pX)).hom ≫
    (sheafExteriorOneIso (cotangentSheaf pX)).inv).val.app U _ = _
  rw [Iso.hom_inv_id]
  rfl

end Projective.GeometricCohomology
