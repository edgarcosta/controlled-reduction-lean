import PoleReduction.Toric.CartierCharacterData
import PoleReduction.Toric.ToricWeightPolytope
import PoleReduction.Toric.ToricSchemeGluing
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-!
# Compatible coefficient sheaves on smooth toric fans

A frame on chart `c` represents the character with exponent `a.q c`.
Thus, a coefficient from chart `d` changes by the character `a.q d - a.q c`.
The minimizing inequalities make this character a unit on the common chart.
The kernel of the difference of the coefficient restrictions is the sheaf of
compatible chart coefficients.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MvPolynomial
open scoped BigOperators

namespace Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] {s : Type} [Fintype s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)
  {Q : Finset (s → ℤ)} (a : F.CartierSupportData Q)

/-- The coefficient transition from frame `d` to frame `c`. -/
def supportCharacter {A : Type} [CommRing A] (c d : F.Cone) (x : s → A) : A :=
  laurentMonomial x (fun i => dotProduct (a.q d - a.q c) (F.basis c i))

@[simp]
theorem supportCharacter_self {A : Type} [CommRing A] (c : F.Cone) (x : s → A) :
    F.supportCharacter a c c x = 1 := by
  simp [supportCharacter, laurentMonomial]

theorem isUnit_supportCharacter {A : Type} [CommRing A] (c d : F.Cone) (x : s → A)
    (hx : ∀ i ∉ F.commonRays c d, IsUnit (x i)) :
    IsUnit (F.supportCharacter a c d x) := by
  classical
  apply isUnit_laurentMonomial
  intro i hi
  apply hx i
  intro hic
  exact hi (F.support_common_ray a c d i hic)

theorem map_supportCharacter {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (c d : F.Cone) (x : s → A)
    (hx : ∀ i ∉ F.commonRays c d, IsUnit (x i)) :
    φ (F.supportCharacter a c d x) =
      F.supportCharacter a c d (fun i => φ (x i)) := by
  classical
  apply map_laurentMonomial
  intro i hi
  apply hx i
  intro hic
  have he := F.support_common_ray a c d i hic
  omega

theorem supportCharacter_cocycle {A : Type} [CommRing A]
    (c d e : F.Cone) (x : s → A)
    (hx : ∀ i, (i ∉ F.commonRays c d ∨ i ∉ F.commonRays c e) → IsUnit (x i)) :
    F.supportCharacter a c d x *
        F.supportCharacter a d e (F.transitionPoint c d x) =
      F.supportCharacter a c e x := by
  classical
  have hunit : ∀ i j, (F.transitionExponent c d i j < 0 ∨
      dotProduct (a.q e - a.q d) (F.basis d j) < 0 ∧
        F.transitionExponent c d i j ≠ 0) → IsUnit (x i) := by
    intro i j hij
    by_cases hid : i ∈ F.commonRays c d
    case neg => exact hx i (Or.inl hid)
    by_cases hie : i ∈ F.commonRays c e
    case neg => exact hx i (Or.inr hie)
    obtain ⟨k, hk⟩ := F.mem_commonRays.mp hid
    obtain ⟨l, hl⟩ := F.mem_commonRays.mp hie
    rw [F.transitionExponent_common c d i k hk j] at hij
    have hzero := F.support_common_ray a d e k
      (F.mem_commonRays.mpr ⟨l, hl.trans hk.symm⟩)
    by_cases hj : j = k
    · subst j
      simp [hzero] at hij
    · simp [hj] at hij
  have hmatrix : (fun i => ∑ j, F.transitionExponent c d i j *
      dotProduct (a.q e - a.q d) (F.basis d j)) =
      fun i => dotProduct (a.q e - a.q d) (F.basis c i) := by
    funext i
    conv_rhs => rw [← (F.basis d).sum_repr (F.basis c i)]
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, transitionExponent]
  have hadd : ∀ i, (dotProduct (a.q d - a.q c) (F.basis c i) < 0 ∨
      dotProduct (a.q e - a.q d) (F.basis c i) < 0) → IsUnit (x i) := by
    intro i hi
    by_cases hid : i ∈ F.commonRays c d
    case neg => exact hx i (Or.inl hid)
    by_cases hie : i ∈ F.commonRays c e
    case neg => exact hx i (Or.inr hie)
    have hd := F.support_common_ray a c d i hid
    have he := F.support_common_ray a c e i hie
    simp only [sub_dotProduct] at hi hd he
    omega
  unfold supportCharacter transitionPoint
  rw [laurentMonomial_comp x (F.transitionExponent c d) _ hunit, hmatrix,
    ← laurentMonomial_add x _ _ hadd]
  congr 1
  funext i
  simp only [Pi.add_apply, sub_dotProduct]
  omega

theorem supportCharacter_inverse {A : Type} [CommRing A]
    (c d : F.Cone) (x : s → A)
    (hx : ∀ i ∉ F.commonRays c d, IsUnit (x i)) :
    F.supportCharacter a c d x *
        F.supportCharacter a d c (F.transitionPoint c d x) = 1 := by
  classical
  rw [F.supportCharacter_cocycle a c d c x, F.supportCharacter_self]
  intro i hi
  rcases hi with hi | hi
  · exact hx i hi
  · exact False.elim (hi (F.mem_commonRays.mpr ⟨i, rfl⟩))

theorem supportCharacter_singleton_zero {A : Type} [CommRing A]
    (a₀ : F.CartierSupportData {0}) (c d : F.Cone) (x : s → A) :
    F.supportCharacter a₀ c d x = 1 := by
  have hc : a₀.q c = 0 := Finset.mem_singleton.mp (a₀.q_mem c)
  have hd : a₀.q d = 0 := Finset.mem_singleton.mp (a₀.q_mem d)
  simp [supportCharacter, hc, hd, laurentMonomial]

/-- The minimizing support data of the dilated Newton polytope. -/
def newtonSupportData (m : ℕ) :
    F.CartierSupportData (ToricVanishing.dilateWeights m f.coeff.support) where
  q c i := (m : ℤ) * F.vertex c i
  q_mem c := Finset.mem_image.mpr ⟨F.vertex c, F.vertex_mem c, rfl⟩
  q_le c u hu i := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have he : (fun j => (m : ℤ) * v j) - (fun j => (m : ℤ) * F.vertex c j) =
        (m : ℤ) • (v - F.vertex c) := by
      ext j
      simp [mul_sub]
    rw [he, smul_dotProduct, smul_eq_mul]
    exact mul_nonneg (Int.natCast_nonneg _) (F.vertex_le c v hv i)

@[simp]
theorem newtonSupportData_q (m : ℕ) (c : F.Cone) (i : s) :
    (F.newtonSupportData m).q c i = (m : ℤ) * F.vertex c i := rfl

variable [DecidableEq s]

section Coefficients

/-- The coefficient character in the ring of the overlap seen from `c`. -/
def lineOverlapCharacter (c d : F.Cone) : Localization.Away (F.overlapElement c d) :=
  F.supportCharacter a c d (F.overlapPoint c d)

theorem isUnit_lineOverlapCharacter (c d : F.Cone) :
    IsUnit (F.lineOverlapCharacter a c d) :=
  F.isUnit_supportCharacter a c d _ (F.isUnit_overlapPoint c d)

theorem overlapHom_lineOverlapCharacter (c d : F.Cone) :
    F.overlapHom c d (F.lineOverlapCharacter a d c) =
      F.supportCharacter a d c (F.transitionPoint c d (F.overlapPoint c d)) := by
  change (F.overlapHom c d).toRingHom
    (F.supportCharacter a d c (F.overlapPoint d c)) = _
  rw [F.map_supportCharacter a (F.overlapHom c d).toRingHom
    d c _ (F.isUnit_overlapPoint d c)]
  congr 1
  funext i
  exact F.overlapHom_X c d i

theorem lineOverlapCharacter_inverse (c d : F.Cone) :
    F.lineOverlapCharacter a c d *
        F.overlapHom c d (F.lineOverlapCharacter a d c) = 1 := by
  rw [F.overlapHom_lineOverlapCharacter]
  exact F.supportCharacter_inverse a c d _ (F.isUnit_overlapPoint c d)

/-- Frame change for coefficients, with its inverse in the opposite overlap ring. -/
def lineOverlapCoefficientEquiv (c d : F.Cone) :
    Localization.Away (F.overlapElement d c) ≃ₗ[R]
      Localization.Away (F.overlapElement c d) where
  toFun b := F.lineOverlapCharacter a c d * F.overlapHom c d b
  invFun b := F.lineOverlapCharacter a d c * F.overlapHom d c b
  map_add' b b' := by simp [mul_add]
  map_smul' r b := by simp
  left_inv b := by
    simp only [map_mul, ← mul_assoc]
    rw [F.lineOverlapCharacter_inverse]
    simpa using congrArg (fun h : _ →ₐ[R] _ => h b) (F.overlapHom_comp_overlapHom c d)
  right_inv b := by
    simp only [map_mul, ← mul_assoc]
    rw [F.lineOverlapCharacter_inverse]
    simpa using congrArg (fun h : _ →ₐ[R] _ => h b) (F.overlapHom_comp_overlapHom d c)

@[simp]
theorem lineOverlapCoefficientEquiv_apply (c d : F.Cone)
    (b : Localization.Away (F.overlapElement d c)) :
    F.lineOverlapCoefficientEquiv a c d b =
      F.lineOverlapCharacter a c d * F.overlapHom c d b := rfl

theorem lineOverlapCoefficientEquiv_semilinear (c d : F.Cone)
    (r b : Localization.Away (F.overlapElement d c)) :
    F.lineOverlapCoefficientEquiv a c d (r * b) =
      F.overlapHom c d r * F.lineOverlapCoefficientEquiv a c d b := by
  simp only [lineOverlapCoefficientEquiv_apply, map_mul]
  ring

private def lineSectionMap {Y : Scheme} {A : Type} [CommRing A]
    (g : Y ⟶ Spec (CommRingCat.of A)) : A →+* Γ(Y, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.appTop).hom

private theorem lineSectionMap_precomp {Y Z : Scheme} {A : Type} [CommRing A]
    (g : Z ⟶ Y) (h : Y ⟶ Spec (CommRingCat.of A)) :
    lineSectionMap (g ≫ h) = g.appTop.hom.comp (lineSectionMap h) := by
  simp only [lineSectionMap, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
    RingHom.comp_assoc]

private theorem lineSectionMap_comp {Y : Scheme} {A B : Type}
    [CommRing A] [CommRing B] (g : Y ⟶ Spec (CommRingCat.of B)) (h : A →+* B) :
    lineSectionMap (g ≫ Spec.map (CommRingCat.ofHom h)) = (lineSectionMap g).comp h := by
  simp only [lineSectionMap, Scheme.Hom.comp_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.hom_comp, RingHom.comp_assoc]
  rfl

private theorem lineSectionMap_inclusion {Y : Scheme} (c d : F.Cone)
    (g : Y ⟶ F.schemeGlueData.V (c, d)) :
    lineSectionMap (g ≫ F.schemeGlueData.f c d) =
      (lineSectionMap g).comp (algebraMap _ _) :=
  lineSectionMap_comp g _

private theorem lineSectionMap_transition {Y : Scheme} (c d : F.Cone)
    (g : Y ⟶ F.schemeGlueData.V (c, d)) :
    lineSectionMap (g ≫ F.schemeGlueData.t c d) =
      (lineSectionMap g).comp (F.overlapHom c d).toRingHom :=
  lineSectionMap_comp g _

/-- The transition character pulled to a scheme mapping into the overlap. -/
def lineCharacterSection {Y : Scheme} (c d : F.Cone)
    (g : Y ⟶ F.schemeGlueData.V (c, d)) : Γ(Y, ⊤) :=
  lineSectionMap g (F.lineOverlapCharacter a c d)

/-- The triple overlap presented as a pullback over chart `c`. -/
abbrev lineTripleScheme (c d e : F.Cone) : Scheme :=
  Limits.pullback (F.schemeGlueData.f c d) (F.schemeGlueData.f c e)

/-- Restriction from the first pairwise overlap to its triple intersection. -/
def lineTripleFirstMap (c d e : F.Cone) :
    Localization.Away (F.overlapElement c d) →+* Γ(F.lineTripleScheme c d e, ⊤) :=
  lineSectionMap (Limits.pullback.fst _ _)

/-- Restriction from the second overlap in the coordinates of the first chart. -/
def lineTripleSecondMap (c d e : F.Cone) :
    Localization.Away (F.overlapElement c e) →+* Γ(F.lineTripleScheme c d e, ⊤) :=
  lineSectionMap (Limits.pullback.snd _ _)

/-- Restriction from the overlap of `d` and `e` to the triple intersection. -/
def lineTripleThirdMap (c d e : F.Cone) :
    Localization.Away (F.overlapElement d e) →+* Γ(F.lineTripleScheme c d e, ⊤) :=
  lineSectionMap (F.schemeGlueData.t' c d e ≫ Limits.pullback.fst _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem lineTripleFirst_coordinate (c d e : F.Cone) (i : s) :
    F.lineTripleFirstMap c d e (F.overlapPoint c d i) =
      F.lineTripleSecondMap c d e (F.overlapPoint c e i) := by
  have h := congrArg (fun g => lineSectionMap g (X i))
    (Limits.pullback.condition (f := F.schemeGlueData.f c d)
      (g := F.schemeGlueData.f c e))
  simpa only [lineTripleFirstMap, lineTripleSecondMap, lineTripleScheme, overlapPoint,
    F.lineSectionMap_inclusion c d, F.lineSectionMap_inclusion c e, RingHom.comp_apply] using h

set_option backward.isDefEq.respectTransparency false in
private theorem lineTripleThird_coordinate (c d e : F.Cone) (i : s) :
    F.lineTripleThirdMap c d e (F.overlapPoint d e i) =
      F.transitionPoint c d
        (fun j => F.lineTripleFirstMap c d e (F.overlapPoint c d j)) i := by
  have hk : (F.schemeGlueData.t' c d e ≫ Limits.pullback.fst _ _) ≫
      F.schemeGlueData.f d e =
      Limits.pullback.fst (F.schemeGlueData.f c d) (F.schemeGlueData.f c e) ≫
        F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c := by
    rw [Category.assoc, Limits.pullback.condition]
    simpa only [Category.assoc] using
      congrArg (fun g => g ≫ F.schemeGlueData.f d c) (F.schemeGlueData.t_fac c d e)
  have h := congrArg (fun g => lineSectionMap g (X i)) hk
  simp only [← Category.assoc, F.lineSectionMap_inclusion d e,
    F.lineSectionMap_inclusion d c, F.lineSectionMap_transition c d, RingHom.comp_apply] at h
  change F.lineTripleThirdMap c d e (F.overlapPoint d e i) = _ at h
  rw [h]
  change F.lineTripleFirstMap c d e
    (F.overlapHom c d (F.overlapPoint d c i)) = _
  rw [F.overlapHom_X, F.map_transitionPoint (F.lineTripleFirstMap c d e)
    c d _ (F.isUnit_overlapPoint c d)]

/-- The coefficient cocycle on the actual triple-overlap scheme. -/
theorem lineTripleCharacter_cocycle (c d e : F.Cone) :
    F.lineTripleFirstMap c d e (F.lineOverlapCharacter a c d) *
        F.lineTripleThirdMap c d e (F.lineOverlapCharacter a d e) =
      F.lineTripleSecondMap c d e (F.lineOverlapCharacter a c e) := by
  simp only [lineOverlapCharacter,
    F.map_supportCharacter a (F.lineTripleFirstMap c d e) c d _ (F.isUnit_overlapPoint c d),
    F.map_supportCharacter a (F.lineTripleSecondMap c d e) c e _ (F.isUnit_overlapPoint c e),
    F.map_supportCharacter a (F.lineTripleThirdMap c d e) d e _ (F.isUnit_overlapPoint d e)]
  simp_rw [F.lineTripleThird_coordinate, ← F.lineTripleFirst_coordinate]
  apply F.supportCharacter_cocycle
  intro i hi
  rcases hi with hi | hi
  · exact (F.isUnit_overlapPoint c d i hi).map (F.lineTripleFirstMap c d e)
  · rw [F.lineTripleFirst_coordinate]
    exact (F.isUnit_overlapPoint c e i hi).map (F.lineTripleSecondMap c d e)

theorem lineTripleCoefficient_cocycle (c d e : F.Cone)
    (b : Localization.Away (F.overlapElement d e)) :
    F.lineTripleFirstMap c d e (F.lineOverlapCharacter a c d) *
        F.lineTripleThirdMap c d e (F.lineOverlapCharacter a d e * b) =
      F.lineTripleSecondMap c d e (F.lineOverlapCharacter a c e) *
        F.lineTripleThirdMap c d e b := by
  rw [map_mul, ← mul_assoc, F.lineTripleCharacter_cocycle]

open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
theorem lineCharacterSection_cocycle {Y : Scheme} (c d e : F.Cone)
    (u : Y ⟶ F.schemeGlueData.V (c, d))
    (v : Y ⟶ F.schemeGlueData.V (c, e))
    (w : Y ⟶ F.schemeGlueData.V (d, e))
    (huv : u ≫ F.schemeGlueData.f c d = v ≫ F.schemeGlueData.f c e)
    (huw : w ≫ F.schemeGlueData.f d e =
      u ≫ F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c) :
    F.lineCharacterSection a c d u * F.lineCharacterSection a d e w =
      F.lineCharacterSection a c e v := by
  change lineSectionMap u (F.lineOverlapCharacter a c d) *
    lineSectionMap w (F.lineOverlapCharacter a d e) =
    lineSectionMap v (F.lineOverlapCharacter a c e)
  let l := pullback.lift u v huv
  have hf : l ≫ pullback.fst _ _ = u := pullback.lift_fst _ _ _
  have hs : l ≫ pullback.snd _ _ = v := pullback.lift_snd _ _ _
  have hl : l ≫ F.schemeGlueData.t' c d e ≫ pullback.fst _ _ = w := by
    apply (cancel_mono (F.schemeGlueData.f d e)).mp
    rw [Category.assoc, Category.assoc, pullback.condition,
      ← Category.assoc (F.schemeGlueData.t' c d e), F.schemeGlueData.t_fac]
    simp only [Category.assoc]
    rw [← Category.assoc l (pullback.fst _ _), hf, huw]
  have hc := congrArg (fun b => l.appTop.hom b) (F.lineTripleCharacter_cocycle a c d e)
  have hm {B : Type} [CommRing B]
      (g : F.lineTripleScheme c d e ⟶ Spec (CommRingCat.of B)) (b : B) :
      l.appTop.hom (lineSectionMap g b) = lineSectionMap (l ≫ g) b := by
    rw [lineSectionMap_precomp]
    rfl
  simp only [map_mul, lineTripleFirstMap, lineTripleSecondMap, lineTripleThirdMap, hm] at hc
  simpa only [Category.assoc, hf, hs, hl] using hc

end Coefficients

section Sheaf

open CategoryTheory.Limits

instance lineChart_isOpenImmersion (c : F.Cone) :
    IsOpenImmersion (F.schemeGlueData.ι c) :=
  F.schemeGlueData.ι_isOpenImmersion c

private abbrev schemeUnit (Y : Scheme) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

set_option backward.isDefEq.respectTransparency false in
private def unitScalar {Y : Scheme} (r : Y.ringCatSheaf.obj.obj (op ⊤)) :
    schemeUnit Y ⟶ schemeUnit Y where
  val.app U := ModuleCat.ofHom
    { toFun := fun b => b * Y.ringCatSheaf.obj.map
        (homOfLE (show U.unop ≤ ⊤ from le_top)).op r
      map_add' b b' := add_mul b b' _
      map_smul' t b := by
        change (t * b) * _ = t * (b * _)
        exact mul_assoc _ _ _ }
  val.naturality {U V} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    change (Y.ringCatSheaf.obj.obj U : Type) at b
    change Y.ringCatSheaf.obj.map i b *
      Y.ringCatSheaf.obj.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op r =
        Y.ringCatSheaf.obj.map i (b *
          Y.ringCatSheaf.obj.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op r)
    rw [map_mul]
    congr 1
    exact ConcreteCategory.congr_hom (Y.ringCatSheaf.obj.map_comp
      (homOfLE (show U.unop ≤ ⊤ from le_top)).op i) r

set_option backward.isDefEq.respectTransparency false in
private theorem unitScalar_one (Y : Scheme) :
    unitScalar (Y := Y) 1 = 𝟙 (schemeUnit Y) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  change (Y.ringCatSheaf.obj.obj U : Type) at b
  change b * (Y.ringCatSheaf.obj.map
    (homOfLE (show U.unop ≤ ⊤ from le_top)).op).hom 1 = b
  rw [map_one, mul_one]

set_option backward.isDefEq.respectTransparency false in
private theorem unitScalar_mul {Y : Scheme}
    (r t : Y.ringCatSheaf.obj.obj (op ⊤)) :
    unitScalar r ≫ unitScalar t = unitScalar (r * t) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  change (Y.ringCatSheaf.obj.obj U : Type) at b
  change (b * (Y.ringCatSheaf.obj.map
    (homOfLE (show U.unop ≤ ⊤ from le_top)).op).hom r) *
      (Y.ringCatSheaf.obj.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op).hom t =
    b * (Y.ringCatSheaf.obj.map
      (homOfLE (show U.unop ≤ ⊤ from le_top)).op).hom (r * t)
  rw [map_mul, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem unitScalar_naturality {Y Z : Scheme} (g : Y ⟶ Z)
    (r : Z.ringCatSheaf.obj.obj (op ⊤)) :
    unitScalar r ≫ SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom =
      SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward g).map (unitScalar (g.appTop.hom r)) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext b
  change Γ(Z, ⊤) at r
  change Γ(Z, U) at b
  change (g.app U).hom (b * (Z.presheaf.map
      (homOfLE (show U ≤ ⊤ from le_top)).op).hom r) =
    (g.app U).hom b * (Y.presheaf.map
      (homOfLE (show g ⁻¹ᵁ U ≤ ⊤ from le_top)).op).hom (g.appTop.hom r)
  rw [map_mul]
  congr 1
  exact ConcreteCategory.congr_hom (g.naturality
    (homOfLE (show U ≤ ⊤ from le_top)).op) r

set_option backward.isDefEq.respectTransparency false in
private def unitScalarIso {Y : Scheme} (r : (Y.ringCatSheaf.obj.obj (op ⊤))ˣ) :
    schemeUnit Y ≅ schemeUnit Y where
  hom := unitScalar (r : Y.ringCatSheaf.obj.obj (op ⊤))
  inv := unitScalar (↑r⁻¹ : Y.ringCatSheaf.obj.obj (op ⊤))
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    change (Y.ringCatSheaf.obj.obj U : Type) at b
    change (b * Y.ringCatSheaf.obj.map
      (homOfLE (show U.unop ≤ ⊤ from le_top)).op (r : Y.ringCatSheaf.obj.obj (op ⊤))) *
        Y.ringCatSheaf.obj.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
          (↑r⁻¹ : Y.ringCatSheaf.obj.obj (op ⊤)) = b
    rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    change (Y.ringCatSheaf.obj.obj U : Type) at b
    change (b * Y.ringCatSheaf.obj.map
      (homOfLE (show U.unop ≤ ⊤ from le_top)).op (↑r⁻¹ : Y.ringCatSheaf.obj.obj (op ⊤))) *
        Y.ringCatSheaf.obj.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
          (r : Y.ringCatSheaf.obj.obj (op ⊤)) = b
    rw [mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]

/-- Multiplication by a pulled-back transition character on the unit sheaf. -/
def lineCharacterScalar {Y : Scheme} (c d : F.Cone)
    (g : Y ⟶ F.schemeGlueData.V (c, d)) :
    SheafOfModules.unit Y.ringCatSheaf ⟶ SheafOfModules.unit Y.ringCatSheaf :=
  unitScalar (F.lineCharacterSection a c d g)

set_option backward.isDefEq.respectTransparency false in
theorem lineCharacterScalar_naturality {Y Z : Scheme} (c d : F.Cone)
    (g : Y ⟶ Z) (h : Z ⟶ F.schemeGlueData.V (c, d)) :
    F.lineCharacterScalar a c d h ≫
        SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom =
      SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward g).map (F.lineCharacterScalar a c d (g ≫ h)) := by
  simpa only [lineCharacterScalar, lineCharacterSection, lineSectionMap_precomp,
    RingHom.comp_apply] using unitScalar_naturality g (F.lineCharacterSection a c d h)

set_option backward.isDefEq.respectTransparency false in
theorem lineCharacterScalar_cocycle {Y : Scheme} (c d e : F.Cone)
    (u : Y ⟶ F.schemeGlueData.V (c, d))
    (v : Y ⟶ F.schemeGlueData.V (c, e))
    (w : Y ⟶ F.schemeGlueData.V (d, e))
    (huv : u ≫ F.schemeGlueData.f c d = v ≫ F.schemeGlueData.f c e)
    (huw : w ≫ F.schemeGlueData.f d e =
      u ≫ F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c) :
    F.lineCharacterScalar a c d u ≫ F.lineCharacterScalar a d e w =
      F.lineCharacterScalar a c e v :=
  (unitScalar_mul _ _).trans
    (congrArg unitScalar (F.lineCharacterSection_cocycle a c d e u v w huv huw))

theorem lineTripleScalar_cocycle (c d e : F.Cone) :
    F.lineCharacterScalar a c d (pullback.fst _ _) ≫
        F.lineCharacterScalar a d e (F.schemeGlueData.t' c d e ≫ pullback.fst _ _) =
      F.lineCharacterScalar a c e (pullback.snd _ _) :=
  (unitScalar_mul _ _).trans (congrArg unitScalar (F.lineTripleCharacter_cocycle a c d e))

/-- Coefficients on chart `c`, pushed to the glued toric scheme. -/
def lineCoefficientSheaf (c : F.Cone) : F.schemeGlueData.glued.Modules :=
  (Scheme.Modules.pushforward (F.schemeGlueData.ι c)).obj
    (SheafOfModules.unit (F.schemeGlueData.U c).ringCatSheaf)

/-- The morphism from the overlap scheme to the glued scheme. -/
def lineOverlapMap (c d : F.Cone) : F.schemeGlueData.V (c, d) ⟶ F.schemeGlueData.glued :=
  F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c

/-- Coefficients on a pairwise overlap, pushed to the glued toric scheme. -/
def lineOverlapSheaf (c d : F.Cone) : F.schemeGlueData.glued.Modules :=
  (Scheme.Modules.pushforward (F.lineOverlapMap c d)).obj
    (SheafOfModules.unit (F.schemeGlueData.V (c, d)).ringCatSheaf)

/-- Restriction of the coefficient in frame `c` to the overlap. -/
def lineLeftRestriction (c d : F.Cone) :
    F.lineCoefficientSheaf c ⟶ F.lineOverlapSheaf c d :=
  (Scheme.Modules.pushforward (F.schemeGlueData.ι c)).map
    (SheafOfModules.unitToPushforwardObjUnit (F.schemeGlueData.f c d).toRingCatSheafHom) ≫
      (Scheme.Modules.pushforwardComp (F.schemeGlueData.f c d)
        (F.schemeGlueData.ι c)).hom.app _

/-- Restriction from frame `d`, including the Laurent coordinate change. -/
def lineRightRestriction (c d : F.Cone) :
    F.lineCoefficientSheaf d ⟶ F.lineOverlapSheaf c d :=
  (Scheme.Modules.pushforward (F.schemeGlueData.ι d)).map
    (SheafOfModules.unitToPushforwardObjUnit
      (F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c).toRingCatSheafHom) ≫
    (Scheme.Modules.pushforwardComp (F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c)
      (F.schemeGlueData.ι d)).hom.app _ ≫
    (Scheme.Modules.pushforwardCongr (by
      simpa only [Category.assoc, lineOverlapMap] using
        F.schemeGlueData.glue_condition c d)).hom.app _

set_option backward.isDefEq.respectTransparency false in
theorem lineRightRestriction_app (c d : F.Cone) (U : F.schemeGlueData.glued.Opens)
    (b : Γ(F.schemeGlueData.U d, F.schemeGlueData.ι d ⁻¹ᵁ U)) :
    (F.lineRightRestriction c d).app U b =
      ((F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c).appLE
        (F.schemeGlueData.ι d ⁻¹ᵁ U) ((F.lineOverlapMap c d) ⁻¹ᵁ U)
        (by rw [← Scheme.Hom.comp_preimage];
            exact le_of_eq (congrArg (fun g => g ⁻¹ᵁ U)
              (F.schemeGlueData.glue_condition c d).symm))).hom b := by
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem lineRightRestriction_self (c : F.Cone) :
    F.lineRightRestriction c c = F.lineLeftRestriction c c := by
  apply Scheme.Modules.hom_ext
  intro U
  ext b
  rw [F.lineRightRestriction_app]
  have ht : F.schemeGlueData.t c c ≫ F.schemeGlueData.f c c =
      F.schemeGlueData.f c c := by rw [F.schemeGlueData.t_id, Category.id_comp]
  have hh : (F.schemeGlueData.t c c ≫ F.schemeGlueData.f c c).appLE
      (F.schemeGlueData.ι c ⁻¹ᵁ U) ((F.lineOverlapMap c c) ⁻¹ᵁ U)
      (by rw [ht]; exact le_rfl) =
      (F.schemeGlueData.f c c).appLE
      (F.schemeGlueData.ι c ⁻¹ᵁ U) ((F.lineOverlapMap c c) ⁻¹ᵁ U) le_rfl := by
    congr 1
  rw [hh]
  rfl

/-- Multiplication by the coefficient character on the overlap. -/
def lineOverlapScalar (c d : F.Cone) :
    F.lineOverlapSheaf c d ⟶ F.lineOverlapSheaf c d :=
  (Scheme.Modules.pushforward (F.lineOverlapMap c d)).map
    (unitScalar ((Scheme.ΓSpecIso
      (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv.hom
        (F.lineOverlapCharacter a c d)))

set_option backward.isDefEq.respectTransparency false in
instance isIso_lineOverlapScalar (c d : F.Cone) :
    IsIso (F.lineOverlapScalar a c d) := by
  have hu : IsUnit (((Scheme.ΓSpecIso
      (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv.hom
        (F.lineOverlapCharacter a c d)) :
      (F.schemeGlueData.V (c, d)).ringCatSheaf.obj.obj (op ⊤)) :=
    (F.isUnit_lineOverlapCharacter a c d).map
    (Scheme.ΓSpecIso
      (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv.hom
  obtain ⟨u, hu⟩ := hu
  let e := (Scheme.Modules.pushforward (F.lineOverlapMap c d)).mapIso
    (unitScalarIso (Y := F.schemeGlueData.V (c, d)) u)
  have he : F.lineOverlapScalar a c d = e.hom := by
    change (Scheme.Modules.pushforward (F.lineOverlapMap c d)).map (unitScalar _) =
      (Scheme.Modules.pushforward (F.lineOverlapMap c d)).map
        (unitScalar (Y := F.schemeGlueData.V (c, d)) u.val)
    rw [hu]
  exact ⟨⟨e.inv, by rw [he]; exact e.hom_inv_id, by rw [he]; exact e.inv_hom_id⟩⟩

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem lineOverlapScalar_self (c : F.Cone) : F.lineOverlapScalar a c c = 𝟙 _ := by
  simp only [lineOverlapScalar, lineOverlapCharacter, supportCharacter_self, map_one,
    unitScalar_one (F.schemeGlueData.V (c, c))]
  exact (Scheme.Modules.pushforward (F.lineOverlapMap c c)).map_id _

private def lineCompatibilityMap :
    (∏ᶜ fun c => F.lineCoefficientSheaf c) ⟶
      ∏ᶜ fun cd : F.Cone × F.Cone => F.lineOverlapSheaf cd.1 cd.2 :=
  Pi.lift fun cd =>
    Pi.π (fun c => F.lineCoefficientSheaf c) cd.1 ≫ F.lineLeftRestriction cd.1 cd.2 -
      Pi.π (fun c => F.lineCoefficientSheaf c) cd.2 ≫
        F.lineRightRestriction cd.1 cd.2 ≫ F.lineOverlapScalar a cd.1 cd.2

/-- Compatible chart coefficients, as a kernel in sheaves of modules. -/
abbrev lineSheaf : F.schemeGlueData.glued.Modules :=
  kernel (F.lineCompatibilityMap a)

/-- Projection of a compatible tuple to its coefficient on chart `c`. -/
def lineCoefficientProjection (c : F.Cone) :
    F.lineSheaf a ⟶ F.lineCoefficientSheaf c :=
  kernel.ι (F.lineCompatibilityMap a) ≫ Pi.π (fun c => F.lineCoefficientSheaf c) c

/-- The chart coefficient map obtained from projection by restriction adjunction. -/
def lineChartCoefficientMap (c : F.Cone) :
    (F.lineSheaf a).restrict (F.schemeGlueData.ι c) ⟶
      SheafOfModules.unit (F.schemeGlueData.U c).ringCatSheaf :=
  ((Scheme.Modules.restrictAdjunction (F.schemeGlueData.ι c)).homEquiv _ _).symm
    (F.lineCoefficientProjection a c)

@[simp]
theorem lineChartCoefficientMap_projection (c : F.Cone) :
    (Scheme.Modules.restrictAdjunction (F.schemeGlueData.ι c)).homEquiv _ _
        (F.lineChartCoefficientMap a c) = F.lineCoefficientProjection a c :=
  Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
theorem lineCoefficientProjection_compatibility (c d : F.Cone) :
    F.lineCoefficientProjection a c ≫ F.lineLeftRestriction c d =
      F.lineCoefficientProjection a d ≫
        F.lineRightRestriction c d ≫ F.lineOverlapScalar a c d := by
  have h : kernel.ι (F.lineCompatibilityMap a) ≫
      (F.lineCompatibilityMap a ≫
        Pi.π (fun cd : F.Cone × F.Cone => F.lineOverlapSheaf cd.1 cd.2) (c, d)) = 0 := by
    rw [← Category.assoc, kernel.condition]
    exact Limits.zero_comp
  apply sub_eq_zero.mp
  simpa only [lineCompatibilityMap, Category.assoc, Pi.lift_comp_π,
    Preadditive.comp_sub, lineCoefficientProjection] using h

set_option backward.isDefEq.respectTransparency false in
/-- A compatible family of sheaf morphisms determines a section of the kernel sheaf. -/
def lineSheafLift {M : F.schemeGlueData.glued.Modules}
    (b : ∀ c, M ⟶ F.lineCoefficientSheaf c)
    (hb : ∀ c d, b c ≫ F.lineLeftRestriction c d =
      b d ≫ F.lineRightRestriction c d ≫ F.lineOverlapScalar a c d) :
    M ⟶ F.lineSheaf a :=
  kernel.lift (F.lineCompatibilityMap a) (Pi.lift b) (by
    apply Pi.hom_ext
    intro cd
    simp only [lineCompatibilityMap, Category.assoc, Pi.lift_comp_π,
      Preadditive.comp_sub, Pi.lift_comp_π_assoc, Limits.zero_comp, sub_eq_zero]
    exact hb cd.1 cd.2)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem lineSheafLift_projection {M : F.schemeGlueData.glued.Modules}
    (b : ∀ c, M ⟶ F.lineCoefficientSheaf c)
    (hb : ∀ c d, b c ≫ F.lineLeftRestriction c d =
      b d ≫ F.lineRightRestriction c d ≫ F.lineOverlapScalar a c d) (c : F.Cone) :
    F.lineSheafLift a b hb ≫ F.lineCoefficientProjection a c = b c := by
  unfold lineSheafLift lineCoefficientProjection
  rw [← Category.assoc, kernel.lift_ι, Pi.lift_comp_π]

theorem lineSheaf_hom_ext {M : F.schemeGlueData.glued.Modules}
    {g h : M ⟶ F.lineSheaf a}
    (he : ∀ c, g ≫ F.lineCoefficientProjection a c =
      h ≫ F.lineCoefficientProjection a c) : g = h := by
  apply (cancel_mono (kernel.ι (F.lineCompatibilityMap a))).mp
  apply Pi.hom_ext
  intro c
  exact he c

instance lineOverlap_isOpenImmersion (c d : F.Cone) :
    IsOpenImmersion (F.schemeGlueData.f c d) := F.schemeGlueData.f_open c d

set_option backward.isDefEq.respectTransparency false in
lemma lineOverlapRange (c d : F.Cone) :
    (F.schemeGlueData.f d c).opensRange =
      F.schemeGlueData.ι d ⁻¹ᵁ (F.schemeGlueData.ι c).opensRange := by
  let e := (F.schemeGlueData.vPullbackConeIsLimit d c).conePointUniqueUpToIso
    (pullback.isLimit (F.schemeGlueData.ι d) (F.schemeGlueData.ι c))
  have he : e.hom ≫ pullback.fst _ _ = F.schemeGlueData.f d c :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.left
  calc
    (F.schemeGlueData.f d c).opensRange = (e.hom ≫ pullback.fst _ _).opensRange := by
      simp only [he]
    _ = (pullback.fst (F.schemeGlueData.ι d) (F.schemeGlueData.ι c)).opensRange :=
      Scheme.Hom.opensRange_comp_of_isIso _ _
    _ = _ := Scheme.Hom.opensRange_pullbackFst _ _

set_option backward.isDefEq.respectTransparency false in
lemma lineLeftRestriction_local_isIso (c d : F.Cone) :
    IsIso ((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
      (F.lineLeftRestriction d c)) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro U
  have hU : F.schemeGlueData.ι d ⁻¹ᵁ (F.schemeGlueData.ι c ''ᵁ U) ≤
      (F.schemeGlueData.f d c).opensRange := by
    rw [F.lineOverlapRange]
    intro x hx
    exact (F.schemeGlueData.ι c).image_le_opensRange U hx
  have := (F.schemeGlueData.f d c).isIso_app _ hU
  change IsIso ((forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat).map
    ((F.schemeGlueData.f d c).app
      (F.schemeGlueData.ι d ⁻¹ᵁ (F.schemeGlueData.ι c ''ᵁ U))))
  infer_instance

/-- Transport a coefficient on chart `c` to its intersection with chart `d`. -/
def lineLocalCoefficientExtension (c d : F.Cone) :
    (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).obj (F.lineCoefficientSheaf c) ⟶
      (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).obj (F.lineCoefficientSheaf d) := by
  have := F.lineLeftRestriction_local_isIso c d
  exact (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
      (F.lineRightRestriction d c ≫ F.lineOverlapScalar a d c) ≫
    inv ((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
      (F.lineLeftRestriction d c))

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem lineLocalCoefficientExtension_restriction (c d : F.Cone) :
    F.lineLocalCoefficientExtension a c d ≫
        (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
          (F.lineLeftRestriction d c) =
      (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
        (F.lineRightRestriction d c ≫ F.lineOverlapScalar a d c) := by
  have := F.lineLeftRestriction_local_isIso c d
  simp only [lineLocalCoefficientExtension, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem lineCoefficientProjection_local_factor (c d : F.Cone) :
    (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
        (F.lineCoefficientProjection a d) =
      (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
          (F.lineCoefficientProjection a c) ≫ F.lineLocalCoefficientExtension a c d := by
  have := F.lineLeftRestriction_local_isIso c d
  apply (cancel_mono ((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
    (F.lineLeftRestriction d c))).mp
  rw [Category.assoc, F.lineLocalCoefficientExtension_restriction]
  simp only [← Functor.map_comp]
  exact congrArg (fun g => (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map g)
    (F.lineCoefficientProjection_compatibility a d c)

private lemma lineRestriction_preservesLimits (c : F.Cone) :
    PreservesLimits (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)) := by
  let T := Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)
  let G := Scheme.Modules.toPresheaf (F.schemeGlueData.U c)
  have : PreservesLimits (T ⋙ G) := by
    change PreservesLimits (Scheme.Modules.toPresheaf F.schemeGlueData.glued ⋙
      (Functor.whiskeringLeft _ _ _).obj (F.schemeGlueData.ι c).opensFunctor.op)
    have : PreservesLimits ((Functor.whiskeringLeft _ _ AddCommGrpCat.{0}).obj
        (F.schemeGlueData.ι c).opensFunctor.op) :=
      ⟨fun {J} _ => whiskeringLeft_preservesLimitsOfShape J _⟩
    exact comp_preservesLimits _ _
  have : ReflectsLimits G := by
    apply reflectsLimits_of_reflectsIsomorphisms
  exact preservesLimits_of_reflects_of_preserves T G
set_option backward.isDefEq.respectTransparency false in
instance lineCoefficientProjection_local_mono (c : F.Cone) :
    Mono ((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
      (F.lineCoefficientProjection a c)) := by
  let T := Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)
  have : PreservesLimits T := F.lineRestriction_preservesLimits c
  constructor
  intro M g h he
  have hcoeff : ∀ d, g ≫ T.map (F.lineCoefficientProjection a d) =
      h ≫ T.map (F.lineCoefficientProjection a d) := by
    intro d
    rw [F.lineCoefficientProjection_local_factor a c d]
    simpa only [Category.assoc] using congrArg
      (fun k => k ≫ F.lineLocalCoefficientExtension a c d) he
  apply (cancel_mono (T.map (kernel.ι _))).mp
  apply (isLimitOfPreserves T (limit.isLimit
    (Discrete.functor (fun d => F.lineCoefficientSheaf d)))).hom_ext
  intro ⟨d⟩
  change g ≫ T.map (kernel.ι _) ≫ T.map (Pi.π _ d) =
    h ≫ T.map (kernel.ι _) ≫ T.map (Pi.π _ d)
  simpa only [Category.assoc, ← Functor.map_comp, lineCoefficientProjection] using hcoeff d

set_option backward.isDefEq.respectTransparency false in
instance lineChartCoefficientMap_mono (c : F.Cone) : Mono (F.lineChartCoefficientMap a c) := by
  change Mono ((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
      (F.lineCoefficientProjection a c) ≫
    (Scheme.Modules.restrictAdjunction (F.schemeGlueData.ι c)).counit.app _)
  infer_instance

@[simp]
theorem lineLocalCoefficientExtension_self (c : F.Cone) :
    F.lineLocalCoefficientExtension a c c = 𝟙 _ := by
  have := F.lineLeftRestriction_local_isIso c c
  simp only [lineLocalCoefficientExtension, F.lineRightRestriction_self,
    F.lineOverlapScalar_self, Category.comp_id, IsIso.hom_inv_id]

set_option backward.isDefEq.respectTransparency false in
private def lineCommonChartMap (c d e : F.Cone) (U : (F.schemeGlueData.U c).Opens) :
    ((F.lineOverlapMap d e) ⁻¹ᵁ (F.schemeGlueData.ι c ''ᵁ U)).toScheme ⟶
      F.schemeGlueData.U c :=
  IsOpenImmersion.lift (F.schemeGlueData.ι c)
    (((F.lineOverlapMap d e) ⁻¹ᵁ (F.schemeGlueData.ι c ''ᵁ U)).ι ≫ F.lineOverlapMap d e)
    (by
      rintro _ ⟨x, rfl⟩
      exact (F.schemeGlueData.ι c).image_le_opensRange U x.property)
set_option backward.isDefEq.respectTransparency false in
private lemma lineCommonChartMap_fac (c d e : F.Cone) (U : (F.schemeGlueData.U c).Opens) :
    F.lineCommonChartMap c d e U ≫ F.schemeGlueData.ι c =
      ((F.lineOverlapMap d e) ⁻¹ᵁ (F.schemeGlueData.ι c ''ᵁ U)).ι ≫ F.lineOverlapMap d e :=
  IsOpenImmersion.lift_fac _ _ _
theorem lineLeftRestriction_app (c d : F.Cone) (W : F.schemeGlueData.glued.Opens)
    (b : Γ(F.schemeGlueData.U c, F.schemeGlueData.ι c ⁻¹ᵁ W)) :
    (F.lineLeftRestriction c d).app W b =
      (F.schemeGlueData.f c d).app (F.schemeGlueData.ι c ⁻¹ᵁ W) b := rfl

theorem lineOverlapScalar_app (c d : F.Cone) (W : F.schemeGlueData.glued.Opens)
    (b : Γ(F.schemeGlueData.V (c, d), F.lineOverlapMap c d ⁻¹ᵁ W)) :
    (F.lineOverlapScalar a c d).app W b = b *
      ((F.schemeGlueData.V (c, d)).presheaf.map (homOfLE
        (show F.lineOverlapMap c d ⁻¹ᵁ W ≤ ⊤ from le_top)).op).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv.hom
          (F.lineOverlapCharacter a c d)) := rfl

private lemma linePullCharacter {Y : Scheme} (c d : F.Cone)
    (g : Y ⟶ F.schemeGlueData.V (c, d)) (W : F.schemeGlueData.glued.Opens)
    (hg : ⊤ ≤ g ⁻¹ᵁ (F.lineOverlapMap c d ⁻¹ᵁ W)) :
    (g.appLE (F.lineOverlapMap c d ⁻¹ᵁ W) ⊤ hg).hom
      (((F.schemeGlueData.V (c, d)).presheaf.map (homOfLE
        (show F.lineOverlapMap c d ⁻¹ᵁ W ≤ ⊤ from le_top)).op).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv.hom
          (F.lineOverlapCharacter a c d))) = F.lineCharacterSection a c d g := by
  change (((F.schemeGlueData.V (c, d)).presheaf.map (homOfLE
      (show F.lineOverlapMap c d ⁻¹ᵁ W ≤ ⊤ from le_top)).op ≫
      g.appLE (F.lineOverlapMap c d ⁻¹ᵁ W) ⊤ hg).hom)
    ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv.hom
      (F.lineOverlapCharacter a c d)) = _
  rw [Scheme.Hom.map_appLE]
  change ((g.appTop ≫ Y.presheaf.map (𝟙 (op ⊤))).hom) _ = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

private lemma lineComposeSections {X Y Z : Scheme} (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z)
    (hk : g ≫ h = k) (A : Z.Opens) (B : Y.Opens)
    (e₁ : B ≤ h ⁻¹ᵁ A) (e₂ : ⊤ ≤ g ⁻¹ᵁ B) (e₃ : ⊤ ≤ k ⁻¹ᵁ A) :
    h.appLE A B e₁ ≫ g.appLE B ⊤ e₂ = k.appLE A ⊤ e₃ := by
  rw [Scheme.Hom.appLE_comp_appLE]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private lemma linePullPair {Y : Scheme} (c d : F.Cone) (W : F.schemeGlueData.glued.Opens)
    (bc : Γ(F.schemeGlueData.U c, F.schemeGlueData.ι c ⁻¹ᵁ W))
    (bd : Γ(F.schemeGlueData.U d, F.schemeGlueData.ι d ⁻¹ᵁ W))
    (h : (F.lineLeftRestriction c d).app W bc =
      (F.lineOverlapScalar a c d).app W ((F.lineRightRestriction c d).app W bd))
    (g : Y ⟶ F.schemeGlueData.V (c, d))
    (gc : Y ⟶ F.schemeGlueData.U c) (gd : Y ⟶ F.schemeGlueData.U d)
    (hc : g ≫ F.schemeGlueData.f c d = gc)
    (hd : g ≫ F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c = gd)
    (hg : ⊤ ≤ g ⁻¹ᵁ (F.lineOverlapMap c d ⁻¹ᵁ W))
    (egc : ⊤ ≤ gc ⁻¹ᵁ (F.schemeGlueData.ι c ⁻¹ᵁ W))
    (egd : ⊤ ≤ gd ⁻¹ᵁ (F.schemeGlueData.ι d ⁻¹ᵁ W)) :
    (gc.appLE (F.schemeGlueData.ι c ⁻¹ᵁ W) ⊤ egc).hom bc =
      (gd.appLE (F.schemeGlueData.ι d ⁻¹ᵁ W) ⊤ egd).hom bd *
        F.lineCharacterSection a c d g := by
  rw [F.lineLeftRestriction_app, F.lineOverlapScalar_app, F.lineRightRestriction_app] at h
  have h' := congrArg (g.appLE (F.lineOverlapMap c d ⁻¹ᵁ W) ⊤ hg).hom h
  rw [map_mul, F.linePullCharacter] at h'
  have hl : (F.schemeGlueData.f c d).app (F.schemeGlueData.ι c ⁻¹ᵁ W) ≫
      g.appLE (F.lineOverlapMap c d ⁻¹ᵁ W) ⊤ hg =
      gc.appLE (F.schemeGlueData.ι c ⁻¹ᵁ W) ⊤ egc := by
    rw [Scheme.Hom.app_eq_appLE]
    exact lineComposeSections _ _ _ hc _ _ _ _ _
  have hr (hh) : (F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c).appLE
      (F.schemeGlueData.ι d ⁻¹ᵁ W) (F.lineOverlapMap c d ⁻¹ᵁ W) hh ≫
      g.appLE (F.lineOverlapMap c d ⁻¹ᵁ W) ⊤ hg =
      gd.appLE (F.schemeGlueData.ι d ⁻¹ᵁ W) ⊤ egd :=
    lineComposeSections _ _ _ hd _ _ _ _ _
  change ((F.schemeGlueData.f c d).app _ ≫ g.appLE _ _ hg).hom bc =
    (((F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c).appLE _ _ _ ≫
      g.appLE _ _ hg).hom bd) * F.lineCharacterSection a c d g at h'
  exact (ConcreteCategory.congr_hom hl bc).symm.trans
    (h'.trans (congrArg (fun x => x * F.lineCharacterSection a c d g)
      (ConcreteCategory.congr_hom (hr _) bd)))

private lemma lineCoefficient_cocycle {A : Type} [CommRing A] (x y z α β γ : A)
    (hx : x = z * γ) (hy : y = z * β) (hc : α * β = γ) : x = y * α := by
  rw [hx, hy, ← hc]
  ring

set_option backward.isDefEq.respectTransparency false in
theorem lineLocalCoefficientExtension_compatibility (c d e : F.Cone) :
    F.lineLocalCoefficientExtension a c d ≫
        (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
          (F.lineLeftRestriction d e) =
      F.lineLocalCoefficientExtension a c e ≫
        (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
          (F.lineRightRestriction d e ≫ F.lineOverlapScalar a d e) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext b
  have hd := ConcreteCategory.congr_hom (congrArg
    (fun h => h.app U) (F.lineLocalCoefficientExtension_restriction a c d)) b
  have he := ConcreteCategory.congr_hom (congrArg
    (fun h => h.app U) (F.lineLocalCoefficientExtension_restriction a c e)) b
  simp only [Scheme.Modules.Hom.comp_app, AddCommGrpCat.coe_comp,
    Function.comp_apply] at hd he ⊢
  let W := F.schemeGlueData.ι c ''ᵁ U
  let V := F.lineOverlapMap d e ⁻¹ᵁ W
  let j : V.toScheme ⟶ F.schemeGlueData.V (d, e) := V.ι
  let gc := F.lineCommonChartMap c d e U
  let gd := j ≫ F.schemeGlueData.f d e
  let ge := j ≫ F.schemeGlueData.t d e ≫ F.schemeGlueData.f e d
  have hdg : gd ≫ F.schemeGlueData.ι d = gc ≫ F.schemeGlueData.ι c := by
    rw [F.lineCommonChartMap_fac]
    rfl
  have heg : ge ≫ F.schemeGlueData.ι e = gc ≫ F.schemeGlueData.ι c := by
    rw [F.lineCommonChartMap_fac]
    dsimp only [ge]
    rw [Category.assoc, Category.assoc, F.schemeGlueData.glue_condition]
    rfl
  let u := (F.schemeGlueData.vPullbackConeIsLimit d c).lift
    (PullbackCone.mk gd gc hdg)
  let v := (F.schemeGlueData.vPullbackConeIsLimit e c).lift
    (PullbackCone.mk ge gc heg)
  have hu₁ : u ≫ F.schemeGlueData.f d c = gd :=
    (F.schemeGlueData.vPullbackConeIsLimit d c).fac _ WalkingCospan.left
  have hu₂ : u ≫ F.schemeGlueData.t d c ≫ F.schemeGlueData.f c d = gc :=
    (F.schemeGlueData.vPullbackConeIsLimit d c).fac _ WalkingCospan.right
  have hv₁ : v ≫ F.schemeGlueData.f e c = ge :=
    (F.schemeGlueData.vPullbackConeIsLimit e c).fac _ WalkingCospan.left
  have hv₂ : v ≫ F.schemeGlueData.t e c ≫ F.schemeGlueData.f c e = gc :=
    (F.schemeGlueData.vPullbackConeIsLimit e c).fac _ WalkingCospan.right
  have hchi := F.lineCharacterSection_cocycle a d e c j u v hu₁.symm hv₁
  let bc : Γ(F.schemeGlueData.U c, F.schemeGlueData.ι c ⁻¹ᵁ W) := b
  let bd : Γ(F.schemeGlueData.U d, F.schemeGlueData.ι d ⁻¹ᵁ W) :=
    (F.lineLocalCoefficientExtension a c d).app U b
  let be : Γ(F.schemeGlueData.U e, F.schemeGlueData.ι e ⁻¹ᵁ W) :=
    (F.lineLocalCoefficientExtension a c e).app U b
  change (F.lineLeftRestriction d c).app W bd =
    (F.lineOverlapScalar a d c).app W ((F.lineRightRestriction d c).app W bc) at hd
  change (F.lineLeftRestriction e c).app W be =
    (F.lineOverlapScalar a e c).app W ((F.lineRightRestriction e c).app W bc) at he
  have hud : ⊤ ≤ u ⁻¹ᵁ (F.lineOverlapMap d c ⁻¹ᵁ W) := by
    change ⊤ ≤ (u ≫ F.schemeGlueData.f d c ≫ F.schemeGlueData.ι d) ⁻¹ᵁ W
    rw [← Category.assoc, hu₁]
    intro x hx
    exact x.property
  have hve : ⊤ ≤ v ⁻¹ᵁ (F.lineOverlapMap e c ⁻¹ᵁ W) := by
    change ⊤ ≤ (v ≫ F.schemeGlueData.f e c ≫ F.schemeGlueData.ι e) ⁻¹ᵁ W
    rw [← Category.assoc, hv₁, heg, ← hdg]
    intro x hx
    exact x.property
  have hgd : ⊤ ≤ gd ⁻¹ᵁ (F.schemeGlueData.ι d ⁻¹ᵁ W) := by
    intro x hx
    exact x.property
  have hge : ⊤ ≤ ge ⁻¹ᵁ (F.schemeGlueData.ι e ⁻¹ᵁ W) := by
    change ⊤ ≤ (ge ≫ F.schemeGlueData.ι e) ⁻¹ᵁ W
    rw [heg, ← hdg]
    exact hgd
  have hgc : ⊤ ≤ gc ⁻¹ᵁ (F.schemeGlueData.ι c ⁻¹ᵁ W) := by
    change ⊤ ≤ (gc ≫ F.schemeGlueData.ι c) ⁻¹ᵁ W
    rw [← hdg]
    exact hgd
  have hd' := F.linePullPair a d c W bd bc hd u gd gc hu₁ hu₂ hud hgd hgc
  have he' := F.linePullPair a e c W be bc he v ge gc hv₁ hv₂ hve hge hgc
  have hj : ⊤ ≤ j ⁻¹ᵁ V := by intro x hx; exact x.property
  have hjtop : j.appLE V ⊤ hj = V.topIso.inv := by
    dsimp only [j]
    rw [Scheme.Opens.ι_appLE]
    rfl
  have hjiso : IsIso (j.appLE V ⊤ hj) := by rw [hjtop]; infer_instance
  change (F.lineLeftRestriction d e).app W bd =
    (F.lineOverlapScalar a d e).app W ((F.lineRightRestriction d e).app W be)
  rw [F.lineLeftRestriction_app, F.lineOverlapScalar_app, F.lineRightRestriction_app]
  apply (ConcreteCategory.bijective_of_isIso (j.appLE V ⊤ hj)).1
  rw [map_mul, F.linePullCharacter]
  have hdl : (F.schemeGlueData.f d e).app (F.schemeGlueData.ι d ⁻¹ᵁ W) ≫
      j.appLE V ⊤ hj = gd.appLE (F.schemeGlueData.ι d ⁻¹ᵁ W) ⊤ hgd := by
    rw [Scheme.Hom.app_eq_appLE]
    exact lineComposeSections _ _ _ rfl _ _ _ _ _
  have hdr (hh) : (F.schemeGlueData.t d e ≫ F.schemeGlueData.f e d).appLE
      (F.schemeGlueData.ι e ⁻¹ᵁ W) V hh ≫ j.appLE V ⊤ hj =
      ge.appLE (F.schemeGlueData.ι e ⁻¹ᵁ W) ⊤ hge :=
    lineComposeSections _ _ _ rfl _ _ _ _ _
  change ((F.schemeGlueData.f d e).app _ ≫ j.appLE V ⊤ hj).hom bd =
    (((F.schemeGlueData.t d e ≫ F.schemeGlueData.f e d).appLE _ V _ ≫
      j.appLE V ⊤ hj).hom be) * F.lineCharacterSection a d e j
  calc
    _ = (gd.appLE _ ⊤ hgd).hom bd := ConcreteCategory.congr_hom hdl bd
    _ = (ge.appLE _ ⊤ hge).hom be * F.lineCharacterSection a d e j := by
      exact lineCoefficient_cocycle _ _ _ _ _ _ hd' he' hchi
    _ = _ := congrArg (fun x => x * F.lineCharacterSection a d e j)
      (ConcreteCategory.congr_hom (hdr _) be).symm


set_option backward.isDefEq.respectTransparency false in
private def lineLocalLiftData (c : F.Cone) {M : (F.schemeGlueData.U c).Modules}
    (b : ∀ d, M ⟶ (F.lineCoefficientSheaf d).restrict (F.schemeGlueData.ι c))
    (hb : ∀ d e, b d ≫ (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
        (F.lineLeftRestriction d e) =
      b e ≫ (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
        (F.lineRightRestriction d e ≫ F.lineOverlapScalar a d e)) :
    {g : M ⟶ (F.lineSheaf a).restrict (F.schemeGlueData.ι c) //
      ∀ d, g ≫ (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
        (F.lineCoefficientProjection a d) = b d} := by
  let T := Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)
  have : PreservesLimits T := F.lineRestriction_preservesLimits c
  have : T.Additive := ⟨rfl⟩
  let P := fun d => F.lineCoefficientSheaf d
  let hp := isLimitOfPreserves T (limit.isLimit (Discrete.functor P))
  let cone : Limits.Cone (Discrete.functor P ⋙ T) :=
    { pt := M
      π :=
        { app := fun d => b d.as
          naturality := by
            rintro ⟨i⟩ ⟨j⟩ h
            obtain rfl := Discrete.eq_of_hom h
            simp } }
  let z := hp.lift cone
  have hz (d) : z ≫ T.map (Pi.π P d) = b d := hp.fac _ (Discrete.mk d)
  have hz₀ : z ≫ T.map (F.lineCompatibilityMap a) = 0 := by
    apply (isLimitOfPreserves T (limit.isLimit (Discrete.functor
      (fun de : F.Cone × F.Cone => F.lineOverlapSheaf de.1 de.2)))).hom_ext
    intro ⟨⟨d, e⟩⟩
    change (z ≫ T.map (F.lineCompatibilityMap a)) ≫ T.map (Pi.π _ (d, e)) = 0 ≫ _
    rw [Category.assoc, ← T.map_comp, lineCompatibilityMap, Pi.lift_comp_π, Limits.zero_comp]
    simp only [T.map_sub, T.map_comp, Preadditive.comp_sub]
    rw [← Category.assoc z (T.map (Pi.π P d)), hz,
      ← Category.assoc z (T.map (Pi.π P e)), hz]
    have hbe := hb d e
    change b d ≫ T.map (F.lineLeftRestriction d e) =
      b e ≫ T.map (F.lineRightRestriction d e ≫ F.lineOverlapScalar a d e) at hbe
    apply sub_eq_zero.mpr
    simpa only [T.map_comp, Category.assoc] using hbe
  let k := isLimitOfHasKernelOfPreservesLimit T (F.lineCompatibilityMap a)
  let g := KernelFork.IsLimit.lift' k z hz₀
  refine ⟨g.val, fun d => ?_⟩
  change g.val ≫ T.map (kernel.ι _ ≫ Pi.π P d) = b d
  have hg : g.val ≫ T.map (kernel.ι (F.lineCompatibilityMap a)) = z := g.property
  rw [T.map_comp, ← Category.assoc]
  exact (congrArg (fun h => h ≫ T.map (Pi.π P d)) hg).trans (hz d)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse coefficient map obtained by lifting the forced compatible family. -/
def lineChartCoefficientInverse (c : F.Cone) :
    SheafOfModules.unit (F.schemeGlueData.U c).ringCatSheaf ⟶
      (F.lineSheaf a).restrict (F.schemeGlueData.ι c) :=
  ((Scheme.Modules.restrictFunctorAdjCounitIso (F.schemeGlueData.ι c)).inv.app
    (SheafOfModules.unit (F.schemeGlueData.U c).ringCatSheaf)) ≫
      (F.lineLocalLiftData a c (fun d => F.lineLocalCoefficientExtension a c d)
        (F.lineLocalCoefficientExtension_compatibility a c)).val

set_option backward.isDefEq.respectTransparency false in
theorem lineChartCoefficientInverse_projection (c d : F.Cone) :
    F.lineChartCoefficientInverse a c ≫
        (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
          (F.lineCoefficientProjection a d) =
      ((Scheme.Modules.restrictFunctorAdjCounitIso (F.schemeGlueData.ι c)).inv.app
        (SheafOfModules.unit (F.schemeGlueData.U c).ringCatSheaf)) ≫
          F.lineLocalCoefficientExtension a c d := by
  unfold lineChartCoefficientInverse
  rw [Category.assoc, (F.lineLocalLiftData a c _ _).property]

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem lineChartCoefficientInverse_coefficientMap (c : F.Cone) :
    F.lineChartCoefficientInverse a c ≫ F.lineChartCoefficientMap a c = 𝟙 _ := by
  change F.lineChartCoefficientInverse a c ≫
    ((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
      (F.lineCoefficientProjection a c) ≫
        (Scheme.Modules.restrictAdjunction (F.schemeGlueData.ι c)).counit.app _) = 𝟙 _
  rw [← Category.assoc, F.lineChartCoefficientInverse_projection,
    F.lineLocalCoefficientExtension_self]
  let E := (Scheme.Modules.restrictFunctorAdjCounitIso (F.schemeGlueData.ι c)).app
    (SheafOfModules.unit (F.schemeGlueData.U c).ringCatSheaf)
  exact (congrArg (fun h => h ≫ E.hom) (Category.comp_id E.inv)).trans E.inv_hom_id

@[simp]
theorem lineChartCoefficientMap_coefficientInverse (c : F.Cone) :
    F.lineChartCoefficientMap a c ≫ F.lineChartCoefficientInverse a c = 𝟙 _ := by
  apply (cancel_mono (F.lineChartCoefficientMap a c)).mp
  calc
    _ = F.lineChartCoefficientMap a c ≫
        (F.lineChartCoefficientInverse a c ≫ F.lineChartCoefficientMap a c) := Category.assoc _ _ _
    _ = F.lineChartCoefficientMap a c ≫ 𝟙 _ :=
      congrArg (fun h => F.lineChartCoefficientMap a c ≫ h)
        (F.lineChartCoefficientInverse_coefficientMap a c)
    _ = _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- Coefficient projection trivializes the actual compatible-coefficient sheaf. -/
def lineChartTrivialization (c : F.Cone) :
    (F.lineSheaf a).restrict (F.schemeGlueData.ι c) ≅
      SheafOfModules.unit (F.schemeGlueData.U c).ringCatSheaf where
  hom := F.lineChartCoefficientMap a c
  inv := F.lineChartCoefficientInverse a c
  hom_inv_id := F.lineChartCoefficientMap_coefficientInverse a c
  inv_hom_id := F.lineChartCoefficientInverse_coefficientMap a c

set_option backward.isDefEq.respectTransparency false in
private def lineRangeTrivialization (c : F.Cone) :
    (F.lineSheaf a).restrict (F.schemeGlueData.ι c).opensRange.ι ≅
      SheafOfModules.unit (F.schemeGlueData.ι c).opensRange.toScheme.ringCatSheaf := by
  let U := (F.schemeGlueData.ι c).opensRange
  let E := IsOpenImmersion.isoOfRangeEq (F.schemeGlueData.ι c) U.ι
    (by rw [Scheme.Opens.range_ι]; rfl)
  have hE : E.inv ≫ F.schemeGlueData.ι c = U.ι :=
    IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
  exact ((Scheme.Modules.restrictFunctorCongr hE).symm.app (F.lineSheaf a)) ≪≫
    (Scheme.Modules.restrictFunctorComp E.inv (F.schemeGlueData.ι c)).app (F.lineSheaf a) ≪≫
    (Scheme.Modules.restrictFunctor E.inv).mapIso (F.lineChartTrivialization a c) ≪≫
    Scheme.Modules.restrictUnitIso E.inv

set_option backward.isDefEq.respectTransparency false in
private def lineOverTrivialization (c : F.Cone) :
    (F.lineSheaf a).over (F.schemeGlueData.ι c).opensRange ≅
      SheafOfModules.unit (F.schemeGlueData.glued.ringCatSheaf.over
        (F.schemeGlueData.ι c).opensRange) := by
  let U := (F.schemeGlueData.ι c).opensRange
  apply (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso
  exact (Scheme.Modules.overFunctorEquiv U).app (F.lineSheaf a) ≪≫
    F.lineRangeTrivialization a c ≪≫
    (TopologicalSpace.Opens.sheafOfModulesEquivOverUnit U
      F.schemeGlueData.glued.ringCatSheaf).symm

/-- One free generator on the open image of each chart. -/
def lineChartRankOneIso (c : F.Cone) :
    SheafOfModules.free (R := F.schemeGlueData.glued.ringCatSheaf.over
      (F.schemeGlueData.ι c).opensRange) PUnit ≅
      (F.lineSheaf a).over (F.schemeGlueData.ι c).opensRange :=
  coproductUniqueIso (fun _ : PUnit => SheafOfModules.unit _) ≪≫
    (F.lineOverTrivialization a c).symm

set_option backward.isDefEq.respectTransparency false in
private def lineChartGenerators (c : F.Cone) :
    ((F.lineSheaf a).over (F.schemeGlueData.ι c).opensRange).GeneratingSections :=
  (SheafOfModules.free.generatingSections PUnit).ofEpi (F.lineChartRankOneIso a c).hom

set_option backward.isDefEq.respectTransparency false in
private instance lineChartGenerators_isIso (c : F.Cone) :
    IsIso (F.lineChartGenerators a c).π := by
  dsimp only [lineChartGenerators]
  rw [SheafOfModules.GeneratingSections.ofEpi_π,
    SheafOfModules.free.generatingSections_π]
  infer_instance

/-- The chart frames give one local generator on a cover of the toric scheme. -/
def lineLocalGeneratorsData : (F.lineSheaf a).LocalGeneratorsData where
  I := F.Cone
  X c := (F.schemeGlueData.ι c).opensRange
  coversTop := by
    apply (_root_.Opens.coversTop_iff _ _).mpr
    apply top_unique
    intro x hx
    obtain ⟨c, y, hy⟩ := F.schemeGlueData.ι_jointly_surjective x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨c, y, hy⟩
  generators c := F.lineChartGenerators a c

instance lineLocalGeneratorsData_isLocallyFreeData :
    (F.lineLocalGeneratorsData a).IsLocallyFreeData where
  isIso c := F.lineChartGenerators_isIso a c

instance lineSheaf_isLocallyFree : (F.lineSheaf a).IsLocallyFree :=
  (F.lineLocalGeneratorsData a).isLocallyFree

instance lineSheaf_isQuasicoherent : (F.lineSheaf a).IsQuasicoherent :=
  (F.lineLocalGeneratorsData a).quasiCoherentData.isQuasicoherent

@[simp]
theorem lineChartTrivialization_hom (c : F.Cone) :
    (F.lineChartTrivialization a c).hom = F.lineChartCoefficientMap a c := rfl

@[simp]
theorem lineChartTrivialization_projection (c : F.Cone) :
    (Scheme.Modules.restrictAdjunction (F.schemeGlueData.ι c)).homEquiv _ _
      (F.lineChartTrivialization a c).hom = F.lineCoefficientProjection a c :=
  F.lineChartCoefficientMap_projection a c

theorem lineChartTrivialization_transition (c d : F.Cone) :
    (Scheme.Modules.restrictAdjunction (F.schemeGlueData.ι c)).homEquiv _ _
        (F.lineChartTrivialization a c).hom ≫ F.lineLeftRestriction c d =
      (Scheme.Modules.restrictAdjunction (F.schemeGlueData.ι d)).homEquiv _ _
        (F.lineChartTrivialization a d).hom ≫
          F.lineRightRestriction c d ≫ F.lineOverlapScalar a c d := by
  rw [F.lineChartTrivialization_projection, F.lineChartTrivialization_projection]
  exact F.lineCoefficientProjection_compatibility a c d

set_option backward.isDefEq.respectTransparency false in
theorem lineChartTrivialization_transition_apply (c d : F.Cone)
    (W : F.schemeGlueData.glued.Opens) (b : Γ(F.lineSheaf a, W)) :
    (F.schemeGlueData.f c d).app (F.schemeGlueData.ι c ⁻¹ᵁ W)
        ((F.lineCoefficientProjection a c).app W b) =
      ((F.schemeGlueData.V (c, d)).presheaf.map (homOfLE
          (show F.lineOverlapMap c d ⁻¹ᵁ W ≤ ⊤ from le_top)).op).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv.hom
          (F.lineOverlapCharacter a c d)) *
        ((F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c).appLE
          (F.schemeGlueData.ι d ⁻¹ᵁ W) (F.lineOverlapMap c d ⁻¹ᵁ W)
          (by rw [← Scheme.Hom.comp_preimage]
              exact le_of_eq (congrArg (fun g => g ⁻¹ᵁ W)
                (F.schemeGlueData.glue_condition c d).symm))).hom
          ((F.lineCoefficientProjection a d).app W b) := by
  have h := ConcreteCategory.congr_hom (congrArg (fun h => h.app W)
    (F.lineCoefficientProjection_compatibility a c d)) b
  change (F.lineLeftRestriction c d).app W ((F.lineCoefficientProjection a c).app W b) =
    (F.lineOverlapScalar a c d).app W
      ((F.lineRightRestriction c d).app W ((F.lineCoefficientProjection a d).app W b)) at h
  rw [F.lineLeftRestriction_app, F.lineOverlapScalar_app, F.lineRightRestriction_app] at h
  exact h.trans (mul_comm (G := Γ(F.schemeGlueData.V (c, d),
    F.lineOverlapMap c d ⁻¹ᵁ W)) _ _)

end Sheaf

end Projective.ToricChart.SmoothFan
