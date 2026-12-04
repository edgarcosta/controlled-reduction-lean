import PoleReduction.Toric.CartierCharacterData
import PoleReduction.Toric.ToricWeightPolytope
import PoleReduction.Toric.ToricSchemeGluing
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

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

end Sheaf

end Projective.ToricChart.SmoothFan
