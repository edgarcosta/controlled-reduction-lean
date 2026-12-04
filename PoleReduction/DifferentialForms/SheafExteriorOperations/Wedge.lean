import PoleReduction.DifferentialForms.SheafExteriorOperations.Core
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-! Exterior multiplication descends through locally bijective sheafification units. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Projective.GeometricCohomology

variable {X : Scheme.{0}}

private abbrev sectionModule (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

attribute [local instance] sectionModule

private abbrev underlying (M : X.PresheafOfModules) := M.presheaf ⋙ forget AddCommGrpCat.{0}

private def pair (F G : X.Opensᵒᵖ ⥤ Type) : X.Opensᵒᵖ ⥤ Type where
  obj U := F.obj U × G.obj U
  map i := ↾fun x => (F.map i x.1, G.map i x.2)

private def pairMap {F F' G G' : X.Opensᵒᵖ ⥤ Type} (f : F ⟶ F') (g : G ⟶ G') :
    pair F G ⟶ pair F' G' where
  app U := ↾fun x => (f.app U x.1, g.app U x.2)
  naturality {U V} i := by
    ext x
    change (f.app V (F.map i x.1), g.app V (G.map i x.2)) = _
    exact Prod.ext (CategoryTheory.congr_fun (f.naturality i) x.1)
      (CategoryTheory.congr_fun (g.naturality i) x.2)

private instance pairMap_surjective {F F' G G' : X.Opensᵒᵖ ⥤ Type}
    (f : F ⟶ F') (g : G ⟶ G')
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) f]
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) g] :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) (pairMap f g) where
  imageSieve_mem {U} x := by
    let J := Opens.grothendieckTopology X
    apply J.superset_covering (S := Presheaf.imageSieve f x.1 ⊓ Presheaf.imageSieve g x.2)
    · intro V i hi
      obtain ⟨a, ha⟩ := hi.1
      obtain ⟨b, hb⟩ := hi.2
      exact ⟨(a,b), Prod.ext ha hb⟩
    · exact J.intersection_covering (Presheaf.imageSieve_mem J f x.1)
        (Presheaf.imageSieve_mem J g x.2)

private instance pairMap_injective {F F' G G' : X.Opensᵒᵖ ⥤ Type}
    (f : F ⟶ F') (g : G ⟶ G')
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) f]
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) g] :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) (pairMap f g) where
  equalizerSieve_mem {U} x y h := by
    change (f.app U x.1, g.app U x.2) = (f.app U y.1, g.app U y.2) at h
    let J := Opens.grothendieckTopology X
    apply J.superset_covering (S := Presheaf.equalizerSieve (F := F) x.1 y.1 ⊓
      Presheaf.equalizerSieve (F := G) x.2 y.2)
    · intro V i hi
      exact Prod.ext hi.1 hi.2
    · exact J.intersection_covering
        (Presheaf.equalizerSieve_mem J f x.1 y.1 (congrArg Prod.fst h))
        (Presheaf.equalizerSieve_mem J g x.2 y.2 (congrArg Prod.snd h))

private theorem underlying_isSheaf (M : X.Modules) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (underlying M.val) :=
  ((sheafCompose _ (forget AddCommGrpCat.{0})).obj ((SheafOfModules.toSheaf X.ringCatSheaf).obj
    M)).property

private def exteriorUnit (M : X.Modules) (p : Nat) :
    exteriorPresheaf M.val p ⟶ (sheafExterior M p).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app _

private def exteriorUnitTypes (M : X.Modules) (p : Nat) :
    underlying (exteriorPresheaf M.val p) ⟶ underlying (sheafExterior M p).val :=
  Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map (exteriorUnit M p))
    (forget AddCommGrpCat.{0})

private instance (M : X.Modules) (p : Nat) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) (exteriorUnitTypes M p) := by
  change Presheaf.IsLocallySurjective _
    (Functor.whiskerRight (CategoryTheory.toSheafify _ _) (forget AddCommGrpCat.{0}))
  infer_instance

private instance (M : X.Modules) (p : Nat) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) (exteriorUnitTypes M p) := by
  change Presheaf.IsLocallyInjective _
    (Functor.whiskerRight (CategoryTheory.toSheafify _ _) (forget AddCommGrpCat.{0}))
  infer_instance

private theorem exteriorUnit_section (M : X.Modules) (p : Nat) (U : X.Opensᵒᵖ)
    (v : Fin p → M.val.obj U) :
    (exteriorUnit M p).app U (exteriorPower.ιMulti (X.presheaf.obj U) p v) =
      sheafExteriorSection M p U v := rfl

private theorem local_ext {F G : X.Opensᵒᵖ ⥤ Type} (f : F ⟶ G)
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) f]
    (P : X.Modules) {U : X.Opensᵒᵖ} (x : G.obj U) (a b : P.val.obj U)
    (h : ∀ (V : X.Opensᵒᵖ) (i : U ⟶ V) (y : F.obj V),
      f.app V y = G.map i x → P.val.map i a = P.val.map i b) : a = b := by
  apply (underlying_isSheaf P).isSeparated _ _ (Presheaf.imageSieve_mem _ f x)
  rintro V i ⟨y, hy⟩
  exact h (op V) i.op y hy


private def algebraWedge {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    (p q : Nat) : (⋀[A]^p V) →ₗ[A] (⋀[A]^q V) →ₗ[A] (⋀[A]^(p+q) V) where
  toFun x :=
    { toFun := fun y => GradedMonoid.GMul.mul (A := fun i : Nat => ⋀[A]^i V) x y
      map_add' := fun y z => Subtype.ext (mul_add _ _ _)
      map_smul' := fun a y => Subtype.ext (by simp only [Submodule.coe_smul,
        RingHom.id_apply, SetLike.coe_gMul, Algebra.mul_smul_comm]) }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    exact Subtype.ext (add_mul (x : ExteriorAlgebra A V) y z)
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    exact Algebra.smul_mul_assoc a (x : ExteriorAlgebra A V) y

private theorem algebraWedge_section {A V : Type} [CommRing A] [AddCommGroup V]
    [Module A V] (p q : Nat) (v : Fin p → V) (w : Fin q → V) :
    algebraWedge p q (exteriorPower.ιMulti A p v) (exteriorPower.ιMulti A q w) =
      exteriorPower.ιMulti A (p + q) (Fin.append v w) :=
  Subtype.ext (ExteriorAlgebra.ιMulti_mul_ιMulti v w)

private theorem exteriorPresheaf_restrict (M : X.Modules) (p : Nat)
    {U V : X.Opensᵒᵖ} (i : U ⟶ V) (v : Fin p → M.val.obj U) :
    (exteriorPresheaf M.val p).map i (exteriorPower.ιMulti (X.presheaf.obj U) p v) =
      exteriorPower.ιMulti (X.presheaf.obj V) p (fun j => (show M.val.obj V from M.val.map i (v
        j))) := by
  let f := (X.presheaf.map i).hom
  let := f.toAlgebra
  let := Module.compHom (M.val.obj V) f
  let := Module.compHom (⋀[X.presheaf.obj V]^p (M.val.obj V)) f
  let : IsScalarTower (X.presheaf.obj U) (X.presheaf.obj V) (M.val.obj V) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let : IsScalarTower (X.presheaf.obj U) (X.presheaf.obj V)
      (⋀[X.presheaf.obj V]^p (M.val.obj V)) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e : (M.val.obj V) [⋀^Fin p]→ₗ[X.presheaf.obj U]
      (⋀[X.presheaf.obj V]^p (M.val.obj V)) :=
    { toMultilinearMap := (exteriorPower.ιMulti (X.presheaf.obj V) p
        (M := M.val.obj V)).toMultilinearMap.restrictScalars (X.presheaf.obj U)
      map_eq_zero_of_eq' := (exteriorPower.ιMulti (X.presheaf.obj V) p
        (M := M.val.obj V)).map_eq_zero_of_eq }
  change exteriorPower.alternatingMapLinearEquiv (e.compLinearMap (M.val.map i).hom)
    (exteriorPower.ιMulti (X.presheaf.obj U) p v) = _
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti
    (R := X.presheaf.obj U) (M := M.val.obj U)
    (N := ⋀[X.presheaf.obj V]^p (M.val.obj V))
    (e.compLinearMap (M.val.map i).hom) v

private def rawProduct (M : X.Modules) (p q : Nat) (U : X.Opensᵒᵖ) :
    (⋀[X.presheaf.obj U]^p (M.val.obj U)) →ₗ[X.presheaf.obj U]
      (⋀[X.presheaf.obj U]^q (M.val.obj U)) →ₗ[X.presheaf.obj U]
        (sheafExterior M (p + q)).val.obj U :=
  (algebraWedge (A := X.presheaf.obj U) (V := M.val.obj U) p q).compr₂
    ((exteriorUnit M (p + q)).app U).hom

private theorem rawProduct_section (M : X.Modules) (p q : Nat) (U : X.Opensᵒᵖ)
    (v : Fin p → M.val.obj U) (w : Fin q → M.val.obj U) :
    rawProduct M p q U (exteriorPower.ιMulti (X.presheaf.obj U) p v)
      (exteriorPower.ιMulti (X.presheaf.obj U) q w) =
        sheafExteriorSection M (p + q) U (Fin.append v w) := by
  change (exteriorUnit M (p + q)).app U (algebraWedge p q _ _) = _
  rw [algebraWedge_section, exteriorUnit_section]

private def exteriorRestriction (M : X.Modules) (p : Nat)
    {U V : X.Opensᵒᵖ} (i : U ⟶ V) :
    (⋀[X.presheaf.obj U]^p (M.val.obj U)) →ₛₗ[(X.presheaf.map i).hom]
      (⋀[X.presheaf.obj V]^p (M.val.obj V)) where
  toFun := (exteriorPresheaf M.val p).map i
  map_add' := ((exteriorPresheaf M.val p).map i).hom.map_add
  map_smul' := fun a x => by
    exact PresheafOfModules.map_smul (exteriorPresheaf M.val p) i a x

private theorem exteriorRestriction_section (M : X.Modules) (p : Nat)
    {U V : X.Opensᵒᵖ} (i : U ⟶ V) (v : Fin p → M.val.obj U) :
    exteriorRestriction M p i (exteriorPower.ιMulti (X.presheaf.obj U) p v) =
      exteriorPower.ιMulti (X.presheaf.obj V) p
        (fun j => (show M.val.obj V from M.val.map i (v j))) :=
  exteriorPresheaf_restrict M p i v

private theorem rawProduct_restrict_generators (M : X.Modules) (p q : Nat)
    {U V : X.Opensᵒᵖ} (i : U ⟶ V) (v : Fin p → M.val.obj U) (w : Fin q → M.val.obj U) :
    (sheafExterior M (p + q)).val.map i
      (rawProduct M p q U (exteriorPower.ιMulti (X.presheaf.obj U) p v)
        (exteriorPower.ιMulti (X.presheaf.obj U) q w)) =
      rawProduct M p q V
        (exteriorRestriction M p i (exteriorPower.ιMulti (X.presheaf.obj U) p v))
        (exteriorRestriction M q i (exteriorPower.ιMulti (X.presheaf.obj U) q w)) := by
  let v' : Fin p → M.val.obj V := fun j => M.val.map i (v j)
  let w' : Fin q → M.val.obj V := fun j => M.val.map i (w j)
  have htuple : (fun j => (show M.val.obj V from M.val.map i (Fin.append v w j))) =
      Fin.append v' w' := by
    ext j
    refine Fin.addCases ?_ ?_ j
    · intro k; simp only [Fin.append_left]; rfl
    · intro k; simp only [Fin.append_right]; rfl
  calc
    _ = (sheafExterior M (p + q)).val.map i
        (sheafExteriorSection M (p + q) U (Fin.append v w)) :=
      congrArg ((sheafExterior M (p + q)).val.map i) (rawProduct_section M p q U v w)
    _ = sheafExteriorSection M (p + q) V (Fin.append v' w') :=
      (sheafExteriorSection_restrict M (p + q) i (Fin.append v w)).trans
        (congrArg (sheafExteriorSection M (p + q) V) htuple)
    _ = rawProduct M p q V (exteriorPower.ιMulti (X.presheaf.obj V) p v')
        (exteriorPower.ιMulti (X.presheaf.obj V) q w') :=
      (rawProduct_section M p q V v' w').symm
    _ = _ := congrArg₂ (fun a b => rawProduct M p q V a b)
      (exteriorRestriction_section M p i v).symm
      (exteriorRestriction_section M q i w).symm

private theorem rawProduct_restrict (M : X.Modules) (p q : Nat)
    {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (x : ⋀[X.presheaf.obj U]^p (M.val.obj U))
    (y : ⋀[X.presheaf.obj U]^q (M.val.obj U)) :
    (sheafExterior M (p + q)).val.map i (rawProduct M p q U x y) =
      rawProduct M p q V (exteriorRestriction M p i x)
        (exteriorRestriction M q i y) := by
  let res : (sheafExterior M (p+q)).val.obj U →ₛₗ[(X.presheaf.map i).hom]
      (sheafExterior M (p+q)).val.obj V :=
    { toFun := (sheafExterior M (p+q)).val.map i
      map_add' := ((sheafExterior M (p+q)).val.map i).hom.map_add
      map_smul' := fun a x => PresheafOfModules.map_smul _ i a x }
  let l := (rawProduct M p q U).compr₂ₛₗ res
  let r := ((rawProduct M p q V).comp (exteriorRestriction M p i)).compl₂
    (exteriorRestriction M q i)
  have h : l = r := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span (X.presheaf.obj U) p (M := M.val.obj U))
    rintro _ ⟨v, rfl⟩
    apply LinearMap.ext_on (exteriorPower.ιMulti_span (X.presheaf.obj U) q (M := M.val.obj U))
    rintro _ ⟨w, rfl⟩
    exact rawProduct_restrict_generators M p q i v w
  exact congrArg (fun b => b x y) h

private def rawProductTypes (M : X.Modules) (p q : Nat) :
    pair (underlying (exteriorPresheaf M.val p)) (underlying (exteriorPresheaf M.val q)) ⟶
      underlying (sheafExterior M (p + q)).val where
  app U := ↾fun x => rawProduct M p q U x.1 x.2
  naturality {U V} i := by
    ext x
    exact (rawProduct_restrict M p q i x.1 x.2).symm

/-- Local bijectivity permits descent on arbitrary sections, before proving bilinearity. -/
private def wedgeTypes (M : X.Modules) (p q : Nat) :
    pair (underlying (sheafExterior M p).val) (underlying (sheafExterior M q).val) ⟶
      underlying (sheafExterior M (p + q)).val :=
  ((Opens.grothendieckTopology X).W_of_isLocallyBijective
    (pairMap (exteriorUnitTypes M p) (exteriorUnitTypes M q))).homEquiv _
      (underlying_isSheaf _) |>.symm (rawProductTypes M p q)

private theorem wedgeTypes_raw (M : X.Modules) (p q : Nat) (U : X.Opensᵒᵖ)
    (x : ⋀[X.presheaf.obj U]^p (M.val.obj U)) (y : ⋀[X.presheaf.obj U]^q (M.val.obj U)) :
    (wedgeTypes M p q).app U ((exteriorUnit M p).app U x,
      (exteriorUnit M q).app U y) = rawProduct M p q U x y := by
  have h := (((Opens.grothendieckTopology X).W_of_isLocallyBijective
      (pairMap (exteriorUnitTypes M p) (exteriorUnitTypes M q))).homEquiv _
        (underlying_isSheaf (sheafExterior M (p + q)))).apply_symm_apply
          (rawProductTypes M p q)
  exact congrArg (fun f => (f.app U) (x, y)) h

private def wedgeSection (M : X.Modules) (p q : Nat) (U : X.Opensᵒᵖ)
    (x : (sheafExterior M p).val.obj U) (y : (sheafExterior M q).val.obj U) :
    (sheafExterior M (p + q)).val.obj U := (wedgeTypes M p q).app U (x,y)

private theorem wedgeSection_restrict (M : X.Modules) (p q : Nat)
    {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (x : (sheafExterior M p).val.obj U) (y : (sheafExterior M q).val.obj U) :
    (sheafExterior M (p + q)).val.map i (wedgeSection M p q U x y) =
      wedgeSection M p q V ((sheafExterior M p).val.map i x)
        ((sheafExterior M q).val.map i y) :=
  by
    have h := (wedgeTypes M p q).naturality i
    exact (congrArg (fun f : (pair (underlying (sheafExterior M p).val)
      (underlying (sheafExterior M q).val)).obj U ⟶
      (underlying (sheafExterior M (p+q)).val).obj V => f (x,y)) h).symm

private theorem wedgeSection_raw (M : X.Modules) (p q : Nat) (U : X.Opensᵒᵖ)
    (x : ⋀[X.presheaf.obj U]^p (M.val.obj U))
    (y : ⋀[X.presheaf.obj U]^q (M.val.obj U)) :
    wedgeSection M p q U ((exteriorUnit M p).app U x) ((exteriorUnit M q).app U y) =
      rawProduct M p q U x y := wedgeTypes_raw M p q U x y

private theorem wedgeSection_raw_add_left (M : X.Modules) (p q : Nat) (U : X.Opensᵒᵖ)
    (a b : ⋀[X.presheaf.obj U]^p (M.val.obj U)) (c : ⋀[X.presheaf.obj U]^q (M.val.obj U)) :
    wedgeSection M p q U ((exteriorUnit M p).app U a + (exteriorUnit M p).app U b) ((exteriorUnit
      M q).app U c) =
      wedgeSection M p q U ((exteriorUnit M p).app U a) ((exteriorUnit M q).app U c) +
        wedgeSection M p q U ((exteriorUnit M p).app U b) ((exteriorUnit M q).app U c) := by
  calc
    _ = wedgeSection M p q U ((exteriorUnit M p).app U (a+b)) ((exteriorUnit M q).app U c) :=
      congrArg (fun z => wedgeSection M p q U z ((exteriorUnit M q).app U c))
        (((exteriorUnit M p).app U).hom.map_add a b).symm
    _ = rawProduct M p q U (a+b) c := wedgeSection_raw M p q U (a+b) c
    _ = rawProduct M p q U a c + rawProduct M p q U b c :=
      congrArg (fun f => f c) ((rawProduct M p q U).map_add a b)
    _ = _ := (congrArg₂ (fun a b => a+b)
      (wedgeSection_raw M p q U a c) (wedgeSection_raw M p q U b c)).symm

private theorem wedgeSection_raw_add_right (M : X.Modules) (p q : Nat) (U : X.Opensᵒᵖ)
    (a : ⋀[X.presheaf.obj U]^p (M.val.obj U)) (b c : ⋀[X.presheaf.obj U]^q (M.val.obj U)) :
    wedgeSection M p q U ((exteriorUnit M p).app U a) ((exteriorUnit M q).app U b + (exteriorUnit
      M q).app U c) =
      wedgeSection M p q U ((exteriorUnit M p).app U a) ((exteriorUnit M q).app U b) +
        wedgeSection M p q U ((exteriorUnit M p).app U a) ((exteriorUnit M q).app U c) := by
  calc
    _ = wedgeSection M p q U ((exteriorUnit M p).app U a) ((exteriorUnit M q).app U (b+c)) :=
      congrArg (fun z => wedgeSection M p q U ((exteriorUnit M p).app U a) z)
        (((exteriorUnit M q).app U).hom.map_add b c).symm
    _ = rawProduct M p q U a (b+c) := wedgeSection_raw M p q U a (b+c)
    _ = rawProduct M p q U a b + rawProduct M p q U a c := (rawProduct M p q U a).map_add b c
    _ = _ := (congrArg₂ (fun a b => a+b)
      (wedgeSection_raw M p q U a b) (wedgeSection_raw M p q U a c)).symm

private theorem wedgeSection_raw_smul_left (M : X.Modules) (p q : Nat) (U : X.Opensᵒᵖ)
    (r : X.presheaf.obj U) (a : ⋀[X.presheaf.obj U]^p (M.val.obj U))
    (b : ⋀[X.presheaf.obj U]^q (M.val.obj U)) :
    wedgeSection M p q U (r • (exteriorUnit M p).app U a) ((exteriorUnit M q).app U b) =
      r • wedgeSection M p q U ((exteriorUnit M p).app U a) ((exteriorUnit M q).app U b) := by
  calc
    _ = wedgeSection M p q U ((exteriorUnit M p).app U (r • a)) ((exteriorUnit M q).app U b) :=
      congrArg (fun z => wedgeSection M p q U z ((exteriorUnit M q).app U b))
        (((exteriorUnit M p).app U).hom.map_smul r a).symm
    _ = rawProduct M p q U (r • a) b := wedgeSection_raw M p q U (r • a) b
    _ = r • rawProduct M p q U a b :=
      congrArg (fun f => f b) ((rawProduct M p q U).map_smul r a)
    _ = _ := congrArg (fun z => r • z) (wedgeSection_raw M p q U a b).symm

private theorem wedgeSection_raw_smul_right (M : X.Modules) (p q : Nat) (U : X.Opensᵒᵖ)
    (r : X.presheaf.obj U) (a : ⋀[X.presheaf.obj U]^p (M.val.obj U))
    (b : ⋀[X.presheaf.obj U]^q (M.val.obj U)) :
    wedgeSection M p q U ((exteriorUnit M p).app U a) (r • (exteriorUnit M q).app U b) =
      r • wedgeSection M p q U ((exteriorUnit M p).app U a) ((exteriorUnit M q).app U b) := by
  calc
    _ = wedgeSection M p q U ((exteriorUnit M p).app U a) ((exteriorUnit M q).app U (r • b)) :=
      congrArg (fun z => wedgeSection M p q U ((exteriorUnit M p).app U a) z)
        (((exteriorUnit M q).app U).hom.map_smul r b).symm
    _ = rawProduct M p q U a (r • b) := wedgeSection_raw M p q U a (r • b)
    _ = r • rawProduct M p q U a b := (rawProduct M p q U a).map_smul r b
    _ = _ := congrArg (fun z => r • z) (wedgeSection_raw M p q U a b).symm

private def sectionRestriction (P : X.Modules) {U V : X.Opensᵒᵖ} (i : U ⟶ V) :
    P.val.obj U →ₛₗ[(X.presheaf.map i).hom] P.val.obj V where
  toFun := P.val.map i
  map_add' := (P.val.map i).hom.map_add
  map_smul' := fun a x => PresheafOfModules.map_smul P.val i a x

private theorem wedgeSection_add_left (M : X.Modules) (p q : Nat) (U : X.Opensᵒᵖ)
    (x x' : (sheafExterior M p).val.obj U) (y : (sheafExterior M q).val.obj U) :
    wedgeSection M p q U (x+x') y =
      wedgeSection M p q U x y + wedgeSection M p q U x' y := by
  apply local_ext (pairMap (exteriorUnitTypes M p)
    (pairMap (exteriorUnitTypes M p) (exteriorUnitTypes M q)))
      (sheafExterior M (p+q)) (x,(x',y))
  rintro V i ⟨a,b,c⟩ h
  have ha : (exteriorUnit M p).app V a = (sheafExterior M p).val.map i x := congrArg Prod.fst h
  have hb : (exteriorUnit M p).app V b = (sheafExterior M p).val.map i x' :=
    congrArg (fun t => t.2.1) h
  have hc : (exteriorUnit M q).app V c = (sheafExterior M q).val.map i y :=
    congrArg (fun t => t.2.2) h
  calc
    _ = wedgeSection M p q V
        ((sheafExterior M p).val.map i (x+x')) ((sheafExterior M q).val.map i y) :=
      wedgeSection_restrict M p q i _ _
    _ = wedgeSection M p q V ((sheafExterior M p).val.map i x + (sheafExterior M p).val.map i x')
      ((sheafExterior M q).val.map i y) :=
      congrArg (fun z => wedgeSection M p q V z ((sheafExterior M q).val.map i y))
        (((sheafExterior M p).val.map i).hom.map_add _ _)
    _ = wedgeSection M p q V ((sheafExterior M p).val.map i x) ((sheafExterior M q).val.map i y) +
        wedgeSection M p q V ((sheafExterior M p).val.map i x') ((sheafExterior M q).val.map i y)
          := by
      simpa only [ha,hb,hc] using wedgeSection_raw_add_left M p q V a b c
    _ = _ := ((congrArg₂ (fun a b => a+b)
      (wedgeSection_restrict M p q i x y)
      (wedgeSection_restrict M p q i x' y)).symm).trans
        (((sheafExterior M (p+q)).val.map i).hom.map_add _ _).symm

private theorem wedgeSection_add_right (M : X.Modules) (p q : Nat) (U : X.Opensᵒᵖ)
    (x : (sheafExterior M p).val.obj U) (y y' : (sheafExterior M q).val.obj U) :
    wedgeSection M p q U x (y+y') =
      wedgeSection M p q U x y + wedgeSection M p q U x y' := by
  apply local_ext (pairMap (exteriorUnitTypes M p)
    (pairMap (exteriorUnitTypes M q) (exteriorUnitTypes M q)))
      (sheafExterior M (p+q)) (x,(y,y'))
  rintro V i ⟨a,b,c⟩ h
  have ha : (exteriorUnit M p).app V a = (sheafExterior M p).val.map i x := congrArg Prod.fst h
  have hb : (exteriorUnit M q).app V b = (sheafExterior M q).val.map i y :=
    congrArg (fun t => t.2.1) h
  have hc : (exteriorUnit M q).app V c = (sheafExterior M q).val.map i y' :=
    congrArg (fun t => t.2.2) h
  calc
    _ = wedgeSection M p q V
        ((sheafExterior M p).val.map i x) ((sheafExterior M q).val.map i (y+y')) :=
      wedgeSection_restrict M p q i _ _
    _ = wedgeSection M p q V ((sheafExterior M p).val.map i x) ((sheafExterior M q).val.map i y +
      (sheafExterior M q).val.map i y') :=
      congrArg (fun z => wedgeSection M p q V ((sheafExterior M p).val.map i x) z)
        (((sheafExterior M q).val.map i).hom.map_add _ _)
    _ = wedgeSection M p q V ((sheafExterior M p).val.map i x) ((sheafExterior M q).val.map i y) +
        wedgeSection M p q V ((sheafExterior M p).val.map i x) ((sheafExterior M q).val.map i y')
          := by
      simpa only [ha,hb,hc] using wedgeSection_raw_add_right M p q V a b c
    _ = _ := ((congrArg₂ (fun a b => a+b)
      (wedgeSection_restrict M p q i x y)
      (wedgeSection_restrict M p q i x y')).symm).trans
        (((sheafExterior M (p+q)).val.map i).hom.map_add _ _).symm

private theorem wedgeSection_smul_left (M : X.Modules) (p q : Nat) (U : X.Opensᵒᵖ)
    (r : X.presheaf.obj U) (x : (sheafExterior M p).val.obj U)
    (y : (sheafExterior M q).val.obj U) :
    wedgeSection M p q U (r • x) y = r • wedgeSection M p q U x y := by
  apply local_ext (pairMap (exteriorUnitTypes M p) (exteriorUnitTypes M q))
    (sheafExterior M (p+q)) (x,y)
  rintro V i ⟨a,b⟩ h
  have ha : (exteriorUnit M p).app V a = (sheafExterior M p).val.map i x := congrArg Prod.fst h
  have hb : (exteriorUnit M q).app V b = (sheafExterior M q).val.map i y := congrArg Prod.snd h
  calc
    _ = wedgeSection M p q V ((sheafExterior M p).val.map i (r • x)) ((sheafExterior M q).val.map
      i y) := wedgeSection_restrict M p q i _ _
    _ = wedgeSection M p q V ((X.presheaf.map i r) • (sheafExterior M p).val.map i x)
      ((sheafExterior M q).val.map i y) :=
      congrArg (fun z => wedgeSection M p q V z ((sheafExterior M q).val.map i y))
        ((sectionRestriction (sheafExterior M p) i).map_smulₛₗ r _)
    _ = (X.presheaf.map i r) • wedgeSection M p q V ((sheafExterior M p).val.map i x)
      ((sheafExterior M q).val.map i y) := by
      simpa only [ha,hb] using wedgeSection_raw_smul_left M p q V (X.presheaf.map i r) a b
    _ = _ := (congrArg (fun z => (X.presheaf.map i r) • z)
      (wedgeSection_restrict M p q i x y).symm).trans
        ((sectionRestriction (sheafExterior M (p+q)) i).map_smulₛₗ r _).symm

private theorem wedgeSection_smul_right (M : X.Modules) (p q : Nat) (U : X.Opensᵒᵖ)
    (r : X.presheaf.obj U) (x : (sheafExterior M p).val.obj U)
    (y : (sheafExterior M q).val.obj U) :
    wedgeSection M p q U x (r • y) = r • wedgeSection M p q U x y := by
  apply local_ext (pairMap (exteriorUnitTypes M p) (exteriorUnitTypes M q))
    (sheafExterior M (p+q)) (x,y)
  rintro V i ⟨a,b⟩ h
  have ha : (exteriorUnit M p).app V a = (sheafExterior M p).val.map i x := congrArg Prod.fst h
  have hb : (exteriorUnit M q).app V b = (sheafExterior M q).val.map i y := congrArg Prod.snd h
  calc
    _ = wedgeSection M p q V ((sheafExterior M p).val.map i x) ((sheafExterior M q).val.map i (r
      • y)) := wedgeSection_restrict M p q i _ _
    _ = wedgeSection M p q V ((sheafExterior M p).val.map i x) ((X.presheaf.map i r) •
      (sheafExterior M q).val.map i y) :=
      congrArg (fun z => wedgeSection M p q V ((sheafExterior M p).val.map i x) z)
        ((sectionRestriction (sheafExterior M q) i).map_smulₛₗ r _)
    _ = (X.presheaf.map i r) • wedgeSection M p q V ((sheafExterior M p).val.map i x)
      ((sheafExterior M q).val.map i y) := by
      simpa only [ha,hb] using wedgeSection_raw_smul_right M p q V (X.presheaf.map i r) a b
    _ = _ := (congrArg (fun z => (X.presheaf.map i r) • z)
      (wedgeSection_restrict M p q i x y).symm).trans
        ((sectionRestriction (sheafExterior M (p+q)) i).map_smulₛₗ r _).symm

private def wedgeBilinear (M : X.Modules) (p q : Nat) :
    SheafBilinear (sheafExterior M p) (sheafExterior M q) (sheafExterior M (p+q)) :=
  ⟨fun U =>
    { toFun := fun x =>
        { toFun := wedgeSection M p q U x
          map_add' := wedgeSection_add_right M p q U x
          map_smul' := fun r y => wedgeSection_smul_right M p q U r x y }
      map_add' := fun x y => LinearMap.ext (wedgeSection_add_left M p q U x y)
      map_smul' := fun r x => LinearMap.ext (wedgeSection_smul_left M p q U r x) },
    wedgeSection_restrict M p q⟩

def sheafExteriorWedge (M : X.Modules) (p q : Nat) :
    sheafTensor (sheafExterior M p) (sheafExterior M q) ⟶ sheafExterior M (p + q) :=
  (sheafTensorBilinearEquiv _ _ _).symm (wedgeBilinear M p q)

private theorem sheafExteriorWedge_apply (M : X.Modules) (p q : Nat) (U : X.Opensᵒᵖ)
    (x : (sheafExterior M p).val.obj U) (y : (sheafExterior M q).val.obj U) :
    (sheafExteriorWedge M p q).val.app U (sheafTensorSection _ _ U x y) =
      wedgeSection M p q U x y := by
  rw [← sheafTensorBilinearEquiv_apply]
  change (sheafTensorBilinearEquiv _ _ _
    ((sheafTensorBilinearEquiv _ _ _).symm (wedgeBilinear M p q))).1 U x y = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem sheafExteriorWedge_section (M : X.Modules) (p q : Nat) (U : X.Opensᵒᵖ)
    (v : Fin p → M.val.obj U) (w : Fin q → M.val.obj U) :
    (sheafExteriorWedge M p q).val.app U
      (sheafTensorSection _ _ U (sheafExteriorSection M p U v)
        (sheafExteriorSection M q U w)) =
      sheafExteriorSection M (p + q) U (Fin.append v w) := by
  rw [sheafExteriorWedge_apply, ← exteriorUnit_section, ← exteriorUnit_section,
    wedgeSection_raw, rawProduct_section]

def omegaWedge {R : Type} [CommRing R] (pX : X ⟶ Spec (CommRingCat.of R)) (p q : Nat) :
    sheafTensor (omega pX p) (omega pX q) ⟶ omega pX (p + q) :=
  sheafExteriorWedge (cotangentSheaf pX) p q

def sheafExteriorWedgeBilinear (M : X.Modules) (p q : Nat) (U : X.Opensᵒᵖ) :
    (sheafExterior M p).val.obj U →ₗ[X.presheaf.obj U]
      (sheafExterior M q).val.obj U →ₗ[X.presheaf.obj U]
        (sheafExterior M (p + q)).val.obj U := (wedgeBilinear M p q).1 U

theorem sheafExteriorWedge_tmul (M : X.Modules) (p q : Nat) (U : X.Opensᵒᵖ)
    (x : (sheafExterior M p).val.obj U) (y : (sheafExterior M q).val.obj U) :
    (sheafExteriorWedge M p q).val.app U (sheafTensorSection _ _ U x y) =
      sheafExteriorWedgeBilinear M p q U x y := sheafExteriorWedge_apply M p q U x y

theorem sheafExteriorWedge_restrict (M : X.Modules) (p q : Nat)
    {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (x : (sheafExterior M p).val.obj U) (y : (sheafExterior M q).val.obj U) :
    (sheafExterior M (p+q)).val.map i (sheafExteriorWedgeBilinear M p q U x y) =
      sheafExteriorWedgeBilinear M p q V ((sheafExterior M p).val.map i x)
        ((sheafExterior M q).val.map i y) := wedgeSection_restrict M p q i x y

theorem sheafExteriorWedge_restrict_tensor (M : X.Modules) (p q : Nat)
    {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (x : (sheafTensor (sheafExterior M p) (sheafExterior M q)).val.obj U) :
    (sheafExterior M (p+q)).val.map i ((sheafExteriorWedge M p q).val.app U x) =
      (sheafExteriorWedge M p q).val.app V
        ((sheafTensor (sheafExterior M p) (sheafExterior M q)).val.map i x) :=
  (PresheafOfModules.naturality_apply (sheafExteriorWedge M p q).val i x).symm

private theorem exteriorBilinear_ext (M : X.Modules) (p q : Nat) {P : X.Modules}
    (a b : SheafBilinear (sheafExterior M p) (sheafExterior M q) P)
    (h : ∀ U v w, a.1 U (sheafExteriorSection M p U v) (sheafExteriorSection M q U w) =
      b.1 U (sheafExteriorSection M p U v) (sheafExteriorSection M q U w)) : a = b := by
  apply Subtype.ext
  funext U
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  apply local_ext (pairMap (exteriorUnitTypes M p) (exteriorUnitTypes M q)) P (x,y)
  rintro V i ⟨v,w⟩ hpre
  have hv : (exteriorUnit M p).app V v = (sheafExterior M p).val.map i x := congrArg Prod.fst hpre
  have hw : (exteriorUnit M q).app V w = (sheafExterior M q).val.map i y := congrArg Prod.snd hpre
  have hraw : (a.1 V).compl₁₂ ((exteriorUnit M p).app V).hom ((exteriorUnit M q).app V).hom =
      (b.1 V).compl₁₂ ((exteriorUnit M p).app V).hom ((exteriorUnit M q).app V).hom := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span (X.presheaf.obj V) p (M := M.val.obj V))
    rintro _ ⟨v, rfl⟩
    apply LinearMap.ext_on (exteriorPower.ιMulti_span (X.presheaf.obj V) q (M := M.val.obj V))
    rintro _ ⟨w, rfl⟩
    exact h V v w
  have hh := congrArg (fun f => f v w) hraw
  change a.1 V ((exteriorUnit M p).app V v) ((exteriorUnit M q).app V w) =
    b.1 V ((exteriorUnit M p).app V v) ((exteriorUnit M q).app V w) at hh
  have hh' : a.1 V ((sheafExterior M p).val.map i x) ((sheafExterior M q).val.map i y) =
      b.1 V ((sheafExterior M p).val.map i x) ((sheafExterior M q).val.map i y) := by
    simpa only [hv,hw] using hh
  exact (a.2 i x y).trans (hh'.trans (b.2 i x y).symm)

private theorem tensorSection_map {M M' N N' : X.Modules} (f : M ⟶ M') (g : N ⟶ N')
    (U : X.Opensᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    (sheafTensorMap f g).val.app U (sheafTensorSection M N U m n) =
      sheafTensorSection M' N' U (f.val.app U m) (g.val.app U n) := by
  exact (congrArg (fun a => a.app U (m ⊗ₜ n))
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.naturality
      (PresheafOfModulesOfCommRing.Monoidal.tensorHom f.val g.val))).symm

theorem sheafExteriorWedge_naturality {M N : X.Modules} (f : M ⟶ N) (p q : Nat) :
    sheafTensorMap (sheafExteriorMap f p) (sheafExteriorMap f q) ≫ sheafExteriorWedge N p q =
      sheafExteriorWedge M p q ≫ sheafExteriorMap f (p+q) := by
  apply (sheafTensorBilinearEquiv _ _ _).injective
  apply exteriorBilinear_ext M p q
  intro U v w
  simp only [sheafTensorBilinearEquiv_apply]
  change (sheafExteriorWedge N p q).val.app U
    ((sheafTensorMap (sheafExteriorMap f p) (sheafExteriorMap f q)).val.app U
      (sheafTensorSection _ _ U (sheafExteriorSection M p U v) (sheafExteriorSection M q U w))) =
    (sheafExteriorMap f (p+q)).val.app U
      ((sheafExteriorWedge M p q).val.app U
        (sheafTensorSection _ _ U (sheafExteriorSection M p U v) (sheafExteriorSection M q U w)))
  rw [tensorSection_map, sheafExteriorMap_section, sheafExteriorMap_section,
    sheafExteriorWedge_section, sheafExteriorWedge_section, sheafExteriorMap_section]
  congr 1
  ext j
  refine Fin.addCases ?_ ?_ j
  · intro k; simp only [Fin.append_left]
  · intro k; simp only [Fin.append_right]

private theorem exteriorOne_repr (M : X.Modules) (U : X.Opensᵒᵖ)
    (x : (sheafExterior M 1).val.obj U) :
    x = sheafExteriorSection M 1 U (fun _ => (sheafExteriorOneIso M).hom.val.app U x) := by
  have h := sheafExteriorOneIso_section M U
    (fun _ => (sheafExteriorOneIso M).hom.val.app U x)
  have hi := congrArg ((sheafExteriorOneIso M).inv.val.app U) h
  have hinv (s : (sheafExterior M 1).val.obj U) :
      (sheafExteriorOneIso M).inv.val.app U ((sheafExteriorOneIso M).hom.val.app U s) = s :=
    congrArg (fun f => f.val.app U s) (sheafExteriorOneIso M).hom_inv_id
  exact ((hinv _).symm.trans (hi.trans (hinv x))).symm

theorem sheafExteriorWedge_one (M : X.Modules) (U : X.Opensᵒᵖ)
    (x y : (sheafExterior M 1).val.obj U) :
    sheafExteriorWedgeBilinear M 1 1 U x y =
      sheafExteriorSection M 2 U
        (Fin.append (fun _ : Fin 1 => (sheafExteriorOneIso M).hom.val.app U x)
          (fun _ : Fin 1 => (sheafExteriorOneIso M).hom.val.app U y)) := by
  have h := sheafExteriorWedge_section M 1 1 U
    (fun _ => (sheafExteriorOneIso M).hom.val.app U x)
    (fun _ => (sheafExteriorOneIso M).hom.val.app U y)
  rw [sheafExteriorWedge_tmul] at h
  exact (congrArg₂ (fun a b => sheafExteriorWedgeBilinear M 1 1 U a b)
    (exteriorOne_repr M U x) (exteriorOne_repr M U y)).trans h

theorem sheafExteriorWedge_square_zero (M : X.Modules) (U : X.Opensᵒᵖ)
    (x : (sheafExterior M 1).val.obj U) :
    sheafExteriorWedgeBilinear M 1 1 U x x = 0 := by
  rw [sheafExteriorWedge_one]
  exact ((sheafExteriorAlternatingEquiv M (sheafExterior M 2) 2 (𝟙 _)).1 U).map_eq_zero_of_eq
    (i := (0 : Fin 2)) (j := 1) _ (by rfl) (by decide)

private def algebraTransport {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    {p q : Nat} (h : p = q) : (⋀[A]^p V) →ₗ[A] (⋀[A]^q V) := by
  subst q
  exact LinearMap.id

private theorem algebraTransport_coe {A V : Type} [CommRing A] [AddCommGroup V]
    [Module A V] {p q : Nat} (h : p = q) (x : ⋀[A]^p V) :
    (algebraTransport h x : ExteriorAlgebra A V) = x := by
  subst q
  rfl

private theorem transport_raw (M : X.Modules) {p q : Nat} (h : p = q) (U : X.Opensᵒᵖ)
    (x : ⋀[X.presheaf.obj U]^p (M.val.obj U)) :
    (eqToHom (congrArg (sheafExterior M) h)).val.app U ((exteriorUnit M p).app U x) =
      (exteriorUnit M q).app U (algebraTransport h x) := by
  subst q
  rfl

private theorem transport_restrict (M : X.Modules) {p q : Nat} (h : p = q)
    {U V : X.Opensᵒᵖ} (i : U ⟶ V) (x : (sheafExterior M p).val.obj U) :
    (sheafExterior M q).val.map i ((eqToHom (congrArg (sheafExterior M) h)).val.app U x) =
      (eqToHom (congrArg (sheafExterior M) h)).val.app V ((sheafExterior M p).val.map i x) :=
  (PresheafOfModules.naturality_apply (eqToHom (congrArg (sheafExterior M) h)).val i x).symm

private theorem wedgeSection_eta (M : X.Modules) (p q : Nat) (U : X.Opensᵒᵖ)
    (x : ⋀[X.presheaf.obj U]^p (M.val.obj U))
    (y : ⋀[X.presheaf.obj U]^q (M.val.obj U)) :
    wedgeSection M p q U ((exteriorUnit M p).app U x) ((exteriorUnit M q).app U y) =
      (exteriorUnit M (p+q)).app U (algebraWedge p q x y) := wedgeSection_raw M p q U x y

private theorem algebraWedge_assoc {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    (p q r : Nat) (x : ⋀[A]^p V) (y : ⋀[A]^q V) (z : ⋀[A]^r V) :
    algebraTransport (Nat.add_assoc p q r) (algebraWedge (p+q) r (algebraWedge p q x y) z) =
      algebraWedge p (q+r) x (algebraWedge q r y z) := by
  apply Subtype.ext
  exact (algebraTransport_coe _ _).trans (mul_assoc (x : ExteriorAlgebra A V) y z)

private theorem wedgeSection_assoc_raw (M : X.Modules) (p q r : Nat) (U : X.Opensᵒᵖ)
    (x : ⋀[X.presheaf.obj U]^p (M.val.obj U))
    (y : ⋀[X.presheaf.obj U]^q (M.val.obj U))
    (z : ⋀[X.presheaf.obj U]^r (M.val.obj U)) :
    (eqToHom (congrArg (sheafExterior M) (Nat.add_assoc p q r))).val.app U
      (wedgeSection M (p+q) r U
        (wedgeSection M p q U ((exteriorUnit M p).app U x) ((exteriorUnit M q).app U y))
        ((exteriorUnit M r).app U z)) =
      wedgeSection M p (q+r) U ((exteriorUnit M p).app U x)
        (wedgeSection M q r U ((exteriorUnit M q).app U y) ((exteriorUnit M r).app U z)) := by
  calc
    _ = (eqToHom (congrArg (sheafExterior M) (Nat.add_assoc p q r))).val.app U
        (wedgeSection M (p+q) r U ((exteriorUnit M (p+q)).app U (algebraWedge p q x y))
          ((exteriorUnit M r).app U z)) :=
      congrArg (fun a => (eqToHom (congrArg (sheafExterior M) (Nat.add_assoc p q r))).val.app U
        (wedgeSection M (p+q) r U a ((exteriorUnit M r).app U z)))
          (wedgeSection_eta M p q U x y)
    _ = (eqToHom (congrArg (sheafExterior M) (Nat.add_assoc p q r))).val.app U
        ((exteriorUnit M ((p+q)+r)).app U (algebraWedge (p+q) r (algebraWedge p q x y) z)) :=
      congrArg ((eqToHom (congrArg (sheafExterior M) (Nat.add_assoc p q r))).val.app U)
        (wedgeSection_eta M (p+q) r U _ z)
    _ = (exteriorUnit M (p+(q+r))).app U
        (algebraWedge p (q+r) x (algebraWedge q r y z)) :=
      (transport_raw M _ U _).trans
        (congrArg ((exteriorUnit M (p+(q+r))).app U) (algebraWedge_assoc p q r x y z))
    _ = wedgeSection M p (q+r) U ((exteriorUnit M p).app U x)
        ((exteriorUnit M (q+r)).app U (algebraWedge q r y z)) :=
      (wedgeSection_eta M p (q+r) U x _).symm
    _ = _ := congrArg (fun a => wedgeSection M p (q+r) U ((exteriorUnit M p).app U x) a)
      (wedgeSection_eta M q r U y z).symm

theorem sheafExteriorWedge_assoc (M : X.Modules) (p q r : Nat) (U : X.Opensᵒᵖ)
    (x : (sheafExterior M p).val.obj U) (y : (sheafExterior M q).val.obj U)
    (z : (sheafExterior M r).val.obj U) :
    (eqToHom (congrArg (sheafExterior M) (Nat.add_assoc p q r))).val.app U
      (sheafExteriorWedgeBilinear M (p+q) r U (sheafExteriorWedgeBilinear M p q U x y) z) =
      sheafExteriorWedgeBilinear M p (q+r) U x (sheafExteriorWedgeBilinear M q r U y z) := by
  apply local_ext (pairMap (exteriorUnitTypes M p)
    (pairMap (exteriorUnitTypes M q) (exteriorUnitTypes M r)))
      (sheafExterior M (p+(q+r))) (x,(y,z))
  rintro V i ⟨a,b,c⟩ h
  have ha : (exteriorUnit M p).app V a = (sheafExterior M p).val.map i x := congrArg Prod.fst h
  have hb : (exteriorUnit M q).app V b = (sheafExterior M q).val.map i y :=
    congrArg (fun t => t.2.1) h
  have hc : (exteriorUnit M r).app V c = (sheafExterior M r).val.map i z :=
    congrArg (fun t => t.2.2) h
  change (sheafExterior M (p+(q+r))).val.map i
      ((eqToHom (congrArg (sheafExterior M) (Nat.add_assoc p q r))).val.app U
        (wedgeSection M (p+q) r U (wedgeSection M p q U x y) z)) =
    (sheafExterior M (p+(q+r))).val.map i
      (wedgeSection M p (q+r) U x (wedgeSection M q r U y z))
  rw [transport_restrict M (Nat.add_assoc p q r) i, wedgeSection_restrict, wedgeSection_restrict,
    wedgeSection_restrict, wedgeSection_restrict]
  simpa only [ha,hb,hc] using wedgeSection_assoc_raw M p q r V a b c

def sheafExteriorUnit (M : X.Modules) (U : X.Opensᵒᵖ) : (sheafExterior M 0).val.obj U :=
  (sheafExteriorZeroIso M).inv.val.app U (1 : X.presheaf.obj U)

theorem sheafExteriorUnit_section (M : X.Modules) (U : X.Opensᵒᵖ) :
    sheafExteriorUnit M U = sheafExteriorSection M 0 U Fin.elim0 :=
  sheafExteriorZeroIso_inv_one M U

private theorem exteriorUnit_zero (M : X.Modules) (U : X.Opensᵒᵖ) :
    sheafExteriorUnit M U = (exteriorUnit M 0).app U
      (exteriorPower.ιMulti (X.presheaf.obj U) 0 Fin.elim0) := sheafExteriorUnit_section M U

theorem sheafExteriorUnit_restrict (M : X.Modules) {U V : X.Opensᵒᵖ} (i : U ⟶ V) :
    (sheafExterior M 0).val.map i (sheafExteriorUnit M U) = sheafExteriorUnit M V := by
  rw [sheafExteriorUnit_section, sheafExteriorUnit_section, sheafExteriorSection_restrict]
  congr 1
  funext j
  exact j.elim0

private theorem algebraWedge_unit_left {A V : Type} [CommRing A] [AddCommGroup V]
    [Module A V] (p : Nat) (x : ⋀[A]^p V) :
    algebraTransport (Nat.zero_add p)
      (algebraWedge 0 p (exteriorPower.ιMulti A 0 Fin.elim0) x) = x := by
  apply Subtype.ext
  refine (algebraTransport_coe _ _).trans ?_
  change ExteriorAlgebra.ιMulti A 0 (M := V) Fin.elim0 * (x : ExteriorAlgebra A V) = x
  rw [ExteriorAlgebra.ιMulti_zero_apply, one_mul]

private theorem algebraWedge_unit_right {A V : Type} [CommRing A] [AddCommGroup V]
    [Module A V] (p : Nat) (x : ⋀[A]^p V) :
    algebraWedge p 0 x (exteriorPower.ιMulti A 0 Fin.elim0) = x := by
  apply Subtype.ext
  change (x : ExteriorAlgebra A V) * ExteriorAlgebra.ιMulti A 0 (M := V) Fin.elim0 = x
  rw [ExteriorAlgebra.ιMulti_zero_apply, mul_one]

private theorem wedgeSection_unit_left_raw (M : X.Modules) (p : Nat) (U : X.Opensᵒᵖ)
    (x : ⋀[X.presheaf.obj U]^p (M.val.obj U)) :
    (eqToHom (congrArg (sheafExterior M) (Nat.zero_add p))).val.app U
      (wedgeSection M 0 p U (sheafExteriorUnit M U) ((exteriorUnit M p).app U x)) =
      (exteriorUnit M p).app U x := by
  calc
    _ = (eqToHom (congrArg (sheafExterior M) (Nat.zero_add p))).val.app U
        (wedgeSection M 0 p U
          ((exteriorUnit M 0).app U (exteriorPower.ιMulti (X.presheaf.obj U) 0 Fin.elim0))
          ((exteriorUnit M p).app U x)) :=
      congrArg (fun a => (eqToHom (congrArg (sheafExterior M) (Nat.zero_add p))).val.app U
        (wedgeSection M 0 p U a ((exteriorUnit M p).app U x))) (exteriorUnit_zero M U)
    _ = (eqToHom (congrArg (sheafExterior M) (Nat.zero_add p))).val.app U
        ((exteriorUnit M (0+p)).app U
          (algebraWedge 0 p (exteriorPower.ιMulti (X.presheaf.obj U) 0 Fin.elim0) x)) :=
      congrArg ((eqToHom (congrArg (sheafExterior M) (Nat.zero_add p))).val.app U)
        (wedgeSection_eta M 0 p U _ x)
    _ = _ := (transport_raw M (Nat.zero_add p) U _).trans
      (congrArg ((exteriorUnit M p).app U) (algebraWedge_unit_left p x))

private theorem wedgeSection_unit_right_raw (M : X.Modules) (p : Nat) (U : X.Opensᵒᵖ)
    (x : ⋀[X.presheaf.obj U]^p (M.val.obj U)) :
    wedgeSection M p 0 U ((exteriorUnit M p).app U x) (sheafExteriorUnit M U) =
      (exteriorUnit M p).app U x := by
  calc
    _ = wedgeSection M p 0 U ((exteriorUnit M p).app U x)
        ((exteriorUnit M 0).app U (exteriorPower.ιMulti (X.presheaf.obj U) 0 Fin.elim0)) :=
      congrArg (wedgeSection M p 0 U ((exteriorUnit M p).app U x)) (exteriorUnit_zero M U)
    _ = (exteriorUnit M p).app U
        (algebraWedge p 0 x (exteriorPower.ιMulti (X.presheaf.obj U) 0 Fin.elim0)) :=
      wedgeSection_eta M p 0 U x _
    _ = _ := congrArg ((exteriorUnit M p).app U) (algebraWedge_unit_right p x)

theorem sheafExteriorWedge_unit_left (M : X.Modules) (p : Nat) (U : X.Opensᵒᵖ)
    (x : (sheafExterior M p).val.obj U) :
    (eqToHom (congrArg (sheafExterior M) (Nat.zero_add p))).val.app U
      (sheafExteriorWedgeBilinear M 0 p U (sheafExteriorUnit M U) x) = x := by
  apply local_ext (exteriorUnitTypes M p) (sheafExterior M p) x
  intro V i a ha
  change (exteriorUnit M p).app V a = (sheafExterior M p).val.map i x at ha
  change (sheafExterior M p).val.map i
      ((eqToHom (congrArg (sheafExterior M) (Nat.zero_add p))).val.app U
        (wedgeSection M 0 p U (sheafExteriorUnit M U) x)) = (sheafExterior M p).val.map i x
  rw [transport_restrict M (Nat.zero_add p) i, wedgeSection_restrict, sheafExteriorUnit_restrict]
  simpa only [ha] using wedgeSection_unit_left_raw M p V a

theorem sheafExteriorWedge_unit_right (M : X.Modules) (p : Nat) (U : X.Opensᵒᵖ)
    (x : (sheafExterior M p).val.obj U) :
    sheafExteriorWedgeBilinear M p 0 U x (sheafExteriorUnit M U) = x := by
  apply local_ext (exteriorUnitTypes M p) (sheafExterior M p) x
  intro V i a ha
  change (exteriorUnit M p).app V a = (sheafExterior M p).val.map i x at ha
  change (sheafExterior M p).val.map i (wedgeSection M p 0 U x (sheafExteriorUnit M U)) =
    (sheafExterior M p).val.map i x
  calc
    _ = wedgeSection M p 0 V ((sheafExterior M p).val.map i x)
        ((sheafExterior M 0).val.map i (sheafExteriorUnit M U)) :=
      wedgeSection_restrict M p 0 i x (sheafExteriorUnit M U)
    _ = wedgeSection M p 0 V ((sheafExterior M p).val.map i x) (sheafExteriorUnit M V) :=
      congrArg (wedgeSection M p 0 V ((sheafExterior M p).val.map i x))
        (sheafExteriorUnit_restrict M i)
    _ = _ := by simpa only [ha] using wedgeSection_unit_right_raw M p V a

end Projective.GeometricCohomology
