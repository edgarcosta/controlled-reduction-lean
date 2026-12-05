import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Quotient.Bilinear
import PoleReduction.DifferentialForms.SheafGodement.Cosimplicial
import PoleReduction.DifferentialForms.SheafGodement.Pullback

/-!
# Bilinear Godement pairings on the finite total complex

Section pairings pass to stalks by the neighborhood-colimit universal property.
Pointwise stalk multiplication then gives bilinear pairings on each Godement iterate.
The front and back simplex inclusions give Alexander-Whitney components with sign (-1)^(q*s).
The coproduct universal property extends them to the existing finite total diagonals.

The cohomology unit and associativity laws remain unproved.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat.Presheaf

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}

structure SectionBilinear (M N P : RSheaf R T) where
  app (V : Opens T) : M.obj.obj (op V) →ₗ[R] N.obj.obj (op V) →ₗ[R] P.obj.obj (op V)
  naturality {V W : Opens T} (i : V ⟶ W)
    (x : M.obj.obj (op W)) (y : N.obj.obj (op W)) :
    P.obj.map i.op (app W x y) = app V (M.obj.map i.op x) (N.obj.map i.op y)

def sectionDegreeTransport (K : RSheafComplex R T) {a b : Nat} (e : a = b)
    (V : Opens T) : (K.X a).obj.obj (op V) →ₗ[R] (K.X b).obj.obj (op V) :=
  (eqToHom (congrArg (fun n => (K.X n).obj.obj (op V)) e)).hom

@[simp] theorem sectionDegreeTransport_rfl (K : RSheafComplex R T) (a : Nat)
    (V : Opens T) : sectionDegreeTransport K (rfl : a = a) V = LinearMap.id := rfl

structure SectionPairing (K L P : RSheafComplex R T) where
  pairing (q t : Nat) : SectionBilinear (K.X q) (L.X t) (P.X (q + t))
  leibniz (q t : Nat) (V : Opens T)
    (x : (K.X q).obj.obj (op V)) (y : (L.X t).obj.obj (op V)) :
    ((P.d (q + t) (q + t + 1)).hom.app (op V)) (pairing q t |>.app V x y) =
      sectionDegreeTransport P (by omega : q + 1 + t = q + t + 1) V
        ((pairing (q + 1) t).app V (((K.d q (q + 1)).hom.app (op V)) x) y) +
      (-1 : R) ^ q • sectionDegreeTransport P (by omega : q + (t + 1) = q + t + 1) V
        ((pairing q (t + 1)).app V x (((L.d t (t + 1)).hom.app (op V)) y))

def SectionPairing.app {K L P : RSheafComplex R T} (mu : SectionPairing K L P)
    (q t : Nat) (V : Opens T) :
    (K.X q).obj.obj (op V) →ₗ[R] (L.X t).obj.obj (op V) →ₗ[R]
      (P.X (q + t)).obj.obj (op V) := (mu.pairing q t).app V

structure SectionDGA (K : RSheafComplex R T) extends SectionPairing K K K where
  unit (V : Opens T) : (K.X 0).obj.obj (op V)
  unit_naturality {V W : Opens T} (i : V ⟶ W) :
    (K.X 0).obj.map i.op (unit W) = unit V
  unit_closed (V : Opens T) : ((K.d 0 1).hom.app (op V)) (unit V) = 0
  unit_left (q : Nat) (V : Opens T) (x : (K.X q).obj.obj (op V)) :
    sectionDegreeTransport K (Nat.zero_add q) V
      (toSectionPairing.app 0 q V (unit V) x) = x
  unit_right (q : Nat) (V : Opens T) (x : (K.X q).obj.obj (op V)) :
    sectionDegreeTransport K (Nat.add_zero q) V
      (toSectionPairing.app q 0 V x (unit V)) = x
  assoc (q t u : Nat) (V : Opens T)
    (x : (K.X q).obj.obj (op V)) (y : (K.X t).obj.obj (op V))
    (z : (K.X u).obj.obj (op V)) :
    sectionDegreeTransport K (Nat.add_assoc q t u) V
      (toSectionPairing.app (q + t) u V (toSectionPairing.app q t V x y) z) =
      toSectionPairing.app q (t + u) V x (toSectionPairing.app t u V y z)

def hyperHDegreeTransport (K : RSheafComplex R T) {a b : Nat} (e : a = b) :
    HyperH K a ≃ₗ[R] HyperH K b := by
  subst b
  exact LinearEquiv.refl R _

@[simp] theorem hyperHDegreeTransport_rfl (K : RSheafComplex R T) (a : Nat) :
    hyperHDegreeTransport K (rfl : a = a) = LinearEquiv.refl R _ := rfl

@[simp] theorem hyperHDegreeTransport_trans (K : RSheafComplex R T)
    {a b c : Nat} (e : a = b) (f : b = c) (x : HyperH K a) :
    hyperHDegreeTransport K f (hyperHDegreeTransport K e x) =
      hyperHDegreeTransport K (e.trans f) x := by
  subst b; subst c; rfl

@[simp] theorem hyperHDegreeTransport_symm (K : RSheafComplex R T)
    {a b : Nat} (e : a = b) (x : HyperH K a) :
    hyperHDegreeTransport K e.symm (hyperHDegreeTransport K e x) = x := by
  subst b; rfl

namespace SectionBilinear

variable {M N P : RSheaf R T} (mu : SectionBilinear M N P) (x : T)

def germPairing (V W : Opens T) (hxV : x ∈ V) (hxW : x ∈ W) :
    M.obj.obj (op V) →ₗ[R] N.obj.obj (op W) →ₗ[R] ((stalkFunctor (ModuleCat R) x).obj P.obj) :=
  (((mu.app (V ⊓ W)).compl₁₂
    (M.obj.map (homOfLE inf_le_left).op).hom
    (N.obj.map (homOfLE inf_le_right).op).hom).compr₂
      (TopCat.Presheaf.germ P.obj (V ⊓ W) x ⟨hxV, hxW⟩).hom)

theorem germPairing_restrict_left {V V' W : Opens T} (i : V' ⟶ V)
    (hxV' : x ∈ V') (hxW : x ∈ W)
    (a : M.obj.obj (op V)) (b : N.obj.obj (op W)) :
    mu.germPairing x V' W hxV' hxW (M.obj.map i.op a) b =
      mu.germPairing x V W (i.le hxV') hxW a b := by
  let j : V' ⊓ W ⟶ V ⊓ W := homOfLE (inf_le_inf i.le le_rfl)
  have h := mu.naturality j
    (M.obj.map (homOfLE inf_le_left).op a)
    (N.obj.map (homOfLE inf_le_right).op b)
  have hm : i.op ≫ (homOfLE (inf_le_left : V' ⊓ W ≤ V')).op =
      (homOfLE (inf_le_left : V ⊓ W ≤ V)).op ≫ j.op := Subsingleton.elim _ _
  have hn : (homOfLE (inf_le_right : V' ⊓ W ≤ W)).op =
      (homOfLE (inf_le_right : V ⊓ W ≤ W)).op ≫ j.op := Subsingleton.elim _ _
  simp only [germPairing, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
  rw [← ConcreteCategory.comp_apply, ← M.obj.map_comp, hm, M.obj.map_comp,
    ConcreteCategory.comp_apply, hn, N.obj.map_comp, ConcreteCategory.comp_apply, ← h]
  exact congrArg (fun f => f (mu.app (V ⊓ W)
    (M.obj.map (homOfLE inf_le_left).op a)
    (N.obj.map (homOfLE inf_le_right).op b))) (TopCat.Presheaf.germ_res P.obj j x ⟨hxV', hxW⟩)

theorem germPairing_restrict_right {V W W' : Opens T} (i : W' ⟶ W)
    (hxV : x ∈ V) (hxW' : x ∈ W')
    (a : M.obj.obj (op V)) (b : N.obj.obj (op W)) :
    mu.germPairing x V W' hxV hxW' a (N.obj.map i.op b) =
      mu.germPairing x V W hxV (i.le hxW') a b := by
  let j : V ⊓ W' ⟶ V ⊓ W := homOfLE (inf_le_inf le_rfl i.le)
  have h := mu.naturality j
    (M.obj.map (homOfLE inf_le_left).op a)
    (N.obj.map (homOfLE inf_le_right).op b)
  have hm : (homOfLE (inf_le_left : V ⊓ W' ≤ V)).op =
      (homOfLE (inf_le_left : V ⊓ W ≤ V)).op ≫ j.op := Subsingleton.elim _ _
  have hn : i.op ≫ (homOfLE (inf_le_right : V ⊓ W' ≤ W')).op =
      (homOfLE (inf_le_right : V ⊓ W ≤ W)).op ≫ j.op := Subsingleton.elim _ _
  simp only [germPairing, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
  rw [← ConcreteCategory.comp_apply, ← N.obj.map_comp, hn, N.obj.map_comp,
    ConcreteCategory.comp_apply, hm, M.obj.map_comp, ConcreteCategory.comp_apply, ← h]
  exact congrArg (fun f => f (mu.app (V ⊓ W)
    (M.obj.map (homOfLE inf_le_left).op a)
    (N.obj.map (homOfLE inf_le_right).op b))) (TopCat.Presheaf.germ_res P.obj j x ⟨hxV, hxW'⟩)

def rightStalkCocone (V : Opens T) (hxV : x ∈ V) :
    Cocone ((OpenNhds.inclusion x).op ⋙ N.obj) where
  pt := ModuleCat.of R (M.obj.obj (op V) →ₗ[R] (stalkFunctor (ModuleCat R) x).obj P.obj)
  ι :=
    { app := fun W => ModuleCat.ofHom (mu.germPairing x V W.unop.1 hxV W.unop.2).flip
      naturality := by
        intro W W' i
        apply ModuleCat.hom_ext
        ext b
        change (mu.germPairing x V W'.unop.1 hxV W'.unop.2).flip
          (N.obj.map i b) = (mu.germPairing x V W.unop.1 hxV W.unop.2).flip b
        ext a
        exact mu.germPairing_restrict_right x i.unop hxV W'.unop.2 a b }

def rightStalk (V : Opens T) (hxV : x ∈ V) :
    M.obj.obj (op V) →ₗ[R] ((stalkFunctor (ModuleCat R) x).obj N.obj) →ₗ[R]
      (stalkFunctor (ModuleCat R) x).obj P.obj :=
  (colimit.desc _ (mu.rightStalkCocone x V hxV)).hom.flip

theorem rightStalk_germ (V W : Opens T) (hxV : x ∈ V) (hxW : x ∈ W)
    (a : M.obj.obj (op V)) (b : N.obj.obj (op W)) :
    mu.rightStalk x V hxV a (TopCat.Presheaf.germ N.obj W x hxW b) =
      mu.germPairing x V W hxV hxW a b := by
  have h := colimit.ι_desc (mu.rightStalkCocone x V hxV) (op ⟨W, hxW⟩)
  have h' := congrArg (fun f => f.hom b) h
  change _ = (mu.germPairing x V W hxV hxW).flip b at h'
  exact LinearMap.congr_fun h' a

def stalkCocone : Cocone ((OpenNhds.inclusion x).op ⋙ M.obj) where
  pt := ModuleCat.of R (((stalkFunctor (ModuleCat R) x).obj N.obj) →ₗ[R]
    (stalkFunctor (ModuleCat R) x).obj P.obj)
  ι :=
    { app := fun V => ModuleCat.ofHom (mu.rightStalk x V.unop.1 V.unop.2)
      naturality := by
        intro V V' i
        apply ModuleCat.hom_ext
        ext a
        change mu.rightStalk x V'.unop.1 V'.unop.2 (M.obj.map i a) =
          mu.rightStalk x V.unop.1 V.unop.2 a
        ext b
        obtain ⟨W, hxW, c, rfl⟩ := TopCat.Presheaf.exists_germ_eq (C := ModuleCat R) N.obj b
        change mu.rightStalk x V'.unop.1 V'.unop.2
          (M.obj.map i.unop.op a) (TopCat.Presheaf.germ N.obj W x hxW c) =
          mu.rightStalk x V.unop.1 V.unop.2 a (TopCat.Presheaf.germ N.obj W x hxW c)
        rw [rightStalk_germ, rightStalk_germ]
        exact mu.germPairing_restrict_left x i.unop V'.unop.2 hxW a c }

def stalk : ((stalkFunctor (ModuleCat R) x).obj M.obj) →ₗ[R]
    ((stalkFunctor (ModuleCat R) x).obj N.obj) →ₗ[R]
      (stalkFunctor (ModuleCat R) x).obj P.obj :=
  (colimit.desc _ (mu.stalkCocone x)).hom

theorem stalk_germ (V W : Opens T) (hxV : x ∈ V) (hxW : x ∈ W)
    (a : M.obj.obj (op V)) (b : N.obj.obj (op W)) :
    mu.stalk x (TopCat.Presheaf.germ M.obj V x hxV a)
      (TopCat.Presheaf.germ N.obj W x hxW b) =
      mu.germPairing x V W hxV hxW a b := by
  have h := colimit.ι_desc (mu.stalkCocone x) (op ⟨V, hxV⟩)
  have h' := congrArg (fun f => f.hom a) h
  change _ = mu.rightStalk x V hxV a at h'
  exact (LinearMap.congr_fun h' (TopCat.Presheaf.germ N.obj W x hxW b)).trans
    (mu.rightStalk_germ x V W hxV hxW a b)

@[simp] theorem germPairing_same (V : Opens T) (hxV : x ∈ V)
    (a : M.obj.obj (op V)) (b : N.obj.obj (op V)) :
    mu.germPairing x V V hxV hxV a b =
      TopCat.Presheaf.germ P.obj V x hxV (mu.app V a b) := by
  let i : V ⊓ V ⟶ V := homOfLE inf_le_left
  have h := mu.naturality i a b
  have hi : (homOfLE (inf_le_right : V ⊓ V ≤ V)) = i := Subsingleton.elim _ _
  simp only [germPairing, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
  rw [hi, ← h]
  exact congrArg (fun f => f (mu.app V a b)) (TopCat.Presheaf.germ_res P.obj i x ⟨hxV, hxV⟩)

@[simp] theorem stalk_germ_same (V : Opens T) (hxV : x ∈ V)
    (a : M.obj.obj (op V)) (b : N.obj.obj (op V)) :
    mu.stalk x (TopCat.Presheaf.germ M.obj V x hxV a)
      (TopCat.Presheaf.germ N.obj V x hxV b) =
      TopCat.Presheaf.germ P.obj V x hxV (mu.app V a b) := by
  rw [stalk_germ, germPairing_same]

def productSectionsIso (F : T → RSheaf R T) (V : Opens T) :
    (∏ᶜ F).obj.obj (op V) ≅ ModuleCat.of R (∀ x : T, (F x).obj.obj (op V)) := by
  let ev := TopCat.Sheaf.forget (ModuleCat R) T ⋙
    (CategoryTheory.evaluation _ (ModuleCat R)).obj (op V)
  have : PreservesLimitsOfShape (Discrete T) ev := by
    dsimp [ev]
    have : PreservesLimitsOfShape (Discrete T)
        ((CategoryTheory.evaluation _ (ModuleCat R)).obj (op V)) :=
      evaluation_preservesLimitsOfShape _
    exact comp_preservesLimitsOfShape _ _
  exact asIso (piComparison ev F) ≪≫ ModuleCat.piIsoPi _

@[simp] theorem productSectionsIso_projection (F : T → RSheaf R T) (V : Opens T) (x : T) :
    (productSectionsIso F V).hom ≫ ModuleCat.ofHom (LinearMap.proj x) =
      (Pi.π F x).hom.app (op V) := by
  simp only [productSectionsIso, Iso.trans_hom, asIso_hom, Category.assoc,
    ModuleCat.piIsoPi_hom_ker_subtype]
  exact piComparison_comp_π _ _ _

theorem productSectionsIso_apply (F : T → RSheaf R T) (V : Opens T) (x : T)
    (a : (∏ᶜ F).obj.obj (op V)) :
    ((productSectionsIso F V).toLinearEquiv a) x = (Pi.π F x).hom.app (op V) a :=
  congrArg (fun f => f.hom a) (productSectionsIso_projection F V x)

open Classical in
def skyscraperSectionsIso (A : ModuleCat R) (y : T) (V : Opens T) (hy : y ∈ V) :
    (skyscraperSheaf y A).obj.obj (op V) ≅ A := eqToIso (ite_eq_left hy)

open Classical in
theorem skyscraperSectionsIso_naturality (A : ModuleCat R) (y : T)
    {V W : Opens T} (i : V ⟶ W) (hy : y ∈ V) :
    (skyscraperSheaf y A).obj.map i.op ≫ (skyscraperSectionsIso A y V hy).hom =
      (skyscraperSectionsIso A y W (i.le hy)).hom := by
  simp [skyscraperSectionsIso, skyscraperSheaf, skyscraperPresheaf, hy, i.le hy]

open Classical in
theorem skyscraperSectionsIso_inv_naturality (A : ModuleCat R) (y : T)
    {V W : Opens T} (i : V ⟶ W) (hy : y ∈ V) :
    (skyscraperSectionsIso A y W (i.le hy)).inv ≫ (skyscraperSheaf y A).obj.map i.op =
      (skyscraperSectionsIso A y V hy).inv := by
  simp [skyscraperSectionsIso, skyscraperSheaf, skyscraperPresheaf, hy, i.le hy]

open Classical in
def skyscraperPairing (y : T) (V : Opens T) :
    (skyscraperSheaf y ((stalkFunctor (ModuleCat R) y).obj M.obj)).obj.obj (op V) →ₗ[R]
    (skyscraperSheaf y ((stalkFunctor (ModuleCat R) y).obj N.obj)).obj.obj (op V) →ₗ[R]
    (skyscraperSheaf y ((stalkFunctor (ModuleCat R) y).obj P.obj)).obj.obj (op V) := by
  classical
  exact if h : y ∈ V then
    ((mu.stalk y).compl₁₂
      (skyscraperSectionsIso _ y V h).hom.hom
      (skyscraperSectionsIso _ y V h).hom.hom).compr₂
      (skyscraperSectionsIso _ y V h).inv.hom
    else 0

open Classical in
theorem skyscraperPairing_naturality (y : T) {V W : Opens T} (i : V ⟶ W)
    (a : (skyscraperSheaf y ((stalkFunctor (ModuleCat R) y).obj M.obj)).obj.obj (op W))
    (b : (skyscraperSheaf y ((stalkFunctor (ModuleCat R) y).obj N.obj)).obj.obj (op W)) :
    (skyscraperSheaf y ((stalkFunctor (ModuleCat R) y).obj P.obj)).obj.map i.op
      (mu.skyscraperPairing y W a b) =
    mu.skyscraperPairing y V
      ((skyscraperSheaf y ((stalkFunctor (ModuleCat R) y).obj M.obj)).obj.map i.op a)
      ((skyscraperSheaf y ((stalkFunctor (ModuleCat R) y).obj N.obj)).obj.map i.op b) := by
  classical
  by_cases hV : y ∈ V
  · have hW : y ∈ W := i.le hV
    simp only [skyscraperPairing, dite_eq_left hV, dite_eq_left hW,
      LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
    simp only [← ConcreteCategory.comp_apply, skyscraperSectionsIso_naturality]
    rw [skyscraperSectionsIso_inv_naturality _ y i hV]
  · have hz : IsZero
        ((skyscraperSheaf y ((stalkFunctor (ModuleCat R) y).obj P.obj)).obj.obj (op V)) := by
      change IsZero (if y ∈ V then (stalkFunctor (ModuleCat R) y).obj P.obj
        else ⊤_ (ModuleCat R))
      rw [ite_eq_right hV]
      exact (isZero_zero (ModuleCat R)).of_iso HasZeroObject.zeroIsoTerminal.symm
    have := ModuleCat.subsingleton_of_isZero hz
    exact Subsingleton.elim _ _

open Classical in
def stalkProductCoordinates (M : RSheaf R T) (V : Opens T) :
    ((Godement.stalkProduct (ModuleCat R) T).obj M).obj.obj (op V) ≃ₗ[R]
      (∀ y : T, (skyscraperSheaf y ((stalkFunctor (ModuleCat R) y).obj M.obj)).obj.obj
        (op V)) :=
  (productSectionsIso (fun y : T =>
    skyscraperSheaf y ((stalkFunctor (ModuleCat R) y).obj M.obj)) V).toLinearEquiv

open Classical in
def stalkProductApp (V : Opens T) :
    ((Godement.stalkProduct (ModuleCat R) T).obj M).obj.obj (op V) →ₗ[R]
    ((Godement.stalkProduct (ModuleCat R) T).obj N).obj.obj (op V) →ₗ[R]
    ((Godement.stalkProduct (ModuleCat R) T).obj P).obj.obj (op V) := by
  classical
  let eM := stalkProductCoordinates M V
  let eN := stalkProductCoordinates N V
  let eP := stalkProductCoordinates P V
  exact LinearMap.mk₂ R (fun a b => eP.symm
    (fun y => mu.skyscraperPairing y V (eM a y) (eN b y)))
    (by intro a a' b; apply eP.injective
        simp only [map_add, LinearEquiv.apply_symm_apply]
        ext y
        simp only [map_add, LinearMap.add_apply, Pi.add_apply])
    (by intro c a b; apply eP.injective
        simp only [map_smul, LinearEquiv.apply_symm_apply]
        ext y
        simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply])
    (by intro a b b'; apply eP.injective
        simp only [map_add, LinearEquiv.apply_symm_apply]
        ext y
        simp only [map_add, Pi.add_apply])
    (by intro c a b; apply eP.injective
        simp only [map_smul, LinearEquiv.apply_symm_apply]
        ext y
        simp only [map_smul, Pi.smul_apply])

open Classical in
theorem stalkProductApp_coordinates (V : Opens T)
    (a : ((Godement.stalkProduct (ModuleCat R) T).obj M).obj.obj (op V))
    (b : ((Godement.stalkProduct (ModuleCat R) T).obj N).obj.obj (op V)) (y : T) :
    (stalkProductCoordinates P V (mu.stalkProductApp V a b)) y =
      mu.skyscraperPairing y V (stalkProductCoordinates M V a y)
        (stalkProductCoordinates N V b y) := by
  exact congrArg (fun f => f y) ((stalkProductCoordinates P V).apply_symm_apply _)

open Classical in
theorem stalkProductCoordinates_restrict (M : RSheaf R T) {V W : Opens T}
    (i : V ⟶ W) (a : ((Godement.stalkProduct (ModuleCat R) T).obj M).obj.obj (op W))
    (y : T) :
    (stalkProductCoordinates M V
      (((Godement.stalkProduct (ModuleCat R) T).obj M).obj.map i.op a)) y =
      (skyscraperSheaf y ((stalkFunctor (ModuleCat R) y).obj M.obj)).obj.map i.op
        (stalkProductCoordinates M W a y) := by
  simp only [stalkProductCoordinates]
  erw [productSectionsIso_apply, productSectionsIso_apply]
  exact congrArg (fun f => f.hom a) ((Pi.π (fun y : T =>
    skyscraperSheaf y ((stalkFunctor (ModuleCat R) y).obj M.obj)) y).hom.naturality i.op)

def stalkProduct : SectionBilinear
    ((Godement.stalkProduct (ModuleCat R) T).obj M)
    ((Godement.stalkProduct (ModuleCat R) T).obj N)
    ((Godement.stalkProduct (ModuleCat R) T).obj P) where
  app V := mu.stalkProductApp V
  naturality {V W} i a b := by
    classical
    apply (stalkProductCoordinates P V).injective
    ext y
    rw [stalkProductCoordinates_restrict, stalkProductApp_coordinates,
      stalkProductApp_coordinates, stalkProductCoordinates_restrict,
      stalkProductCoordinates_restrict]
    exact mu.skyscraperPairing_naturality y i _ _

open Classical in
theorem stalkProductCoordinates_evaluation (M : RSheaf R T) (V : Opens T)
    (y : T) (hy : y ∈ V)
    (a : ((Godement.stalkProduct (ModuleCat R) T).obj M).obj.obj (op V)) :
    (skyscraperSectionsIso ((stalkFunctor (ModuleCat R) y).obj M.obj) y V hy).hom
      (stalkProductCoordinates M V a y) = Godement.stalkProductEvaluation M V y hy a := by
  unfold stalkProductCoordinates
  erw [productSectionsIso_apply]
  rfl

theorem stalkProductApp_evaluation (V : Opens T) (y : T) (hy : y ∈ V)
    (a : ((Godement.stalkProduct (ModuleCat R) T).obj M).obj.obj (op V))
    (b : ((Godement.stalkProduct (ModuleCat R) T).obj N).obj.obj (op V)) :
    Godement.stalkProductEvaluation P V y hy (mu.stalkProductApp V a b) =
      mu.stalk y (Godement.stalkProductEvaluation M V y hy a)
        (Godement.stalkProductEvaluation N V y hy b) := by
  classical
  rw [← stalkProductCoordinates_evaluation, stalkProductApp_coordinates]
  simp only [skyscraperPairing, dite_eq_left hy, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply]
  rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]
  rw [stalkProductCoordinates_evaluation, stalkProductCoordinates_evaluation]
  rfl

def iterate (n : Nat) : SectionBilinear
    ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) n).obj M)
    ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) n).obj N)
    ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) n).obj P) :=
  Nat.rec (motive := fun n => SectionBilinear
    ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) n).obj M)
    ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) n).obj N)
    ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) n).obj P))
    mu (fun _ ih => ih.stalkProduct) n

end SectionBilinear

def godementBidegreePairing {K L P : RSheafComplex R T} (mu : SectionPairing K L P)
    (r q s t : Nat) :
    ((godementBicomplex K).X r).X q →ₗ[R] ((godementBicomplex L).X s).X t →ₗ[R]
      ((godementBicomplex P).X (r + s)).X (q + t) :=
  (-1 : R) ^ (q * s) •
    (((mu.pairing q t).iterate (r + s + 1)).app ⊤).compl₁₂
      (((godement (K.X q)).map (SimplexCategory.subinterval 0 r (by omega : 0 + r ≤ r + s))).hom.app
        (op ⊤)).hom
      (((godement (L.X t)).map (SimplexCategory.subinterval r s (le_refl (r + s)))).hom.app
        (op ⊤)).hom


def godementPairingRight {K L P : RSheafComplex R T} (mu : SectionPairing K L P)
    (a b r q : Nat) (hrq : r + q = a) :
    ((godementBicomplex K).X r).X q →ₗ[R] (RGamma L).X b →ₗ[R] (RGamma P).X (a + b) :=
  ((godementBicomplex L).totalDesc (c₁₂ := ComplexShape.up Nat) (i₁₂ := b)
    (A := ModuleCat.of R (((godementBicomplex K).X r).X q →ₗ[R] (RGamma P).X (a + b)))
    (fun s t hst => ModuleCat.ofHom
      (((godementBidegreePairing mu r q s t).compr₂
        ((godementBicomplex P).ιTotal (ComplexShape.up Nat) (r + s) (q + t) (a + b)
          (by
            change s + t = b at hst
            change (r + s) + (q + t) = a + b
            omega)).hom).flip))).hom.flip

def godementPairing {K L P : RSheafComplex R T} (mu : SectionPairing K L P)
    (a b : Nat) : (RGamma K).X a →ₗ[R] (RGamma L).X b →ₗ[R] (RGamma P).X (a + b) :=
  ((godementBicomplex K).totalDesc (c₁₂ := ComplexShape.up Nat) (i₁₂ := a)
    (A := ModuleCat.of R ((RGamma L).X b →ₗ[R] (RGamma P).X (a + b)))
    (fun r q hrq => ModuleCat.ofHom (godementPairingRight mu a b r q hrq))).hom


theorem godementPairing_ιTotal {K L P : RSheafComplex R T} (mu : SectionPairing K L P)
    (a b r q s t : Nat) (hrq : r + q = a) (hst : s + t = b)
    (x : ((godementBicomplex K).X r).X q) (y : ((godementBicomplex L).X s).X t) :
    godementPairing mu a b
      ((godementBicomplex K).ιTotal (ComplexShape.up Nat) r q a hrq x)
      ((godementBicomplex L).ιTotal (ComplexShape.up Nat) s t b hst y) =
      (godementBicomplex P).ιTotal (ComplexShape.up Nat) (r + s) (q + t) (a + b)
        (by change (r + s) + (q + t) = a + b; omega)
        (godementBidegreePairing mu r q s t x y) := by
  simp only [godementPairing, godementPairingRight]
  erw [← ConcreteCategory.comp_apply, HomologicalComplex₂.ι_totalDesc]
  change (((((godementBicomplex L).ιTotal (ComplexShape.up Nat) s t b hst) ≫
    (_ : (RGamma L).X b ⟶ ModuleCat.of R
      (((godementBicomplex K).X r).X q →ₗ[R] (RGamma P).X (a + b)))) y) x) = _
  rw [HomologicalComplex₂.ι_totalDesc]
  rfl


def hyperHUnit {K : RSheafComplex R T} (A : SectionDGA K) : HyperH K 0 :=
  (Godement.hyperHZeroCyclesEquiv K).symm ⟨A.unit ⊤, A.unit_closed ⊤⟩

@[simp] theorem hyperHUnit_sections {K : RSheafComplex R T} (A : SectionDGA K) :
    (Godement.hyperHZeroCyclesEquiv K) (hyperHUnit A) =
      ⟨A.unit ⊤, A.unit_closed ⊤⟩ := LinearEquiv.apply_symm_apply _ _


end Projective.GeometricCohomology

namespace Projective.GeometricCohomology.SectionBilinear
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {M N P M' N' P' : RSheaf R T}
local notation "Iter" => Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T)

theorem stalk_naturality (mu : SectionBilinear M N P) (nu : SectionBilinear M' N' P')
    (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P')
    (hc : ∀ (V : Opens T) (a : M.obj.obj (op V)) (b : N.obj.obj (op V)),
      h.hom.app (op V) (mu.app V a b) =
        nu.app V (f.hom.app (op V) a) (g.hom.app (op V) b))
    (x : T) (a : (stalkFunctor (ModuleCat R) x).obj M.obj)
    (b : (stalkFunctor (ModuleCat R) x).obj N.obj) :
    (stalkFunctor (ModuleCat R) x).map h.hom (mu.stalk x a b) =
      nu.stalk x ((stalkFunctor (ModuleCat R) x).map f.hom a)
        ((stalkFunctor (ModuleCat R) x).map g.hom b) := by
  obtain ⟨V, hxV, a, rfl⟩ := exists_germ_eq M.obj a
  obtain ⟨W, hWV, hxW, b, rfl⟩ := exists_le_germ_eq N.obj b hxV
  rw [← germ_res_apply M.obj (homOfLE hWV) x hxW a]
  rw [stalk_germ_same, stalkFunctor_map_germ_apply, stalkFunctor_map_germ_apply,
    stalkFunctor_map_germ_apply, stalk_germ_same, hc]

open Classical in
theorem stalkProduct_ext (M : RSheaf R T) (V : Opens T)
    {a b : ((Godement.stalkProduct (ModuleCat R) T).obj M).obj.obj (op V)}
    (h : ∀ (x : T) (hx : x ∈ V),
      Godement.stalkProductEvaluation M V x hx a =
        Godement.stalkProductEvaluation M V x hx b) : a = b := by
  classical
  apply (stalkProductCoordinates M V).injective
  ext x
  by_cases hx : x ∈ V
  · apply (skyscraperSectionsIso _ x V hx).toLinearEquiv.injective
    change (skyscraperSectionsIso _ x V hx).hom _ =
      (skyscraperSectionsIso _ x V hx).hom _
    simpa only [stalkProductCoordinates_evaluation] using h x hx
  · have hz : IsZero
        ((skyscraperSheaf x ((stalkFunctor (ModuleCat R) x).obj M.obj)).obj.obj (op V)) := by
      change IsZero (if x ∈ V then (stalkFunctor (ModuleCat R) x).obj M.obj
        else ⊤_ (ModuleCat R))
      rw [ite_eq_right hx]
      exact (isZero_zero (ModuleCat R)).of_iso HasZeroObject.zeroIsoTerminal.symm
    have := ModuleCat.subsingleton_of_isZero hz
    exact Subsingleton.elim _ _

theorem stalkProduct_unit (mu : SectionBilinear M N P) (V : Opens T)
    (a : M.obj.obj (op V)) (b : N.obj.obj (op V)) :
    ((Godement.unit T).app P).hom.app (op V) (mu.app V a b) =
      mu.stalkProduct.app V (((Godement.unit T).app M).hom.app (op V) a)
        (((Godement.unit T).app N).hom.app (op V) b) := by
  apply stalkProduct_ext P V
  intro x hx
  change _ = Godement.stalkProductEvaluation P V x hx (mu.stalkProductApp V _ _)
  rw [stalkProductApp_evaluation]
  simp only [← ConcreteCategory.comp_apply, Godement.unit_stalkProductEvaluation]
  exact (mu.stalk_germ_same x V hx a b).symm
theorem stalkProduct_naturality (mu : SectionBilinear M N P)
    (nu : SectionBilinear M' N' P') (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P')
    (hc : ∀ (V : Opens T) (a : M.obj.obj (op V)) (b : N.obj.obj (op V)),
      h.hom.app (op V) (mu.app V a b) =
        nu.app V (f.hom.app (op V) a) (g.hom.app (op V) b))
    (V : Opens T)
    (a : ((Godement.stalkProduct (ModuleCat R) T).obj M).obj.obj (op V))
    (b : ((Godement.stalkProduct (ModuleCat R) T).obj N).obj.obj (op V)) :
    ((Godement.stalkProduct (ModuleCat R) T).map h).hom.app (op V)
      (mu.stalkProduct.app V a b) =
    nu.stalkProduct.app V
      (((Godement.stalkProduct (ModuleCat R) T).map f).hom.app (op V) a)
      (((Godement.stalkProduct (ModuleCat R) T).map g).hom.app (op V) b) := by
  apply stalkProduct_ext P' V
  intro x hx
  change _ = Godement.stalkProductEvaluation P' V x hx (nu.stalkProductApp V _ _)
  rw [stalkProductApp_evaluation]
  rw [← ConcreteCategory.comp_apply, Godement.stalkProductEvaluation_map,
    ConcreteCategory.comp_apply]
  change (stalkFunctor (ModuleCat R) x).map h.hom
    (Godement.stalkProductEvaluation P V x hx (mu.stalkProductApp V a b)) = _
  rw [stalkProductApp_evaluation, mu.stalk_naturality nu f g h hc]
  have hf := congrArg (fun k => k a) (Godement.stalkProductEvaluation_map f V x hx)
  have hg := congrArg (fun k => k b) (Godement.stalkProductEvaluation_map g V x hx)
  simp only [ConcreteCategory.comp_apply] at hf hg
  rw [hf, hg]

theorem iterate_naturality (mu : SectionBilinear M N P)
    (nu : SectionBilinear M' N' P') (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P')
    (hc : ∀ (V : Opens T) (a : M.obj.obj (op V)) (b : N.obj.obj (op V)),
      h.hom.app (op V) (mu.app V a b) =
        nu.app V (f.hom.app (op V) a) (g.hom.app (op V) b))
    (n : Nat) (V : Opens T)
    (a : ((Iter n).obj M).obj.obj (op V))
    (b : ((Iter n).obj N).obj.obj (op V)) :
    ((Iter n).map h).hom.app (op V)
      ((mu.iterate n).app V a b) =
    (nu.iterate n).app V
      (((Iter n).map f).hom.app (op V) a)
      (((Iter n).map g).hom.app (op V) b) := by
  induction n generalizing V with
  | zero => exact hc V a b
  | succ n ih =>
    exact (mu.iterate n).stalkProduct_naturality (nu.iterate n) _ _ _ ih V a b

open Godement.MonadResolution in
theorem iterate_coface (mu : SectionBilinear M N P) (n : Nat) (i : Fin (n + 1))
    (V : Opens T)
    (a : ((Iter n).obj M).obj.obj (op V))
    (b : ((Iter n).obj N).obj.obj (op V)) :
    ((coface (Godement.stalkMonad (ModuleCat R) T) n i).app P).hom.app (op V)
      ((mu.iterate n).app V a b) =
    (mu.iterate (n + 1)).app V
      (((coface (Godement.stalkMonad (ModuleCat R) T) n i).app M).hom.app (op V) a)
      (((coface (Godement.stalkMonad (ModuleCat R) T) n i).app N).hom.app (op V) b) := by
  have hunit : (Godement.stalkMonad (ModuleCat R) T).η = Godement.unit T :=
    Godement.adjunction_unit T
  induction n generalizing V with
  | zero =>
    have hi : i = 0 := by apply Fin.ext; omega
    subst i
    rw [coface_zero, coface_zero, coface_zero, hunit]
    exact mu.stalkProduct_unit V a b
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      rw [coface_zero, coface_zero, coface_zero, hunit]
      exact (mu.iterate (n + 1)).stalkProduct_unit V a b
    | succ i =>
      rw [coface_succ, coface_succ, coface_succ]
      exact (mu.iterate n).stalkProduct_naturality (mu.iterate (n + 1))
        ((coface (Godement.stalkMonad (ModuleCat R) T) n i).app M)
        ((coface (Godement.stalkMonad (ModuleCat R) T) n i).app N)
        ((coface (Godement.stalkMonad (ModuleCat R) T) n i).app P) (ih i) V a b

end Projective.GeometricCohomology.SectionBilinear

namespace Projective.GeometricCohomology.SectionBilinear
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {M N P : RSheaf R T}

theorem stalkProduct_stalkRetraction (mu : SectionBilinear M N P) (x : T)
    (a : (stalkFunctor (ModuleCat R) x).obj
      ((Godement.stalkProduct (ModuleCat R) T).obj M).obj)
    (b : (stalkFunctor (ModuleCat R) x).obj
      ((Godement.stalkProduct (ModuleCat R) T).obj N).obj) :
    Godement.stalkRetraction T P x (mu.stalkProduct.stalk x a b) =
      mu.stalk x (Godement.stalkRetraction T M x a)
        (Godement.stalkRetraction T N x b) := by
  obtain ⟨V, hxV, a, rfl⟩ := exists_germ_eq
    ((Godement.stalkProduct (ModuleCat R) T).obj M).obj a
  obtain ⟨W, hWV, hxW, b, rfl⟩ := exists_le_germ_eq
    ((Godement.stalkProduct (ModuleCat R) T).obj N).obj b hxV
  rw [← germ_res_apply ((Godement.stalkProduct (ModuleCat R) T).obj M).obj
    (homOfLE hWV) x hxW a]
  rw [stalk_germ_same]
  have hr (Q : RSheaf R T)
      (c : ((Godement.stalkProduct (ModuleCat R) T).obj Q).obj.obj (op W)) :
      Godement.stalkRetraction T Q x
        (germ ((Godement.stalkProduct (ModuleCat R) T).obj Q).obj W x hxW c) =
      Godement.stalkProductEvaluation Q W x hxW c :=
    congrArg (fun k => k c) (Godement.germ_stalkRetraction Q W x hxW)
  rw [hr, hr, hr]
  exact mu.stalkProductApp_evaluation W x hxW _ b

theorem stalkProduct_multiplication (mu : SectionBilinear M N P) (V : Opens T)
    (a : ((Godement.stalkProduct (ModuleCat R) T).obj
      ((Godement.stalkProduct (ModuleCat R) T).obj M)).obj.obj (op V))
    (b : ((Godement.stalkProduct (ModuleCat R) T).obj
      ((Godement.stalkProduct (ModuleCat R) T).obj N)).obj.obj (op V)) :
    ((Godement.stalkMonad (ModuleCat R) T).μ.app P).hom.app (op V)
      (mu.stalkProduct.stalkProduct.app V a b) =
    mu.stalkProduct.app V
      (((Godement.stalkMonad (ModuleCat R) T).μ.app M).hom.app (op V) a)
      (((Godement.stalkMonad (ModuleCat R) T).μ.app N).hom.app (op V) b) := by
  apply stalkProduct_ext P V
  intro x hx
  change _ = Godement.stalkProductEvaluation P V x hx (mu.stalkProductApp V _ _)
  rw [stalkProductApp_evaluation]
  have hm (Q : RSheaf R T)
      (c : ((Godement.stalkProduct (ModuleCat R) T).obj
        ((Godement.stalkProduct (ModuleCat R) T).obj Q)).obj.obj (op V)) :
      Godement.stalkProductEvaluation Q V x hx
        (((Godement.stalkMonad (ModuleCat R) T).μ.app Q).hom.app (op V) c) =
      Godement.stalkRetraction T Q x
        (Godement.stalkProductEvaluation ((Godement.stalkProduct (ModuleCat R) T).obj Q)
          V x hx c) :=
    congrArg (fun k => k c) (Godement.multiplication_stalkProductEvaluation Q V x hx)
  rw [hm, hm, hm]
  change Godement.stalkRetraction T P x
    (Godement.stalkProductEvaluation ((Godement.stalkProduct (ModuleCat R) T).obj P)
      V x hx (mu.stalkProduct.stalkProductApp V a b)) = _
  rw [stalkProductApp_evaluation, stalkProduct_stalkRetraction]
open Godement.MonadResolution in
theorem iterate_codegeneracy (mu : SectionBilinear M N P) (n : Nat) (i : Fin (n + 1))
    (V : Opens T)
    (a : ((Godement.MonadResolution.iterate
      (Godement.stalkMonad (ModuleCat R) T) (n + 2)).obj M).obj.obj (op V))
    (b : ((Godement.MonadResolution.iterate
      (Godement.stalkMonad (ModuleCat R) T) (n + 2)).obj N).obj.obj (op V)) :
    ((codegeneracy (Godement.stalkMonad (ModuleCat R) T) n i).app P).hom.app (op V)
      ((mu.iterate (n + 2)).app V a b) =
    (mu.iterate (n + 1)).app V
      (((codegeneracy (Godement.stalkMonad (ModuleCat R) T) n i).app M).hom.app (op V) a)
      (((codegeneracy (Godement.stalkMonad (ModuleCat R) T) n i).app N).hom.app (op V) b) := by
  induction n generalizing V with
  | zero =>
    have hi : i = 0 := by apply Fin.ext; omega
    subst i
    rw [codegeneracy_zero, codegeneracy_zero, codegeneracy_zero]
    exact mu.stalkProduct_multiplication V a b
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      rw [codegeneracy_zero, codegeneracy_zero, codegeneracy_zero]
      exact (mu.iterate (n + 1)).stalkProduct_multiplication V a b
    | succ i =>
      rw [codegeneracy_succ, codegeneracy_succ, codegeneracy_succ]
      exact (mu.iterate (n + 2)).stalkProduct_naturality (mu.iterate (n + 1))
        ((codegeneracy (Godement.stalkMonad (ModuleCat R) T) n i).app M)
        ((codegeneracy (Godement.stalkMonad (ModuleCat R) T) n i).app N)
        ((codegeneracy (Godement.stalkMonad (ModuleCat R) T) n i).app P) (ih i) V a b

open Godement.MonadResolution in
theorem presentation_pairing (mu : SectionBilinear M N P)
    {a b : SimplexCategoryGenRel} (f : a ⟶ b) (V : Opens T)
    (x : ((cosimplicialPresentation (Godement.stalkMonad (ModuleCat R) T) M).obj a).obj.obj (op V))
    (y :
      ((cosimplicialPresentation (Godement.stalkMonad (ModuleCat R) T) N).obj a).obj.obj (op V)) :
    ((cosimplicialPresentation (Godement.stalkMonad (ModuleCat R) T) P).map f).hom.app (op V)
      ((mu.iterate (a.len + 1)).app V x y) =
    (mu.iterate (b.len + 1)).app V
      (((cosimplicialPresentation (Godement.stalkMonad (ModuleCat R) T) M).map f).hom.app (op V) x)
      (((cosimplicialPresentation (Godement.stalkMonad (ModuleCat R) T) N).map f).hom.app
        (op V) y) := by
  induction f with
  | id => rfl
  | @comp_δ n m f i ih =>
    simp only [Functor.map_comp, cosimplicialPresentation_map_coface]
    change ((coface (Godement.stalkMonad (ModuleCat R) T) (m + 1) i).app P).hom.app (op V)
      (((cosimplicialPresentation (Godement.stalkMonad (ModuleCat R) T) P).map f).hom.app (op V)
        ((mu.iterate (n + 1)).app V x y)) = _
    erw [ih, iterate_coface]
    rfl
  | @comp_σ n m f i ih =>
    simp only [Functor.map_comp, cosimplicialPresentation_map_codegeneracy]
    change ((codegeneracy (Godement.stalkMonad (ModuleCat R) T) m i).app P).hom.app (op V)
      (((cosimplicialPresentation (Godement.stalkMonad (ModuleCat R) T) P).map f).hom.app (op V)
        ((mu.iterate (n + 1)).app V x y)) = _
    erw [ih, iterate_codegeneracy]
    rfl

theorem godement_map_pairing (mu : SectionBilinear M N P)
    {a b : SimplexCategory} (f : a ⟶ b) (V : Opens T)
    (x : ((godement M).obj a).obj.obj (op V))
    (y : ((godement N).obj a).obj.obj (op V)) :
    ((godement P).map f).hom.app (op V)
      ((mu.iterate (a.len + 1)).app V x y) =
    (mu.iterate (b.len + 1)).app V
      (((godement M).map f).hom.app (op V) x)
      (((godement N).map f).hom.app (op V) y) :=
  mu.presentation_pairing (Godement.SimplexPresentation.fromSimplex.map f) V x y

end Projective.GeometricCohomology.SectionBilinear

open scoped Simplicial

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {T : TopCat.{0}}

lemma godement_d_apply (M : RSheaf R T) (n : Nat)
    (x : ((Godement.resolution M).X n).obj.obj (op ⊤)) :
    ((Godement.resolution M).d n (n + 1)).hom.app (op ⊤) x =
      ∑ i : Fin (n + 2), (-1 : Int) ^ i.val • ((godement M).δ i).hom.app (op ⊤) x := by
  change (rSections R T).map ((Godement.resolution M).d n (n + 1)) x = _
  rw [Godement.resolution_d, Godement.MonadResolution.differential_eq_sum,
    Functor.map_sum]
  simp only [Functor.map_zsmul, godement_coface]
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply,
    LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rfl

private lemma aw_front_left (r s : Nat) (i : Fin (r + 1)) :
    SimplexCategory.subinterval 0 r (by omega : 0 + r ≤ r + s) ≫
      SimplexCategory.δ (i.castLE (by omega : r + 1 ≤ r + s + 2)) =
    SimplexCategory.δ i.castSucc ≫
      SimplexCategory.subinterval 0 (r + 1) (by omega : 0 + (r + 1) ≤ r + s + 1) := by
  apply SimplexCategory.Hom.ext
  ext k
  simp [SimplexCategory.subinterval, SimplexCategory.δ, Fin.succAbove]
  split_ifs <;> simp_all only [Fin.lt_def, Fin.val_castLE,
    Fin.val_castSucc, Fin.val_succ, not_true_eq_false]

private lemma aw_back_left (r s : Nat) (i : Fin (r + 1)) :
    SimplexCategory.subinterval r s (le_refl (r + s)) ≫
      SimplexCategory.δ (i.castLE (by omega : r + 1 ≤ r + s + 2)) =
    SimplexCategory.subinterval (r + 1) s (by omega : r + 1 + s ≤ r + s + 1) := by
  apply SimplexCategory.Hom.ext
  ext k
  simp [SimplexCategory.subinterval, SimplexCategory.δ, Fin.succAbove]
  split_ifs <;> simp_all only [Fin.lt_def, Fin.val_castLE] <;> omega

private lemma aw_front_right (r s : Nat) (i : Fin (s + 1)) :
    SimplexCategory.subinterval 0 r (by omega : 0 + r ≤ r + s) ≫
      SimplexCategory.δ (⟨r + 1 + i.val, by omega⟩ : Fin (r + s + 2)) =
    SimplexCategory.subinterval 0 r (by omega : 0 + r ≤ r + s + 1) := by
  apply SimplexCategory.Hom.ext
  ext k
  simp [SimplexCategory.subinterval, SimplexCategory.δ, Fin.succAbove]
  split_ifs <;> simp_all only [] <;> omega

private lemma aw_back_right (r s : Nat) (i : Fin (s + 1)) :
    SimplexCategory.subinterval r s (le_refl (r + s)) ≫
      SimplexCategory.δ (⟨r + 1 + i.val, by omega⟩ : Fin (r + s + 2)) =
    SimplexCategory.δ i.succ ≫
      SimplexCategory.subinterval r (s + 1) (by omega : r + (s + 1) ≤ r + s + 1) := by
  apply SimplexCategory.Hom.ext
  ext k
  simp [SimplexCategory.subinterval, SimplexCategory.δ, Fin.succAbove]
  split_ifs <;> simp_all only [Fin.val_castSucc, Fin.val_succ] <;> omega
private lemma aw_front_last (r s : Nat) :
    SimplexCategory.δ (Fin.last (r + 1)) ≫
      SimplexCategory.subinterval 0 (r + 1) (by omega : 0 + (r + 1) ≤ r + s + 1) =
    SimplexCategory.subinterval 0 r (by omega : 0 + r ≤ r + s + 1) := by
  apply SimplexCategory.Hom.ext
  ext k
  simp [SimplexCategory.subinterval, SimplexCategory.δ, Fin.succAbove]

private lemma aw_back_zero (r s : Nat) :
    SimplexCategory.δ (0 : Fin (s + 2)) ≫
      SimplexCategory.subinterval r (s + 1) (by omega : r + (s + 1) ≤ r + s + 1) =
    SimplexCategory.subinterval (r + 1) s (by omega : r + 1 + s ≤ r + s + 1) := by
  apply SimplexCategory.Hom.ext
  ext k
  simp [SimplexCategory.subinterval, SimplexCategory.δ, Fin.succAbove]
  omega

namespace SectionBilinear
variable {M N P : RSheaf R T}

private def after (mu : SectionBilinear M N P) {a b c : Nat}
    (f : ⦋a⦌ ⟶ ⦋c⦌) (g : ⦋b⦌ ⟶ ⦋c⦌) :
    ((godement M).obj ⦋a⦌).obj.obj (op ⊤) →ₗ[R]
      ((godement N).obj ⦋b⦌).obj.obj (op ⊤) →ₗ[R]
        ((godement P).obj ⦋c⦌).obj.obj (op ⊤) :=
  ((mu.iterate (c + 1)).app ⊤).compl₁₂
    (((godement M).map f).hom.app (op ⊤)).hom
    (((godement N).map g).hom.app (op ⊤)).hom

private lemma after_comp (mu : SectionBilinear M N P) {a b c d : Nat}
    (f : ⦋a⦌ ⟶ ⦋c⦌) (g : ⦋b⦌ ⟶ ⦋c⦌) (h : ⦋c⦌ ⟶ ⦋d⦌)
    (x : ((godement M).obj ⦋a⦌).obj.obj (op ⊤))
    (y : ((godement N).obj ⦋b⦌).obj.obj (op ⊤)) :
    ((godement P).map h).hom.app (op ⊤) (mu.after f g x y) =
      mu.after (f ≫ h) (g ≫ h) x y := by
  unfold after
  erw [LinearMap.compl₁₂_apply, mu.godement_map_pairing]
  rw [Functor.map_comp, Functor.map_comp]
  rfl

def alexanderWhitney (mu : SectionBilinear M N P) (r s : Nat) :
    ((godement M).obj ⦋r⦌).obj.obj (op ⊤) →ₗ[R]
      ((godement N).obj ⦋s⦌).obj.obj (op ⊤) →ₗ[R]
        ((godement P).obj ⦋r + s⦌).obj.obj (op ⊤) :=
  mu.after (SimplexCategory.subinterval 0 r (by omega))
    (SimplexCategory.subinterval r s (le_refl (r + s)))

private lemma sum_split {A : Type*} [AddCommMonoid A] (r s : Nat)
    (f : Fin (r + s + 2) → A) :
    ∑ i, f i =
      (∑ i : Fin (r + 1), f (i.castLE (by omega))) +
      ∑ i : Fin (s + 1), f ⟨r + 1 + i.val, by omega⟩ := by
  have e : (r + 1) + (s + 1) = r + s + 2 := by omega
  rw [← Fin.sum_congr' f e, Fin.sum_univ_add]
  rfl

private lemma alternating_sum_split {A : Type*} [AddCommGroup A] (r s : Nat)
    (d : Fin (r + s + 2) → A) (l : Fin (r + 2) → A) (h : Fin (s + 2) → A)
    (hl : ∀ i : Fin (r + 1), d (i.castLE (by omega)) = l i.castSucc)
    (hr : ∀ i : Fin (s + 1), d ⟨r + 1 + i.val, by omega⟩ = h i.succ)
    (hb : l (Fin.last (r + 1)) = h 0) :
    ∑ i, (-1 : Int) ^ i.val • d i =
      (∑ i, (-1 : Int) ^ i.val • l i) +
        (-1 : Int) ^ r • ∑ i, (-1 : Int) ^ i.val • h i := by
  rw [sum_split r s]
  simp only [Fin.val_castLE, hl, hr]
  rw [Fin.sum_univ_castSucc (fun i : Fin (r + 2) => (-1 : Int) ^ i.val • l i),
    Fin.sum_univ_succ (fun i : Fin (s + 2) => (-1 : Int) ^ i.val • h i)]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, pow_zero, one_smul,
    Fin.val_succ, hb, smul_add]
  have hs : (∑ i : Fin (s + 1), (-1 : Int) ^ (r + 1 + i.val) • h i.succ) =
      (-1 : Int) ^ r • ∑ i : Fin (s + 1), (-1 : Int) ^ (i.val + 1) • h i.succ := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_smul]
    congr 1
    rw [pow_add, pow_add, pow_succ]
    ring
  rw [hs]
  have hp : (-1 : Int) ^ (r + 1) = -((-1 : Int) ^ r) := by
    rw [pow_succ]
    ring
  rw [hp, neg_smul]
  abel

private lemma after_precomp_left (mu : SectionBilinear M N P) {a a' b c : Nat}
    (f : ⦋a'⦌ ⟶ ⦋c⦌) (g : ⦋b⦌ ⟶ ⦋c⦌) (u : ⦋a⦌ ⟶ ⦋a'⦌)
    (x : ((godement M).obj ⦋a⦌).obj.obj (op ⊤))
    (y : ((godement N).obj ⦋b⦌).obj.obj (op ⊤)) :
    mu.after f g (((godement M).map u).hom.app (op ⊤) x) y =
      mu.after (u ≫ f) g x y := by
  unfold after
  rw [Functor.map_comp]
  rfl

private lemma after_precomp_right (mu : SectionBilinear M N P) {a b b' c : Nat}
    (f : ⦋a⦌ ⟶ ⦋c⦌) (g : ⦋b'⦌ ⟶ ⦋c⦌) (u : ⦋b⦌ ⟶ ⦋b'⦌)
    (x : ((godement M).obj ⦋a⦌).obj.obj (op ⊤))
    (y : ((godement N).obj ⦋b⦌).obj.obj (op ⊤)) :
    mu.after f g x (((godement N).map u).hom.app (op ⊤) y) =
      mu.after f (u ≫ g) x y := by
  unfold after
  rw [Functor.map_comp]
  rfl

private lemma alexanderWhitney_cast (mu : SectionBilinear M N P) (r s n : Nat)
    (e : r + s = n)
    (x : ((godement M).obj ⦋r⦌).obj.obj (op ⊤))
    (y : ((godement N).obj ⦋s⦌).obj.obj (op ⊤)) :
    sectionDegreeTransport (Godement.resolution P) e ⊤ (mu.alexanderWhitney r s x y) =
      mu.after (SimplexCategory.subinterval 0 r (by omega : 0 + r ≤ n))
        (SimplexCategory.subinterval r s (by omega : r + s ≤ n)) x y := by
  subst n
  rfl

theorem alexanderWhitney_leibniz (mu : SectionBilinear M N P) (r s : Nat)
    (x : ((godement M).obj ⦋r⦌).obj.obj (op ⊤))
    (y : ((godement N).obj ⦋s⦌).obj.obj (op ⊤)) :
    ((Godement.resolution P).d (r + s) (r + s + 1)).hom.app (op ⊤)
      (mu.alexanderWhitney r s x y) =
    sectionDegreeTransport (Godement.resolution P) (by omega : r + 1 + s = r + s + 1) ⊤
      (mu.alexanderWhitney (r + 1) s
        (((Godement.resolution M).d r (r + 1)).hom.app (op ⊤) x) y) +
    (-1 : Int) ^ r •
      sectionDegreeTransport (Godement.resolution P) (by omega : r + (s + 1) = r + s + 1) ⊤
        (mu.alexanderWhitney r (s + 1) x
          (((Godement.resolution N).d s (s + 1)).hom.app (op ⊤) y)) := by
  rw [godement_d_apply, alexanderWhitney_cast, alexanderWhitney_cast,
    godement_d_apply, godement_d_apply]
  simp only [alexanderWhitney, map_sum, map_zsmul, LinearMap.sum_apply,
    LinearMap.smul_apply, CosimplicialObject.δ, after_comp,
    after_precomp_left, after_precomp_right]
  apply alternating_sum_split r s
  · intro i
    rw [aw_front_left, aw_back_left]
  · intro i
    rw [aw_front_right, aw_back_right]
  · rw [aw_front_last, aw_back_zero]

end SectionBilinear
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {T : TopCat.{0}} {K L P : RSheafComplex R T}

theorem godementBidegreePairing_horizontal_leibniz (mu : SectionPairing K L P) (r q s t : Nat)
    (x : ((godementBicomplex K).X r).X q) (y : ((godementBicomplex L).X s).X t) :
    (((godementBicomplex P).d (r + s) (r + s + 1)).f (q + t))
        (godementBidegreePairing mu r q s t x y) =
      (eqToHom (congrArg (fun n => ((godementBicomplex P).X n).X (q + t))
        (by omega : r + 1 + s = r + s + 1)))
        (godementBidegreePairing mu (r + 1) q s t
          ((((godementBicomplex K).d r (r + 1)).f q) x) y) +
      (-1 : R) ^ (r + q) •
        (eqToHom (congrArg (fun n => ((godementBicomplex P).X n).X (q + t))
          (by omega : r + (s + 1) = r + s + 1)))
          (godementBidegreePairing mu r q (s + 1) t x
            ((((godementBicomplex L).d s (s + 1)).f t) y)) := by
  have hz (n : Nat)
      (z : ((Godement.resolution (P.X (q + t))).X (r + s + 1)).obj.obj (Opposite.op ⊤)) :
      (-1 : Int) ^ n • z = (-1 : R) ^ n • z := by
    simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using
      (Int.cast_smul_eq_zsmul R ((-1 : Int) ^ n) z).symm
  have he : (-1 : R) ^ (r + q) * (-1 : R) ^ (q * (s + 1)) =
      (-1 : R) ^ (q * s) * (-1 : R) ^ r := by
    rw [Nat.mul_add, Nat.mul_one, pow_add, pow_add]
    have hq : (-1 : R) ^ q * (-1 : R) ^ q = 1 := by
      rw [← mul_pow]
      simp
    calc
      _ = ((-1 : R) ^ (q * s) * (-1 : R) ^ r) *
          ((-1 : R) ^ q * (-1 : R) ^ q) := by ring
      _ = _ := by rw [hq, mul_one]
  change ((Godement.resolution (P.X (q + t))).d (r + s) (r + s + 1)).hom.app (Opposite.op ⊤)
      (((-1 : R) ^ (q * s)) • (mu.pairing q t).alexanderWhitney r s x y) = _
  rw [map_smul, (mu.pairing q t).alexanderWhitney_leibniz, hz, smul_add, smul_smul]
  change _ = sectionDegreeTransport (Godement.resolution (P.X (q + t)))
      (by omega : r + 1 + s = r + s + 1) ⊤
      (((-1 : R) ^ (q * s)) • (mu.pairing q t).alexanderWhitney (r + 1) s
        (((Godement.resolution (K.X q)).d r (r + 1)).hom.app (Opposite.op ⊤) x) y) +
    (-1 : R) ^ (r + q) •
      sectionDegreeTransport (Godement.resolution (P.X (q + t)))
        (by omega : r + (s + 1) = r + s + 1) ⊤
        (((-1 : R) ^ (q * (s + 1))) • (mu.pairing q t).alexanderWhitney r (s + 1) x
          (((Godement.resolution (L.X t)).d s (s + 1)).hom.app (Opposite.op ⊤) y))
  rw [map_smul, map_smul, smul_smul, he]

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology.SectionBilinear
variable {R : Type} [CommRing R] {T : TopCat.{0}}
local notation "Iter" => Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T)
variable {M N P M' N' P' Q S : RSheaf R T}

theorem stalk_leibniz (mu : SectionBilinear M N P)
    (nu : SectionBilinear M' N Q) (xi : SectionBilinear M N' S)
    (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P') (i : Q ⟶ P') (j : S ⟶ P') (c : R)
    (hc : ∀ (V : Opens T) (a : M.obj.obj (op V)) (b : N.obj.obj (op V)),
      h.hom.app (op V) (mu.app V a b) =
        i.hom.app (op V) (nu.app V (f.hom.app (op V) a) b) +
          c • j.hom.app (op V) (xi.app V a (g.hom.app (op V) b)))
    (x : T) (a : (stalkFunctor (ModuleCat R) x).obj M.obj)
    (b : (stalkFunctor (ModuleCat R) x).obj N.obj) :
    (stalkFunctor (ModuleCat R) x).map h.hom (mu.stalk x a b) =
      (stalkFunctor (ModuleCat R) x).map i.hom
        (nu.stalk x ((stalkFunctor (ModuleCat R) x).map f.hom a) b) +
      c • (stalkFunctor (ModuleCat R) x).map j.hom
        (xi.stalk x a ((stalkFunctor (ModuleCat R) x).map g.hom b)) := by
  obtain ⟨V, hxV, a, rfl⟩ := exists_germ_eq M.obj a
  obtain ⟨W, hWV, hxW, b, rfl⟩ := exists_le_germ_eq N.obj b hxV
  rw [← germ_res_apply M.obj (homOfLE hWV) x hxW a]
  rw [stalk_germ_same, stalkFunctor_map_germ_apply, stalkFunctor_map_germ_apply,
    stalkFunctor_map_germ_apply, stalk_germ_same, stalk_germ_same,
    stalkFunctor_map_germ_apply, stalkFunctor_map_germ_apply, hc]
  simp only [map_add, map_smul]

theorem stalkProduct_leibniz (mu : SectionBilinear M N P)
    (nu : SectionBilinear M' N Q) (xi : SectionBilinear M N' S)
    (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P') (i : Q ⟶ P') (j : S ⟶ P') (c : R)
    (hc : ∀ (V : Opens T) (a : M.obj.obj (op V)) (b : N.obj.obj (op V)),
      h.hom.app (op V) (mu.app V a b) =
        i.hom.app (op V) (nu.app V (f.hom.app (op V) a) b) +
          c • j.hom.app (op V) (xi.app V a (g.hom.app (op V) b)))
    (V : Opens T)
    (a : ((Godement.stalkProduct (ModuleCat R) T).obj M).obj.obj (op V))
    (b : ((Godement.stalkProduct (ModuleCat R) T).obj N).obj.obj (op V)) :
    ((Godement.stalkProduct (ModuleCat R) T).map h).hom.app (op V)
      (mu.stalkProduct.app V a b) =
    ((Godement.stalkProduct (ModuleCat R) T).map i).hom.app (op V)
      (nu.stalkProduct.app V
        (((Godement.stalkProduct (ModuleCat R) T).map f).hom.app (op V) a) b) +
    c • ((Godement.stalkProduct (ModuleCat R) T).map j).hom.app (op V)
      (xi.stalkProduct.app V a
        (((Godement.stalkProduct (ModuleCat R) T).map g).hom.app (op V) b)) := by
  apply stalkProduct_ext P' V
  intro x hx
  have he {A B : RSheaf R T} (u : A ⟶ B)
      (z : ((Godement.stalkProduct (ModuleCat R) T).obj A).obj.obj (op V)) :
      Godement.stalkProductEvaluation B V x hx
        (((Godement.stalkProduct (ModuleCat R) T).map u).hom.app (op V) z) =
      (stalkFunctor (ModuleCat R) x).map u.hom
        (Godement.stalkProductEvaluation A V x hx z) :=
    congrArg (fun k => k z) (Godement.stalkProductEvaluation_map u V x hx)
  simp only [map_add, map_smul]
  rw [he, he, he]
  change (stalkFunctor (ModuleCat R) x).map h.hom
    (Godement.stalkProductEvaluation P V x hx (mu.stalkProductApp V a b)) = _
  rw [stalkProductApp_evaluation, stalk_leibniz mu nu xi f g h i j c hc]
  change _ = (stalkFunctor (ModuleCat R) x).map i.hom
    (Godement.stalkProductEvaluation Q V x hx (nu.stalkProductApp V _ b)) +
      c • (stalkFunctor (ModuleCat R) x).map j.hom
        (Godement.stalkProductEvaluation S V x hx (xi.stalkProductApp V a _))
  rw [stalkProductApp_evaluation, stalkProductApp_evaluation, he, he]
theorem iterate_leibniz (mu : SectionBilinear M N P)
    (nu : SectionBilinear M' N Q) (xi : SectionBilinear M N' S)
    (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P') (i : Q ⟶ P') (j : S ⟶ P') (c : R)
    (hc : ∀ (V : Opens T) (a : M.obj.obj (op V)) (b : N.obj.obj (op V)),
      h.hom.app (op V) (mu.app V a b) =
        i.hom.app (op V) (nu.app V (f.hom.app (op V) a) b) +
          c • j.hom.app (op V) (xi.app V a (g.hom.app (op V) b)))
    (n : Nat) (V : Opens T)
    (a : ((Iter n).obj M).obj.obj (op V))
    (b : ((Iter n).obj N).obj.obj (op V)) :
    ((Iter n).map h).hom.app (op V)
      ((mu.iterate n).app V a b) =
    ((Iter n).map i).hom.app (op V)
      ((nu.iterate n).app V
        (((Iter n).map f).hom.app (op V) a) b) +
    c • ((Iter n).map j).hom.app (op V)
      ((xi.iterate n).app V a
        (((Iter n).map g).hom.app (op V) b)) := by
  induction n generalizing V with
  | zero => exact hc V a b
  | succ n ih =>
    exact (mu.iterate n).stalkProduct_leibniz (nu.iterate n) (xi.iterate n)
      _ _ _ _ _ c ih V a b

end Projective.GeometricCohomology.SectionBilinear

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {T : TopCat.{0}}
local notation "Iter" => Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T)

private lemma iterate_transport (K : RSheafComplex R T) (n : Nat) {a b : Nat}
    (e : a = b) (V : Opens T) :
    (((Iter n).map
      (eqToHom (congrArg K.X e))).hom.app (op V)) =
    ModuleCat.ofHom (sectionDegreeTransport
      (((Iter n).mapHomologicalComplex
         (ComplexShape.up Nat)).obj K) e V) := by
  subst b
  change (((Iter n).map
    (𝟙 (K.X a))).hom.app (op V)) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem SectionPairing.iterate_leibniz {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (n q t : Nat) (V : Opens T)
    (a : ((Godement.MonadResolution.iterate
      (Godement.stalkMonad (ModuleCat R) T) n).obj (K.X q)).obj.obj (op V))
    (b : ((Godement.MonadResolution.iterate
      (Godement.stalkMonad (ModuleCat R) T) n).obj (L.X t)).obj.obj (op V)) :
    ((Iter n).map
      (P.d (q + t) (q + t + 1))).hom.app (op V)
      (((mu.pairing q t).iterate n).app V a b) =
    sectionDegreeTransport
      (((Iter n).mapHomologicalComplex
         (ComplexShape.up Nat)).obj P)
      (by omega : q + 1 + t = q + t + 1) V
      (((mu.pairing (q + 1) t).iterate n).app V
        (((Iter n).map
          (K.d q (q + 1))).hom.app (op V) a) b) +
    (-1 : R) ^ q • sectionDegreeTransport
      (((Iter n).mapHomologicalComplex
         (ComplexShape.up Nat)).obj P)
      (by omega : q + (t + 1) = q + t + 1) V
      (((mu.pairing q (t + 1)).iterate n).app V a
        (((Iter n).map
          (L.d t (t + 1))).hom.app (op V) b)) := by
  have hc (W : Opens T) (x : (K.X q).obj.obj (op W)) (y : (L.X t).obj.obj (op W)) :
      (P.d (q + t) (q + t + 1)).hom.app (op W) (mu.app q t W x y) =
      (eqToHom (congrArg P.X (by omega : q + 1 + t = q + t + 1))).hom.app (op W)
        (mu.app (q + 1) t W ((K.d q (q + 1)).hom.app (op W) x) y) +
      (-1 : R) ^ q •
        (eqToHom (congrArg P.X (by omega : q + (t + 1) = q + t + 1))).hom.app (op W)
          (mu.app q (t + 1) W x ((L.d t (t + 1)).hom.app (op W) y)) := by
    have ht {A B : RSheaf R T} (e : A = B) :
        (eqToHom e).hom.app (op W) =
          eqToHom (congrArg (fun Z => Z.obj.obj (op W)) e) := by
      subst B
      rfl
    rw [ht, ht]
    exact mu.leibniz q t W x y
  have h := (mu.pairing q t).iterate_leibniz (mu.pairing (q + 1) t)
    (mu.pairing q (t + 1)) (K.d q (q + 1)) (L.d t (t + 1))
    (P.d (q + t) (q + t + 1))
    (eqToHom (congrArg P.X (by omega : q + 1 + t = q + t + 1)))
    (eqToHom (congrArg P.X (by omega : q + (t + 1) = q + t + 1)))
    ((-1 : R) ^ q) hc n V a b
  erw [iterate_transport P n (by omega : q + 1 + t = q + t + 1) V,
    iterate_transport P n (by omega : q + (t + 1) = q + t + 1) V] at h
  exact h
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {T : TopCat.{0}} {K L P : RSheafComplex R T}
local notation "Iter" => Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T)

lemma godement_map_sections_naturality {M N : RSheaf R T} (f : M ⟶ N)
    {a b : SimplexCategory} (u : a ⟶ b) (V : Opens T)
    (x : ((godement M).obj a).obj.obj (op V)) :
    ((Iter (b.len + 1)).map f).hom.app (op V)
      (((godement M).map u).hom.app (op V) x) =
    ((godement N).map u).hom.app (op V)
      (((Iter (a.len + 1)).map f).hom.app (op V) x) :=
  congrArg (fun k => k.hom.app (op V) x) ((godementFunctor.map f).naturality u)

theorem SectionPairing.alexanderWhitney_internal_leibniz (mu : SectionPairing K L P)
    (r q s t : Nat)
    (x : ((godementBicomplex K).X r).X q) (y : ((godementBicomplex L).X s).X t) :
    ((Iter (r + s + 1)).map (P.d (q + t) (q + t + 1))).hom.app (op ⊤)
      ((mu.pairing q t).alexanderWhitney r s x y) =
    sectionDegreeTransport
      (((Iter (r + s + 1)).mapHomologicalComplex (ComplexShape.up Nat)).obj P)
      (by omega : q + 1 + t = q + t + 1) ⊤
      ((mu.pairing (q + 1) t).alexanderWhitney r s
        (((Iter (r + 1)).map (K.d q (q + 1))).hom.app (op ⊤) x) y) +
    (-1 : R) ^ q • sectionDegreeTransport
      (((Iter (r + s + 1)).mapHomologicalComplex (ComplexShape.up Nat)).obj P)
      (by omega : q + (t + 1) = q + t + 1) ⊤
      ((mu.pairing q (t + 1)).alexanderWhitney r s x
        (((Iter (s + 1)).map (L.d t (t + 1))).hom.app (op ⊤) y)) := by
  have h := mu.iterate_leibniz (r + s + 1) q t ⊤
    (((godement (K.X q)).map
      (SimplexCategory.subinterval 0 r (by omega : 0 + r ≤ r + s))).hom.app (op ⊤) x)
    (((godement (L.X t)).map
      (SimplexCategory.subinterval r s (le_refl (r + s)))).hom.app (op ⊤) y)
  rw [godement_map_sections_naturality, godement_map_sections_naturality] at h
  exact h

private lemma signed_internal_algebra {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] C) (g : B →ₗ[R] C) (u : A) (v : B) (q s : Nat) :
    (-1 : R) ^ (q * s) • (f u + (-1 : R) ^ q • g v) =
      (-1 : R) ^ s • f ((-1 : R) ^ ((q + 1) * s) • u) +
      (-1 : R) ^ q • g ((-1 : R) ^ (q * s) • v) := by
  have he : (-1 : R) ^ s * (-1 : R) ^ ((q + 1) * s) = (-1 : R) ^ (q * s) := by
    rw [Nat.add_mul, Nat.one_mul, pow_add]
    have hs : (-1 : R) ^ s * (-1 : R) ^ s = 1 := by rw [← mul_pow]; simp
    calc
      _ = (-1 : R) ^ (q * s) * ((-1 : R) ^ s * (-1 : R) ^ s) := by ring
      _ = _ := by rw [hs, mul_one]
  rw [smul_add, map_smul, map_smul, smul_smul, smul_smul, smul_smul, he,
    mul_comm ((-1 : R) ^ (q * s)) ((-1 : R) ^ q)]

theorem godementBidegreePairing_internal_leibniz (mu : SectionPairing K L P) (r q s t : Nat)
    (x : ((godementBicomplex K).X r).X q) (y : ((godementBicomplex L).X s).X t) :
    ((godementBicomplex P).X (r + s)).d (q + t) (q + t + 1)
      (godementBidegreePairing mu r q s t x y) =
    (-1 : R) ^ s •
      (eqToHom (congrArg (fun n => ((godementBicomplex P).X (r + s)).X n)
        (by omega : q + 1 + t = q + t + 1)))
        (godementBidegreePairing mu r (q + 1) s t
          (((godementBicomplex K).X r).d q (q + 1) x) y) +
    (-1 : R) ^ q •
      (eqToHom (congrArg (fun n => ((godementBicomplex P).X (r + s)).X n)
        (by omega : q + (t + 1) = q + t + 1)))
        (godementBidegreePairing mu r q s (t + 1) x
          (((godementBicomplex L).X s).d t (t + 1) y)) := by
  change ((Iter (r + s + 1)).map (P.d (q + t) (q + t + 1))).hom.app (op ⊤)
    (((-1 : R) ^ (q * s)) • (mu.pairing q t).alexanderWhitney r s x y) = _
  rw [map_smul]
  calc
    _ = (-1 : R) ^ (q * s) • _ :=
      congrArg (fun z => (-1 : R) ^ (q * s) • z)
        (mu.alexanderWhitney_internal_leibniz r q s t x y)
    _ = _ := signed_internal_algebra
      (sectionDegreeTransport
        (((Iter (r + s + 1)).mapHomologicalComplex (ComplexShape.up Nat)).obj P)
        (by omega : q + 1 + t = q + t + 1) ⊤)
      (sectionDegreeTransport
        (((Iter (r + s + 1)).mapHomologicalComplex (ComplexShape.up Nat)).obj P)
        (by omega : q + (t + 1) = q + t + 1) ⊤)
      ((mu.pairing (q + 1) t).alexanderWhitney r s
        (((Iter (r + 1)).map (K.d q (q + 1))).hom.app (op ⊤) x) y)
      ((mu.pairing q (t + 1)).alexanderWhitney r s x
        (((Iter (s + 1)).map (L.d t (t + 1))).hom.app (op ⊤) y)) q s

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {T : TopCat.{0}}

lemma godementTotal_d_ι (K : RSheafComplex R T) (r q n : Nat) (h : r + q = n)
    (x : ((godementBicomplex K).X r).X q) :
    (RGamma K).d n (n + 1)
      ((godementBicomplex K).ιTotal (ComplexShape.up Nat) r q n h x) =
    (godementBicomplex K).ιTotal (ComplexShape.up Nat) (r + 1) q (n + 1)
      (by change r + 1 + q = n + 1; omega)
      ((((godementBicomplex K).d r (r + 1)).f q) x) +
    (-1 : R) ^ r •
      (godementBicomplex K).ιTotal (ComplexShape.up Nat) r (q + 1) (n + 1)
      (by change r + (q + 1) = n + 1; omega)
        (((godementBicomplex K).X r).d q (q + 1) x) := by
  have he : (godementBicomplex K).ιTotal (ComplexShape.up Nat) r q n h ≫
      (RGamma K).d n (n + 1) =
      ((godementBicomplex K).d r (r + 1)).f q ≫
        (godementBicomplex K).ιTotal (ComplexShape.up Nat) (r + 1) q (n + 1)
      (by change r + 1 + q = n + 1; omega) +
      (-1 : Intˣ) ^ r • (((godementBicomplex K).X r).d q (q + 1) ≫
        (godementBicomplex K).ιTotal (ComplexShape.up Nat) r (q + 1) (n + 1)
      (by change r + (q + 1) = n + 1; omega)) := by
    change (godementBicomplex K).ιTotal (ComplexShape.up Nat) r q n h ≫
      ((godementBicomplex K).total (ComplexShape.up Nat)).d n (n + 1) = _
    rw [HomologicalComplex₂.total_d, CategoryTheory.Preadditive.comp_add,
      HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
      (godementBicomplex K).d₁_eq (ComplexShape.up Nat) rfl q (n + 1)
      (by change r + 1 + q = n + 1; omega),
      (godementBicomplex K).d₂_eq (ComplexShape.up Nat) r rfl (n + 1)
      (by change r + (q + 1) = n + 1; omega)]
    change (1 : Intˣ) • _ + (-1 : Intˣ) ^ r • _ = _
    rw [one_smul]
  rw [Units.smul_def] at he
  change _ = _ + (-1 : Int) ^ r • _ at he
  have he' := congrArg (fun f => f.hom x) he
  simp only [ModuleCat.hom_add, ModuleCat.hom_zsmul, ModuleCat.hom_comp,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply] at he'
  have hz (z : (RGamma K).X (n + 1)) : (-1 : Int) ^ r • z = (-1 : R) ^ r • z := by
    simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using
      (Int.cast_smul_eq_zsmul R ((-1 : Int) ^ r) z).symm
  rw [hz] at he'
  exact he'
end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {T : TopCat.{0}}

private lemma total_ι_cast_left (K : RSheafComplex R T) (r r' q n : Nat)
    (e : r = r') (h : r' + q = n) (x : ((godementBicomplex K).X r).X q) :
    (godementBicomplex K).ιTotal (ComplexShape.up Nat) r' q n h
      (eqToHom (congrArg (fun m => ((godementBicomplex K).X m).X q) e) x) =
    (godementBicomplex K).ιTotal (ComplexShape.up Nat) r q n (by
      change r + q = n; omega) x := by
  subst r'
  rfl

private lemma total_ι_cast_right (K : RSheafComplex R T) (r q q' n : Nat)
    (e : q = q') (h : r + q' = n) (x : ((godementBicomplex K).X r).X q) :
    (godementBicomplex K).ιTotal (ComplexShape.up Nat) r q' n h
      (eqToHom (congrArg (fun m => ((godementBicomplex K).X r).X m) e) x) =
    (godementBicomplex K).ιTotal (ComplexShape.up Nat) r q n (by
      change r + q = n; omega) x := by
  subst q'
  rfl

private lemma total_ι_cast (K : RSheafComplex R T) (r q n m : Nat)
    (e : n = m) (h : r + q = n) (x : ((godementBicomplex K).X r).X q) :
    eqToHom (congrArg (RGamma K).X e)
      ((godementBicomplex K).ιTotal (ComplexShape.up Nat) r q n h x) =
    (godementBicomplex K).ιTotal (ComplexShape.up Nat) r q m (h.trans e) x := by
  subst m
  rfl

lemma godementPairing_d_left_summands {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b r q s t : Nat) (hrq : r + q = a) (hst : s + t = b)
    (x : ((godementBicomplex K).X r).X q) (y : ((godementBicomplex L).X s).X t) :
    godementPairing mu (a + 1) b
      ((RGamma K).d a (a + 1)
        ((godementBicomplex K).ιTotal (ComplexShape.up Nat) r q a hrq x))
      ((godementBicomplex L).ιTotal (ComplexShape.up Nat) s t b hst y) =
    (godementBicomplex P).ιTotal (ComplexShape.up Nat) (r + 1 + s) (q + t) (a + 1 + b)
      (by change r + 1 + s + (q + t) = a + 1 + b; omega)
      (godementBidegreePairing mu (r + 1) q s t
        ((((godementBicomplex K).d r (r + 1)).f q) x) y) +
    (-1 : R) ^ r •
      (godementBicomplex P).ιTotal (ComplexShape.up Nat) (r + s) (q + 1 + t) (a + 1 + b)
        (by change r + s + (q + 1 + t) = a + 1 + b; omega)
        (godementBidegreePairing mu r (q + 1) s t
          (((godementBicomplex K).X r).d q (q + 1) x) y) := by
  rw [godementTotal_d_ι]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [godementPairing_ιTotal, godementPairing_ιTotal]

lemma godementPairing_d_right_summands {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b r q s t : Nat) (hrq : r + q = a) (hst : s + t = b)
    (x : ((godementBicomplex K).X r).X q) (y : ((godementBicomplex L).X s).X t) :
    godementPairing mu a (b + 1)
      ((godementBicomplex K).ιTotal (ComplexShape.up Nat) r q a hrq x)
      ((RGamma L).d b (b + 1)
        ((godementBicomplex L).ιTotal (ComplexShape.up Nat) s t b hst y)) =
    (godementBicomplex P).ιTotal (ComplexShape.up Nat) (r + (s + 1)) (q + t) (a + (b + 1))
      (by change r + (s + 1) + (q + t) = a + (b + 1); omega)
      (godementBidegreePairing mu r q (s + 1) t x
        ((((godementBicomplex L).d s (s + 1)).f t) y)) +
    (-1 : R) ^ s •
      (godementBicomplex P).ιTotal (ComplexShape.up Nat) (r + s) (q + (t + 1)) (a + (b + 1))
        (by change r + s + (q + (t + 1)) = a + (b + 1); omega)
        (godementBidegreePairing mu r q s (t + 1) x
          (((godementBicomplex L).X s).d t (t + 1) y)) := by
  rw [godementTotal_d_ι, map_add, map_smul,
    godementPairing_ιTotal, godementPairing_ιTotal]

lemma godementPairing_d_summands {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b r q s t : Nat) (hrq : r + q = a) (hst : s + t = b)
    (x : ((godementBicomplex K).X r).X q) (y : ((godementBicomplex L).X s).X t) :
    (RGamma P).d (a + b) (a + b + 1)
      (godementPairing mu a b
        ((godementBicomplex K).ιTotal (ComplexShape.up Nat) r q a hrq x)
        ((godementBicomplex L).ιTotal (ComplexShape.up Nat) s t b hst y)) =
    (godementBicomplex P).ιTotal (ComplexShape.up Nat) (r + 1 + s) (q + t) (a + b + 1)
      (by change r + 1 + s + (q + t) = a + b + 1; omega)
      (godementBidegreePairing mu (r + 1) q s t
        ((((godementBicomplex K).d r (r + 1)).f q) x) y) +
    (-1 : R) ^ (r + q) •
      (godementBicomplex P).ιTotal (ComplexShape.up Nat) (r + (s + 1)) (q + t) (a + b + 1)
        (by change r + (s + 1) + (q + t) = a + b + 1; omega)
        (godementBidegreePairing mu r q (s + 1) t x
          ((((godementBicomplex L).d s (s + 1)).f t) y)) +
    (-1 : R) ^ (r + s) • (
      (-1 : R) ^ s •
        (godementBicomplex P).ιTotal (ComplexShape.up Nat) (r + s) (q + 1 + t) (a + b + 1)
          (by change r + s + (q + 1 + t) = a + b + 1; omega)
          (godementBidegreePairing mu r (q + 1) s t
            (((godementBicomplex K).X r).d q (q + 1) x) y) +
      (-1 : R) ^ q •
        (godementBicomplex P).ιTotal (ComplexShape.up Nat) (r + s) (q + (t + 1)) (a + b + 1)
          (by change r + s + (q + (t + 1)) = a + b + 1; omega)
          (godementBidegreePairing mu r q s (t + 1) x
            (((godementBicomplex L).X s).d t (t + 1) y))) := by
  rw [godementPairing_ιTotal, godementTotal_d_ι,
    godementBidegreePairing_horizontal_leibniz, godementBidegreePairing_internal_leibniz]
  simp only [map_add, map_smul]
  rw [total_ι_cast_left, total_ι_cast_left, total_ι_cast_right, total_ι_cast_right] <;> omega

private lemma total_leibniz_algebra {A : Type*} [AddCommGroup A] [Module R A]
    (u v w z : A) (r q s : Nat) :
    u + (-1 : R) ^ (r + q) • v +
      (-1 : R) ^ (r + s) • ((-1 : R) ^ s • w + (-1 : R) ^ q • z) =
    u + (-1 : R) ^ r • w + (-1 : R) ^ (r + q) • (v + (-1 : R) ^ s • z) := by
  have he : (-1 : R) ^ (r + s) * (-1 : R) ^ s = (-1 : R) ^ r := by
    rw [pow_add, mul_assoc, ← mul_pow]
    simp
  rw [smul_add, smul_smul, smul_smul, he]
  simp only [smul_add, smul_smul, pow_add]
  module

lemma godementPairing_leibniz_summands {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b r q s t : Nat) (hrq : r + q = a) (hst : s + t = b)
    (x : ((godementBicomplex K).X r).X q) (y : ((godementBicomplex L).X s).X t) :
    (RGamma P).d (a + b) (a + b + 1)
      (godementPairing mu a b
        ((godementBicomplex K).ιTotal (ComplexShape.up Nat) r q a hrq x)
        ((godementBicomplex L).ιTotal (ComplexShape.up Nat) s t b hst y)) =
    eqToHom (congrArg (RGamma P).X (by omega : a + 1 + b = a + b + 1))
      (godementPairing mu (a + 1) b
        ((RGamma K).d a (a + 1)
          ((godementBicomplex K).ιTotal (ComplexShape.up Nat) r q a hrq x))
        ((godementBicomplex L).ιTotal (ComplexShape.up Nat) s t b hst y)) +
    (-1 : R) ^ a •
      eqToHom (congrArg (RGamma P).X (by omega : a + (b + 1) = a + b + 1))
        (godementPairing mu a (b + 1)
          ((godementBicomplex K).ιTotal (ComplexShape.up Nat) r q a hrq x)
          ((RGamma L).d b (b + 1)
            ((godementBicomplex L).ιTotal (ComplexShape.up Nat) s t b hst y))) := by
  rw [godementPairing_d_summands, godementPairing_d_left_summands,
    godementPairing_d_right_summands]
  simp only [map_add, map_smul]
  erw [total_ι_cast P _ _ _ _ (by omega : a + 1 + b = a + b + 1),
    total_ι_cast P _ _ _ _ (by omega : a + 1 + b = a + b + 1),
    total_ι_cast P _ _ _ _ (by omega : a + (b + 1) = a + b + 1),
    total_ι_cast P _ _ _ _ (by omega : a + (b + 1) = a + b + 1)]
  subst a
  subst b
  exact total_leibniz_algebra (R := R) (A := (RGamma P).X (r + q + (s + t) + 1)) _ _ _ _ r q s

theorem godementPairing_leibniz {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b : Nat)
    (x : (RGamma K).X a) (y : (RGamma L).X b) :
    (RGamma P).d (a + b) (a + b + 1) (godementPairing mu a b x y) =
    eqToHom (congrArg (RGamma P).X (by omega : a + 1 + b = a + b + 1))
      (godementPairing mu (a + 1) b ((RGamma K).d a (a + 1) x) y) +
    (-1 : R) ^ a •
      eqToHom (congrArg (RGamma P).X (by omega : a + (b + 1) = a + b + 1))
        (godementPairing mu a (b + 1) x ((RGamma L).d b (b + 1) y)) := by
  let f : (RGamma K).X a →ₗ[R] (RGamma L).X b →ₗ[R] (RGamma P).X (a + b + 1) :=
    (godementPairing mu a b).compr₂ ((RGamma P).d (a + b) (a + b + 1)).hom
  let g : (RGamma K).X a →ₗ[R] (RGamma L).X b →ₗ[R] (RGamma P).X (a + b + 1) :=
    (((godementPairing mu (a + 1) b).compl₁₂ ((RGamma K).d a (a + 1)).hom
      LinearMap.id).compr₂
        (eqToHom (congrArg (RGamma P).X (by omega : a + 1 + b = a + b + 1))).hom) +
    (-1 : R) ^ a •
      (((godementPairing mu a (b + 1)).compl₁₂ LinearMap.id ((RGamma L).d b (b + 1)).hom).compr₂
         (eqToHom (congrArg (RGamma P).X (by omega : a + (b + 1) = a + b + 1))).hom)
  change f x y = g x y
  suffices he : ModuleCat.ofHom f = ModuleCat.ofHom g from congrArg (fun u => u.hom x y) he
  apply HomologicalComplex₂.total.hom_ext (K := godementBicomplex K)
  intro r q hrq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change f ((godementBicomplex K).ιTotal (ComplexShape.up Nat) r q a hrq z) =
    g ((godementBicomplex K).ιTotal (ComplexShape.up Nat) r q a hrq z)
  suffices he : ModuleCat.ofHom
      (f ((godementBicomplex K).ιTotal (ComplexShape.up Nat) r q a hrq z)) =
      ModuleCat.ofHom (g ((godementBicomplex K).ιTotal (ComplexShape.up Nat) r q a hrq z))
      from congrArg ModuleCat.Hom.hom he
  apply HomologicalComplex₂.total.hom_ext (K := godementBicomplex L)
  intro s t hst
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  exact godementPairing_leibniz_summands mu a b r q s t hrq hst z w

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {T : TopCat.{0}}

private abbrev productShortComplex (K : RSheafComplex R T) (a : Nat) :=
  (RGamma K).sc' (a - 1) a (a + 1)

private def productHomologyIso (K : RSheafComplex R T) (a : Nat) :
    HyperH K a ≅ (productShortComplex K a).moduleCatLeftHomologyData.H := by
  have hp : (ComplexShape.up Nat).prev a = a - 1 := by
    cases a with
    | zero =>
      apply (ComplexShape.up Nat).prev_eq_self'
      intro j
      change ¬j + 1 = 0
      omega
    | succ a => exact (ComplexShape.up Nat).prev_eq' (show a + 1 = a + 1 from rfl)
  have hn : (ComplexShape.up Nat).next a = a + 1 :=
    (ComplexShape.up Nat).next_eq' rfl
  exact (ShortComplex.homologyFunctor (ModuleCat R)).mapIso
    ((RGamma K).isoSc' (i := a - 1) (j := a) (k := a + 1) hp hn) ≪≫
      (productShortComplex K a).moduleCatHomologyIso

private abbrev productCycles (K : RSheafComplex R T) (a : Nat) :=
  LinearMap.ker ((RGamma K).d a (a + 1)).hom

private abbrev productBoundaries (K : RSheafComplex R T) (a : Nat) :=
  (productShortComplex K a).moduleCatToCycles.range

lemma godementPairing_closed {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b : Nat) (x : (RGamma K).X a) (y : (RGamma L).X b)
    (hx : (RGamma K).d a (a + 1) x = 0) (hy : (RGamma L).d b (b + 1) y = 0) :
    (RGamma P).d (a + b) (a + b + 1) (godementPairing mu a b x y) = 0 := by
  rw [godementPairing_leibniz, hx, hy]
  simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]

private def productCyclePairing {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b : Nat) :
    productCycles K a →ₗ[R] productCycles L b →ₗ[R] productCycles P (a + b) :=
  ((godementPairing mu a b).compl₁₂ (productCycles K a).subtype
    (productCycles L b).subtype).codRestrict₂ (productCycles P (a + b)).subtype
      (Submodule.injective_subtype _) (fun x y =>
        ⟨⟨godementPairing mu a b x.val y.val,
          godementPairing_closed mu a b x.val y.val x.property y.property⟩, rfl⟩)

private lemma productCyclePairing_val {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b : Nat) (x : productCycles K a) (y : productCycles L b) :
    (productCyclePairing mu a b x y).val = godementPairing mu a b x.val y.val :=
  LinearMap.codRestrict₂_apply
    ((godementPairing mu a b).compl₁₂ (productCycles K a).subtype
      (productCycles L b).subtype) (productCycles P (a + b)).subtype
    (Submodule.injective_subtype _) (fun x y =>
      ⟨⟨godementPairing mu a b x.val y.val,
        godementPairing_closed mu a b x.val y.val x.property y.property⟩, rfl⟩) x y

private lemma d_transport (C : CochainComplex (ModuleCat R) Nat) {a a' b b' : Nat}
    (e : a = a') (f : b = b') (x : C.X a) :
    C.d a' b' (eqToHom (congrArg C.X e) x) =
      eqToHom (congrArg C.X f) (C.d a b x) := by
  subst a'
  subst b'
  rfl
private lemma cast_symm (C : CochainComplex (ModuleCat R) Nat) {a b : Nat}
    (e : a = b) (x : C.X a) :
    eqToHom (congrArg C.X e.symm) (eqToHom (congrArg C.X e) x) = x := by
  subst b
  rfl

private lemma productCyclePairing_boundary_left {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b : Nat) (x : (RGamma K).X (a - 1))
    (y : productCycles L b) :
    productCyclePairing mu a b ((productShortComplex K a).moduleCatToCycles x) y ∈
      productBoundaries P (a + b) := by
  cases a with
  | zero =>
    have hx : (productShortComplex K 0).moduleCatToCycles x = 0 := by
      apply Subtype.ext
      change (RGamma K).d 0 0 x = 0
      rw [(RGamma K).shape 0 0 (by change ¬0 + 1 = 0; omega)]
      rfl
    rw [hx, map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | succ a =>
    let v := godementPairing mu a b x y.val
    have hd := godementPairing_leibniz mu a b x y.val
    rw [y.property, map_zero, map_zero, smul_zero, add_zero] at hd
    refine ⟨eqToHom (congrArg (RGamma P).X
      (by omega : a + b = (a + 1 + b) - 1)) v, ?_⟩
    apply Subtype.ext
    rw [productCyclePairing_val]
    change (RGamma P).d ((a + 1 + b) - 1) (a + 1 + b)
      (eqToHom (congrArg (RGamma P).X
        (by omega : a + b = (a + 1 + b) - 1)) v) = _
    calc
      _ = eqToHom (congrArg (RGamma P).X
          (by omega : a + b + 1 = a + 1 + b))
          ((RGamma P).d (a + b) (a + b + 1) v) :=
            d_transport (RGamma P) (by omega) (by omega) v
      _ = _ := by
        rw [hd, cast_symm (RGamma P) (by omega : a + 1 + b = a + b + 1)]
        rfl

private lemma productCyclePairing_boundary_right {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b : Nat) (x : productCycles K a)
    (y : (RGamma L).X (b - 1)) :
    productCyclePairing mu a b x ((productShortComplex L b).moduleCatToCycles y) ∈
      productBoundaries P (a + b) := by
  cases b with
  | zero =>
    have hy : (productShortComplex L 0).moduleCatToCycles y = 0 := by
      apply Subtype.ext
      change (RGamma L).d 0 0 y = 0
      rw [(RGamma L).shape 0 0 (by change ¬0 + 1 = 0; omega)]
      rfl
    rw [hy, map_zero]
    exact Submodule.zero_mem _
  | succ b =>
    let v := (-1 : R) ^ a • godementPairing mu a b x.val y
    have hd := godementPairing_leibniz mu a b x.val y
    rw [x.property, map_zero, LinearMap.zero_apply, map_zero, zero_add] at hd
    have hs : (-1 : R) ^ a * (-1 : R) ^ a = 1 := by rw [← mul_pow]; simp
    have hd' : (RGamma P).d (a + b) (a + b + 1) v =
        eqToHom (congrArg (RGamma P).X (by omega : a + (b + 1) = a + b + 1))
          (godementPairing mu a (b + 1) x.val ((RGamma L).d b (b + 1) y)) := by
      dsimp only [v]
      rw [map_smul, hd, smul_smul, hs, one_smul]
    refine ⟨eqToHom (congrArg (RGamma P).X
      (by omega : a + b = (a + (b + 1)) - 1)) v, ?_⟩
    apply Subtype.ext
    rw [productCyclePairing_val]
    change (RGamma P).d ((a + (b + 1)) - 1) (a + (b + 1))
      (eqToHom (congrArg (RGamma P).X
        (by omega : a + b = (a + (b + 1)) - 1)) v) = _
    calc
      _ = eqToHom (congrArg (RGamma P).X
          (by omega : a + b + 1 = a + (b + 1)))
          ((RGamma P).d (a + b) (a + b + 1) v) :=
            d_transport (RGamma P) (by omega) (by omega) v
      _ = _ := by
        rw [hd', cast_symm (RGamma P) (by omega : a + (b + 1) = a + b + 1)]
        rfl

private def quotientCyclePairing {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b : Nat) :
    (productCycles K a ⧸ productBoundaries K a) →ₗ[R]
      (productCycles L b ⧸ productBoundaries L b) →ₗ[R]
        (productCycles P (a + b) ⧸ productBoundaries P (a + b)) := by
  let f := (productCyclePairing mu a b).compr₂ (productBoundaries P (a + b)).mkQ
  apply f.liftQ₂ (productBoundaries K a) (productBoundaries L b)
  · rintro z ⟨w, rfl⟩
    apply LinearMap.ext
    intro y
    change (productBoundaries P (a + b)).mkQ
      (productCyclePairing mu a b ((productShortComplex K a).moduleCatToCycles w) y) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (productCyclePairing_boundary_left mu a b w y)
  · rintro z ⟨w, rfl⟩
    apply LinearMap.ext
    intro x
    change (productBoundaries P (a + b)).mkQ
      (productCyclePairing mu a b x ((productShortComplex L b).moduleCatToCycles w)) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (productCyclePairing_boundary_right mu a b x w)

def hyperHCup {K L P : RSheafComplex R T} (mu : SectionPairing K L P) (a b : Nat) :
    HyperH K a →ₗ[R] HyperH L b →ₗ[R] HyperH P (a + b) :=
  ((quotientCyclePairing mu a b).compl₁₂
    (productHomologyIso K a).hom.hom (productHomologyIso L b).hom.hom).compr₂
      (productHomologyIso P (a + b)).inv.hom

private def productClass (K : RSheafComplex R T) (a : Nat) (x : productCycles K a) :
    HyperH K a := (productHomologyIso K a).inv (Submodule.Quotient.mk x)

private lemma hyperHCup_class {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b : Nat) (x : productCycles K a) (y : productCycles L b) :
    hyperHCup mu a b (productClass K a x) (productClass L b y) =
      productClass P (a + b) (productCyclePairing mu a b x y) := by
  simp only [hyperHCup, productClass, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    ]
  erw [ModuleCat.hom_inv_apply, ModuleCat.hom_inv_apply]
  rfl

private lemma productClass_surjective (K : RSheafComplex R T) (a : Nat) :
    Function.Surjective (productClass K a) := by
  intro x
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (productBoundaries K a)
    ((productHomologyIso K a).hom x)
  refine ⟨z, ?_⟩
  change (productHomologyIso K a).inv (Submodule.Quotient.mk z) = x
  rw [hz, ModuleCat.inv_hom_apply]

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {T : TopCat.{0}} {K L P : RSheafComplex R T}

def cupPower (A : SectionDGA K) (d : Nat) (x : HyperH K d) (j : Nat) : HyperH K (j * d) :=
  Nat.rec (motive := fun j => HyperH K (j * d))
    (hyperHDegreeTransport K (Nat.zero_mul d).symm (hyperHUnit A))
    (fun j y => hyperHDegreeTransport K (Nat.succ_mul j d).symm
      (hyperHCup A.toSectionPairing (j * d) d y x)) j

@[simp] theorem cupPower_zero (A : SectionDGA K) (d : Nat) (x : HyperH K d) :
    cupPower A d x 0 = hyperHDegreeTransport K (Nat.zero_mul d).symm (hyperHUnit A) := rfl

@[simp] theorem cupPower_succ (A : SectionDGA K) (d : Nat) (x : HyperH K d) (j : Nat) :
    cupPower A d x (j + 1) = hyperHDegreeTransport K (Nat.succ_mul j d).symm
      (hyperHCup A.toSectionPairing (j * d) d (cupPower A d x j) x) := rfl

def cupPowerTwo (A : SectionDGA K) (x : HyperH K 2) (j : Nat) : HyperH K (2 * j) :=
  hyperHDegreeTransport K (Nat.mul_comm j 2) (cupPower A 2 x j)

theorem hyperHCup_transport (mu : SectionPairing K L P) {a a' b b' : Nat}
    (e : a = a') (f : b = b') (x : HyperH K a) (y : HyperH L b) :
    hyperHCup mu a' b' (hyperHDegreeTransport K e x) (hyperHDegreeTransport L f y) =
      hyperHDegreeTransport P (congrArg₂ (· + ·) e f) (hyperHCup mu a b x y) := by
  subst a'
  subst b'
  rfl

@[simp] theorem cupPower_degree_zero (A : SectionDGA K) (d : Nat) (x : HyperH K d) :
    hyperHDegreeTransport K (Nat.zero_mul d) (cupPower A d x 0) = hyperHUnit A := by
  rw [cupPower_zero]
  exact hyperHDegreeTransport_symm K (Nat.zero_mul d).symm _

@[simp] theorem cupPower_degree_succ (A : SectionDGA K) (d j : Nat) (x : HyperH K d) :
    hyperHDegreeTransport K (Nat.succ_mul j d) (cupPower A d x (j + 1)) =
      hyperHCup A.toSectionPairing (j * d) d (cupPower A d x j) x := by
  rw [cupPower_succ]
  exact hyperHDegreeTransport_symm K (Nat.succ_mul j d).symm _

theorem cupPowerTwo_transport (A : SectionDGA K) (x : HyperH K 2) (j : Nat) :
    cupPowerTwo A x j =
      hyperHDegreeTransport K (Nat.mul_comm j 2) (cupPower A 2 x j) := rfl

@[simp] theorem cupPowerTwo_zero (A : SectionDGA K) (x : HyperH K 2) :
    cupPowerTwo A x 0 = hyperHUnit A := rfl

@[simp] theorem cupPowerTwo_succ (A : SectionDGA K) (x : HyperH K 2) (j : Nat) :
    cupPowerTwo A x (j + 1) =
      hyperHDegreeTransport K (by omega : 2 * j + 2 = 2 * (j + 1))
        (hyperHCup A.toSectionPairing (2 * j) 2 (cupPowerTwo A x j) x) := by
  unfold cupPowerTwo
  rw [cupPower_succ]
  have h := hyperHCup_transport A.toSectionPairing (Nat.mul_comm j 2) (rfl : 2 = 2)
    (cupPower A 2 x j) x
  change _ = hyperHDegreeTransport K _
    (hyperHCup A.toSectionPairing (2 * j) 2
      (hyperHDegreeTransport K (Nat.mul_comm j 2) (cupPower A 2 x j))
      (hyperHDegreeTransport K (rfl : 2 = 2) x))
  rw [h, hyperHDegreeTransport_trans, hyperHDegreeTransport_trans]
end Projective.GeometricCohomology

open CategoryTheory.Functor

namespace Projective.GeometricCohomology.Godement.MonadResolution
variable {D : Type*} [Category* D] (A : Monad D)

def iterateUnit (n : Nat) : 𝟭 D ⟶ iterate A n :=
  Nat.rec (motive := fun n => 𝟭 D ⟶ iterate A n) (𝟙 (𝟭 D))
    (fun n ih => ih ≫ whiskerLeft (iterate A n) A.η) n

@[simp] theorem iterateUnit_zero (X : D) : (iterateUnit A 0).app X = 𝟙 X := rfl

@[simp] theorem iterateUnit_succ (n : Nat) (X : D) :
    (iterateUnit A (n + 1)).app X =
      (iterateUnit A n).app X ≫ A.η.app ((iterate A n).obj X) := rfl

theorem iterateUnit_coface (n : Nat) (i : Fin (n + 1)) (X : D) :
    (iterateUnit A n).app X ≫ (coface A n i).app X = (iterateUnit A (n + 1)).app X := by
  induction n with
  | zero =>
    have hi : i = 0 := by apply Fin.ext; omega
    subst i
    erw [coface_zero, iterateUnit_zero, Category.id_comp, iterateUnit_succ,
      iterateUnit_zero, Category.id_comp]
  | succ n ih =>
    induction i using Fin.cases with
    | zero => erw [coface_zero]; rfl
    | succ i =>
      erw [iterateUnit_succ A n, coface_succ, Category.assoc,
        ← A.η.naturality, Functor.id_map, ← Category.assoc, ih]
      rfl

theorem iterateUnit_codegeneracy (n : Nat) (i : Fin (n + 1)) (X : D) :
    (iterateUnit A (n + 2)).app X ≫ (codegeneracy A n i).app X =
      (iterateUnit A (n + 1)).app X := by
  induction n with
  | zero =>
    have hi : i = 0 := by apply Fin.ext; omega
    subst i
    erw [iterateUnit_succ, codegeneracy_zero, iterateUnit_succ, Category.assoc,
      A.left_unit, Category.comp_id]
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      erw [iterateUnit_succ, codegeneracy_zero, iterateUnit_succ, Category.assoc,
        A.left_unit, Category.comp_id]
    | succ i =>
      erw [iterateUnit_succ A (n + 2), codegeneracy_succ, Category.assoc,
        ← A.η.naturality, Functor.id_map, ← Category.assoc, ih]
      rfl

theorem presentation_unit (X : D) {a b : SimplexCategoryGenRel} (f : a ⟶ b) :
    (iterateUnit A (a.len + 1)).app X ≫ (cosimplicialPresentation A X).map f =
      (iterateUnit A (b.len + 1)).app X := by
  induction f with
  | id => simp
  | @comp_δ n m f i ih =>
    erw [Functor.map_comp, cosimplicialPresentation_map_coface, ← Category.assoc, ih,
      iterateUnit_coface]
    rfl
  | @comp_σ n m f i ih =>
    erw [Functor.map_comp, cosimplicialPresentation_map_codegeneracy, ← Category.assoc, ih,
      iterateUnit_codegeneracy]
    rfl
end Projective.GeometricCohomology.Godement.MonadResolution

namespace Projective.GeometricCohomology.SectionBilinear
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {M N P : RSheaf R T}

theorem stalk_unit_left (mu : SectionBilinear M N P)
    (u : ∀ V : Opens T, M.obj.obj (op V))
    (hu : ∀ {V W : Opens T} (i : V ⟶ W), M.obj.map i.op (u W) = u V)
    (h : P ⟶ N)
    (hc : ∀ (V : Opens T) (b : N.obj.obj (op V)), h.hom.app (op V) (mu.app V (u V) b) = b)
    (x : T) (V : Opens T) (hx : x ∈ V)
    (b : (stalkFunctor (ModuleCat R) x).obj N.obj) :
    (stalkFunctor (ModuleCat R) x).map h.hom
      (mu.stalk x (germ M.obj V x hx (u V)) b) = b := by
  obtain ⟨W, hWV, hxW, b, rfl⟩ := exists_le_germ_eq N.obj b hx
  rw [← germ_res_apply M.obj (homOfLE hWV) x hxW (u V), hu,
    stalk_germ_same, stalkFunctor_map_germ_apply, hc]

theorem stalk_unit_right (mu : SectionBilinear M N P)
    (u : ∀ V : Opens T, N.obj.obj (op V))
    (hu : ∀ {V W : Opens T} (i : V ⟶ W), N.obj.map i.op (u W) = u V)
    (h : P ⟶ M)
    (hc : ∀ (V : Opens T) (a : M.obj.obj (op V)), h.hom.app (op V) (mu.app V a (u V)) = a)
    (x : T) (V : Opens T) (hx : x ∈ V)
    (a : (stalkFunctor (ModuleCat R) x).obj M.obj) :
    (stalkFunctor (ModuleCat R) x).map h.hom
      (mu.stalk x a (germ N.obj V x hx (u V))) = a := by
  obtain ⟨W, hWV, hxW, a, rfl⟩ := exists_le_germ_eq M.obj a hx
  rw [← germ_res_apply N.obj (homOfLE hWV) x hxW (u V), hu,
    stalk_germ_same, stalkFunctor_map_germ_apply, hc]

theorem stalkProduct_unit_left (mu : SectionBilinear M N P)
    (u : ∀ V : Opens T, M.obj.obj (op V))
    (hu : ∀ {V W : Opens T} (i : V ⟶ W), M.obj.map i.op (u W) = u V)
    (h : P ⟶ N)
    (hc : ∀ (V : Opens T) (b : N.obj.obj (op V)), h.hom.app (op V) (mu.app V (u V) b) = b)
    (V : Opens T) (b : ((Godement.stalkProduct (ModuleCat R) T).obj N).obj.obj (op V)) :
    ((Godement.stalkProduct (ModuleCat R) T).map h).hom.app (op V)
      (mu.stalkProduct.app V (((Godement.unit T).app M).hom.app (op V) (u V)) b) = b := by
  apply stalkProduct_ext N V
  intro x hx
  have he := congrArg (fun k => k
      (mu.stalkProduct.app V (((Godement.unit T).app M).hom.app (op V) (u V)) b))
    (Godement.stalkProductEvaluation_map h V x hx)
  change _ = (stalkFunctor (ModuleCat R) x).map h.hom
    (Godement.stalkProductEvaluation P V x hx
      (mu.stalkProductApp V (((Godement.unit T).app M).hom.app (op V) (u V)) b)) at he
  simp only [ConcreteCategory.comp_apply] at he
  rw [he, stalkProductApp_evaluation]
  have he' := congrArg (fun k => k (u V)) (Godement.unit_stalkProductEvaluation M V x hx)
  simp only [ConcreteCategory.comp_apply] at he'
  rw [show Godement.stalkProductEvaluation M V x hx
    (((Godement.unit T).app M).hom.app (op V) (u V)) = germ M.obj V x hx (u V) from he']
  exact mu.stalk_unit_left u hu h hc x V hx _

theorem stalkProduct_unit_right (mu : SectionBilinear M N P)
    (u : ∀ V : Opens T, N.obj.obj (op V))
    (hu : ∀ {V W : Opens T} (i : V ⟶ W), N.obj.map i.op (u W) = u V)
    (h : P ⟶ M)
    (hc : ∀ (V : Opens T) (a : M.obj.obj (op V)), h.hom.app (op V) (mu.app V a (u V)) = a)
    (V : Opens T) (a : ((Godement.stalkProduct (ModuleCat R) T).obj M).obj.obj (op V)) :
    ((Godement.stalkProduct (ModuleCat R) T).map h).hom.app (op V)
      (mu.stalkProduct.app V a (((Godement.unit T).app N).hom.app (op V) (u V))) = a := by
  apply stalkProduct_ext M V
  intro x hx
  have he := congrArg (fun k => k
      (mu.stalkProduct.app V a (((Godement.unit T).app N).hom.app (op V) (u V))))
    (Godement.stalkProductEvaluation_map h V x hx)
  change _ = (stalkFunctor (ModuleCat R) x).map h.hom
    (Godement.stalkProductEvaluation P V x hx
      (mu.stalkProductApp V a (((Godement.unit T).app N).hom.app (op V) (u V)))) at he
  simp only [ConcreteCategory.comp_apply] at he
  rw [he, stalkProductApp_evaluation]
  have he' := congrArg (fun k => k (u V)) (Godement.unit_stalkProductEvaluation N V x hx)
  simp only [ConcreteCategory.comp_apply] at he'
  rw [show Godement.stalkProductEvaluation N V x hx
    (((Godement.unit T).app N).hom.app (op V) (u V)) = germ N.obj V x hx (u V) from he']
  exact mu.stalk_unit_right u hu h hc x V hx _
end Projective.GeometricCohomology.SectionBilinear

namespace Projective.GeometricCohomology.SectionBilinear
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {M N P : RSheaf R T}
local notation "A" => Godement.stalkMonad (ModuleCat R) T
local notation "Iter" => Godement.MonadResolution.iterate A
open Godement.MonadResolution

def unitSection (u : ∀ V : Opens T, M.obj.obj (op V)) (n : Nat) (V : Opens T) :
    ((Iter n).obj M).obj.obj (op V) := ((iterateUnit A n).app M).hom.app (op V) (u V)

theorem unitSection_naturality (u : ∀ V : Opens T, M.obj.obj (op V))
    (hu : ∀ {V W : Opens T} (i : V ⟶ W), M.obj.map i.op (u W) = u V)
    (n : Nat) {V W : Opens T} (i : V ⟶ W) :
    ((Iter n).obj M).obj.map i.op (unitSection u n W) = unitSection u n V := by
  calc
    _ = ((iterateUnit A n).app M).hom.app (op V) (M.obj.map i.op (u W)) :=
      (congrArg (fun k => k (u W)) (((iterateUnit A n).app M).hom.naturality i.op)).symm
    _ = _ := by rw [hu]; rfl

theorem unitSection_succ (u : ∀ V : Opens T, M.obj.obj (op V)) (n : Nat) (V : Opens T) :
    unitSection u (n + 1) V =
      ((Godement.unit T).app ((Iter n).obj M)).hom.app (op V) (unitSection u n V) := by
  unfold unitSection
  have hunit : (Godement.stalkMonad (ModuleCat R) T).η = Godement.unit T := Godement.adjunction_unit T
  erw [iterateUnit_succ, hunit]
  rfl

theorem iterate_unit_left (mu : SectionBilinear M N P)
    (u : ∀ V : Opens T, M.obj.obj (op V))
    (hu : ∀ {V W : Opens T} (i : V ⟶ W), M.obj.map i.op (u W) = u V)
    (h : P ⟶ N)
    (hc : ∀ (V : Opens T) (b : N.obj.obj (op V)), h.hom.app (op V) (mu.app V (u V) b) = b)
    (n : Nat) (V : Opens T) (b : ((Iter n).obj N).obj.obj (op V)) :
    ((Iter n).map h).hom.app (op V) ((mu.iterate n).app V (unitSection u n V) b) = b := by
  induction n generalizing V with
  | zero => exact hc V b
  | succ n ih =>
    rw [unitSection_succ]
    exact (mu.iterate n).stalkProduct_unit_left (unitSection u n)
      (unitSection_naturality u hu n) ((Iter n).map h) ih V b

theorem iterate_unit_right (mu : SectionBilinear M N P)
    (u : ∀ V : Opens T, N.obj.obj (op V))
    (hu : ∀ {V W : Opens T} (i : V ⟶ W), N.obj.map i.op (u W) = u V)
    (h : P ⟶ M)
    (hc : ∀ (V : Opens T) (a : M.obj.obj (op V)), h.hom.app (op V) (mu.app V a (u V)) = a)
    (n : Nat) (V : Opens T) (a : ((Iter n).obj M).obj.obj (op V)) :
    ((Iter n).map h).hom.app (op V) ((mu.iterate n).app V a (unitSection u n V)) = a := by
  induction n generalizing V with
  | zero => exact hc V a
  | succ n ih =>
    rw [unitSection_succ]
    exact (mu.iterate n).stalkProduct_unit_right (unitSection u n)
      (unitSection_naturality u hu n) ((Iter n).map h) ih V a
end Projective.GeometricCohomology.SectionBilinear

namespace Projective.GeometricCohomology.SectionBilinear
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {A B C D E F G : RSheaf R T}
local notation "Iter" => Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T)

theorem stalk_assoc (mu : SectionBilinear A B D) (nu : SectionBilinear D C F)
    (xi : SectionBilinear B C E) (zi : SectionBilinear A E G) (h : F ⟶ G)
    (hc : ∀ (V : Opens T) (a : A.obj.obj (op V)) (b : B.obj.obj (op V))
      (c : C.obj.obj (op V)), h.hom.app (op V) (nu.app V (mu.app V a b) c) =
        zi.app V a (xi.app V b c)) (x : T)
    (a : (stalkFunctor (ModuleCat R) x).obj A.obj)
    (b : (stalkFunctor (ModuleCat R) x).obj B.obj)
    (c : (stalkFunctor (ModuleCat R) x).obj C.obj) :
    (stalkFunctor (ModuleCat R) x).map h.hom (nu.stalk x (mu.stalk x a b) c) =
      zi.stalk x a (xi.stalk x b c) := by
  obtain ⟨V, hxV, a, rfl⟩ := exists_germ_eq A.obj a
  obtain ⟨W, hWV, hxW, b, rfl⟩ := exists_le_germ_eq B.obj b hxV
  obtain ⟨U, hUW, hxU, c, rfl⟩ := exists_le_germ_eq C.obj c hxW
  rw [← germ_res_apply A.obj (homOfLE (le_trans hUW hWV)) x hxU a,
    ← germ_res_apply B.obj (homOfLE hUW) x hxU b]
  rw [mu.stalk_germ_same, nu.stalk_germ_same, xi.stalk_germ_same, zi.stalk_germ_same,
    stalkFunctor_map_germ_apply, hc]

theorem stalkProduct_assoc (mu : SectionBilinear A B D) (nu : SectionBilinear D C F)
    (xi : SectionBilinear B C E) (zi : SectionBilinear A E G) (h : F ⟶ G)
    (hc : ∀ (V : Opens T) (a : A.obj.obj (op V)) (b : B.obj.obj (op V))
      (c : C.obj.obj (op V)), h.hom.app (op V) (nu.app V (mu.app V a b) c) =
        zi.app V a (xi.app V b c)) (V : Opens T)
    (a : ((Godement.stalkProduct (ModuleCat R) T).obj A).obj.obj (op V))
    (b : ((Godement.stalkProduct (ModuleCat R) T).obj B).obj.obj (op V))
    (c : ((Godement.stalkProduct (ModuleCat R) T).obj C).obj.obj (op V)) :
    ((Godement.stalkProduct (ModuleCat R) T).map h).hom.app (op V)
      (nu.stalkProduct.app V (mu.stalkProduct.app V a b) c) =
    zi.stalkProduct.app V a (xi.stalkProduct.app V b c) := by
  apply stalkProduct_ext G V
  intro x hx
  have he {M N : RSheaf R T} (f : M ⟶ N)
      (z : ((Godement.stalkProduct (ModuleCat R) T).obj M).obj.obj (op V)) :
      Godement.stalkProductEvaluation N V x hx
        (((Godement.stalkProduct (ModuleCat R) T).map f).hom.app (op V) z) =
      (stalkFunctor (ModuleCat R) x).map f.hom
        (Godement.stalkProductEvaluation M V x hx z) :=
    congrArg (fun k => k z) (Godement.stalkProductEvaluation_map f V x hx)
  rw [he]
  change (stalkFunctor (ModuleCat R) x).map h.hom
    (Godement.stalkProductEvaluation F V x hx
      (nu.stalkProductApp V (mu.stalkProductApp V a b) c)) =
    Godement.stalkProductEvaluation G V x hx
      (zi.stalkProductApp V a (xi.stalkProductApp V b c))
  rw [nu.stalkProductApp_evaluation, mu.stalkProductApp_evaluation,
    zi.stalkProductApp_evaluation, xi.stalkProductApp_evaluation]
  exact mu.stalk_assoc nu xi zi h hc x _ _ _

theorem iterate_assoc (mu : SectionBilinear A B D) (nu : SectionBilinear D C F)
    (xi : SectionBilinear B C E) (zi : SectionBilinear A E G) (h : F ⟶ G)
    (hc : ∀ (V : Opens T) (a : A.obj.obj (op V)) (b : B.obj.obj (op V))
      (c : C.obj.obj (op V)), h.hom.app (op V) (nu.app V (mu.app V a b) c) =
        zi.app V a (xi.app V b c)) (n : Nat) (V : Opens T)
    (a : ((Iter n).obj A).obj.obj (op V))
    (b : ((Iter n).obj B).obj.obj (op V))
    (c : ((Iter n).obj C).obj.obj (op V)) :
    ((Iter n).map h).hom.app (op V)
      ((nu.iterate n).app V ((mu.iterate n).app V a b) c) =
    (zi.iterate n).app V a ((xi.iterate n).app V b c) := by
  induction n generalizing V with
  | zero => exact hc V a b c
  | succ n ih =>
    exact (mu.iterate n).stalkProduct_assoc
      (nu.iterate n) (xi.iterate n) (zi.iterate n) _ ih V a b c
end Projective.GeometricCohomology.SectionBilinear
