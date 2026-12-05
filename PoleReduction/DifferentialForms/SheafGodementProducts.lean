import Mathlib.Algebra.Category.ModuleCat.Products
import PoleReduction.DifferentialForms.SheafGodement.Cosimplicial
import PoleReduction.DifferentialForms.SheafGodement.Pullback

/-!
# Bilinear Godement pairings on the finite total complex

Section pairings pass to stalks by the neighborhood-colimit universal property.
Pointwise stalk multiplication then gives bilinear pairings on each Godement iterate.
The front and back simplex inclusions give Alexander-Whitney components with sign (-1)^(q*s).
The coproduct universal property extends them to the existing finite total diagonals.

The cochain Leibniz identity, cup product, and cohomology product laws remain unproved.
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
