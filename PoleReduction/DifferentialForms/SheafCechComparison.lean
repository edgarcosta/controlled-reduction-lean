import PoleReduction.DifferentialForms.SheafCech.AdditiveComparison
import PoleReduction.DifferentialForms.SheafGodement
import PoleReduction.DifferentialForms.SheafGodementProducts
import Mathlib.Data.Finset.Sort
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.RingTheory.Flat.Basic

/-!
# Products and coefficient comparisons on ordered Cech totals

Front and back subintervals of each increasing index determine the section restrictions.
The signed section products extend bilinearly over the existing finite total diagonals.
Scalar restriction identifies native Godement and ordered totals through stalk and product
comparisons.
The sheafified tensor-extension unit then gives the coefficient comparison square.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Simplicial

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]

namespace CechProducts

/-- The consecutive vertices from `start` through `start + len`, with their inherited order. -/
def subinterval {n : Nat} (J : FiniteOrderedCech.Index I n) (start len : Nat)
    (h : start + len ≤ n) : FiniteOrderedCech.Index I len := by
  let f : Fin (len + 1) ↪ I :=
    { toFun := fun i => J.val.val.orderEmbOfFin J.property ⟨start + i.val, by omega⟩
      inj' := by
        intro i j hij
        have he := (J.val.val.orderEmbOfFin J.property).injective hij
        apply Fin.ext
        have := congrArg Fin.val he
        dsimp at this
        omega }
  exact ⟨⟨Finset.univ.map f, by
    apply Finset.card_pos.mp
    simp⟩, by simp⟩

omit [Fintype I] in
theorem subinterval_subset {n : Nat} (J : FiniteOrderedCech.Index I n)
    (start len : Nat) (h : start + len ≤ n) :
    (subinterval J start len h).val.val ⊆ J.val.val := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  exact Finset.orderEmbOfFin_mem J.val.val J.property ⟨start + j.val, by omega⟩

abbrev front (a b : Nat) (J : FiniteOrderedCech.Index I (a + b)) :=
  subinterval J 0 a (by omega)

abbrev back (a b : Nat) (J : FiniteOrderedCech.Index I (a + b)) :=
  subinterval J a b (le_refl _)

def orderedPairing {M N P : RSheaf R T} (U : FinOpenCover T I)
    (mu : SectionBilinear M N P) (a b : Nat) :
    coverTerm U M a →ₗ[R] coverTerm U N b →ₗ[R] coverTerm U P (a + b) :=
  { toFun := fun x =>
      { toFun := fun y J => mu.app (inter U J)
          (OrderedSections.restrict U M (subinterval_subset J 0 a (by omega))
            (x (front a b J)))
          (OrderedSections.restrict U N (subinterval_subset J a b (le_refl _))
            (y (back a b J)))
        map_add' := by intro y z; funext J; simp
        map_smul' := by intro c y; funext J; simp }
    map_add' := by intro x y; ext z J; simp
    map_smul' := by intro c x; ext y J; simp }

@[simp] theorem orderedPairing_apply {M N P : RSheaf R T} (U : FinOpenCover T I)
    (mu : SectionBilinear M N P) (a b : Nat)
    (x : coverTerm U M a) (y : coverTerm U N b)
    (J : FiniteOrderedCech.Index I (a + b)) :
    orderedPairing U mu a b x y J = mu.app (inter U J)
      (M.obj.map (homOfLE (OrderedSections.inter_le U
        (subinterval_subset J 0 a (by omega)))).op (x (front a b J)))
      (N.obj.map (homOfLE (OrderedSections.inter_le U
        (subinterval_subset J a b (le_refl _)))).op (y (back a b J))) := rfl

def totalBilinear
    (B C D : HomologicalComplex₂ (ModuleCat R) (ComplexShape.up Nat) (ComplexShape.up Nat))
    (mu : ∀ a q b t, (B.X a).X q →ₗ[R] (C.X b).X t →ₗ[R] (D.X (a + b)).X (q + t))
    (n m : Nat) : (B.total (ComplexShape.up Nat)).X n →ₗ[R]
      (C.total (ComplexShape.up Nat)).X m →ₗ[R] (D.total (ComplexShape.up Nat)).X (n + m) :=
  (B.totalDesc (c₁₂ := ComplexShape.up Nat) (i₁₂ := n)
    (A := ModuleCat.of R ((C.total (ComplexShape.up Nat)).X m →ₗ[R]
      (D.total (ComplexShape.up Nat)).X (n + m)))
    (fun a q haq => ModuleCat.ofHom
      ((C.totalDesc (c₁₂ := ComplexShape.up Nat) (i₁₂ := m)
        (A := ModuleCat.of R ((B.X a).X q →ₗ[R] (D.total (ComplexShape.up Nat)).X (n + m)))
        (fun b t hbt => ModuleCat.ofHom
          (((mu a q b t).compr₂
            (D.ιTotal (ComplexShape.up Nat) (a + b) (q + t) (n + m) (by
              change a + q = n at haq
              change b + t = m at hbt
              change a + b + (q + t) = n + m
              omega)).hom).flip))).hom.flip))).hom

theorem totalBilinear_inject
    (B C D : HomologicalComplex₂ (ModuleCat R) (ComplexShape.up Nat) (ComplexShape.up Nat))
    (mu : ∀ a q b t, (B.X a).X q →ₗ[R] (C.X b).X t →ₗ[R] (D.X (a + b)).X (q + t))
    (n m a q b t : Nat) (haq : a + q = n) (hbt : b + t = m)
    (x : (B.X a).X q) (y : (C.X b).X t) :
    totalBilinear B C D mu n m
      (B.ιTotal (ComplexShape.up Nat) a q n haq x)
      (C.ιTotal (ComplexShape.up Nat) b t m hbt y) =
      D.ιTotal (ComplexShape.up Nat) (a + b) (q + t) (n + m) (by
        change a + b + (q + t) = n + m
        omega) (mu a q b t x y) := by
  unfold totalBilinear
  erw [← ConcreteCategory.comp_apply, HomologicalComplex₂.ι_totalDesc]
  change (((((C.ιTotal (ComplexShape.up Nat) b t m hbt) ≫
    (_ : (C.total (ComplexShape.up Nat)).X m ⟶
      ModuleCat.of R ((B.X a).X q →ₗ[R] (D.total (ComplexShape.up Nat)).X (n + m))))) y) x) = _
  erw [HomologicalComplex₂.ι_totalDesc]
  rfl

end CechProducts

variable {K L P : RSheafComplex R T}

def cechBidegreePairing (U : FinOpenCover T I) (mu : SectionPairing K L P)
    (a q b t : Nat) :
    doubleTerm U K a q →ₗ[R] doubleTerm U L b t →ₗ[R] doubleTerm U P (a + b) (q + t) :=
  (-1 : R) ^ (q * b) • CechProducts.orderedPairing U (mu.pairing q t) a b

def cechPairing (U : FinOpenCover T I) (mu : SectionPairing K L P) (n m : Nat) :
    (cech U K).X n →ₗ[R] (cech U L).X m →ₗ[R] (cech U P).X (n + m) :=
  CechProducts.totalBilinear (cechBicomplex U K) (cechBicomplex U L) (cechBicomplex U P)
    (cechBidegreePairing U mu) n m

theorem cechPairing_inject (U : FinOpenCover T I) (mu : SectionPairing K L P)
    (n m a q b t : Nat) (haq : a + q = n) (hbt : b + t = m)
    (x : doubleTerm U K a q) (y : doubleTerm U L b t) :
    cechPairing U mu n m (cechInject U K a q n haq x) (cechInject U L b t m hbt y) =
      cechInject U P (a + b) (q + t) (n + m) (by omega)
        (cechBidegreePairing U mu a q b t x y) :=
  CechProducts.totalBilinear_inject (cechBicomplex U K) (cechBicomplex U L)
    (cechBicomplex U P) (cechBidegreePairing U mu) n m a q b t haq hbt x y

namespace CechProducts

def resolvedPairing {M N P : RSheaf R T} (mu : SectionBilinear M N P) (r s : Nat) :
    SectionBilinear ((Godement.resolution M).X r) ((Godement.resolution N).X s)
      ((Godement.resolution P).X (r + s)) where
  app V := (((mu.iterate (r + s + 1)).app V).compl₁₂
    (((godement M).map (SimplexCategory.subinterval 0 r (by omega))).hom.app (op V)).hom
    (((godement N).map (SimplexCategory.subinterval r s (le_refl (r + s)))).hom.app
      (op V)).hom)
  naturality {V W} i x y := by
    let f := (godement M).map (SimplexCategory.subinterval 0 r (by omega : 0 + r ≤ r + s))
    let g := (godement N).map (SimplexCategory.subinterval r s (le_refl (r + s)))
    change (((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T)
      (r + s + 1)).obj P).obj.map i.op)
      ((mu.iterate (r + s + 1)).app W (f.hom.app (op W) x) (g.hom.app (op W) y)) =
      (mu.iterate (r + s + 1)).app V
        (f.hom.app (op V) (((godement M).obj ⦋r⦌).obj.map i.op x))
        (g.hom.app (op V) (((godement N).obj ⦋s⦌).obj.map i.op y))
    rw [(mu.iterate (r + s + 1)).naturality i]
    exact congrArg₂ (fun x y => (mu.iterate (r + s + 1)).app V x y)
      (ConcreteCategory.congr_hom (f.hom.naturality i.op) x).symm
      (ConcreteCategory.congr_hom (g.hom.naturality i.op) y).symm

end CechProducts

def cechGodementBidegreePairing (U : FinOpenCover T I) (mu : SectionPairing K L P)
    (a r q b s t : Nat) :
    tripleTerm U K a r q →ₗ[R] tripleTerm U L b s t →ₗ[R]
      tripleTerm U P (a + b) (r + s) (q + t) :=
  (-1 : R) ^ ((r + q) * b + q * s) •
    CechProducts.orderedPairing U (CechProducts.resolvedPairing (mu.pairing q t) r s) a b

def cechGodementColumnPairing (U : FinOpenCover T I) (mu : SectionPairing K L P)
    (a b m n : Nat) :
    ((resolvedColumn U K a).total (ComplexShape.up Nat)).X m →ₗ[R]
      ((resolvedColumn U L b).total (ComplexShape.up Nat)).X n →ₗ[R]
        ((resolvedColumn U P (a + b)).total (ComplexShape.up Nat)).X (m + n) :=
  CechProducts.totalBilinear (resolvedColumn U K a) (resolvedColumn U L b)
    (resolvedColumn U P (a + b))
    (fun r q s t => cechGodementBidegreePairing U mu a r q b s t) m n

def cechGodementPairing (U : FinOpenCover T I) (mu : SectionPairing K L P) (n m : Nat) :
    (cechGodement U K).X n →ₗ[R] (cechGodement U L).X m →ₗ[R]
      (cechGodement U P).X (n + m) :=
  CechProducts.totalBilinear (tripleBicomplex U K) (tripleBicomplex U L) (tripleBicomplex U P)
    (fun a q b t => cechGodementColumnPairing U mu a b q t) n m

theorem cechGodementPairing_inject (U : FinOpenCover T I) (mu : SectionPairing K L P)
    (n m a r q b s t : Nat) (harq : a + (r + q) = n) (hbst : b + (s + t) = m)
    (x : tripleTerm U K a r q) (y : tripleTerm U L b s t) :
    cechGodementPairing U mu n m
      (tripleInject U K a r q n harq x) (tripleInject U L b s t m hbst y) =
      tripleInject U P (a + b) (r + s) (q + t) (n + m) (by omega)
        (cechGodementBidegreePairing U mu a r q b s t x y) := by
  unfold tripleInject cechGodementPairing
  simp only [ConcreteCategory.comp_apply]
  erw [CechProducts.totalBilinear_inject]
  change (tripleBicomplex U P).ιTotal (ComplexShape.up Nat) (a + b)
    ((r + q) + (s + t)) (n + m) _
    (cechGodementColumnPairing U mu a b (r + q) (s + t) _ _) = _
  unfold cechGodementColumnPairing
  erw [CechProducts.totalBilinear_inject]
  change ((resolvedColumn U P (a + b)).ιTotal (ComplexShape.up Nat) (r + s) (q + t)
    ((r + q) + (s + t)) (by change (r + s) + (q + t) = (r + q) + (s + t); omega) ≫
      (tripleBicomplex U P).ιTotal (ComplexShape.up Nat) (a + b)
        ((r + q) + (s + t)) (n + m) _) _ = _
  rw [tripleInject_via]
  rfl

namespace CechProducts

lemma total_linear_ext
    (B : HomologicalComplex₂ (ModuleCat R) (ComplexShape.up Nat) (ComplexShape.up Nat))
    (n : Nat) {A : ModuleCat.{0} R} (f g : (B.total (ComplexShape.up Nat)).X n →ₗ[R] A)
    (h : ∀ a q (haq : a + q = n) (x : (B.X a).X q),
      f (B.ιTotal (ComplexShape.up Nat) a q n haq x) =
        g (B.ιTotal (ComplexShape.up Nat) a q n haq x)) : f = g := by
  have he : ModuleCat.ofHom f = ModuleCat.ofHom g := by
    apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
    intro a q haq
    ext x
    exact h a q haq x
  exact congrArg ModuleCat.Hom.hom he

lemma resolvedPairing_zero_app {M N P : RSheaf R T} (mu : SectionBilinear M N P)
    (V : Opens T) (x : ((Godement.resolution M).X 0).obj.obj (op V))
    (y : ((Godement.resolution N).X 0).obj.obj (op V)) :
    (resolvedPairing mu 0 0).app V x y = mu.stalkProduct.app V x y := by
  have e : SimplexCategory.subinterval 0 0 (le_refl 0) = 𝟙 ⦋0⦌ := by
    apply SimplexCategory.Hom.ext
    ext i
    rfl
  change mu.stalkProduct.app V
    (((godement M).map (SimplexCategory.subinterval 0 0 (le_refl 0))).hom.app (op V) x)
    (((godement N).map (SimplexCategory.subinterval 0 0 (le_refl 0))).hom.app (op V) y) = _
  rw [e, (godement M).map_id, (godement N).map_id]
  rfl

lemma orderedPairing_germs {M N P : RSheaf R T} (U : FinOpenCover T I)
    (mu : SectionBilinear M N P) (a b : Nat)
    (x : coverTerm U M a) (y : coverTerm U N b) :
    OrderedSections.map U ((Godement.unit T).app P) (a + b)
      (orderedPairing U mu a b x y) =
      orderedPairing U mu.stalkProduct a b
        (OrderedSections.map U ((Godement.unit T).app M) a x)
        (OrderedSections.map U ((Godement.unit T).app N) b y) := by
  funext J
  let i : inter U J ⟶ inter U (front a b J) :=
    homOfLE (OrderedSections.inter_le U (subinterval_subset J 0 a (by omega)))
  let j : inter U J ⟶ inter U (back a b J) :=
    homOfLE (OrderedSections.inter_le U (subinterval_subset J a b (le_refl _)))
  change ((Godement.unit T).app P).hom.app (op (inter U J))
    (mu.app (inter U J) (M.obj.map i.op (x (front a b J)))
      (N.obj.map j.op (y (back a b J)))) =
    mu.stalkProduct.app (inter U J)
      (((Godement.stalkProduct (ModuleCat R) T).obj M).obj.map i.op
        (((Godement.unit T).app M).hom.app (op (inter U (front a b J))) (x (front a b J))))
      (((Godement.stalkProduct (ModuleCat R) T).obj N).obj.map j.op
        (((Godement.unit T).app N).hom.app (op (inter U (back a b J))) (y (back a b J))))
  rw [mu.stalkProduct_unit]
  exact congrArg₂ (fun x y => mu.stalkProduct.app (inter U J) x y)
    (ConcreteCategory.congr_hom (((Godement.unit T).app M).hom.naturality i.op)
      (x (front a b J)))
    (ConcreteCategory.congr_hom (((Godement.unit T).app N).hom.naturality j.op)
      (y (back a b J)))

end CechProducts

lemma cechBidegreePairing_germs (U : FinOpenCover T I) (mu : SectionPairing K L P)
    (a q b t : Nat) (x : doubleTerm U K a q) (y : doubleTerm U L b t) :
    germComponent U P (a + b) (q + t) (cechBidegreePairing U mu a q b t x y) =
      cechGodementBidegreePairing U mu a 0 q b 0 t
        (germComponent U K a q x) (germComponent U L b t y) := by
  have h := CechProducts.orderedPairing_germs U (mu.pairing q t) a b x y
  change OrderedSections.map U ((Godement.unit T).app (P.X (q + t))) (a + b)
      (((-1 : R) ^ (q * b)) • CechProducts.orderedPairing U (mu.pairing q t) a b x y) = _
  rw [map_smul, h]
  funext J
  simp only [cechGodementBidegreePairing, LinearMap.smul_apply, Pi.smul_apply,
    zero_add, mul_zero, add_zero, CechProducts.orderedPairing_apply,
    CechProducts.resolvedPairing_zero_app]
  rfl


theorem cechUnit_pairing (U : FinOpenCover T I) (mu : SectionPairing K L P)
    (n m : Nat) (x : (cech U K).X n) (y : (cech U L).X m) :
    (cechUnit U P).f (n + m) (cechPairing U mu n m x y) =
      cechGodementPairing U mu n m ((cechUnit U K).f n x) ((cechUnit U L).f m y) := by
  let f := (cechPairing U mu n m).compr₂ ((cechUnit U P).f (n + m)).hom
  let g := (cechGodementPairing U mu n m).compl₁₂
    ((cechUnit U K).f n).hom ((cechUnit U L).f m).hom
  have he : f = g := by
    apply CechProducts.total_linear_ext (cechBicomplex U K) n
      (A := ModuleCat.of R ((cech U L).X m →ₗ[R] (cechGodement U P).X (n + m))) f g
    intro a q haq x'
    apply CechProducts.total_linear_ext (cechBicomplex U L) m
      (A := (cechGodement U P).X (n + m))
    intro b t hbt y'
    change (cechUnit U P).f (n + m)
      (cechPairing U mu n m (cechInject U K a q n haq x')
        (cechInject U L b t m hbt y')) = _
    rw [cechPairing_inject]
    change (cechInject U P (a + b) (q + t) (n + m) _ ≫ (cechUnit U P).f (n + m)) _ = _
    rw [cechInject_unit]
    have hx := ConcreteCategory.congr_hom (cechInject_unit U K a q n haq) x'
    have hy := ConcreteCategory.congr_hom (cechInject_unit U L b t m hbt) y'
    simp only [ConcreteCategory.comp_apply] at hx hy ⊢
    change _ = cechGodementPairing U mu n m
      ((cechUnit U K).f n (cechInject U K a q n haq x'))
      ((cechUnit U L).f m (cechInject U L b t m hbt y'))
    rw [hx, hy, cechGodementPairing_inject, cechBidegreePairing_germs]
  exact congrArg (fun h => h x y) he

namespace CechProducts

omit [Fintype I] in
lemma subinterval_vertex {n : Nat} (J : FiniteOrderedCech.Index I n)
    (start len : Nat) (h : start + len ≤ n) (i : Fin (len + 1)) :
    (subinterval J start len h).val.val.orderEmbOfFin (subinterval J start len h).property i =
      J.val.val.orderEmbOfFin J.property ⟨start + i.val, by omega⟩ := by
  have he := Finset.orderEmbOfFin_unique (subinterval J start len h).property
    (f := fun j : Fin (len + 1) =>
      J.val.val.orderEmbOfFin J.property ⟨start + j.val, by omega⟩)
    (fun j => Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    (by
      intro j k hjk
      apply (J.val.val.orderEmbOfFin J.property).strictMono
      change start + j.val < start + k.val
      exact Nat.add_lt_add_left hjk start)
  exact (congrFun he i).symm

omit [Fintype I] in
lemma index_ext_vertices {n : Nat} (J H : FiniteOrderedCech.Index I n)
    (h : ∀ i : Fin (n + 1), J.val.val.orderEmbOfFin J.property i =
      H.val.val.orderEmbOfFin H.property i) : J = H := by
  apply Subtype.ext
  apply Subtype.ext
  rw [← Finset.image_orderEmbOfFin_univ J.val.val J.property,
    ← Finset.image_orderEmbOfFin_univ H.val.val H.property]
  exact congrArg (fun f => Finset.image f Finset.univ) (funext h)

omit [Fintype I] in
lemma subinterval_full {n : Nat} (J : FiniteOrderedCech.Index I n) :
    subinterval J 0 n (Nat.zero_add n).le = J := by
  apply index_ext_vertices
  intro i
  rw [subinterval_vertex]
  congr 1
  exact Fin.ext (Nat.zero_add i.val)

omit [Fintype I] in
lemma subinterval_subinterval {n : Nat} (J : FiniteOrderedCech.Index I n)
    (start len offset width : Nat) (h : start + len ≤ n) (k : offset + width ≤ len) :
    subinterval (subinterval J start len h) offset width k =
      subinterval J (start + offset) width (by omega) := by
  apply index_ext_vertices
  intro i
  rw [subinterval_vertex, subinterval_vertex, subinterval_vertex]
  congr 1
  exact Fin.ext (Nat.add_assoc start offset i.val).symm

end CechProducts

namespace CechProducts

lemma restrict_value_self {M : RSheaf R T} (U : FinOpenCover T I) {n : Nat}
    (J H : FiniteOrderedCech.Index I n) (h : J.val.val ⊆ H.val.val) (e : J = H)
    (x : coverTerm U M n) : OrderedSections.restrict U M h (x J) = x H := by
  subst H
  change M.obj.map (homOfLE (OrderedSections.inter_le U h)).op (x J) = x J
  have he : (homOfLE (OrderedSections.inter_le U h)).op = 𝟙 (op (inter U J)) :=
    Subsingleton.elim _ _
  rw [he]
  erw [M.obj.map_id]
  rfl

lemma orderedPairing_zero {M N P : RSheaf R T} (U : FinOpenCover T I)
    (mu : SectionBilinear M N P) (x : coverTerm U M 0) (y : coverTerm U N 0)
    (J : FiniteOrderedCech.Index I 0) :
    orderedPairing U mu 0 0 x y J = mu.app (inter U J) (x J) (y J) := by
  change mu.app (inter U J)
    (OrderedSections.restrict U M (subinterval_subset J 0 0 (by omega)) (x (front 0 0 J)))
    (OrderedSections.restrict U N (subinterval_subset J 0 0 (by omega)) (y (back 0 0 J))) = _
  rw [restrict_value_self U _ J _ (subinterval_full J) x,
    restrict_value_self U _ J _ (subinterval_full J) y]

end CechProducts

lemma cechGodementBidegreePairing_restriction (U : FinOpenCover T I)
    (mu : SectionPairing K L P) (r q s t : Nat)
    (x : globalTerm K r q) (y : globalTerm L s t) :
    restrictionComponent U P (r + s) (q + t) (godementBidegreePairing mu r q s t x y) =
      cechGodementBidegreePairing U mu 0 r q 0 s t
        (restrictionComponent U K r q x) (restrictionComponent U L s t y) := by
  funext J
  change ((Godement.resolution (P.X (q + t))).X (r + s)).obj.map
    (homOfLE (le_top : inter U J ≤ ⊤)).op (godementBidegreePairing mu r q s t x y) = _
  have he : godementBidegreePairing mu r q s t x y =
      (-1 : R) ^ (q * s) •
        (CechProducts.resolvedPairing (mu.pairing q t) r s).app ⊤ x y := rfl
  rw [he, map_smul,
    (CechProducts.resolvedPairing (mu.pairing q t) r s).naturality (homOfLE le_top)]
  simp only [cechGodementBidegreePairing, LinearMap.smul_apply, Pi.smul_apply,
    mul_zero, zero_add, CechProducts.orderedPairing_zero]
  rfl

theorem godementRestriction_pairing (U : FinOpenCover T I) (mu : SectionPairing K L P)
    (n m : Nat) (x : (RGamma K).X n) (y : (RGamma L).X m) :
    (godementRestriction U P).f (n + m) (godementPairing mu n m x y) =
      cechGodementPairing U mu n m
        ((godementRestriction U K).f n x) ((godementRestriction U L).f m y) := by
  let f := (godementPairing mu n m).compr₂ ((godementRestriction U P).f (n + m)).hom
  let g := (cechGodementPairing U mu n m).compl₁₂
    ((godementRestriction U K).f n).hom ((godementRestriction U L).f m).hom
  have he : f = g := by
    apply CechProducts.total_linear_ext (godementBicomplex K) n
      (A := ModuleCat.of R ((RGamma L).X m →ₗ[R] (cechGodement U P).X (n + m))) f g
    intro r q hrq x'
    apply CechProducts.total_linear_ext (godementBicomplex L) m
      (A := (cechGodement U P).X (n + m))
    intro s t hst y'
    change (godementRestriction U P).f (n + m)
      (godementPairing mu n m ((godementBicomplex K).ιTotal _ r q n hrq x')
        ((godementBicomplex L).ιTotal _ s t m hst y')) = _
    rw [godementPairing_ιTotal]
    change (rgInject P (r + s) (q + t) (n + m) _ ≫
      (godementRestriction U P).f (n + m)) _ = _
    rw [rgInject_restriction]
    have hx := ConcreteCategory.congr_hom (rgInject_restriction U K r q n hrq) x'
    have hy := ConcreteCategory.congr_hom (rgInject_restriction U L s t m hst) y'
    simp only [ConcreteCategory.comp_apply] at hx hy ⊢
    change _ = cechGodementPairing U mu n m
      ((godementRestriction U K).f n (rgInject K r q n hrq x'))
      ((godementRestriction U L).f m (rgInject L s t m hst y'))
    rw [hx, hy, cechGodementPairing_inject, cechGodementBidegreePairing_restriction]
  exact congrArg (fun h => h x y) he

def cechUnitCochain (U : FinOpenCover T I) (A : SectionDGA K) : (cech U K).X 0 :=
  cechInject U K 0 0 0 rfl (fun J => A.unit (inter U J))

def cechGodementUnitCochain (U : FinOpenCover T I) (A : SectionDGA K) :
    (cechGodement U K).X 0 :=
  tripleInject U K 0 0 0 0 rfl (fun J =>
    ((Godement.unit T).app (K.X 0)).hom.app (op (inter U J)) (A.unit (inter U J)))

theorem cechUnit_unit (U : FinOpenCover T I) (A : SectionDGA K) :
    (cechUnit U K).f 0 (cechUnitCochain U A) = cechGodementUnitCochain U A := by
  exact ConcreteCategory.congr_hom (cechInject_unit U K 0 0 0 rfl) _

theorem godementRestriction_unit (U : FinOpenCover T I) (A : SectionDGA K) :
    (godementRestriction U K).f 0 (godementUnitCochain A) =
      cechGodementUnitCochain U A := by
  change (rgInject K 0 0 0 rfl ≫ (godementRestriction U K).f 0)
    (SectionBilinear.unitSection A.unit 1 ⊤) = _
  rw [rgInject_restriction]
  change tripleInject U K 0 0 0 0 rfl
    (restrictionComponent U K 0 0 (SectionBilinear.unitSection A.unit 1 ⊤)) = _
  congr 1
  funext J
  change ((Godement.resolution (K.X 0)).X 0).obj.map
    (homOfLE (le_top : inter U J ≤ ⊤)).op (SectionBilinear.unitSection A.unit 1 ⊤) = _
  exact (SectionBilinear.unitSection_naturality A.unit A.unit_naturality 1
    (homOfLE (le_top : inter U J ≤ ⊤))).trans
      (SectionBilinear.unitSection_succ A.unit 0 (inter U J))


end Projective.GeometricCohomology

namespace Projective.GeometricCohomology.CechProducts

variable {I : Type} [LinearOrder I]

lemma face_vertex {n : Nat} (J : FiniteOrderedCech.Index I (n + 1))
    (i : Fin (n + 2)) (k : Fin (n + 1)) :
    (J.face (J.val.val.orderIsoOfFin J.property i)).val.val.orderEmbOfFin
      (J.face (J.val.val.orderIsoOfFin J.property i)).property k =
        J.val.val.orderEmbOfFin J.property (i.succAbove k) := by
  have he := Finset.orderEmbOfFin_unique
    (J.face (J.val.val.orderIsoOfFin J.property i)).property
    (f := fun j : Fin (n + 1) => J.val.val.orderEmbOfFin J.property (i.succAbove j))
    (by
      intro j
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.orderEmbOfFin_mem _ _ _⟩
      change J.val.val.orderEmbOfFin J.property (i.succAbove j) ≠
        J.val.val.orderEmbOfFin J.property i
      exact (J.val.val.orderEmbOfFin J.property).injective.ne (Fin.succAbove_ne i j))
    ((J.val.val.orderEmbOfFin J.property).strictMono.comp (Fin.strictMono_succAbove i))
  exact (congrFun he k).symm

lemma vertex_sign (R : Type) [CommRing R] {n : Nat} (J : FiniteOrderedCech.Index I n)
    (i : Fin (n + 1)) :
    FiniteOrderedCech.sign R J.val.val (J.val.val.orderEmbOfFin J.property i) =
      (-1 : R) ^ i.val := by
  unfold FiniteOrderedCech.sign
  congr 1
  let v := J.val.val.orderEmbOfFin J.property
  have he : (J.val.val.filter fun j => j < v i) =
      ((Finset.univ.map v.toEmbedding).filter fun j => j < v i) :=
    congrArg (fun s : Finset I => s.filter fun j => j < v i)
      (Finset.map_orderEmbOfFin_univ J.val.val J.property).symm
  rw [he, Finset.filter_map, Finset.card_map]
  change (Finset.univ.filter (fun j : Fin (n + 1) => v j < v i)).card = i.val
  simp only [v.lt_iff_lt]
  change (Finset.univ.filter (fun j : Fin (n + 1) => j.val < i.val)).card = i.val
  rw [Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt i.isLt)]

lemma face_front_left (a b : Nat) (J : FiniteOrderedCech.Index I (a + b + 1))
    (i : Fin (a + 1)) :
    subinterval (J.face (J.val.val.orderIsoOfFin J.property (i.castLE (by omega))))
        0 a (by omega) =
      (subinterval J 0 (a + 1) (by omega)).face
        ((subinterval J 0 (a + 1) (by omega)).val.val.orderIsoOfFin
          (subinterval J 0 (a + 1) (by omega)).property i.castSucc) := by
  apply index_ext_vertices
  intro k
  rw [subinterval_vertex, face_vertex, face_vertex, subinterval_vertex]
  congr 1
  apply Fin.ext
  simp only [Fin.succAbove]
  split_ifs <;> simp_all only [Fin.val_castLE, Fin.val_castSucc, Fin.val_succ,
    Fin.lt_def] <;> omega

lemma face_back_left (a b : Nat) (J : FiniteOrderedCech.Index I (a + b + 1))
    (i : Fin (a + 1)) :
    subinterval (J.face (J.val.val.orderIsoOfFin J.property (i.castLE (by omega))))
        a b (by omega) = subinterval J (a + 1) b (by omega) := by
  apply index_ext_vertices
  intro k
  rw [subinterval_vertex, face_vertex, subinterval_vertex]
  congr 1
  apply Fin.ext
  simp only [Fin.succAbove]
  split_ifs <;> simp_all only [Fin.val_castLE, Fin.val_castSucc, Fin.val_succ,
    Fin.lt_def] <;> omega

lemma face_front_right (a b : Nat) (J : FiniteOrderedCech.Index I (a + b + 1))
    (i : Fin (b + 1)) :
    subinterval (J.face (J.val.val.orderIsoOfFin J.property ⟨a + 1 + i.val, by omega⟩))
        0 a (by omega) = subinterval J 0 a (by omega) := by
  apply index_ext_vertices
  intro k
  rw [subinterval_vertex, face_vertex, subinterval_vertex]
  congr 1
  apply Fin.ext
  simp only [Fin.succAbove]
  split_ifs <;> simp_all only [Fin.val_castLE, Fin.val_castSucc, Fin.val_succ,
    Fin.lt_def] <;> omega

lemma face_back_right (a b : Nat) (J : FiniteOrderedCech.Index I (a + b + 1))
    (i : Fin (b + 1)) :
    subinterval (J.face (J.val.val.orderIsoOfFin J.property ⟨a + 1 + i.val, by omega⟩))
        a b (by omega) =
      (subinterval J a (b + 1) (by omega)).face
        ((subinterval J a (b + 1) (by omega)).val.val.orderIsoOfFin
          (subinterval J a (b + 1) (by omega)).property i.succ) := by
  apply index_ext_vertices
  intro k
  rw [subinterval_vertex, face_vertex, face_vertex, subinterval_vertex]
  congr 1
  apply Fin.ext
  simp only [Fin.succAbove]
  split_ifs <;> simp_all only [Fin.val_castLE, Fin.val_castSucc, Fin.val_succ,
    Fin.lt_def] <;> omega

lemma face_front_last (a b : Nat) (J : FiniteOrderedCech.Index I (a + b + 1)) :
    (subinterval J 0 (a + 1) (by omega)).face
      ((subinterval J 0 (a + 1) (by omega)).val.val.orderIsoOfFin
        (subinterval J 0 (a + 1) (by omega)).property (Fin.last (a + 1))) =
      subinterval J 0 a (by omega) := by
  apply index_ext_vertices
  intro k
  rw [face_vertex, subinterval_vertex, subinterval_vertex]
  congr 1
  apply Fin.ext
  simp only [Fin.succAbove]
  split_ifs <;> simp_all only [Fin.val_last, Fin.val_castSucc, Fin.val_succ,
    Fin.lt_def] <;> omega

lemma face_back_zero (a b : Nat) (J : FiniteOrderedCech.Index I (a + b + 1)) :
    (subinterval J a (b + 1) (by omega)).face
      ((subinterval J a (b + 1) (by omega)).val.val.orderIsoOfFin
        (subinterval J a (b + 1) (by omega)).property 0) =
      subinterval J (a + 1) b (by omega) := by
  apply index_ext_vertices
  intro k
  rw [face_vertex, subinterval_vertex, subinterval_vertex]
  congr 1
  apply Fin.ext
  simp only [Fin.succAbove]
  split_ifs <;> simp_all only [Fin.val_zero, Fin.val_castSucc, Fin.val_succ,
    Fin.lt_def] <;> omega


variable {R : Type} [CommRing R] {T : TopCat.{0}} [Fintype I]

open scoped BigOperators

private def pairOn {M N P : RSheaf R T} (U : FinOpenCover T I)
    (mu : SectionBilinear M N P) {a b : Nat} (x : coverTerm U M a) (y : coverTerm U N b)
    (J : FiniteOrderedCech.NonemptySet I) (A : FiniteOrderedCech.Index I a)
    (B : FiniteOrderedCech.Index I b) (hA : A.val.val ⊆ J.val) (hB : B.val.val ⊆ J.val) :
    sections P (J.val.inf U.opens) :=
  mu.app (J.val.inf U.opens) (OrderedSections.restrict U M hA (x A))
    (OrderedSections.restrict U N hB (y B))

private lemma pairOn_congr {M N P : RSheaf R T} (U : FinOpenCover T I)
    (mu : SectionBilinear M N P) {a b : Nat} (x : coverTerm U M a) (y : coverTerm U N b)
    (J : FiniteOrderedCech.NonemptySet I) (A A' : FiniteOrderedCech.Index I a)
    (B B' : FiniteOrderedCech.Index I b) (hA : A.val.val ⊆ J.val) (hB : B.val.val ⊆ J.val)
    (hA' : A'.val.val ⊆ J.val) (hB' : B'.val.val ⊆ J.val) (eA : A = A') (eB : B = B') :
    pairOn U mu x y J A B hA hB = pairOn U mu x y J A' B' hA' hB' := by
  subst A'; subst B'; rfl

private lemma pairOn_restrict {M N P : RSheaf R T} (U : FinOpenCover T I)
    (mu : SectionBilinear M N P) {a b : Nat} (x : coverTerm U M a) (y : coverTerm U N b)
    (J H : FiniteOrderedCech.NonemptySet I) (A : FiniteOrderedCech.Index I a)
    (B : FiniteOrderedCech.Index I b) (hA : A.val.val ⊆ J.val) (hB : B.val.val ⊆ J.val)
    (h : J.val ⊆ H.val) :
    OrderedSections.restrict U P h (pairOn U mu x y J A B hA hB) =
      pairOn U mu x y H A B (hA.trans h) (hB.trans h) := by
  change P.obj.map (homOfLE (OrderedSections.inter_le U h)).op
    (mu.app _ _ _) = _
  rw [mu.naturality]
  change mu.app _
    (OrderedSections.restrict U M h (OrderedSections.restrict U M hA (x A)))
    (OrderedSections.restrict U N h (OrderedSections.restrict U N hB (y B))) = _
  have hm := congrArg (fun f => f (x A)) (OrderedSections.restrict_comp U M hA h)
  have hn := congrArg (fun f => f (y B)) (OrderedSections.restrict_comp U N hB h)
  exact congrArg₂ (fun x y => mu.app (H.val.inf U.opens) x y) hm hn

lemma delta_vertices (U : FinOpenCover T I) (M : RSheaf R T) (a : Nat)
    (x : coverTerm U M a) (J : FiniteOrderedCech.Index I (a + 1)) :
    OrderedSections.delta U M a x J =
      ∑ i : Fin (a + 2), (-1 : R) ^ i.val •
        OrderedSections.restrict U M (J.face_subset (J.val.val.orderIsoOfFin J.property i))
          (x (J.face (J.val.val.orderIsoOfFin J.property i))) := by
  change (∑ j : J.val.val, _) = _
  symm
  apply Fintype.sum_equiv (J.val.val.orderIsoOfFin J.property).toEquiv
  intro i
  change (-1 : R) ^ i.val • _ =
    FiniteOrderedCech.sign R J.val.val (J.val.val.orderEmbOfFin J.property i) • _
  rw [vertex_sign]
  rfl

private lemma alternating_split {A : Type} [AddCommGroup A] [Module R A]
    (a b : Nat) (d : Fin (a + b + 2) → A) (l : Fin (a + 2) → A) (r : Fin (b + 2) → A)
    (hl : ∀ i : Fin (a + 1), d (i.castLE (by omega)) = l i.castSucc)
    (hr : ∀ i : Fin (b + 1), d ⟨a + 1 + i.val, by omega⟩ = r i.succ)
    (hb : l (Fin.last (a + 1)) = r 0) :
    ∑ i, (-1 : R) ^ i.val • d i =
      (∑ i, (-1 : R) ^ i.val • l i) + (-1 : R) ^ a • ∑ i, (-1 : R) ^ i.val • r i := by
  have he : (a + 1) + (b + 1) = a + b + 2 := by omega
  rw [← Fin.sum_congr' (fun i => (-1 : R) ^ i.val • d i) he, Fin.sum_univ_add]
  simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  rw [Fin.sum_univ_castSucc (fun i : Fin (a + 2) => (-1 : R) ^ i.val • l i),
    Fin.sum_univ_succ (fun i : Fin (b + 2) => (-1 : R) ^ i.val • r i)]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, pow_zero, one_smul,
    Fin.val_succ, hb, smul_add]
  have hs (i : Fin (b + 1)) :
      (-1 : R) ^ (i.val + (a + 1)) = (-1 : R) ^ a * (-1 : R) ^ (i.val + 1) := by
    simp only [pow_add, pow_succ]
    ring
  have hleft : (∑ i : Fin (a + 1), (-1 : R) ^ i.val • d (Fin.cast he (Fin.castAdd (b + 1) i))) =
      ∑ i : Fin (a + 1), (-1 : R) ^ i.val • l i.castSucc := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show Fin.cast he (Fin.castAdd (b + 1) i) = i.castLE (by omega) from Fin.ext rfl, hl]
  rw [hleft]
  have hright : (∑ i : Fin (b + 1), (-1 : R) ^ (a + 1 + i.val) •
      d (Fin.cast he (Fin.natAdd (a + 1) i))) =
      (-1 : R) ^ a • ∑ i : Fin (b + 1), (-1 : R) ^ (i.val + 1) • r i.succ := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show Fin.cast he (Fin.natAdd (a + 1) i) = ⟨a + 1 + i.val, by omega⟩ from Fin.ext rfl, hr,
      smul_smul]
    congr 1
    rw [← hs]
    congr 1
    omega
  rw [hright]
  have hp : (-1 : R) ^ (a + 1) = -((-1 : R) ^ a) := by rw [pow_succ]; ring
  rw [hp, neg_smul]
  abel


private lemma restrict_comp_value (U : FinOpenCover T I) (M : RSheaf R T)
    {A B C : FiniteOrderedCech.NonemptySet I} (h : A.val ⊆ B.val) (k : B.val ⊆ C.val)
    (x : OrderedSections.coefficients U M A) :
    OrderedSections.restrict U M k (OrderedSections.restrict U M h x) =
      OrderedSections.restrict U M (h.trans k) x :=
  congrArg (fun f => f x) (OrderedSections.restrict_comp U M h k)

lemma orderedPairing_leibniz_at {M N P : RSheaf R T} (U : FinOpenCover T I)
    (mu : SectionBilinear M N P) (a b : Nat) (x : coverTerm U M a) (y : coverTerm U N b)
    (J : FiniteOrderedCech.Index I (a + b + 1)) :
    OrderedSections.delta U P (a + b) (orderedPairing U mu a b x y) J =
      pairOn U mu (OrderedSections.delta U M a x) y J.val
        (subinterval J 0 (a + 1) (by omega)) (subinterval J (a + 1) b (by omega))
        (subinterval_subset J 0 (a + 1) (by omega))
        (subinterval_subset J (a + 1) b (by omega)) +
      (-1 : R) ^ a • pairOn U mu x (OrderedSections.delta U N b y) J.val
        (subinterval J 0 a (by omega)) (subinterval J a (b + 1) (by omega))
        (subinterval_subset J 0 a (by omega))
        (subinterval_subset J a (b + 1) (by omega)) := by
  let A := subinterval J 0 (a + 1) (by omega)
  let B := subinterval J (a + 1) b (by omega)
  let C := subinterval J 0 a (by omega)
  let D := subinterval J a (b + 1) (by omega)
  let d (i : Fin (a + b + 2)) := pairOn U mu x y J.val
    (subinterval (J.face (J.val.val.orderIsoOfFin J.property i)) 0 a (by omega))
    (subinterval (J.face (J.val.val.orderIsoOfFin J.property i)) a b (by omega))
    ((subinterval_subset _ 0 a (by omega)).trans (J.face_subset _))
    ((subinterval_subset _ a b (by omega)).trans (J.face_subset _))
  let l (i : Fin (a + 2)) := pairOn U mu x y J.val
    (A.face (A.val.val.orderIsoOfFin A.property i)) B
    ((A.face_subset _).trans (subinterval_subset J 0 (a + 1) (by omega)))
    (subinterval_subset J (a + 1) b (by omega))
  let r (i : Fin (b + 2)) := pairOn U mu x y J.val C
    (D.face (D.val.val.orderIsoOfFin D.property i))
    (subinterval_subset J 0 a (by omega))
    ((D.face_subset _).trans (subinterval_subset J a (b + 1) (by omega)))
  have hd : OrderedSections.delta U P (a + b) (orderedPairing U mu a b x y) J =
      ∑ i, (-1 : R) ^ i.val • d i := by
    rw [delta_vertices]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact pairOn_restrict U mu x y _ _ _ _ _ _ (J.face_subset _)
  have hl : pairOn U mu (OrderedSections.delta U M a x) y J.val A B
      (subinterval_subset J 0 (a + 1) (by omega))
      (subinterval_subset J (a + 1) b (by omega)) =
      ∑ i, (-1 : R) ^ i.val • l i := by
    unfold pairOn
    erw [delta_vertices U M a x A]
    simp only [map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, restrict_comp_value, l, pairOn]
  have hr : pairOn U mu x (OrderedSections.delta U N b y) J.val C D
      (subinterval_subset J 0 a (by omega))
      (subinterval_subset J a (b + 1) (by omega)) =
      ∑ i, (-1 : R) ^ i.val • r i := by
    unfold pairOn
    erw [delta_vertices U N b y D]
    simp only [map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, restrict_comp_value, r, pairOn]
  change _ = pairOn U mu (OrderedSections.delta U M a x) y J.val A B _ _ +
    (-1 : R) ^ a • pairOn U mu x (OrderedSections.delta U N b y) J.val C D _ _
  rw [hd, hl, hr]
  apply alternating_split
  · intro i
    exact pairOn_congr U mu x y J.val _ _ _ _ _ _ _ _
      (face_front_left a b J i) (face_back_left a b J i)
  · intro i
    exact pairOn_congr U mu x y J.val _ _ _ _ _ _ _ _
      (face_front_right a b J i) (face_back_right a b J i)
  · exact pairOn_congr U mu x y J.val _ _ _ _ _ _ _ _
      (face_front_last a b J) (face_back_zero a b J).symm


private lemma orderedPairing_cast {M N P : RSheaf R T} (U : FinOpenCover T I)
    (mu : SectionBilinear M N P) (a b n : Nat) (e : a + b = n)
    (x : coverTerm U M a) (y : coverTerm U N b) (J : FiniteOrderedCech.Index I n) :
    eqToHom (congrArg (fun k => ModuleCat.of R (coverTerm U P k)) e)
      (orderedPairing U mu a b x y) J =
      pairOn U mu x y J.val (subinterval J 0 a (by omega))
        (subinterval J a b (by omega))
        (subinterval_subset J 0 a (by omega)) (subinterval_subset J a b (by omega)) := by
  subst n
  rfl

lemma orderedPairing_leibniz {M N P : RSheaf R T} (U : FinOpenCover T I)
    (mu : SectionBilinear M N P) (a b : Nat) (x : coverTerm U M a) (y : coverTerm U N b) :
    OrderedSections.delta U P (a + b) (orderedPairing U mu a b x y) =
      eqToHom (congrArg (fun k => ModuleCat.of R (coverTerm U P k))
        (by omega : a + 1 + b = a + b + 1))
        (orderedPairing U mu (a + 1) b (OrderedSections.delta U M a x) y) +
      (-1 : R) ^ a • eqToHom (congrArg (fun k => ModuleCat.of R (coverTerm U P k))
        (by omega : a + (b + 1) = a + b + 1))
        (orderedPairing U mu a (b + 1) x (OrderedSections.delta U N b y)) := by
  funext J
  change _ = (_ : sections P (inter U J)) + (-1 : R) ^ a • (_ : sections P (inter U J))
  rw [orderedPairing_cast, orderedPairing_cast]
  · exact orderedPairing_leibniz_at U mu a b x y J
  all_goals omega


def internalTransport (U : FinOpenCover T I) (K : RSheafComplex R T)
    (a : Nat) {q t : Nat} (e : q = t) : doubleTerm U K a q →ₗ[R] doubleTerm U K a t :=
  (eqToHom (congrArg (fun q => ModuleCat.of R (doubleTerm U K a q)) e)).hom

lemma internalTransport_apply (U : FinOpenCover T I) (K : RSheafComplex R T)
    (a : Nat) {q t : Nat} (e : q = t) (x : doubleTerm U K a q)
    (J : FiniteOrderedCech.Index I a) :
    internalTransport U K a e x J = sectionDegreeTransport K e (inter U J) (x J) := by
  subst t
  rfl

lemma orderedPairing_internal_leibniz {K L P : RSheafComplex R T} (U : FinOpenCover T I)
    (mu : SectionPairing K L P) (a q b t : Nat)
    (x : doubleTerm U K a q) (y : doubleTerm U L b t) :
    OrderedSections.map U (P.d (q + t) (q + t + 1)) (a + b)
      (orderedPairing U (mu.pairing q t) a b x y) =
      internalTransport U P (a + b) (by omega : q + 1 + t = q + t + 1)
        (orderedPairing U (mu.pairing (q + 1) t) a b
          (OrderedSections.map U (K.d q (q + 1)) a x) y) +
      (-1 : R) ^ q • internalTransport U P (a + b) (by omega : q + (t + 1) = q + t + 1)
        (orderedPairing U (mu.pairing q (t + 1)) a b x
          (OrderedSections.map U (L.d t (t + 1)) b y)) := by
  funext J
  let i : inter U J ⟶ inter U (front a b J) :=
    homOfLE (OrderedSections.inter_le U (subinterval_subset J 0 a (by omega)))
  let j : inter U J ⟶ inter U (back a b J) :=
    homOfLE (OrderedSections.inter_le U (subinterval_subset J a b (le_refl _)))
  have hx := ConcreteCategory.congr_hom ((K.d q (q + 1)).hom.naturality i.op)
    (x (front a b J))
  have hy := ConcreteCategory.congr_hom ((L.d t (t + 1)).hom.naturality j.op)
    (y (back a b J))
  change (P.d (q + t) (q + t + 1)).hom.app (op (inter U J))
    (mu.app q t (inter U J)
      ((K.X q).obj.map i.op (x (front a b J)))
      ((L.X t).obj.map j.op (y (back a b J)))) = _
  erw [mu.leibniz q t (inter U J)]
  change sectionDegreeTransport P (by omega : q + 1 + t = q + t + 1) (inter U J)
    (mu.app (q + 1) t (inter U J)
      ((K.d q (q + 1)).hom.app (op (inter U J)) ((K.X q).obj.map i.op (x (front a b J))))
      ((L.X t).obj.map j.op (y (back a b J)))) +
    (-1 : R) ^ q • sectionDegreeTransport P (by omega : q + (t + 1) = q + t + 1) (inter U J)
      (mu.app q (t + 1) (inter U J)
        ((K.X q).obj.map i.op (x (front a b J)))
        ((L.d t (t + 1)).hom.app (op (inter U J)) ((L.X t).obj.map j.op (y (back a b J))))) = _
  simp only [ConcreteCategory.comp_apply] at hx hy
  rw [hx, hy]
  simp only [Pi.add_apply, Pi.smul_apply, internalTransport_apply, orderedPairing_apply]
  rfl

end Projective.GeometricCohomology.CechProducts

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K L P : RSheafComplex R T}

lemma cech_horizontal_d (U : FinOpenCover T I) (K : RSheafComplex R T) (a q : Nat) :
    ((cechBicomplex U K).d a (a + 1)).f q = OrderedSections.delta U (K.X q) a := by
  dsimp only [cechBicomplex, HomologicalComplex₂.flip, Functor.mapHomologicalComplex,
    OrderedSections.complexFunctor, OrderedSections.complex, CochainComplex.of]
  erw [CochainComplex.of_d]

theorem cechBidegreePairing_horizontal_leibniz (U : FinOpenCover T I)
    (mu : SectionPairing K L P) (a q b t : Nat)
    (x : doubleTerm U K a q) (y : doubleTerm U L b t) :
    (((cechBicomplex U P).d (a + b) (a + b + 1)).f (q + t))
        (cechBidegreePairing U mu a q b t x y) =
      eqToHom (congrArg (fun n => ((cechBicomplex U P).X n).X (q + t))
        (by omega : a + 1 + b = a + b + 1))
        (cechBidegreePairing U mu (a + 1) q b t
          ((((cechBicomplex U K).d a (a + 1)).f q) x) y) +
      (-1 : R) ^ (a + q) •
        eqToHom (congrArg (fun n => ((cechBicomplex U P).X n).X (q + t))
          (by omega : a + (b + 1) = a + b + 1))
          (cechBidegreePairing U mu a q (b + 1) t x
            ((((cechBicomplex U L).d b (b + 1)).f t) y)) := by
  have he : (-1 : R) ^ (a + q) * (-1 : R) ^ (q * (b + 1)) =
      (-1 : R) ^ (q * b) * (-1 : R) ^ a := by
    rw [Nat.mul_add, Nat.mul_one, pow_add, pow_add]
    have hq : (-1 : R) ^ q * (-1 : R) ^ q = 1 := by rw [← mul_pow]; simp
    calc
      _ = ((-1 : R) ^ (q * b) * (-1 : R) ^ a) *
          ((-1 : R) ^ q * (-1 : R) ^ q) := by ring
      _ = _ := by rw [hq, mul_one]
  rw [cech_horizontal_d, cech_horizontal_d, cech_horizontal_d]
  change OrderedSections.delta U (P.X (q + t)) (a + b)
    (((-1 : R) ^ (q * b)) • CechProducts.orderedPairing U (mu.pairing q t) a b x y) = _
  rw [map_smul, CechProducts.orderedPairing_leibniz, smul_add, smul_smul]
  change _ =
    eqToHom (congrArg (fun n => ModuleCat.of R (coverTerm U (P.X (q + t)) n))
      (by omega : a + 1 + b = a + b + 1))
      (((-1 : R) ^ (q * b)) • CechProducts.orderedPairing U (mu.pairing q t) (a + 1) b
        (OrderedSections.delta U (K.X q) a x) y) +
    (-1 : R) ^ (a + q) •
      eqToHom (congrArg (fun n => ModuleCat.of R (coverTerm U (P.X (q + t)) n))
        (by omega : a + (b + 1) = a + b + 1))
        (((-1 : R) ^ (q * (b + 1))) • CechProducts.orderedPairing U (mu.pairing q t) a (b + 1)
          x (OrderedSections.delta U (L.X t) b y))
  rw [map_smul, map_smul, smul_smul, he]

theorem cechBidegreePairing_internal_leibniz (U : FinOpenCover T I)
    (mu : SectionPairing K L P) (a q b t : Nat)
    (x : doubleTerm U K a q) (y : doubleTerm U L b t) :
    ((cechBicomplex U P).X (a + b)).d (q + t) (q + t + 1)
      (cechBidegreePairing U mu a q b t x y) =
    (-1 : R) ^ b •
      eqToHom (congrArg (fun n => ((cechBicomplex U P).X (a + b)).X n)
        (by omega : q + 1 + t = q + t + 1))
        (cechBidegreePairing U mu a (q + 1) b t
          (((cechBicomplex U K).X a).d q (q + 1) x) y) +
    (-1 : R) ^ q •
      eqToHom (congrArg (fun n => ((cechBicomplex U P).X (a + b)).X n)
        (by omega : q + (t + 1) = q + t + 1))
        (cechBidegreePairing U mu a q b (t + 1) x
          (((cechBicomplex U L).X b).d t (t + 1) y)) := by
  have he : (-1 : R) ^ b * (-1 : R) ^ ((q + 1) * b) = (-1 : R) ^ (q * b) := by
    rw [Nat.add_mul, Nat.one_mul, pow_add]
    calc
      _ = (-1 : R) ^ (q * b) * ((-1 : R) ^ b * (-1 : R) ^ b) := by ring
      _ = _ := by rw [← mul_pow]; simp
  change OrderedSections.map U (P.d (q + t) (q + t + 1)) (a + b)
    (((-1 : R) ^ (q * b)) • CechProducts.orderedPairing U (mu.pairing q t) a b x y) = _
  rw [map_smul, CechProducts.orderedPairing_internal_leibniz, smul_add]
  change _ = (-1 : R) ^ b •
      CechProducts.internalTransport U P (a + b) (by omega : q + 1 + t = q + t + 1)
        (((-1 : R) ^ ((q + 1) * b)) •
          CechProducts.orderedPairing U (mu.pairing (q + 1) t) a b
            (OrderedSections.map U (K.d q (q + 1)) a x) y) +
    (-1 : R) ^ q •
      CechProducts.internalTransport U P (a + b) (by omega : q + (t + 1) = q + t + 1)
        (((-1 : R) ^ (q * b)) •
          CechProducts.orderedPairing U (mu.pairing q (t + 1)) a b x
            (OrderedSections.map U (L.d t (t + 1)) b y))
  rw [map_smul, map_smul]
  simp only [smul_smul, he]
  rw [mul_comm ((-1 : R) ^ (q * b)) ((-1 : R) ^ q)]

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]

theorem cechPairing_ιTotal {K L P : RSheafComplex R T} (U : FinOpenCover T I)
    (mu : SectionPairing K L P)
    (a b r q s t : Nat) (hrq : r + q = a) (hst : s + t = b)
    (x : ((cechBicomplex U K).X r).X q) (y : ((cechBicomplex U L).X s).X t) :
    cechPairing U mu a b
      ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q a hrq x)
      ((cechBicomplex U L).ιTotal (ComplexShape.up Nat) s t b hst y) =
      (cechBicomplex U P).ιTotal (ComplexShape.up Nat) (r + s) (q + t) (a + b)
        (by change (r + s) + (q + t) = a + b; omega)
        (cechBidegreePairing U mu r q s t x y) := by
  exact CechProducts.totalBilinear_inject (cechBicomplex U K) (cechBicomplex U L)
    (cechBicomplex U P) (cechBidegreePairing U mu) a b r q s t hrq hst x y

lemma cechTotal_d_ι (U : FinOpenCover T I) (K : RSheafComplex R T) (r q n : Nat) (h : r + q = n)
    (x : ((cechBicomplex U K).X r).X q) :
    (cech U K).d n (n + 1)
      ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q n h x) =
    (cechBicomplex U K).ιTotal (ComplexShape.up Nat) (r + 1) q (n + 1)
      (by change r + 1 + q = n + 1; omega)
      ((((cechBicomplex U K).d r (r + 1)).f q) x) +
    (-1 : R) ^ r •
      (cechBicomplex U K).ιTotal (ComplexShape.up Nat) r (q + 1) (n + 1)
      (by change r + (q + 1) = n + 1; omega)
        (((cechBicomplex U K).X r).d q (q + 1) x) := by
  have he : (cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q n h ≫
      (cech U K).d n (n + 1) =
      ((cechBicomplex U K).d r (r + 1)).f q ≫
        (cechBicomplex U K).ιTotal (ComplexShape.up Nat) (r + 1) q (n + 1)
      (by change r + 1 + q = n + 1; omega) +
      (-1 : Intˣ) ^ r • (((cechBicomplex U K).X r).d q (q + 1) ≫
        (cechBicomplex U K).ιTotal (ComplexShape.up Nat) r (q + 1) (n + 1)
      (by change r + (q + 1) = n + 1; omega)) := by
    change (cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q n h ≫
      ((cechBicomplex U K).total (ComplexShape.up Nat)).d n (n + 1) = _
    rw [HomologicalComplex₂.total_d, CategoryTheory.Preadditive.comp_add,
      HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
      (cechBicomplex U K).d₁_eq (ComplexShape.up Nat) rfl q (n + 1)
      (by change r + 1 + q = n + 1; omega),
      (cechBicomplex U K).d₂_eq (ComplexShape.up Nat) r rfl (n + 1)
      (by change r + (q + 1) = n + 1; omega)]
    change (1 : Intˣ) • _ + (-1 : Intˣ) ^ r • _ = _
    rw [one_smul]
  rw [Units.smul_def] at he
  change _ = _ + (-1 : Int) ^ r • _ at he
  have he' := congrArg (fun f => f.hom x) he
  simp only [ModuleCat.hom_add, ModuleCat.hom_zsmul, ModuleCat.hom_comp,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply] at he'
  have hz (z : (cech U K).X (n + 1)) : (-1 : Int) ^ r • z = (-1 : R) ^ r • z := by
    simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using
      (Int.cast_smul_eq_zsmul R ((-1 : Int) ^ r) z).symm
  rw [hz] at he'
  exact he'

private lemma cech_total_ι_cast_left (U : FinOpenCover T I) (K : RSheafComplex R T) (r r' q n : Nat)
    (e : r = r') (h : r' + q = n) (x : ((cechBicomplex U K).X r).X q) :
    (cechBicomplex U K).ιTotal (ComplexShape.up Nat) r' q n h
      (eqToHom (congrArg (fun m => ((cechBicomplex U K).X m).X q) e) x) =
    (cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q n (by
      change r + q = n; omega) x := by
  subst r'
  rfl

private lemma cech_total_ι_cast_right (U : FinOpenCover T I) (K : RSheafComplex R T)
    (r q q' n : Nat)
    (e : q = q') (h : r + q' = n) (x : ((cechBicomplex U K).X r).X q) :
    (cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q' n h
      (eqToHom (congrArg (fun m => ((cechBicomplex U K).X r).X m) e) x) =
    (cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q n (by
      change r + q = n; omega) x := by
  subst q'
  rfl

private lemma cech_total_ι_cast (U : FinOpenCover T I) (K : RSheafComplex R T) (r q n m : Nat)
    (e : n = m) (h : r + q = n) (x : ((cechBicomplex U K).X r).X q) :
    eqToHom (congrArg (cech U K).X e)
      ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q n h x) =
    (cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q m (h.trans e) x := by
  subst m
  rfl

lemma cechPairing_d_left_summands {K L P : RSheafComplex R T}
    (U : FinOpenCover T I) (mu : SectionPairing K L P) (a b r q s t : Nat) (hrq : r + q = a)
    (hst : s + t = b)
    (x : ((cechBicomplex U K).X r).X q) (y : ((cechBicomplex U L).X s).X t) :
    cechPairing U mu (a + 1) b
      ((cech U K).d a (a + 1)
        ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q a hrq x))
      ((cechBicomplex U L).ιTotal (ComplexShape.up Nat) s t b hst y) =
    (cechBicomplex U P).ιTotal (ComplexShape.up Nat) (r + 1 + s) (q + t) (a + 1 + b)
      (by change r + 1 + s + (q + t) = a + 1 + b; omega)
      (cechBidegreePairing U mu (r + 1) q s t
        ((((cechBicomplex U K).d r (r + 1)).f q) x) y) +
    (-1 : R) ^ r •
      (cechBicomplex U P).ιTotal (ComplexShape.up Nat) (r + s) (q + 1 + t) (a + 1 + b)
        (by change r + s + (q + 1 + t) = a + 1 + b; omega)
        (cechBidegreePairing U mu r (q + 1) s t
          (((cechBicomplex U K).X r).d q (q + 1) x) y) := by
  rw [cechTotal_d_ι U]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [cechPairing_ιTotal U, cechPairing_ιTotal U]

lemma cechPairing_d_right_summands {K L P : RSheafComplex R T}
    (U : FinOpenCover T I) (mu : SectionPairing K L P) (a b r q s t : Nat) (hrq : r + q = a)
    (hst : s + t = b)
    (x : ((cechBicomplex U K).X r).X q) (y : ((cechBicomplex U L).X s).X t) :
    cechPairing U mu a (b + 1)
      ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q a hrq x)
      ((cech U L).d b (b + 1)
        ((cechBicomplex U L).ιTotal (ComplexShape.up Nat) s t b hst y)) =
    (cechBicomplex U P).ιTotal (ComplexShape.up Nat) (r + (s + 1)) (q + t) (a + (b + 1))
      (by change r + (s + 1) + (q + t) = a + (b + 1); omega)
      (cechBidegreePairing U mu r q (s + 1) t x
        ((((cechBicomplex U L).d s (s + 1)).f t) y)) +
    (-1 : R) ^ s •
      (cechBicomplex U P).ιTotal (ComplexShape.up Nat) (r + s) (q + (t + 1)) (a + (b + 1))
        (by change r + s + (q + (t + 1)) = a + (b + 1); omega)
        (cechBidegreePairing U mu r q s (t + 1) x
          (((cechBicomplex U L).X s).d t (t + 1) y)) := by
  rw [cechTotal_d_ι, map_add, map_smul,
    cechPairing_ιTotal U, cechPairing_ιTotal U]

lemma cechPairing_d_summands {K L P : RSheafComplex R T}
    (U : FinOpenCover T I) (mu : SectionPairing K L P) (a b r q s t : Nat) (hrq : r + q = a)
    (hst : s + t = b)
    (x : ((cechBicomplex U K).X r).X q) (y : ((cechBicomplex U L).X s).X t) :
    (cech U P).d (a + b) (a + b + 1)
      (cechPairing U mu a b
        ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q a hrq x)
        ((cechBicomplex U L).ιTotal (ComplexShape.up Nat) s t b hst y)) =
    (cechBicomplex U P).ιTotal (ComplexShape.up Nat) (r + 1 + s) (q + t) (a + b + 1)
      (by change r + 1 + s + (q + t) = a + b + 1; omega)
      (cechBidegreePairing U mu (r + 1) q s t
        ((((cechBicomplex U K).d r (r + 1)).f q) x) y) +
    (-1 : R) ^ (r + q) •
      (cechBicomplex U P).ιTotal (ComplexShape.up Nat) (r + (s + 1)) (q + t) (a + b + 1)
        (by change r + (s + 1) + (q + t) = a + b + 1; omega)
        (cechBidegreePairing U mu r q (s + 1) t x
          ((((cechBicomplex U L).d s (s + 1)).f t) y)) +
    (-1 : R) ^ (r + s) • (
      (-1 : R) ^ s •
        (cechBicomplex U P).ιTotal (ComplexShape.up Nat) (r + s) (q + 1 + t) (a + b + 1)
          (by change r + s + (q + 1 + t) = a + b + 1; omega)
          (cechBidegreePairing U mu r (q + 1) s t
            (((cechBicomplex U K).X r).d q (q + 1) x) y) +
      (-1 : R) ^ q •
        (cechBicomplex U P).ιTotal (ComplexShape.up Nat) (r + s) (q + (t + 1)) (a + b + 1)
          (by change r + s + (q + (t + 1)) = a + b + 1; omega)
          (cechBidegreePairing U mu r q s (t + 1) x
            (((cechBicomplex U L).X s).d t (t + 1) y))) := by
  rw [cechPairing_ιTotal U, cechTotal_d_ι,
    cechBidegreePairing_horizontal_leibniz U, cechBidegreePairing_internal_leibniz U]
  simp only [map_add, map_smul]
  rw [cech_total_ι_cast_left, cech_total_ι_cast_left, cech_total_ι_cast_right,
    cech_total_ι_cast_right U] <;> omega

private lemma cech_total_leibniz_algebra {A : Type*} [AddCommGroup A] [Module R A]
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

lemma cechPairing_leibniz_summands {K L P : RSheafComplex R T}
    (U : FinOpenCover T I) (mu : SectionPairing K L P) (a b r q s t : Nat) (hrq : r + q = a)
    (hst : s + t = b)
    (x : ((cechBicomplex U K).X r).X q) (y : ((cechBicomplex U L).X s).X t) :
    (cech U P).d (a + b) (a + b + 1)
      (cechPairing U mu a b
        ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q a hrq x)
        ((cechBicomplex U L).ιTotal (ComplexShape.up Nat) s t b hst y)) =
    eqToHom (congrArg (cech U P).X (by omega : a + 1 + b = a + b + 1))
      (cechPairing U mu (a + 1) b
        ((cech U K).d a (a + 1)
          ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q a hrq x))
        ((cechBicomplex U L).ιTotal (ComplexShape.up Nat) s t b hst y)) +
    (-1 : R) ^ a •
      eqToHom (congrArg (cech U P).X (by omega : a + (b + 1) = a + b + 1))
        (cechPairing U mu a (b + 1)
          ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q a hrq x)
          ((cech U L).d b (b + 1)
            ((cechBicomplex U L).ιTotal (ComplexShape.up Nat) s t b hst y))) := by
  rw [cechPairing_d_summands, cechPairing_d_left_summands,
    cechPairing_d_right_summands U]
  simp only [map_add, map_smul]
  erw [cech_total_ι_cast U P _ _ _ _ (by omega : a + 1 + b = a + b + 1),
    cech_total_ι_cast U P _ _ _ _ (by omega : a + 1 + b = a + b + 1),
    cech_total_ι_cast U P _ _ _ _ (by omega : a + (b + 1) = a + b + 1),
    cech_total_ι_cast U P _ _ _ _ (by omega : a + (b + 1) = a + b + 1)]
  subst a
  subst b
  exact cech_total_leibniz_algebra (R := R) (A := (cech U P).X (r + q + (s + t) + 1)) _ _ _ _ r q s

theorem cechPairing_leibniz {K L P : RSheafComplex R T}
    (U : FinOpenCover T I) (mu : SectionPairing K L P) (a b : Nat)
    (x : (cech U K).X a) (y : (cech U L).X b) :
    (cech U P).d (a + b) (a + b + 1) (cechPairing U mu a b x y) =
    eqToHom (congrArg (cech U P).X (by omega : a + 1 + b = a + b + 1))
      (cechPairing U mu (a + 1) b ((cech U K).d a (a + 1) x) y) +
    (-1 : R) ^ a •
      eqToHom (congrArg (cech U P).X (by omega : a + (b + 1) = a + b + 1))
        (cechPairing U mu a (b + 1) x ((cech U L).d b (b + 1) y)) := by
  let f : (cech U K).X a →ₗ[R] (cech U L).X b →ₗ[R] (cech U P).X (a + b + 1) :=
    (cechPairing U mu a b).compr₂ ((cech U P).d (a + b) (a + b + 1)).hom
  let g : (cech U K).X a →ₗ[R] (cech U L).X b →ₗ[R] (cech U P).X (a + b + 1) :=
    (((cechPairing U mu (a + 1) b).compl₁₂ ((cech U K).d a (a + 1)).hom
      LinearMap.id).compr₂
        (eqToHom (congrArg (cech U P).X (by omega : a + 1 + b = a + b + 1))).hom) +
    (-1 : R) ^ a •
      (((cechPairing U mu a (b + 1)).compl₁₂ LinearMap.id ((cech U L).d b (b + 1)).hom).compr₂
         (eqToHom (congrArg (cech U P).X (by omega : a + (b + 1) = a + b + 1))).hom)
  change f x y = g x y
  suffices he : ModuleCat.ofHom f = ModuleCat.ofHom g from congrArg (fun u => u.hom x y) he
  apply HomologicalComplex₂.total.hom_ext (K := cechBicomplex U K)
  intro r q hrq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change f ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q a hrq z) =
    g ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q a hrq z)
  suffices he : ModuleCat.ofHom
      (f ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q a hrq z)) =
      ModuleCat.ofHom (g ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q a hrq z))
      from congrArg ModuleCat.Hom.hom he
  apply HomologicalComplex₂.total.hom_ext (K := cechBicomplex U L)
  intro s t hst
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  exact cechPairing_leibniz_summands U mu a b r q s t hrq hst z w

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology.CechProducts
variable {R : Type} [CommRing R]

structure GradedPairing (K L P : CochainComplex (ModuleCat.{0} R) Nat) where
  app (a b : Nat) : K.X a →ₗ[R] L.X b →ₗ[R] P.X (a + b)
  leibniz (a b : Nat) (x : K.X a) (y : L.X b) :
    P.d (a + b) (a + b + 1) (app a b x y) =
      eqToHom (congrArg P.X (by omega : a + 1 + b = a + b + 1))
        (app (a + 1) b (K.d a (a + 1) x) y) +
      (-1 : R) ^ a • eqToHom (congrArg P.X (by omega : a + (b + 1) = a + b + 1))
        (app a (b + 1) x (L.d b (b + 1) y))

private abbrev productShortComplex (K : CochainComplex (ModuleCat.{0} R) Nat) (a : Nat) :=
  K.sc' (a - 1) a (a + 1)

private def productHomologyIso (K : CochainComplex (ModuleCat.{0} R) Nat) (a : Nat) :
    K.homology a ≅ (productShortComplex K a).moduleCatLeftHomologyData.H :=
  cochainHomologyQuotientIso K a

private abbrev productCycles (K : CochainComplex (ModuleCat.{0} R) Nat) (a : Nat) :=
  LinearMap.ker (K.d a (a + 1)).hom

private abbrev productBoundaries (K : CochainComplex (ModuleCat.{0} R) Nat) (a : Nat) :=
  (productShortComplex K a).moduleCatToCycles.range

lemma gradedPairing_closed {K L P : CochainComplex (ModuleCat.{0} R) Nat}
    (mu : GradedPairing K L P) (a b : Nat) (x : K.X a) (y : L.X b)
    (hx : K.d a (a + 1) x = 0) (hy : L.d b (b + 1) y = 0) :
    P.d (a + b) (a + b + 1) (mu.app a b x y) = 0 := by
  rw [mu.leibniz, hx, hy]
  simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]

private def productCyclePairing {K L P : CochainComplex (ModuleCat.{0} R) Nat}
    (mu : GradedPairing K L P) (a b : Nat) :
    productCycles K a →ₗ[R] productCycles L b →ₗ[R] productCycles P (a + b) :=
  ((mu.app a b).compl₁₂ (productCycles K a).subtype
    (productCycles L b).subtype).codRestrict₂ (productCycles P (a + b)).subtype
      (Submodule.injective_subtype _) (fun x y =>
        ⟨⟨mu.app a b x.val y.val,
          gradedPairing_closed mu a b x.val y.val x.property y.property⟩, rfl⟩)

private lemma productCyclePairing_val {K L P : CochainComplex (ModuleCat.{0} R) Nat}
    (mu : GradedPairing K L P) (a b : Nat) (x : productCycles K a) (y : productCycles L b) :
    (productCyclePairing mu a b x y).val = mu.app a b x.val y.val :=
  LinearMap.codRestrict₂_apply
    ((mu.app a b).compl₁₂ (productCycles K a).subtype
      (productCycles L b).subtype) (productCycles P (a + b)).subtype
    (Submodule.injective_subtype _) (fun x y =>
      ⟨⟨mu.app a b x.val y.val,
        gradedPairing_closed mu a b x.val y.val x.property y.property⟩, rfl⟩) x y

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

private lemma productCyclePairing_boundary_left {K L P : CochainComplex (ModuleCat.{0} R) Nat}
    (mu : GradedPairing K L P) (a b : Nat) (x : K.X (a - 1))
    (y : productCycles L b) :
    productCyclePairing mu a b ((productShortComplex K a).moduleCatToCycles x) y ∈
      productBoundaries P (a + b) := by
  cases a with
  | zero =>
    have hx : (productShortComplex K 0).moduleCatToCycles x = 0 := by
      apply Subtype.ext
      change K.d 0 0 x = 0
      rw [K.shape 0 0 (by change ¬0 + 1 = 0; omega)]
      rfl
    rw [hx, map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | succ a =>
    let v := mu.app a b x y.val
    have hd := mu.leibniz a b x y.val
    rw [y.property, map_zero, map_zero, smul_zero, add_zero] at hd
    refine ⟨eqToHom (congrArg P.X
      (by omega : a + b = (a + 1 + b) - 1)) v, ?_⟩
    apply Subtype.ext
    rw [productCyclePairing_val]
    change P.d ((a + 1 + b) - 1) (a + 1 + b)
      (eqToHom (congrArg P.X
        (by omega : a + b = (a + 1 + b) - 1)) v) = _
    calc
      _ = eqToHom (congrArg P.X
          (by omega : a + b + 1 = a + 1 + b))
          (P.d (a + b) (a + b + 1) v) :=
            d_transport P (by omega) (by omega) v
      _ = _ := by
        rw [hd, cast_symm P (by omega : a + 1 + b = a + b + 1)]
        rfl

private lemma productCyclePairing_boundary_right {K L P : CochainComplex (ModuleCat.{0} R) Nat}
    (mu : GradedPairing K L P) (a b : Nat) (x : productCycles K a)
    (y : L.X (b - 1)) :
    productCyclePairing mu a b x ((productShortComplex L b).moduleCatToCycles y) ∈
      productBoundaries P (a + b) := by
  cases b with
  | zero =>
    have hy : (productShortComplex L 0).moduleCatToCycles y = 0 := by
      apply Subtype.ext
      change L.d 0 0 y = 0
      rw [L.shape 0 0 (by change ¬0 + 1 = 0; omega)]
      rfl
    rw [hy, map_zero]
    exact Submodule.zero_mem _
  | succ b =>
    let v := (-1 : R) ^ a • mu.app a b x.val y
    have hd := mu.leibniz a b x.val y
    rw [x.property, map_zero, LinearMap.zero_apply, map_zero, zero_add] at hd
    have hs : (-1 : R) ^ a * (-1 : R) ^ a = 1 := by rw [← mul_pow]; simp
    have hd' : P.d (a + b) (a + b + 1) v =
        eqToHom (congrArg P.X (by omega : a + (b + 1) = a + b + 1))
          (mu.app a (b + 1) x.val (L.d b (b + 1) y)) := by
      dsimp only [v]
      rw [map_smul, hd, smul_smul, hs, one_smul]
    refine ⟨eqToHom (congrArg P.X
      (by omega : a + b = (a + (b + 1)) - 1)) v, ?_⟩
    apply Subtype.ext
    rw [productCyclePairing_val]
    change P.d ((a + (b + 1)) - 1) (a + (b + 1))
      (eqToHom (congrArg P.X
        (by omega : a + b = (a + (b + 1)) - 1)) v) = _
    calc
      _ = eqToHom (congrArg P.X
          (by omega : a + b + 1 = a + (b + 1)))
          (P.d (a + b) (a + b + 1) v) :=
            d_transport P (by omega) (by omega) v
      _ = _ := by
        rw [hd', cast_symm P (by omega : a + (b + 1) = a + b + 1)]
        rfl

private def quotientCyclePairing {K L P : CochainComplex (ModuleCat.{0} R) Nat}
    (mu : GradedPairing K L P) (a b : Nat) :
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

def gradedCup {K L P : CochainComplex (ModuleCat.{0} R) Nat} (mu : GradedPairing K L P)
    (a b : Nat) :
    K.homology a →ₗ[R] L.homology b →ₗ[R] P.homology (a + b) :=
  ((quotientCyclePairing mu a b).compl₁₂
    (productHomologyIso K a).hom.hom (productHomologyIso L b).hom.hom).compr₂
      (productHomologyIso P (a + b)).inv.hom

private def productClass (K : CochainComplex (ModuleCat.{0} R) Nat) (a : Nat)
    (x : productCycles K a) :
    K.homology a := (productHomologyIso K a).inv (Submodule.Quotient.mk x)

private lemma gradedCup_class {K L P : CochainComplex (ModuleCat.{0} R) Nat}
    (mu : GradedPairing K L P) (a b : Nat) (x : productCycles K a) (y : productCycles L b) :
    gradedCup mu a b (productClass K a x) (productClass L b y) =
      productClass P (a + b) (productCyclePairing mu a b x y) := by
  simp only [gradedCup, productClass, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    ]
  erw [ModuleCat.hom_inv_apply, ModuleCat.hom_inv_apply]
  rfl

private lemma productClass_surjective (K : CochainComplex (ModuleCat.{0} R) Nat) (a : Nat) :
    Function.Surjective (productClass K a) := by
  intro x
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (productBoundaries K a)
    ((productHomologyIso K a).hom x)
  refine ⟨z, ?_⟩
  change (productHomologyIso K a).inv (Submodule.Quotient.mk z) = x
  rw [hz, ModuleCat.inv_hom_apply]

lemma gradedCup_cochainClass {K L P : CochainComplex (ModuleCat.{0} R) Nat}
    (mu : GradedPairing K L P) (a b : Nat)
    (x : LinearMap.ker (K.d a (a + 1)).hom)
    (y : LinearMap.ker (L.d b (b + 1)).hom) :
    gradedCup mu a b (cochainClass K a x) (cochainClass L b y) =
      cochainClass P (a + b)
        ⟨mu.app a b x.val y.val,
          gradedPairing_closed mu a b x.val y.val x.property y.property⟩ := by
  calc
    _ = productClass P (a + b) (productCyclePairing mu a b x y) :=
      gradedCup_class mu a b x y
    _ = _ := congrArg (cochainClass P (a + b))
      (Subtype.ext (productCyclePairing_val mu a b x y))

lemma cochainClass_surjective (K : CochainComplex (ModuleCat.{0} R) Nat) (a : Nat) :
    Function.Surjective (cochainClass K a) := productClass_surjective K a

end Projective.GeometricCohomology.CechProducts

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K L P : RSheafComplex R T}

def cechGradedPairing (U : FinOpenCover T I) (mu : SectionPairing K L P) :
    CechProducts.GradedPairing (cech U K) (cech U L) (cech U P) where
  app := cechPairing U mu
  leibniz := cechPairing_leibniz U mu

def cechCup (U : FinOpenCover T I) (mu : SectionPairing K L P) (a b : Nat) :
    (cech U K).homology a →ₗ[R] (cech U L).homology b →ₗ[R] (cech U P).homology (a + b) :=
  CechProducts.gradedCup (cechGradedPairing U mu) a b

lemma cechCup_cochainClass (U : FinOpenCover T I) (mu : SectionPairing K L P) (a b : Nat)
    (x : LinearMap.ker ((cech U K).d a (a + 1)).hom)
    (y : LinearMap.ker ((cech U L).d b (b + 1)).hom) :
    cechCup U mu a b (cochainClass (cech U K) a x) (cochainClass (cech U L) b y) =
      cochainClass (cech U P) (a + b)
        ⟨cechPairing U mu a b x.val y.val,
          CechProducts.gradedPairing_closed (cechGradedPairing U mu) a b
            x.val y.val x.property y.property⟩ :=
  CechProducts.gradedCup_cochainClass (cechGradedPairing U mu) a b x y

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology.CechProducts.Resolved
open scoped Simplicial
variable {R : Type} [CommRing R] {T : TopCat.{0}}

lemma godement_d_apply_at (V : Opens T) (M : RSheaf R T) (n : Nat)
    (x : ((Godement.resolution M).X n).obj.obj (op V)) :
    ((Godement.resolution M).d n (n + 1)).hom.app (op V) x =
      ∑ i : Fin (n + 2), (-1 : Int) ^ i.val • ((godement M).δ i).hom.app (op V) x := by
  change (CechOpenResolution.sectionsFunctor V).map ((Godement.resolution M).d n (n + 1)) x = _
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

variable {M N P : RSheaf R T}

private def afterAt (V : Opens T) (mu : SectionBilinear M N P) {a b c : Nat}
    (f : ⦋a⦌ ⟶ ⦋c⦌) (g : ⦋b⦌ ⟶ ⦋c⦌) :
    ((godement M).obj ⦋a⦌).obj.obj (op V) →ₗ[R]
      ((godement N).obj ⦋b⦌).obj.obj (op V) →ₗ[R]
        ((godement P).obj ⦋c⦌).obj.obj (op V) :=
  ((mu.iterate (c + 1)).app V).compl₁₂
    (((godement M).map f).hom.app (op V)).hom
    (((godement N).map g).hom.app (op V)).hom

private lemma afterAt_comp (V : Opens T) (mu : SectionBilinear M N P) {a b c d : Nat}
    (f : ⦋a⦌ ⟶ ⦋c⦌) (g : ⦋b⦌ ⟶ ⦋c⦌) (h : ⦋c⦌ ⟶ ⦋d⦌)
    (x : ((godement M).obj ⦋a⦌).obj.obj (op V))
    (y : ((godement N).obj ⦋b⦌).obj.obj (op V)) :
    ((godement P).map h).hom.app (op V) (afterAt V mu f g x y) =
      afterAt V mu (f ≫ h) (g ≫ h) x y := by
  unfold afterAt
  erw [LinearMap.compl₁₂_apply, mu.godement_map_pairing]
  rw [Functor.map_comp, Functor.map_comp]
  rfl

def awAt (V : Opens T) (mu : SectionBilinear M N P) (r s : Nat) :
    ((godement M).obj ⦋r⦌).obj.obj (op V) →ₗ[R]
      ((godement N).obj ⦋s⦌).obj.obj (op V) →ₗ[R]
        ((godement P).obj ⦋r + s⦌).obj.obj (op V) :=
  afterAt V mu (SimplexCategory.subinterval 0 r (by omega))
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

private lemma afterAt_precomp_left (V : Opens T) (mu : SectionBilinear M N P) {a a' b c : Nat}
    (f : ⦋a'⦌ ⟶ ⦋c⦌) (g : ⦋b⦌ ⟶ ⦋c⦌) (u : ⦋a⦌ ⟶ ⦋a'⦌)
    (x : ((godement M).obj ⦋a⦌).obj.obj (op V))
    (y : ((godement N).obj ⦋b⦌).obj.obj (op V)) :
    afterAt V mu f g (((godement M).map u).hom.app (op V) x) y =
      afterAt V mu (u ≫ f) g x y := by
  unfold afterAt
  rw [Functor.map_comp]
  rfl

private lemma afterAt_precomp_right (V : Opens T) (mu : SectionBilinear M N P) {a b b' c : Nat}
    (f : ⦋a⦌ ⟶ ⦋c⦌) (g : ⦋b'⦌ ⟶ ⦋c⦌) (u : ⦋b⦌ ⟶ ⦋b'⦌)
    (x : ((godement M).obj ⦋a⦌).obj.obj (op V))
    (y : ((godement N).obj ⦋b⦌).obj.obj (op V)) :
    afterAt V mu f g x (((godement N).map u).hom.app (op V) y) =
      afterAt V mu f (u ≫ g) x y := by
  unfold afterAt
  rw [Functor.map_comp]
  rfl

private lemma awAt_cast (V : Opens T) (mu : SectionBilinear M N P) (r s n : Nat)
    (e : r + s = n)
    (x : ((godement M).obj ⦋r⦌).obj.obj (op V))
    (y : ((godement N).obj ⦋s⦌).obj.obj (op V)) :
    sectionDegreeTransport (Godement.resolution P) e V (awAt V mu r s x y) =
      afterAt V mu (SimplexCategory.subinterval 0 r (by omega : 0 + r ≤ n))
        (SimplexCategory.subinterval r s (by omega : r + s ≤ n)) x y := by
  subst n
  rfl

theorem awAt_leibniz (V : Opens T) (mu : SectionBilinear M N P) (r s : Nat)
    (x : ((godement M).obj ⦋r⦌).obj.obj (op V))
    (y : ((godement N).obj ⦋s⦌).obj.obj (op V)) :
    ((Godement.resolution P).d (r + s) (r + s + 1)).hom.app (op V)
      (awAt V mu r s x y) =
    sectionDegreeTransport (Godement.resolution P) (by omega : r + 1 + s = r + s + 1) V
      (awAt V mu (r + 1) s
        (((Godement.resolution M).d r (r + 1)).hom.app (op V) x) y) +
    (-1 : Int) ^ r •
      sectionDegreeTransport (Godement.resolution P) (by omega : r + (s + 1) = r + s + 1) V
        (awAt V mu r (s + 1) x
          (((Godement.resolution N).d s (s + 1)).hom.app (op V) y)) := by
  rw [godement_d_apply_at, awAt_cast, awAt_cast,
    godement_d_apply_at, godement_d_apply_at]
  simp only [awAt, map_sum, map_zsmul, LinearMap.sum_apply,
    LinearMap.smul_apply, CosimplicialObject.δ, afterAt_comp,
    afterAt_precomp_left, afterAt_precomp_right]
  apply alternating_sum_split r s
  · intro i
    rw [aw_front_left, aw_back_left]
  · intro i
    rw [aw_front_right, aw_back_right]
  · rw [aw_front_last, aw_back_zero]

end Projective.GeometricCohomology.CechProducts.Resolved

namespace Projective.GeometricCohomology.CechProducts

variable {R : Type} [CommRing R] {T : TopCat.{0}}

def resolvedSectionPairing {M N P : RSheaf R T} (mu : SectionBilinear M N P) :
    SectionPairing (Godement.resolution M) (Godement.resolution N) (Godement.resolution P) where
  pairing := resolvedPairing mu
  leibniz r s V x y := by
    have h := Resolved.awAt_leibniz V mu r s x y
    have hz (z : ((Godement.resolution P).X (r + s + 1)).obj.obj (op V)) :
        (-1 : Int) ^ r • z = (-1 : R) ^ r • z := by
      simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using
        (Int.cast_smul_eq_zsmul R ((-1 : Int) ^ r) z).symm
    rw [hz] at h
    exact h

abbrev iteratedComplex (K : RSheafComplex R T) (r : Nat) : RSheafComplex R T :=
  ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T)
    (r + 1)).mapHomologicalComplex
    (ComplexShape.up Nat)).obj K

def fixedResolutionPairing {K L P : RSheafComplex R T} (mu : SectionPairing K L P)
    (r s : Nat) : SectionPairing (iteratedComplex K r) (iteratedComplex L s)
      (iteratedComplex P (r + s)) where
  pairing q t := resolvedPairing (mu.pairing q t) r s
  leibniz q t V x y := by
    have h := mu.iterate_leibniz (r + s + 1) q t V
      (((godement (K.X q)).map
        (SimplexCategory.subinterval 0 r (by omega : 0 + r ≤ r + s))).hom.app (op V) x)
      (((godement (L.X t)).map
        (SimplexCategory.subinterval r s (le_refl (r + s)))).hom.app (op V) y)
    rw [godement_map_sections_naturality, godement_map_sections_naturality] at h
    exact h

end Projective.GeometricCohomology.CechProducts

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K L P : RSheafComplex R T}

private lemma sign_eq_mod (i j : Nat) (h : i % 2 = j % 2) : (-1 : R) ^ i = (-1 : R) ^ j := by
  rw [neg_one_pow_eq_pow_mod_two i, neg_one_pow_eq_pow_mod_two j, h]

theorem triplePairing_cech_leibniz (U : FinOpenCover T I) (mu : SectionPairing K L P)
    (a r q b s t : Nat) (x : tripleTerm U K a r q) (y : tripleTerm U L b s t) :
    OrderedSections.delta U ((Godement.resolution (P.X (q + t))).X (r + s)) (a + b)
      (cechGodementBidegreePairing U mu a r q b s t x y) =
      eqToHom (congrArg (fun n => ModuleCat.of R (tripleTerm U P n (r + s) (q + t)))
        (by omega : a + 1 + b = a + b + 1))
        (cechGodementBidegreePairing U mu (a + 1) r q b s t
          (OrderedSections.delta U ((Godement.resolution (K.X q)).X r) a x) y) +
      (-1 : R) ^ (a + r + q) •
        eqToHom (congrArg (fun n => ModuleCat.of R (tripleTerm U P n (r + s) (q + t)))
          (by omega : a + (b + 1) = a + b + 1))
          (cechGodementBidegreePairing U mu a r q (b + 1) s t x
            (OrderedSections.delta U ((Godement.resolution (L.X t)).X s) b y)) := by
  have he : (-1 : R) ^ (a + r + q) * (-1 : R) ^ ((r + q) * (b + 1) + q * s) =
      (-1 : R) ^ ((r + q) * b + q * s) * (-1 : R) ^ a := by
    rw [← pow_add, ← pow_add]
    apply sign_eq_mod
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  change OrderedSections.delta U _ (a + b)
    (((-1 : R) ^ ((r + q) * b + q * s)) •
      CechProducts.orderedPairing U (CechProducts.resolvedPairing (mu.pairing q t) r s) a b x y) = _
  rw [map_smul, CechProducts.orderedPairing_leibniz, smul_add, smul_smul]
  change _ =
    eqToHom (congrArg (fun n => ModuleCat.of R (tripleTerm U P n (r + s) (q + t)))
      (by omega : a + 1 + b = a + b + 1))
      (((-1 : R) ^ ((r + q) * b + q * s)) •
        CechProducts.orderedPairing U (CechProducts.resolvedPairing (mu.pairing q t) r s)
          (a + 1) b (OrderedSections.delta U _ a x) y) +
    (-1 : R) ^ (a + r + q) •
      eqToHom (congrArg (fun n => ModuleCat.of R (tripleTerm U P n (r + s) (q + t)))
        (by omega : a + (b + 1) = a + b + 1))
        (((-1 : R) ^ ((r + q) * (b + 1) + q * s)) •
          CechProducts.orderedPairing U (CechProducts.resolvedPairing (mu.pairing q t) r s)
            a (b + 1) x (OrderedSections.delta U _ b y))
  rw [map_smul, map_smul, smul_smul, he]

theorem triplePairing_godement_leibniz (U : FinOpenCover T I) (mu : SectionPairing K L P)
    (a r q b s t : Nat) (x : tripleTerm U K a r q) (y : tripleTerm U L b s t) :
    OrderedSections.map U ((Godement.resolution (P.X (q + t))).d (r + s) (r + s + 1)) (a + b)
      (cechGodementBidegreePairing U mu a r q b s t x y) =
      (-1 : R) ^ b •
        eqToHom (congrArg (fun n => ModuleCat.of R (tripleTerm U P (a + b) n (q + t)))
          (by omega : r + 1 + s = r + s + 1))
          (cechGodementBidegreePairing U mu a (r + 1) q b s t
            (OrderedSections.map U ((Godement.resolution (K.X q)).d r (r + 1)) a x) y) +
      (-1 : R) ^ (r + q) •
        eqToHom (congrArg (fun n => ModuleCat.of R (tripleTerm U P (a + b) n (q + t)))
          (by omega : r + (s + 1) = r + s + 1))
          (cechGodementBidegreePairing U mu a r q b (s + 1) t x
            (OrderedSections.map U ((Godement.resolution (L.X t)).d s (s + 1)) b y)) := by
  have he : (-1 : R) ^ b * (-1 : R) ^ ((r + 1 + q) * b + q * s) =
      (-1 : R) ^ ((r + q) * b + q * s) := by
    rw [← pow_add]
    apply sign_eq_mod
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  have hf : (-1 : R) ^ (r + q) * (-1 : R) ^ ((r + q) * b + q * (s + 1)) =
      (-1 : R) ^ ((r + q) * b + q * s) * (-1 : R) ^ r := by
    rw [← pow_add, ← pow_add]
    apply sign_eq_mod
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  change OrderedSections.map U _ (a + b)
    (((-1 : R) ^ ((r + q) * b + q * s)) •
      CechProducts.orderedPairing U (CechProducts.resolvedPairing (mu.pairing q t) r s) a b x y) = _
  rw [map_smul]
  have h := CechProducts.orderedPairing_internal_leibniz U
    (CechProducts.resolvedSectionPairing (mu.pairing q t)) a r b s x y
  erw [h, smul_add, smul_smul]
  change _ = (-1 : R) ^ b •
    CechProducts.internalTransport U (Godement.resolution (P.X (q + t))) (a + b)
      (by omega : r + 1 + s = r + s + 1)
      (((-1 : R) ^ ((r + 1 + q) * b + q * s)) •
        CechProducts.orderedPairing U (CechProducts.resolvedPairing (mu.pairing q t) (r + 1) s)
          a b (OrderedSections.map U _ a x) y) +
    (-1 : R) ^ (r + q) •
      CechProducts.internalTransport U (Godement.resolution (P.X (q + t))) (a + b)
        (by omega : r + (s + 1) = r + s + 1)
        (((-1 : R) ^ ((r + q) * b + q * (s + 1))) •
          CechProducts.orderedPairing U (CechProducts.resolvedPairing (mu.pairing q t) r (s + 1))
            a b x (OrderedSections.map U _ b y))
  rw [map_smul, map_smul, smul_smul, smul_smul, he, hf]
  rfl

theorem triplePairing_internal_leibniz (U : FinOpenCover T I) (mu : SectionPairing K L P)
    (a r q b s t : Nat) (x : tripleTerm U K a r q) (y : tripleTerm U L b s t) :
    OrderedSections.map U ((CechProducts.iteratedComplex P (r + s)).d (q + t) (q + t + 1))
      (a + b) (cechGodementBidegreePairing U mu a r q b s t x y) =
      (-1 : R) ^ (b + s) •
        eqToHom (congrArg (fun n => ModuleCat.of R (tripleTerm U P (a + b) (r + s) n))
          (by omega : q + 1 + t = q + t + 1))
          (cechGodementBidegreePairing U mu a r (q + 1) b s t
            (OrderedSections.map U ((CechProducts.iteratedComplex K r).d q (q + 1)) a x) y) +
      (-1 : R) ^ q •
        eqToHom (congrArg (fun n => ModuleCat.of R (tripleTerm U P (a + b) (r + s) n))
          (by omega : q + (t + 1) = q + t + 1))
          (cechGodementBidegreePairing U mu a r q b s (t + 1) x
            (OrderedSections.map U ((CechProducts.iteratedComplex L s).d t (t + 1)) b y)) := by
  have he : (-1 : R) ^ (b + s) * (-1 : R) ^ ((r + (q + 1)) * b + (q + 1) * s) =
      (-1 : R) ^ ((r + q) * b + q * s) := by
    rw [← pow_add]
    apply sign_eq_mod
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  change OrderedSections.map U _ (a + b)
    (((-1 : R) ^ ((r + q) * b + q * s)) •
      CechProducts.orderedPairing U (CechProducts.resolvedPairing (mu.pairing q t) r s) a b x y) = _
  rw [map_smul]
  have h := CechProducts.orderedPairing_internal_leibniz U
    (CechProducts.fixedResolutionPairing mu r s) a q b t x y
  erw [h, smul_add]
  change _ = (-1 : R) ^ (b + s) •
    CechProducts.internalTransport U (CechProducts.iteratedComplex P (r + s)) (a + b)
      (by omega : q + 1 + t = q + t + 1)
      (((-1 : R) ^ ((r + (q + 1)) * b + (q + 1) * s)) •
        CechProducts.orderedPairing U (CechProducts.resolvedPairing (mu.pairing (q + 1) t) r s)
          a b (OrderedSections.map U _ a x) y) +
    (-1 : R) ^ q •
      CechProducts.internalTransport U (CechProducts.iteratedComplex P (r + s)) (a + b)
        (by omega : q + (t + 1) = q + t + 1)
        (((-1 : R) ^ ((r + q) * b + q * s)) •
          CechProducts.orderedPairing U (CechProducts.resolvedPairing (mu.pairing q (t + 1)) r s)
            a b x (OrderedSections.map U _ b y))
  rw [map_smul, map_smul]
  simp only [smul_smul, he]
  rw [mul_comm ((-1 : R) ^ ((r + q) * b + q * s)) ((-1 : R) ^ q)]
  rfl

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology.CechProducts

variable {R : Type} [CommRing R]
variable {K L P K' L' P' : CochainComplex (ModuleCat.{0} R) Nat}

lemma gradedCup_naturality (mu : GradedPairing K L P) (nu : GradedPairing K' L' P')
    (f : K ⟶ K') (g : L ⟶ L') (h : P ⟶ P')
    (hc : ∀ (a b : Nat) (x : K.X a) (y : L.X b),
      h.f (a + b) (mu.app a b x y) = nu.app a b (f.f a x) (g.f b y))
    (a b : Nat) (x : K.homology a) (y : L.homology b) :
    HomologicalComplex.homologyMap h (a + b) (gradedCup mu a b x y) =
      gradedCup nu a b (HomologicalComplex.homologyMap f a x)
        (HomologicalComplex.homologyMap g b y) := by
  obtain ⟨x, rfl⟩ := cochainClass_surjective K a x
  obtain ⟨y, rfl⟩ := cochainClass_surjective L b y
  rw [gradedCup_cochainClass, cochainClass_naturality,
    cochainClass_naturality, cochainClass_naturality, gradedCup_cochainClass]
  apply congrArg (cochainClass P' (a + b))
  apply Subtype.ext
  exact hc a b x.val y.val

end Projective.GeometricCohomology.CechProducts

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {K L P : RSheafComplex R T}

def godementGradedPairing (mu : SectionPairing K L P) :
    CechProducts.GradedPairing (RGamma K) (RGamma L) (RGamma P) where
  app := godementPairing mu
  leibniz := godementPairing_leibniz mu

lemma gradedCup_godement (mu : SectionPairing K L P) (a b : Nat)
    (x : HyperH K a) (y : HyperH L b) :
    CechProducts.gradedCup (godementGradedPairing mu) a b x y = hyperHCup mu a b x y := by
  obtain ⟨x, rfl⟩ := cochainClass_surjective K a x
  obtain ⟨y, rfl⟩ := cochainClass_surjective L b y
  rw [CechProducts.gradedCup_cochainClass, hyperHCup_cochainClass]
  rfl

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]

private lemma triple_linear_ext (U : FinOpenCover T I) (K : RSheafComplex R T)
    (n : Nat) {A : ModuleCat.{0} R} (f g : (cechGodement U K).X n →ₗ[R] A)
    (h : ∀ a r q (harq : a + (r + q) = n) (x : tripleTerm U K a r q),
      f (tripleInject U K a r q n harq x) = g (tripleInject U K a r q n harq x)) : f = g := by
  apply CechProducts.total_linear_ext (tripleBicomplex U K) n (A := A) f g
  intro a m ham x
  let f' := f.comp ((tripleBicomplex U K).ιTotal (ComplexShape.up Nat) a m n ham).hom
  let g' := g.comp ((tripleBicomplex U K).ιTotal (ComplexShape.up Nat) a m n ham).hom
  have he : f' = g' := by
    apply CechProducts.total_linear_ext (resolvedColumn U K a) m (A := A) f' g'
    intro r q hrq z
    change f (((resolvedColumn U K a).ιTotal (ComplexShape.up Nat) r q m hrq ≫
      (tripleBicomplex U K).ιTotal (ComplexShape.up Nat) a m n ham) z) =
      g (((resolvedColumn U K a).ιTotal (ComplexShape.up Nat) r q m hrq ≫
        (tripleBicomplex U K).ιTotal (ComplexShape.up Nat) a m n ham) z)
    rw [tripleInject_via]
    exact h a r q (by omega) z
  exact LinearMap.congr_fun he x

private lemma triple_ι_cast_cech (U : FinOpenCover T I) (K : RSheafComplex R T)
    (a a' r q n : Nat) (e : a = a') (h : a' + (r + q) = n) (x : tripleTerm U K a r q) :
    tripleInject U K a' r q n h
      (eqToHom (congrArg (fun a => ModuleCat.of R (tripleTerm U K a r q)) e) x) =
      tripleInject U K a r q n (by omega) x := by subst a'; rfl

private lemma triple_ι_cast_godement (U : FinOpenCover T I) (K : RSheafComplex R T)
    (a r r' q n : Nat) (e : r = r') (h : a + (r' + q) = n) (x : tripleTerm U K a r q) :
    tripleInject U K a r' q n h
      (eqToHom (congrArg (fun r => ModuleCat.of R (tripleTerm U K a r q)) e) x) =
      tripleInject U K a r q n (by omega) x := by subst r'; rfl

private lemma triple_ι_cast_internal (U : FinOpenCover T I) (K : RSheafComplex R T)
    (a r q q' n : Nat) (e : q = q') (h : a + (r + q') = n) (x : tripleTerm U K a r q) :
    tripleInject U K a r q' n h
      (eqToHom (congrArg (fun q => ModuleCat.of R (tripleTerm U K a r q)) e) x) =
      tripleInject U K a r q n (by omega) x := by subst q'; rfl

private lemma triple_ι_cast_total (U : FinOpenCover T I) (K : RSheafComplex R T)
    (a r q n m : Nat) (e : n = m) (h : a + (r + q) = n) (x : tripleTerm U K a r q) :
    eqToHom (congrArg (cechGodement U K).X e) (tripleInject U K a r q n h x) =
      tripleInject U K a r q m (h.trans e) x := by subst m; rfl

lemma tripleTotal_d_ι (U : FinOpenCover T I) (K : RSheafComplex R T)
    (a r q n : Nat) (h : a + (r + q) = n) (x : tripleTerm U K a r q) :
    (cechGodement U K).d n (n + 1) (tripleInject U K a r q n h x) =
      tripleInject U K (a + 1) r q (n + 1) (by omega)
        (OrderedSections.delta U ((Godement.resolution (K.X q)).X r) a x) +
      (-1 : R) ^ a • tripleInject U K a (r + 1) q (n + 1) (by omega)
        (OrderedSections.map U ((Godement.resolution (K.X q)).d r (r + 1)) a x) +
      (-1 : R) ^ (a + r) • tripleInject U K a r (q + 1) (n + 1) (by omega)
        (OrderedSections.map U ((CechProducts.iteratedComplex K r).d q (q + 1)) a x) := by
  have he := congrArg (fun f => f.hom x) (tripleInject_d U K a r q n h)
  simp only [tripleCechPart, tripleGodementPart, tripleKPart, ModuleCat.hom_add,
    ModuleCat.hom_zsmul, ModuleCat.hom_comp, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.comp_apply] at he
  have hz (k : Nat) (z : (cechGodement U K).X (n + 1)) :
      (-1 : Int) ^ k • z = (-1 : R) ^ k • z := by
    simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using
      (Int.cast_smul_eq_zsmul R ((-1 : Int) ^ k) z).symm
  rw [hz, hz] at he
  exact he

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K L P : RSheafComplex R T}

private lemma triplePairing_d_left_summands (U : FinOpenCover T I)
    (mu : SectionPairing K L P) (n m a r q b s t : Nat)
    (hx : a + (r + q) = n) (hy : b + (s + t) = m)
    (x : tripleTerm U K a r q) (y : tripleTerm U L b s t) :
    cechGodementPairing U mu (n + 1) m
      ((cechGodement U K).d n (n + 1) (tripleInject U K a r q n hx x))
      (tripleInject U L b s t m hy y) =
    tripleInject U P (a + 1 + b) (r + s) (q + t) (n + 1 + m) (by omega)
      (cechGodementBidegreePairing U mu (a + 1) r q b s t
        (OrderedSections.delta U ((Godement.resolution (K.X q)).X r) a x) y) +
    (-1 : R) ^ a • tripleInject U P (a + b) (r + 1 + s) (q + t) (n + 1 + m) (by omega)
      (cechGodementBidegreePairing U mu a (r + 1) q b s t
        (OrderedSections.map U ((Godement.resolution (K.X q)).d r (r + 1)) a x) y) +
    (-1 : R) ^ (a + r) •
      tripleInject U P (a + b) (r + s) (q + 1 + t) (n + 1 + m) (by omega)
        (cechGodementBidegreePairing U mu a r (q + 1) b s t
          (OrderedSections.map U ((CechProducts.iteratedComplex K r).d q (q + 1)) a x) y) := by
  rw [tripleTotal_d_ι]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [cechGodementPairing_inject, cechGodementPairing_inject, cechGodementPairing_inject]

private lemma triplePairing_d_right_summands (U : FinOpenCover T I)
    (mu : SectionPairing K L P) (n m a r q b s t : Nat)
    (hx : a + (r + q) = n) (hy : b + (s + t) = m)
    (x : tripleTerm U K a r q) (y : tripleTerm U L b s t) :
    cechGodementPairing U mu n (m + 1) (tripleInject U K a r q n hx x)
      ((cechGodement U L).d m (m + 1) (tripleInject U L b s t m hy y)) =
    tripleInject U P (a + (b + 1)) (r + s) (q + t) (n + (m + 1)) (by omega)
      (cechGodementBidegreePairing U mu a r q (b + 1) s t x
        (OrderedSections.delta U ((Godement.resolution (L.X t)).X s) b y)) +
    (-1 : R) ^ b • tripleInject U P (a + b) (r + (s + 1)) (q + t) (n + (m + 1)) (by omega)
      (cechGodementBidegreePairing U mu a r q b (s + 1) t x
        (OrderedSections.map U ((Godement.resolution (L.X t)).d s (s + 1)) b y)) +
    (-1 : R) ^ (b + s) •
      tripleInject U P (a + b) (r + s) (q + (t + 1)) (n + (m + 1)) (by omega)
        (cechGodementBidegreePairing U mu a r q b s (t + 1) x
          (OrderedSections.map U ((CechProducts.iteratedComplex L s).d t (t + 1)) b y)) := by
  rw [tripleTotal_d_ι]
  simp only [map_add, map_smul]
  rw [cechGodementPairing_inject, cechGodementPairing_inject, cechGodementPairing_inject]

private lemma triplePairing_d_summands (U : FinOpenCover T I)
    (mu : SectionPairing K L P) (n m a r q b s t : Nat)
    (hx : a + (r + q) = n) (hy : b + (s + t) = m)
    (x : tripleTerm U K a r q) (y : tripleTerm U L b s t) :
    (cechGodement U P).d (n + m) (n + m + 1)
      (cechGodementPairing U mu n m
        (tripleInject U K a r q n hx x) (tripleInject U L b s t m hy y)) =
    tripleInject U P (a + 1 + b) (r + s) (q + t) (n + m + 1) (by omega)
      (cechGodementBidegreePairing U mu (a + 1) r q b s t
        (OrderedSections.delta U ((Godement.resolution (K.X q)).X r) a x) y) +
    (-1 : R) ^ (a + r + q) •
      tripleInject U P (a + (b + 1)) (r + s) (q + t) (n + m + 1) (by omega)
        (cechGodementBidegreePairing U mu a r q (b + 1) s t x
          (OrderedSections.delta U ((Godement.resolution (L.X t)).X s) b y)) +
    (-1 : R) ^ (a + b) • (
      (-1 : R) ^ b • tripleInject U P (a + b) (r + 1 + s) (q + t) (n + m + 1) (by omega)
        (cechGodementBidegreePairing U mu a (r + 1) q b s t
          (OrderedSections.map U ((Godement.resolution (K.X q)).d r (r + 1)) a x) y) +
      (-1 : R) ^ (r + q) •
        tripleInject U P (a + b) (r + (s + 1)) (q + t) (n + m + 1) (by omega)
          (cechGodementBidegreePairing U mu a r q b (s + 1) t x
            (OrderedSections.map U ((Godement.resolution (L.X t)).d s (s + 1)) b y))) +
    (-1 : R) ^ ((a + b) + (r + s)) • (
      (-1 : R) ^ (b + s) •
        tripleInject U P (a + b) (r + s) (q + 1 + t) (n + m + 1) (by omega)
          (cechGodementBidegreePairing U mu a r (q + 1) b s t
            (OrderedSections.map U ((CechProducts.iteratedComplex K r).d q (q + 1)) a x) y) +
      (-1 : R) ^ q •
        tripleInject U P (a + b) (r + s) (q + (t + 1)) (n + m + 1) (by omega)
          (cechGodementBidegreePairing U mu a r q b s (t + 1) x
            (OrderedSections.map U ((CechProducts.iteratedComplex L s).d t (t + 1)) b y))) := by
  rw [cechGodementPairing_inject, tripleTotal_d_ι,
    triplePairing_cech_leibniz, triplePairing_godement_leibniz, triplePairing_internal_leibniz]
  simp only [map_add, map_smul]
  rw [triple_ι_cast_cech, triple_ι_cast_cech, triple_ι_cast_godement, triple_ι_cast_godement,
    triple_ι_cast_internal, triple_ι_cast_internal] <;> omega

private lemma triple_leibniz_algebra {A : Type} [AddCommGroup A] [Module R A]
    (u v w z c d : A) (a r q b s : Nat) :
    u + (-1 : R) ^ (a + r + q) • v +
      (-1 : R) ^ (a + b) • ((-1 : R) ^ b • w + (-1 : R) ^ (r + q) • z) +
      (-1 : R) ^ ((a + b) + (r + s)) • ((-1 : R) ^ (b + s) • c + (-1 : R) ^ q • d) =
    u + (-1 : R) ^ a • w + (-1 : R) ^ (a + r) • c +
      (-1 : R) ^ (a + r + q) • (v + (-1 : R) ^ b • z + (-1 : R) ^ (b + s) • d) := by
  have h1 : (-1 : R) ^ (a + b) * (-1 : R) ^ b = (-1 : R) ^ a := by
    rw [← pow_add]; apply sign_eq_mod; omega
  have h2 : (-1 : R) ^ ((a + b) + (r + s)) * (-1 : R) ^ (b + s) =
      (-1 : R) ^ (a + r) := by
    rw [← pow_add]; apply sign_eq_mod; omega
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, h1, h2]
  simp only [smul_add, smul_smul, pow_add]
  module

private lemma triplePairing_d_left_cast (U : FinOpenCover T I)
    (mu : SectionPairing K L P) (n m a r q b s t : Nat)
    (hx : a + (r + q) = n) (hy : b + (s + t) = m)
    (x : tripleTerm U K a r q) (y : tripleTerm U L b s t) :
    eqToHom (congrArg (cechGodement U P).X (by omega : n + 1 + m = n + m + 1))
      (cechGodementPairing U mu (n + 1) m
      ((cechGodement U K).d n (n + 1) (tripleInject U K a r q n hx x))
      (tripleInject U L b s t m hy y)) =
    tripleInject U P (a + 1 + b) (r + s) (q + t) (n + m + 1) (by omega)
      (cechGodementBidegreePairing U mu (a + 1) r q b s t
        (OrderedSections.delta U ((Godement.resolution (K.X q)).X r) a x) y) +
    (-1 : R) ^ a • tripleInject U P (a + b) (r + 1 + s) (q + t) (n + m + 1) (by omega)
      (cechGodementBidegreePairing U mu a (r + 1) q b s t
        (OrderedSections.map U ((Godement.resolution (K.X q)).d r (r + 1)) a x) y) +
    (-1 : R) ^ (a + r) •
      tripleInject U P (a + b) (r + s) (q + 1 + t) (n + m + 1) (by omega)
        (cechGodementBidegreePairing U mu a r (q + 1) b s t
          (OrderedSections.map U ((CechProducts.iteratedComplex K r).d q (q + 1)) a x) y) := by
  rw [triplePairing_d_left_summands]
  simp only [map_add, map_smul]
  erw [triple_ι_cast_total U P (a + 1 + b) (r + s) (q + t) (n + 1 + m) (n + m + 1)
    (by omega : n + 1 + m = n + m + 1),
    triple_ι_cast_total U P (a + b) (r + 1 + s) (q + t) (n + 1 + m) (n + m + 1)
      (by omega : n + 1 + m = n + m + 1),
    triple_ι_cast_total U P (a + b) (r + s) (q + 1 + t) (n + 1 + m) (n + m + 1)
    (by omega : n + 1 + m = n + m + 1)]

private lemma triplePairing_d_right_cast (U : FinOpenCover T I)
    (mu : SectionPairing K L P) (n m a r q b s t : Nat)
    (hx : a + (r + q) = n) (hy : b + (s + t) = m)
    (x : tripleTerm U K a r q) (y : tripleTerm U L b s t) :
    eqToHom (congrArg (cechGodement U P).X (by omega : n + (m + 1) = n + m + 1))
      (cechGodementPairing U mu n (m + 1) (tripleInject U K a r q n hx x)
      ((cechGodement U L).d m (m + 1) (tripleInject U L b s t m hy y))) =
    tripleInject U P (a + (b + 1)) (r + s) (q + t) (n + m + 1) (by omega)
      (cechGodementBidegreePairing U mu a r q (b + 1) s t x
        (OrderedSections.delta U ((Godement.resolution (L.X t)).X s) b y)) +
    (-1 : R) ^ b • tripleInject U P (a + b) (r + (s + 1)) (q + t) (n + m + 1) (by omega)
      (cechGodementBidegreePairing U mu a r q b (s + 1) t x
        (OrderedSections.map U ((Godement.resolution (L.X t)).d s (s + 1)) b y)) +
    (-1 : R) ^ (b + s) •
      tripleInject U P (a + b) (r + s) (q + (t + 1)) (n + m + 1) (by omega)
        (cechGodementBidegreePairing U mu a r q b s (t + 1) x
          (OrderedSections.map U ((CechProducts.iteratedComplex L s).d t (t + 1)) b y)) := by
  rw [triplePairing_d_right_summands]
  simp only [map_add, map_smul]
  erw [triple_ι_cast_total U P (a + (b + 1)) (r + s) (q + t) (n + (m + 1)) (n + m + 1)
    (by omega : n + (m + 1) = n + m + 1),
    triple_ι_cast_total U P (a + b) (r + (s + 1)) (q + t) (n + (m + 1)) (n + m + 1)
      (by omega : n + (m + 1) = n + m + 1),
    triple_ι_cast_total U P (a + b) (r + s) (q + (t + 1)) (n + (m + 1)) (n + m + 1)
    (by omega : n + (m + 1) = n + m + 1)]

private lemma triplePairing_leibniz_summands (U : FinOpenCover T I)
    (mu : SectionPairing K L P) (n m a r q b s t : Nat)
    (hx : a + (r + q) = n) (hy : b + (s + t) = m)
    (x : tripleTerm U K a r q) (y : tripleTerm U L b s t) :
    (cechGodement U P).d (n + m) (n + m + 1)
      (cechGodementPairing U mu n m
        (tripleInject U K a r q n hx x) (tripleInject U L b s t m hy y)) =
    eqToHom (congrArg (cechGodement U P).X (by omega : n + 1 + m = n + m + 1))
      (cechGodementPairing U mu (n + 1) m
        ((cechGodement U K).d n (n + 1) (tripleInject U K a r q n hx x))
        (tripleInject U L b s t m hy y)) +
    (-1 : R) ^ n •
      eqToHom (congrArg (cechGodement U P).X (by omega : n + (m + 1) = n + m + 1))
        (cechGodementPairing U mu n (m + 1) (tripleInject U K a r q n hx x)
          ((cechGodement U L).d m (m + 1) (tripleInject U L b s t m hy y))) := by
  rw [triplePairing_d_summands, triplePairing_d_left_cast, triplePairing_d_right_cast]
  have hn : (-1 : R) ^ n = (-1 : R) ^ (a + r + q) :=
    congrArg (fun k => (-1 : R) ^ k) (by omega : n = a + r + q)
  rw [hn]
  exact triple_leibniz_algebra (A := (cechGodement U P).X (n + m + 1)) _ _ _ _ _ _ a r q b s

theorem cechGodementPairing_leibniz (U : FinOpenCover T I) (mu : SectionPairing K L P)
    (n m : Nat) (x : (cechGodement U K).X n) (y : (cechGodement U L).X m) :
    (cechGodement U P).d (n + m) (n + m + 1) (cechGodementPairing U mu n m x y) =
      eqToHom (congrArg (cechGodement U P).X (by omega : n + 1 + m = n + m + 1))
        (cechGodementPairing U mu (n + 1) m ((cechGodement U K).d n (n + 1) x) y) +
      (-1 : R) ^ n • eqToHom
        (congrArg (cechGodement U P).X (by omega : n + (m + 1) = n + m + 1))
        (cechGodementPairing U mu n (m + 1) x ((cechGodement U L).d m (m + 1) y)) := by
  let f := (cechGodementPairing U mu n m).compr₂
    ((cechGodement U P).d (n + m) (n + m + 1)).hom
  let g :=
    (((cechGodementPairing U mu (n + 1) m).compl₁₂
      ((cechGodement U K).d n (n + 1)).hom LinearMap.id).compr₂
        (eqToHom (congrArg (cechGodement U P).X (by omega : n + 1 + m = n + m + 1))).hom) +
    (-1 : R) ^ n •
      (((cechGodementPairing U mu n (m + 1)).compl₁₂ LinearMap.id
        ((cechGodement U L).d m (m + 1)).hom).compr₂
        (eqToHom (congrArg (cechGodement U P).X (by omega : n + (m + 1) = n + m + 1))).hom)
  have he : f = g := by
    apply triple_linear_ext U K n
      (A := ModuleCat.of R ((cechGodement U L).X m →ₗ[R] (cechGodement U P).X (n + m + 1))) f g
    intro a r q hx x'
    apply triple_linear_ext U L m (A := (cechGodement U P).X (n + m + 1))
    intro b s t hy y'
    exact triplePairing_leibniz_summands U mu n m a r q b s t hx hy x' y'
  exact congrArg (fun h => h x y) he

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K L P : RSheafComplex R T}

attribute [local instance] godementRestriction_isQIso

def cechGodementGradedPairing (U : FinOpenCover T I) (mu : SectionPairing K L P) :
    CechProducts.GradedPairing (cechGodement U K) (cechGodement U L) (cechGodement U P) where
  app := cechGodementPairing U mu
  leibniz := cechGodementPairing_leibniz U mu

lemma cechComparison_restriction_apply (U : FinOpenCover T I) (K : RSheafComplex R T)
    (hK : AcyclicOn U K) (n : Nat) (x : (cech U K).homology n) :
    HomologicalComplex.homologyMap (godementRestriction U K) n
      ((cechComparison U K hK n).hom x) =
        HomologicalComplex.homologyMap (cechUnit U K) n x := by
  have he : (cechComparison U K hK n).hom ≫
      HomologicalComplex.homologyMap (godementRestriction U K) n =
        HomologicalComplex.homologyMap (cechUnit U K) n := by
    rw [cechComparison_hom, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact ConcreteCategory.congr_hom he x

theorem cechComparison_cup (U : FinOpenCover T I) (mu : SectionPairing K L P)
    (hK : AcyclicOn U K) (hL : AcyclicOn U L) (hP : AcyclicOn U P)
    (a b : Nat) (x : (cech U K).homology a) (y : (cech U L).homology b) :
    (cechComparison U P hP (a + b)).hom (cechCup U mu a b x y) =
      hyperHCup mu a b ((cechComparison U K hK a).hom x) ((cechComparison U L hL b).hom y) := by
  apply (asIso
    (HomologicalComplex.homologyMap (godementRestriction U P) (a + b))).toLinearEquiv.injective
  change HomologicalComplex.homologyMap (godementRestriction U P) (a + b)
    ((cechComparison U P hP (a + b)).hom (cechCup U mu a b x y)) =
      HomologicalComplex.homologyMap (godementRestriction U P) (a + b)
        (hyperHCup mu a b ((cechComparison U K hK a).hom x) ((cechComparison U L hL b).hom y))
  have hu := CechProducts.gradedCup_naturality (cechGradedPairing U mu)
    (cechGodementGradedPairing U mu) (cechUnit U K) (cechUnit U L) (cechUnit U P)
    (cechUnit_pairing U mu) a b x y
  have hr := CechProducts.gradedCup_naturality (godementGradedPairing mu)
    (cechGodementGradedPairing U mu) (godementRestriction U K) (godementRestriction U L)
    (godementRestriction U P) (godementRestriction_pairing U mu) a b
    ((cechComparison U K hK a).hom x) ((cechComparison U L hL b).hom y)
  rw [gradedCup_godement] at hr
  rw [cechComparison_restriction_apply U K hK a x,
    cechComparison_restriction_apply U L hL b y] at hr
  rw [cechComparison_restriction_apply U P hP (a + b)]
  exact hu.trans hr.symm

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology.CechProducts

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]

lemma orderedPairing_assoc_at {A B C D E F G : RSheaf R T} (U : FinOpenCover T I)
    (mu : SectionBilinear A B D) (nu : SectionBilinear D C F)
    (xi : SectionBilinear B C E) (zi : SectionBilinear A E G) (h : F ⟶ G)
    (hc : ∀ (V : Opens T) (x : A.obj.obj (op V)) (y : B.obj.obj (op V))
      (z : C.obj.obj (op V)), h.hom.app (op V) (nu.app V (mu.app V x y) z) =
        zi.app V x (xi.app V y z))
    (a b c n : Nat) (hn : a + b + c = n) (J : FiniteOrderedCech.Index I n)
    (x : coverTerm U A a) (y : coverTerm U B b) (z : coverTerm U C c) :
    h.hom.app (op (inter U J))
      (pairOn U nu (orderedPairing U mu a b x y) z J.val
        (subinterval J 0 (a + b) (by omega)) (subinterval J (a + b) c (by omega))
        (subinterval_subset J 0 (a + b) (by omega))
        (subinterval_subset J (a + b) c (by omega))) =
      pairOn U zi x (orderedPairing U xi b c y z) J.val
        (subinterval J 0 a (by omega)) (subinterval J a (b + c) (by omega))
        (subinterval_subset J 0 a (by omega))
        (subinterval_subset J a (b + c) (by omega)) := by
  let AB := subinterval J 0 (a + b) (by omega)
  let BC := subinterval J a (b + c) (by omega)
  let AA := subinterval J 0 a (by omega)
  let BB := subinterval J a b (by omega)
  let CC := subinterval J (a + b) c (by omega)
  have haa : front a b AB = AA := by
    exact subinterval_subinterval J 0 (a + b) 0 a (by omega) (by omega)
  have hab : back a b AB = BB := by
    simpa only [Nat.zero_add] using
      subinterval_subinterval J 0 (a + b) a b (by omega) (by omega)
  have hbb : front b c BC = BB := by
    simpa only [Nat.add_zero] using
      subinterval_subinterval J a (b + c) 0 b (by omega) (by omega)
  have hbc : back b c BC = CC :=
    subinterval_subinterval J a (b + c) b c (by omega) (by omega)
  have hl : OrderedSections.restrict U D (subinterval_subset J 0 (a + b) (by omega))
      (orderedPairing U mu a b x y AB) =
      pairOn U mu x y J.val AA BB (subinterval_subset J 0 a (by omega))
        (subinterval_subset J a b (by omega)) := by
    calc
      _ = pairOn U mu x y J.val (front a b AB) (back a b AB) _ _ :=
        pairOn_restrict U mu x y AB.val J.val _ _ _ _ _
      _ = _ := pairOn_congr U mu x y J.val _ _ _ _ _ _ _ _ haa hab
  have hr : OrderedSections.restrict U E (subinterval_subset J a (b + c) (by omega))
      (orderedPairing U xi b c y z BC) =
      pairOn U xi y z J.val BB CC (subinterval_subset J a b (by omega))
        (subinterval_subset J (a + b) c (by omega)) := by
    calc
      _ = pairOn U xi y z J.val (front b c BC) (back b c BC) _ _ :=
        pairOn_restrict U xi y z BC.val J.val _ _ _ _ _
      _ = _ := pairOn_congr U xi y z J.val _ _ _ _ _ _ _ _ hbb hbc
  change h.hom.app (op (inter U J))
    (nu.app (inter U J)
      (OrderedSections.restrict U D (subinterval_subset J 0 (a + b) (by omega))
        (orderedPairing U mu a b x y AB))
      (OrderedSections.restrict U C (subinterval_subset J (a + b) c (by omega)) (z CC))) =
    zi.app (inter U J)
      (OrderedSections.restrict U A (subinterval_subset J 0 a (by omega)) (x AA))
      (OrderedSections.restrict U E (subinterval_subset J a (b + c) (by omega))
        (orderedPairing U xi b c y z BC))
  rw [hl, hr]
  exact hc (inter U J) _ _ _

end Projective.GeometricCohomology.CechProducts

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K : RSheafComplex R T}

lemma cechUnitCochain_closed (U : FinOpenCover T I) (A : SectionDGA K) :
    (cech U K).d 0 1 (cechUnitCochain U A) = 0 := by
  let u : doubleTerm U K 0 0 := fun J => A.unit (inter U J)
  have hu : u = OrderedSections.augment U (K.X 0) (A.unit ⊤) := by
    funext J
    exact (A.unit_naturality (homOfLE le_top)).symm
  have hdelta : OrderedSections.delta U (K.X 0) 0 u = 0 := by
    rw [hu]
    exact ConcreteCategory.congr_hom (OrderedSections.augment_delta U (K.X 0)) (A.unit ⊤)
  have hd : OrderedSections.map U (K.d 0 1) 0 u = 0 := by
    funext J
    exact A.unit_closed (inter U J)
  change (cech U K).d 0 1 ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) 0 0 0 rfl u) = 0
  rw [cechTotal_d_ι, cech_horizontal_d]
  erw [hdelta, map_zero, zero_add]
  change (-1 : R) ^ 0 •
    ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) 0 1 1 rfl
      (OrderedSections.map U (K.d 0 1) 0 u)) = 0
  rw [hd, map_zero, smul_zero]

def cechHUnit (U : FinOpenCover T I) (A : SectionDGA K) : (cech U K).homology 0 :=
  cochainClass (cech U K) 0 ⟨cechUnitCochain U A, cechUnitCochain_closed U A⟩

theorem cechComparison_unit (U : FinOpenCover T I) (A : SectionDGA K) (hK : AcyclicOn U K) :
    (cechComparison U K hK 0).hom (cechHUnit U A) = hyperHUnit A := by
  letI := godementRestriction_isQIso U K
  apply (asIso (HomologicalComplex.homologyMap (godementRestriction U K) 0)).toLinearEquiv.injective
  change HomologicalComplex.homologyMap (godementRestriction U K) 0
    ((cechComparison U K hK 0).hom (cechHUnit U A)) =
      HomologicalComplex.homologyMap (godementRestriction U K) 0 (hyperHUnit A)
  rw [cechComparison_restriction_apply, cechHUnit, cochainClass_naturality,
    hyperHUnit_cochainClass, cochainClass_naturality]
  apply congrArg (cochainClass (cechGodement U K) 0)
  apply Subtype.ext
  change (cechUnit U K).f 0 (cechUnitCochain U A) =
    (godementRestriction U K).f 0 (godementUnitCochain A)
  rw [cechUnit_unit, godementRestriction_unit]

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K : RSheafComplex R T}

private lemma sectionTransport_map (K : RSheafComplex R T) {a b : Nat}
    (e : a = b) (V : Opens T) :
    (eqToHom (congrArg K.X e)).hom.app (op V) =
      ModuleCat.ofHom (sectionDegreeTransport K e V) := by subst b; rfl

theorem cechBidegreePairing_assoc (U : FinOpenCover T I) (A : SectionDGA K)
    (a q b t c u : Nat) (x : doubleTerm U K a q) (y : doubleTerm U K b t)
    (z : doubleTerm U K c u) :
    CechProducts.internalTransport U K (a + (b + c)) (Nat.add_assoc q t u)
      (eqToHom (congrArg (fun n => ModuleCat.of R (doubleTerm U K n ((q + t) + u)))
        (Nat.add_assoc a b c))
        (cechBidegreePairing U A.toSectionPairing (a + b) (q + t) c u
          (cechBidegreePairing U A.toSectionPairing a q b t x y) z)) =
      cechBidegreePairing U A.toSectionPairing a q (b + c) (t + u) x
        (cechBidegreePairing U A.toSectionPairing b t c u y z) := by
  have hsign : q * b + (q + t) * c = t * c + q * (b + c) := by ring
  simp only [cechBidegreePairing, LinearMap.smul_apply, map_smul, smul_smul]
  rw [← pow_add, ← pow_add, hsign]
  apply congrArg (fun v => (-1 : R) ^ (t * c + q * (b + c)) • v)
  funext J
  rw [CechProducts.internalTransport_apply, CechProducts.orderedPairing_cast]
  · have hc (V : Opens T) (x : (K.X q).obj.obj (op V)) (y : (K.X t).obj.obj (op V))
        (z : (K.X u).obj.obj (op V)) :
        (eqToHom (congrArg K.X (Nat.add_assoc q t u))).hom.app (op V)
          ((A.pairing (q + t) u).app V ((A.pairing q t).app V x y) z) =
          (A.pairing q (t + u)).app V x ((A.pairing t u).app V y z) := by
      rw [sectionTransport_map K (Nat.add_assoc q t u) V]
      exact A.assoc q t u V x y z
    have h := CechProducts.orderedPairing_assoc_at U (A.pairing q t) (A.pairing (q + t) u)
      (A.pairing t u) (A.pairing q (t + u))
      (eqToHom (congrArg K.X (Nat.add_assoc q t u))) hc
      a b c (a + (b + c)) (Nat.add_assoc a b c) J x y z
    rw [sectionTransport_map K (Nat.add_assoc q t u) (inter U J)] at h
    exact h
  all_goals omega

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K : RSheafComplex R T}

private lemma cech_assoc_total_cast (U : FinOpenCover T I) (K : RSheafComplex R T)
    {r s q t a b : Nat} (er : r = s) (eq : q = t) (e : a = b)
    (hrq : r + q = a) (hst : s + t = b) (x : ((cechBicomplex U K).X r).X q) :
    eqToHom (congrArg (cech U K).X e)
      ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q a hrq x) =
      (cechBicomplex U K).ιTotal (ComplexShape.up Nat) s t b hst
        (CechProducts.internalTransport U K s eq
          (eqToHom (congrArg (fun r => ModuleCat.of R (doubleTerm U K r q)) er) x)) := by
  subst s
  subst t
  subst b
  rfl

private def cechPairing_assoc_left (U : FinOpenCover T I) (A : SectionDGA K) (a b c : Nat) :
    (cech U K).X a →ₗ[R] (cech U K).X b →ₗ[R]
      (cech U K).X c →ₗ[R] (cech U K).X (a + (b + c)) :=
  LinearMap.mk₂ R (fun x y =>
    (eqToHom (congrArg (cech U K).X (Nat.add_assoc a b c))).hom.comp
      (cechPairing U A.toSectionPairing (a + b) c
        (cechPairing U A.toSectionPairing a b x y)))
    (by
      intro x x' y
      ext z
      simp only [LinearMap.comp_apply, _root_.map_add, LinearMap.add_apply])
    (by
      intro d x y
      ext z
      simp only [LinearMap.comp_apply, _root_.map_smul, LinearMap.smul_apply])
    (by
      intro x y y'
      ext z
      simp only [LinearMap.comp_apply, _root_.map_add, LinearMap.add_apply])
    (by
      intro d x y
      ext z
      simp only [LinearMap.comp_apply, _root_.map_smul, LinearMap.smul_apply])

private def cechPairing_assoc_right (U : FinOpenCover T I) (A : SectionDGA K) (a b c : Nat) :
    (cech U K).X a →ₗ[R] (cech U K).X b →ₗ[R]
      (cech U K).X c →ₗ[R] (cech U K).X (a + (b + c)) :=
  LinearMap.mk₂ R (fun x y => (cechPairing U A.toSectionPairing a (b + c) x).comp
    (cechPairing U A.toSectionPairing b c y))
    (by
      intro x x' y
      ext z
      simp only [LinearMap.comp_apply, _root_.map_add, LinearMap.add_apply])
    (by
      intro d x y
      ext z
      simp only [LinearMap.comp_apply, _root_.map_smul, LinearMap.smul_apply])
    (by
      intro x y y'
      ext z
      simp only [LinearMap.comp_apply, _root_.map_add, LinearMap.add_apply])
    (by
      intro d x y
      ext z
      simp only [LinearMap.comp_apply, _root_.map_smul, LinearMap.smul_apply])

theorem cechPairing_assoc (U : FinOpenCover T I) (A : SectionDGA K) (a b c : Nat)
    (x : (cech U K).X a) (y : (cech U K).X b) (z : (cech U K).X c) :
    eqToHom (congrArg (cech U K).X (Nat.add_assoc a b c))
      (cechPairing U A.toSectionPairing (a + b) c
        (cechPairing U A.toSectionPairing a b x y) z) =
    cechPairing U A.toSectionPairing a (b + c) x
      (cechPairing U A.toSectionPairing b c y z) := by
  have h : cechPairing_assoc_left U A a b c = cechPairing_assoc_right U A a b c := by
    apply CechProducts.total_linear_ext (cechBicomplex U K) a
      (A := ModuleCat.of R ((cech U K).X b →ₗ[R]
      (cech U K).X c →ₗ[R] (cech U K).X (a + (b + c))))
    intro r q hrq x'
    apply CechProducts.total_linear_ext (cechBicomplex U K) b
      (A := ModuleCat.of R ((cech U K).X c →ₗ[R]
      (cech U K).X (a + (b + c))))
    intro s t hst y'
    apply CechProducts.total_linear_ext (cechBicomplex U K) c
      (A := (cech U K).X (a + (b + c)))
    intro u v huv z'
    change eqToHom (congrArg (cech U K).X (Nat.add_assoc a b c))
      (cechPairing U A.toSectionPairing (a + b) c
        (cechPairing U A.toSectionPairing a b
          ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q a hrq x')
          ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) s t b hst y'))
        ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) u v c huv z')) =
      cechPairing U A.toSectionPairing a (b + c)
        ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) r q a hrq x')
        (cechPairing U A.toSectionPairing b c
          ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) s t b hst y')
          ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) u v c huv z'))
    rw [cechPairing_ιTotal U, cechPairing_ιTotal U,
      cechPairing_ιTotal U, cechPairing_ιTotal U]
    erw [cech_assoc_total_cast U K (Nat.add_assoc r s u) (Nat.add_assoc q t v)
      (Nat.add_assoc a b c) _ (by omega), cechBidegreePairing_assoc U]
  exact congrArg (fun f => f x y z) h

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K : RSheafComplex R T}

def cechHDegreeTransport (U : FinOpenCover T I) (K : RSheafComplex R T)
    {a b : Nat} (e : a = b) : (cech U K).homology a ≃ₗ[R] (cech U K).homology b := by
  subst b
  exact LinearEquiv.refl R _

@[simp] lemma cechHDegreeTransport_symm (U : FinOpenCover T I) (K : RSheafComplex R T)
    {a b : Nat} (e : a = b) (x : (cech U K).homology a) :
    cechHDegreeTransport U K e.symm (cechHDegreeTransport U K e x) = x := by subst b; rfl

lemma cechComparison_degreeTransport (U : FinOpenCover T I) (K : RSheafComplex R T)
    (hK : AcyclicOn U K) {a b : Nat} (e : a = b) (x : (cech U K).homology a) :
    (cechComparison U K hK b).hom (cechHDegreeTransport U K e x) =
      hyperHDegreeTransport K e ((cechComparison U K hK a).hom x) := by subst b; rfl

def cechCupPower (U : FinOpenCover T I) (A : SectionDGA K) (d : Nat)
    (x : (cech U K).homology d) (j : Nat) : (cech U K).homology (j * d) :=
  Nat.rec (motive := fun j => (cech U K).homology (j * d))
    (cechHDegreeTransport U K (Nat.zero_mul d).symm (cechHUnit U A))
    (fun j y => cechHDegreeTransport U K (Nat.succ_mul j d).symm
      (cechCup U A.toSectionPairing (j * d) d y x)) j

@[simp] theorem cechCupPower_zero (U : FinOpenCover T I) (A : SectionDGA K)
    (d : Nat) (x : (cech U K).homology d) :
    cechCupPower U A d x 0 = cechHDegreeTransport U K (Nat.zero_mul d).symm (cechHUnit U A) := rfl

@[simp] theorem cechCupPower_succ (U : FinOpenCover T I) (A : SectionDGA K)
    (d : Nat) (x : (cech U K).homology d) (j : Nat) :
    cechCupPower U A d x (j + 1) = cechHDegreeTransport U K (Nat.succ_mul j d).symm
      (cechCup U A.toSectionPairing (j * d) d (cechCupPower U A d x j) x) := rfl

@[simp] theorem cechCupPower_degree_zero (U : FinOpenCover T I) (A : SectionDGA K)
    (d : Nat) (x : (cech U K).homology d) :
    cechHDegreeTransport U K (Nat.zero_mul d) (cechCupPower U A d x 0) = cechHUnit U A := by
  rw [cechCupPower_zero, cechHDegreeTransport_symm]

@[simp] theorem cechCupPower_degree_succ (U : FinOpenCover T I) (A : SectionDGA K)
    (d : Nat) (x : (cech U K).homology d) (j : Nat) :
    cechHDegreeTransport U K (Nat.succ_mul j d) (cechCupPower U A d x (j + 1)) =
      cechCup U A.toSectionPairing (j * d) d (cechCupPower U A d x j) x := by
  rw [cechCupPower_succ, cechHDegreeTransport_symm]

def cechCupPowerTwo (U : FinOpenCover T I) (A : SectionDGA K)
    (x : (cech U K).homology 2) (j : Nat) : (cech U K).homology (2 * j) :=
  cechHDegreeTransport U K (Nat.mul_comm j 2) (cechCupPower U A 2 x j)

theorem cechComparison_cupPower (U : FinOpenCover T I) (A : SectionDGA K)
    (hK : AcyclicOn U K) (d : Nat) (x : (cech U K).homology d) (j : Nat) :
    (cechComparison U K hK (j * d)).hom (cechCupPower U A d x j) =
      cupPower A d ((cechComparison U K hK d).hom x) j := by
  induction j with
  | zero =>
      rw [cechCupPower_zero, cupPower_zero, cechComparison_degreeTransport, cechComparison_unit]
  | succ j ih =>
    rw [cechCupPower_succ, cupPower_succ, cechComparison_degreeTransport,
      cechComparison_cup U A.toSectionPairing hK hK hK, ih]

theorem cechComparison_cupPowerTwo (U : FinOpenCover T I) (A : SectionDGA K)
    (hK : AcyclicOn U K) (x : (cech U K).homology 2) (j : Nat) :
    (cechComparison U K hK (2 * j)).hom (cechCupPowerTwo U A x j) =
      cupPowerTwo A ((cechComparison U K hK 2).hom x) j := by
  rw [cechCupPowerTwo, cupPowerTwo, cechComparison_degreeTransport, cechComparison_cupPower]

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K : RSheafComplex R T}

lemma cechBidegreePairing_unit_left (U : FinOpenCover T I) (A : SectionDGA K)
    (a q : Nat) (x : doubleTerm U K a q) :
    CechProducts.internalTransport U K a (Nat.zero_add q)
      (eqToHom (congrArg (fun n => ModuleCat.of R (doubleTerm U K n (0 + q))) (Nat.zero_add a))
        (cechBidegreePairing U A.toSectionPairing 0 0 a q
          (fun J => A.unit (inter U J)) x)) = x := by
  simp only [cechBidegreePairing, LinearMap.smul_apply, zero_mul, pow_zero, one_smul]
  funext J
  rw [CechProducts.internalTransport_apply, CechProducts.orderedPairing_cast]
  · change sectionDegreeTransport K (Nat.zero_add q) (inter U J)
      (A.toSectionPairing.app 0 q (inter U J)
        (OrderedSections.restrict U (K.X 0) (CechProducts.subinterval_subset J 0 0 (by omega))
          (A.unit (inter U (CechProducts.subinterval J 0 0 (by omega)))))
        (OrderedSections.restrict U (K.X q) (CechProducts.subinterval_subset J 0 a (by omega))
          (x (CechProducts.subinterval J 0 a (by omega))))) = x J
    have hu := A.unit_naturality
      (homOfLE (OrderedSections.inter_le U (CechProducts.subinterval_subset J 0 0 (by omega))))
    have hx := CechProducts.restrict_value_self (M := K.X q) U _ J
      (CechProducts.subinterval_subset J 0 a (by omega)) (CechProducts.subinterval_full J) x
    change OrderedSections.restrict U (K.X 0) (CechProducts.subinterval_subset J 0 0 (by omega))
      (A.unit (inter U (CechProducts.subinterval J 0 0 (by omega)))) = A.unit (inter U J) at hu
    rw [hu, hx]
    exact A.unit_left q (inter U J) (x J)
  all_goals omega

lemma cechBidegreePairing_unit_right (U : FinOpenCover T I) (A : SectionDGA K)
    (a q : Nat) (x : doubleTerm U K a q) :
    CechProducts.internalTransport U K a (Nat.add_zero q)
      (eqToHom (congrArg (fun n => ModuleCat.of R (doubleTerm U K n (q + 0))) (Nat.add_zero a))
        (cechBidegreePairing U A.toSectionPairing a q 0 0 x
          (fun J => A.unit (inter U J)))) = x := by
  simp only [cechBidegreePairing, LinearMap.smul_apply, mul_zero, pow_zero, one_smul]
  funext J
  rw [CechProducts.internalTransport_apply, CechProducts.orderedPairing_cast]
  · change sectionDegreeTransport K (Nat.add_zero q) (inter U J)
      (A.toSectionPairing.app q 0 (inter U J)
        (OrderedSections.restrict U (K.X q) (CechProducts.subinterval_subset J 0 a (by omega))
          (x (CechProducts.subinterval J 0 a (by omega))))
        (OrderedSections.restrict U (K.X 0) (CechProducts.subinterval_subset J a 0 (by omega))
          (A.unit (inter U (CechProducts.subinterval J a 0 (by omega)))))) = x J
    have hx := CechProducts.restrict_value_self (M := K.X q) U _ J
      (CechProducts.subinterval_subset J 0 a (by omega)) (CechProducts.subinterval_full J) x
    have hu := A.unit_naturality
      (homOfLE (OrderedSections.inter_le U (CechProducts.subinterval_subset J a 0 (by omega))))
    change OrderedSections.restrict U (K.X 0) (CechProducts.subinterval_subset J a 0 (by omega))
      (A.unit (inter U (CechProducts.subinterval J a 0 (by omega)))) = A.unit (inter U J) at hu
    rw [hx, hu]
    exact A.unit_right q (inter U J) (x J)
  all_goals omega

theorem cechPairing_unit_left (U : FinOpenCover T I) (A : SectionDGA K)
    (n : Nat) (x : (cech U K).X n) :
    eqToHom (congrArg (cech U K).X (Nat.zero_add n))
      (cechPairing U A.toSectionPairing 0 n (cechUnitCochain U A) x) = x := by
  let f := (eqToHom (congrArg (cech U K).X (Nat.zero_add n))).hom.comp
    (cechPairing U A.toSectionPairing 0 n (cechUnitCochain U A))
  have he : f = LinearMap.id := by
    apply CechProducts.total_linear_ext (cechBicomplex U K) n (A := (cech U K).X n) f LinearMap.id
    intro a q haq y
    change eqToHom (congrArg (cech U K).X (Nat.zero_add n))
      (cechPairing U A.toSectionPairing 0 n (cechInject U K 0 0 0 rfl _)
        ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) a q n haq y)) = _
    erw [cechPairing_ιTotal]
    erw [cech_assoc_total_cast U K (Nat.zero_add a) (Nat.zero_add q) (Nat.zero_add n) _ haq,
      cechBidegreePairing_unit_left]
    rfl
  exact LinearMap.congr_fun he x

theorem cechPairing_unit_right (U : FinOpenCover T I) (A : SectionDGA K)
    (n : Nat) (x : (cech U K).X n) :
    eqToHom (congrArg (cech U K).X (Nat.add_zero n))
      (cechPairing U A.toSectionPairing n 0 x (cechUnitCochain U A)) = x := by
  let f := (eqToHom (congrArg (cech U K).X (Nat.add_zero n))).hom.comp
    ((cechPairing U A.toSectionPairing n 0).flip (cechUnitCochain U A))
  have he : f = LinearMap.id := by
    apply CechProducts.total_linear_ext (cechBicomplex U K) n (A := (cech U K).X n) f LinearMap.id
    intro a q haq y
    change eqToHom (congrArg (cech U K).X (Nat.add_zero n))
      (cechPairing U A.toSectionPairing n 0
        ((cechBicomplex U K).ιTotal (ComplexShape.up Nat) a q n haq y)
        (cechInject U K 0 0 0 rfl _)) = _
    erw [cechPairing_ιTotal]
    erw [cech_assoc_total_cast U K (Nat.add_zero a) (Nat.add_zero q) (Nat.add_zero n) _ haq,
      cechBidegreePairing_unit_right]
    rfl
  exact LinearMap.congr_fun he x

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology.CechProducts

variable {R : Type} [CommRing R]
variable {C : CochainComplex (ModuleCat.{0} R) Nat}

lemma cochainClass_transport {a b : Nat} (e : a = b)
    (x : LinearMap.ker (C.d a (a + 1)).hom) :
    eqToHom (congrArg (fun n => C.homology n) e) (cochainClass C a x) =
      cochainClass C b (cochainCycleDegreeTransport C e x) := by subst b; rfl

lemma gradedCup_assoc (mu : GradedPairing C C C)
    (ha : ∀ (a b c : Nat) (x : C.X a) (y : C.X b) (z : C.X c),
      eqToHom (congrArg C.X (Nat.add_assoc a b c))
        (mu.app (a + b) c (mu.app a b x y) z) = mu.app a (b + c) x (mu.app b c y z))
    (a b c : Nat) (x : C.homology a) (y : C.homology b) (z : C.homology c) :
    eqToHom (congrArg (fun n => C.homology n) (Nat.add_assoc a b c))
      (gradedCup mu (a + b) c (gradedCup mu a b x y) z) =
      gradedCup mu a (b + c) x (gradedCup mu b c y z) := by
  obtain ⟨x, rfl⟩ := cochainClass_surjective C a x
  obtain ⟨y, rfl⟩ := cochainClass_surjective C b y
  obtain ⟨z, rfl⟩ := cochainClass_surjective C c z
  rw [gradedCup_cochainClass, gradedCup_cochainClass,
    cochainClass_transport (C := C) (Nat.add_assoc a b c),
    gradedCup_cochainClass, gradedCup_cochainClass]
  apply congrArg (cochainClass C (a + (b + c)))
  apply Subtype.ext
  rw [cochainCycleDegreeTransport_val C (Nat.add_assoc a b c)]
  exact ha a b c x.val y.val z.val

lemma gradedCup_unit_left (mu : GradedPairing C C C) (u : C.X 0) (hu : C.d 0 1 u = 0)
    (hl : ∀ (a : Nat) (x : C.X a),
      eqToHom (congrArg C.X (Nat.zero_add a)) (mu.app 0 a u x) = x)
    (a : Nat) (x : C.homology a) :
    eqToHom (congrArg (fun n => C.homology n) (Nat.zero_add a))
      (gradedCup mu 0 a (cochainClass C 0 ⟨u, hu⟩) x) = x := by
  obtain ⟨x, rfl⟩ := cochainClass_surjective C a x
  rw [gradedCup_cochainClass, cochainClass_transport (C := C) (Nat.zero_add a)]
  apply congrArg (cochainClass C a)
  apply Subtype.ext
  rw [cochainCycleDegreeTransport_val C (Nat.zero_add a)]
  exact hl a x.val

lemma gradedCup_unit_right (mu : GradedPairing C C C) (u : C.X 0) (hu : C.d 0 1 u = 0)
    (hr : ∀ (a : Nat) (x : C.X a),
      eqToHom (congrArg C.X (Nat.add_zero a)) (mu.app a 0 x u) = x)
    (a : Nat) (x : C.homology a) :
    eqToHom (congrArg (fun n => C.homology n) (Nat.add_zero a))
      (gradedCup mu a 0 x (cochainClass C 0 ⟨u, hu⟩)) = x := by
  obtain ⟨x, rfl⟩ := cochainClass_surjective C a x
  rw [gradedCup_cochainClass, cochainClass_transport (C := C) (Nat.add_zero a)]
  apply congrArg (cochainClass C a)
  apply Subtype.ext
  rw [cochainCycleDegreeTransport_val C (Nat.add_zero a)]
  exact hr a x.val

end Projective.GeometricCohomology.CechProducts

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K : RSheafComplex R T}

private lemma cechHtransport_eq (U : FinOpenCover T I) (K : RSheafComplex R T)
    {a b : Nat} (e : a = b) (x : (cech U K).homology a) :
    cechHDegreeTransport U K e x = eqToHom (congrArg (fun n => (cech U K).homology n) e) x := by
      subst b; rfl

theorem cechCup_assoc (U : FinOpenCover T I) (A : SectionDGA K) (a b c : Nat)
    (x : (cech U K).homology a) (y : (cech U K).homology b) (z : (cech U K).homology c) :
    cechHDegreeTransport U K (Nat.add_assoc a b c)
      (cechCup U A.toSectionPairing (a + b) c (cechCup U A.toSectionPairing a b x y) z) =
      cechCup U A.toSectionPairing a (b + c) x (cechCup U A.toSectionPairing b c y z) := by
  rw [cechHtransport_eq]
  exact CechProducts.gradedCup_assoc (cechGradedPairing U A.toSectionPairing)
    (cechPairing_assoc U A) a b c x y z

theorem cechCup_unit_left (U : FinOpenCover T I) (A : SectionDGA K)
    (a : Nat) (x : (cech U K).homology a) :
    cechHDegreeTransport U K (Nat.zero_add a)
      (cechCup U A.toSectionPairing 0 a (cechHUnit U A) x) = x := by
  rw [cechHtransport_eq]
  exact CechProducts.gradedCup_unit_left (cechGradedPairing U A.toSectionPairing)
    (cechUnitCochain U A) (cechUnitCochain_closed U A) (cechPairing_unit_left U A) a x

theorem cechCup_unit_right (U : FinOpenCover T I) (A : SectionDGA K)
    (a : Nat) (x : (cech U K).homology a) :
    cechHDegreeTransport U K (Nat.add_zero a)
      (cechCup U A.toSectionPairing a 0 x (cechHUnit U A)) = x := by
  rw [cechHtransport_eq]
  exact CechProducts.gradedCup_unit_right (cechGradedPairing U A.toSectionPairing)
    (cechUnitCochain U A) (cechUnitCochain_closed U A) (cechPairing_unit_right U A) a x

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology.CechProducts.Resolved
open scoped Simplicial
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {A B C D E F G M N P : RSheaf R T}

private lemma subinterval_comp {m n : Nat} (j l k : Nat)
    (h : j + l ≤ n) (h' : k + n ≤ m) :
    SimplexCategory.subinterval j l h ≫ SimplexCategory.subinterval k n h' =
      SimplexCategory.subinterval (j + k) l (by omega : j + k + l ≤ m) := by
  apply SimplexCategory.Hom.ext
  ext i
  simp [SimplexCategory.subinterval]
  omega

lemma map_awAt (V : Opens T) (mu : SectionBilinear A B D) (r s n : Nat)
    (f : ⦋r + s⦌ ⟶ ⦋n⦌)
    (x : ((godement A).obj ⦋r⦌).obj.obj (op V))
    (y : ((godement B).obj ⦋s⦌).obj.obj (op V)) :
    ((godement D).map f).hom.app (op V) (awAt V mu r s x y) =
    (mu.iterate (n + 1)).app V
      (((godement A).map (SimplexCategory.subinterval 0 r (by omega) ≫ f)).hom.app (op V) x)
      (((godement B).map (SimplexCategory.subinterval r s (le_refl (r + s)) ≫ f)).hom.app
        (op V) y) := by
  rw [Functor.map_comp, Functor.map_comp]
  exact mu.godement_map_pairing f V _ _

lemma awAt_assoc_into (V : Opens T) (mu : SectionBilinear A B D) (nu : SectionBilinear D C F)
    (xi : SectionBilinear B C E) (zi : SectionBilinear A E G) (h : F ⟶ G)
    (hc : ∀ (V : Opens T) (a : A.obj.obj (op V)) (b : B.obj.obj (op V))
      (c : C.obj.obj (op V)), h.hom.app (op V) (nu.app V (mu.app V a b) c) =
        zi.app V a (xi.app V b c)) (r s t n : Nat)
    (hn : (r + s) + t ≤ n)
    (x : ((godement A).obj ⦋r⦌).obj.obj (op V))
    (y : ((godement B).obj ⦋s⦌).obj.obj (op V))
    (z : ((godement C).obj ⦋t⦌).obj.obj (op V)) :
    (((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T)) (n + 1)).map
      h).hom.app (op V)
      (((godement F).map (SimplexCategory.subinterval 0 ((r + s) + t) (by omega))).hom.app
        (op V) (awAt V nu (r + s) t (awAt V mu r s x y) z)) =
    ((godement G).map (SimplexCategory.subinterval 0 (r + (s + t)) (by omega))).hom.app
      (op V) (awAt V zi r (s + t) x (awAt V xi s t y z)) := by
  rw [map_awAt V nu, map_awAt V zi]
  simp only [subinterval_comp, Nat.add_zero]
  rw [map_awAt V mu, map_awAt V xi]
  simp only [subinterval_comp, Nat.add_zero, Nat.zero_add]
  simp only [Nat.add_comm s r]
  exact mu.iterate_assoc nu xi zi h hc (n + 1) V _ _ _
private lemma subinterval_full (n : Nat) :
    SimplexCategory.subinterval 0 n (by omega : 0 + n ≤ n) = 𝟙 ⦋n⦌ := by
  apply SimplexCategory.Hom.ext
  ext i
  simp [SimplexCategory.subinterval]

private lemma godement_full_range (M : RSheaf R T) (r n : Nat) (e : r = n) (V : Opens T)
    (x : ((godement M).obj ⦋r⦌).obj.obj (op V)) :
    ((godement M).map (SimplexCategory.subinterval 0 r (by omega : 0 + r ≤ n))).hom.app
      (op V) x = sectionDegreeTransport (Godement.resolution M) e V x := by
  subst n
  rw [subinterval_full, CategoryTheory.Functor.map_id]
  rfl

theorem awAt_unit_left (V : Opens T) (mu : SectionBilinear M N P)
    (u : ∀ V : Opens T, M.obj.obj (op V))
    (hu : ∀ {V W : Opens T} (i : V ⟶ W), M.obj.map i.op (u W) = u V)
    (h : P ⟶ N)
    (hc : ∀ (V : Opens T) (b : N.obj.obj (op V)), h.hom.app (op V) (mu.app V (u V) b) = b)
    (r : Nat) (x : ((godement N).obj ⦋r⦌).obj.obj (op V)) :
    sectionDegreeTransport (Godement.resolution N) (Nat.zero_add r) V
      ((((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T)) (0 + r + 1)).map
        h).hom.app (op V)
        (awAt V mu 0 r (SectionBilinear.unitSection u 1 V) x)) = x := by
  have hraw :
    (((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T)) (0 + r + 1)).map
    h).hom.app (op V)
      (awAt V mu 0 r (SectionBilinear.unitSection u 1 V) x) =
      ((godement N).map (SimplexCategory.subinterval 0 r (le_refl (0 + r)))).hom.app
        (op V) x := by
    change (((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T))
      (0 + r + 1)).map h).hom.app (op V)
      ((mu.iterate (0 + r + 1)).app V
        (((godement M).map (SimplexCategory.subinterval 0 0 (by omega))).hom.app (op V)
          (SectionBilinear.unitSection u 1 V))
        (((godement N).map (SimplexCategory.subinterval 0 r (le_refl (0 + r)))).hom.app
          (op V) x)) = _
    rw [SectionBilinear.unitSection_map]
    exact mu.iterate_unit_left u hu h hc (0 + r + 1) V _
  rw [hraw, godement_full_range N r (0 + r) (Nat.zero_add r).symm V x]
  exact sectionDegreeTransport_symm (Godement.resolution N) (Nat.zero_add r).symm V x

theorem awAt_unit_right (V : Opens T) (mu : SectionBilinear M N P)
    (u : ∀ V : Opens T, N.obj.obj (op V))
    (hu : ∀ {V W : Opens T} (i : V ⟶ W), N.obj.map i.op (u W) = u V)
    (h : P ⟶ M)
    (hc : ∀ (V : Opens T) (a : M.obj.obj (op V)), h.hom.app (op V) (mu.app V a (u V)) = a)
    (r : Nat) (x : ((godement M).obj ⦋r⦌).obj.obj (op V)) :
    sectionDegreeTransport (Godement.resolution M) (Nat.add_zero r) V
      ((((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T)) (r + 0 + 1)).map
        h).hom.app (op V)
        (awAt V mu r 0 x (SectionBilinear.unitSection u 1 V))) = x := by
  have hraw :
    (((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T)) (r + 0 + 1)).map
    h).hom.app (op V)
      (awAt V mu r 0 x (SectionBilinear.unitSection u 1 V)) =
      ((godement M).map (SimplexCategory.subinterval 0 r (by omega : 0 + r ≤ r + 0))).hom.app
        (op V) x := by
    change (((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T))
      (r + 0 + 1)).map h).hom.app (op V)
      ((mu.iterate (r + 0 + 1)).app V
        (((godement M).map (SimplexCategory.subinterval 0 r (by omega))).hom.app (op V) x)
        (((godement N).map (SimplexCategory.subinterval r 0 (le_refl (r + 0)))).hom.app
          (op V) (SectionBilinear.unitSection u 1 V))) = _
    rw [SectionBilinear.unitSection_map]
    exact mu.iterate_unit_right u hu h hc (r + 0 + 1) V _
  rw [hraw, godement_full_range M r (r + 0) (Nat.add_zero r).symm V x]
  exact sectionDegreeTransport_symm (Godement.resolution M) (Nat.add_zero r).symm V x
end Projective.GeometricCohomology.CechProducts.Resolved

namespace Projective.GeometricCohomology.CechProducts.Resolved
variable {R : Type} [CommRing R] {T : TopCat.{0}} {K : RSheafComplex R T}

private lemma iterate_transport (K : RSheafComplex R T) (n : Nat) {a b : Nat}
    (e : a = b) (V : Opens T) :
    ((((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T)) n).map
      (eqToHom (congrArg K.X e))).hom.app (op V)) =
    ModuleCat.ofHom (sectionDegreeTransport
      ((((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T))
        n).mapHomologicalComplex
         (ComplexShape.up Nat)).obj K) e V) := by
  subst b
  change ((((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T)) n).map
    (𝟙 (K.X a))).hom.app (op V)) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem dga_awAt_assoc (V : Opens T) (A : SectionDGA K) (r q s t v u : Nat)
    (x : ((Godement.resolution (K.X q)).X r).obj.obj (op V))
    (y : ((Godement.resolution (K.X t)).X s).obj.obj (op V))
    (z : ((Godement.resolution (K.X u)).X v).obj.obj (op V)) :
    sectionDegreeTransport (Godement.resolution (K.X (q + (t + u)))) (Nat.add_assoc r s v) V
      (sectionDegreeTransport
        ((((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T))
          ((r + s) + v + 1)).mapHomologicalComplex (ComplexShape.up Nat)).obj K)
        (Nat.add_assoc q t u) V
        (awAt V (A.pairing (q + t) u) (r + s) v
          (awAt V (A.pairing q t) r s x y) z)) =
      awAt V (A.pairing q (t + u)) r (s + v) x
        (awAt V (A.pairing t u) s v y z) := by
  have hc (V : Opens T) (a : (K.X q).obj.obj (op V)) (b : (K.X t).obj.obj (op V))
      (c : (K.X u).obj.obj (op V)) :
      (eqToHom (congrArg K.X (Nat.add_assoc q t u))).hom.app (op V)
        ((A.pairing (q + t) u).app V ((A.pairing q t).app V a b) c) =
      (A.pairing q (t + u)).app V a ((A.pairing t u).app V b c) := by
    have ht : (eqToHom (congrArg K.X (Nat.add_assoc q t u))).hom.app (op V) =
        ModuleCat.ofHom (sectionDegreeTransport K (Nat.add_assoc q t u) V) :=
      iterate_transport K 0 (Nat.add_assoc q t u) V
    rw [ht]
    exact A.assoc q t u V a b c
  have h := awAt_assoc_into V (A.pairing q t) (A.pairing (q + t) u)
    (A.pairing t u) (A.pairing q (t + u))
    (eqToHom (congrArg K.X (Nat.add_assoc q t u))) hc r s v ((r + s) + v)
    le_rfl x y z
  rw [godement_full_range _ ((r + s) + v) ((r + s) + v) rfl,
    godement_full_range _ (r + (s + v)) ((r + s) + v) (Nat.add_assoc r s v).symm] at h
  erw [iterate_transport K ((r + s) + v + 1) (Nat.add_assoc q t u) V] at h
  have hh := congrArg (sectionDegreeTransport (Godement.resolution (K.X (q + (t + u))))
    (Nat.add_assoc r s v) V) h
  rw [sectionDegreeTransport_symm] at hh
  exact hh

end Projective.GeometricCohomology.CechProducts.Resolved

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K : RSheafComplex R T}

private def tripleAssocHom (K : RSheafComplex R T) (r s v q t u : Nat) :
    (Godement.resolution (K.X ((q + t) + u))).X ((r + s) + v) ⟶
      (Godement.resolution (K.X (q + (t + u)))).X (r + (s + v)) :=
  ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T)) ((r + s) + v + 1)).map
  (eqToHom (congrArg K.X (Nat.add_assoc q t u))) ≫
    eqToHom (congrArg (fun n => (Godement.resolution (K.X (q + (t + u)))).X n)
      (Nat.add_assoc r s v))

private lemma tripleAssocHom_apply (K : RSheafComplex R T) (r s v q t u : Nat)
    (V : Opens T) (x : ((Godement.resolution (K.X ((q + t) + u))).X ((r + s) + v)).obj.obj (op V)) :
    (tripleAssocHom K r s v q t u).hom.app (op V) x =
      sectionDegreeTransport (Godement.resolution (K.X (q + (t + u)))) (Nat.add_assoc r s v) V
        (sectionDegreeTransport (CechProducts.iteratedComplex K ((r + s) + v))
          (Nat.add_assoc q t u) V x) := by
  change (eqToHom (congrArg (fun n => (Godement.resolution (K.X (q + (t + u)))).X n)
    (Nat.add_assoc r s v))).hom.app (op V)
      ((((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T))
        ((r + s) + v + 1)).map (eqToHom (congrArg K.X (Nat.add_assoc q t u)))).hom.app
        (op V) x) = _
  rw [sectionTransport_map (Godement.resolution (K.X (q + (t + u)))) (Nat.add_assoc r s v) V,
    CechProducts.Resolved.iterate_transport K ((r + s) + v + 1) (Nat.add_assoc q t u) V]
  rfl

private lemma triplePairing_assoc_sections (A : SectionDGA K) (r q s t v u : Nat)
    (V : Opens T) (x : ((Godement.resolution (K.X q)).X r).obj.obj (op V))
    (y : ((Godement.resolution (K.X t)).X s).obj.obj (op V))
    (z : ((Godement.resolution (K.X u)).X v).obj.obj (op V)) :
    (tripleAssocHom K r s v q t u).hom.app (op V)
      ((CechProducts.resolvedPairing (A.pairing (q + t) u) (r + s) v).app V
        ((CechProducts.resolvedPairing (A.pairing q t) r s).app V x y) z) =
      (CechProducts.resolvedPairing (A.pairing q (t + u)) r (s + v)).app V x
        ((CechProducts.resolvedPairing (A.pairing t u) s v).app V y z) := by
  rw [tripleAssocHom_apply]
  exact CechProducts.Resolved.dga_awAt_assoc V A r q s t v u x y z

theorem cechGodementBidegreePairing_assoc (U : FinOpenCover T I) (A : SectionDGA K)
    (a r q b s t c v u : Nat) (x : tripleTerm U K a r q) (y : tripleTerm U K b s t)
    (z : tripleTerm U K c v u) :
    CechProducts.internalTransport U (Godement.resolution (K.X (q + (t + u))))
      (a + (b + c)) (Nat.add_assoc r s v)
      (CechProducts.internalTransport U (CechProducts.iteratedComplex K ((r + s) + v))
        (a + (b + c)) (Nat.add_assoc q t u)
        (eqToHom (congrArg (fun n => ModuleCat.of R (tripleTerm U K n ((r + s) + v) ((q + t) + u)))
          (Nat.add_assoc a b c))
          (cechGodementBidegreePairing U A.toSectionPairing (a + b) (r + s) (q + t) c v u
            (cechGodementBidegreePairing U A.toSectionPairing a r q b s t x y) z))) =
      cechGodementBidegreePairing U A.toSectionPairing a r q (b + c) (s + v) (t + u) x
        (cechGodementBidegreePairing U A.toSectionPairing b s t c v u y z) := by
  have hsign : ((r + q) * b + q * s) + ((r + s + (q + t)) * c + (q + t) * v) =
      ((s + t) * c + t * v) + ((r + q) * (b + c) + q * (s + v)) := by ring
  simp only [cechGodementBidegreePairing, LinearMap.smul_apply, map_smul, smul_smul]
  rw [← pow_add, ← pow_add, hsign]
  apply congrArg (fun w => (-1 : R) ^
    (((s + t) * c + t * v) + ((r + q) * (b + c) + q * (s + v))) • w)
  funext J
  rw [CechProducts.internalTransport_apply, CechProducts.internalTransport_apply,
    CechProducts.orderedPairing_cast]
  · have h := CechProducts.orderedPairing_assoc_at U
      (CechProducts.resolvedPairing (A.pairing q t) r s)
      (CechProducts.resolvedPairing (A.pairing (q + t) u) (r + s) v)
      (CechProducts.resolvedPairing (A.pairing t u) s v)
      (CechProducts.resolvedPairing (A.pairing q (t + u)) r (s + v))
      (tripleAssocHom K r s v q t u)
      (fun V x y z => triplePairing_assoc_sections A r q s t v u V x y z)
      a b c (a + (b + c)) (Nat.add_assoc a b c) J x y z
    rw [tripleAssocHom_apply] at h
    exact h
  all_goals omega

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K : RSheafComplex R T}

private lemma triple_assoc_total_cast (U : FinOpenCover T I) (K : RSheafComplex R T)
    {a a' r r' q q' n m : Nat} (ea : a = a') (er : r = r') (eq : q = q') (en : n = m)
    (h : a + (r + q) = n) (h' : a' + (r' + q') = m) (x : tripleTerm U K a r q) :
    eqToHom (congrArg (cechGodement U K).X en) (tripleInject U K a r q n h x) =
      tripleInject U K a' r' q' m h'
        (CechProducts.internalTransport U (Godement.resolution (K.X q')) a' er
          (CechProducts.internalTransport U (CechProducts.iteratedComplex K r) a' eq
            (eqToHom (congrArg (fun a => ModuleCat.of R (tripleTerm U K a r q)) ea) x))) := by
  subst a'; subst r'; subst q'; subst m; rfl

private lemma triplePairing_assoc_summands (U : FinOpenCover T I) (A : SectionDGA K)
    (n m l a r q b s t c v u : Nat)
    (hx : a + (r + q) = n) (hy : b + (s + t) = m) (hz : c + (v + u) = l)
    (x : tripleTerm U K a r q) (y : tripleTerm U K b s t) (z : tripleTerm U K c v u) :
    eqToHom (congrArg (cechGodement U K).X (Nat.add_assoc n m l))
      (cechGodementPairing U A.toSectionPairing (n + m) l
        (cechGodementPairing U A.toSectionPairing n m
          (tripleInject U K a r q n hx x) (tripleInject U K b s t m hy y))
        (tripleInject U K c v u l hz z)) =
      cechGodementPairing U A.toSectionPairing n (m + l) (tripleInject U K a r q n hx x)
        (cechGodementPairing U A.toSectionPairing m l
          (tripleInject U K b s t m hy y) (tripleInject U K c v u l hz z)) := by
  rw [cechGodementPairing_inject, cechGodementPairing_inject,
    cechGodementPairing_inject, cechGodementPairing_inject]
  erw [triple_assoc_total_cast U K (Nat.add_assoc a b c) (Nat.add_assoc r s v)
    (Nat.add_assoc q t u) (Nat.add_assoc n m l) _ (by omega)]
  exact congrArg (fun w : tripleTerm U K (a + (b + c)) (r + (s + v)) (q + (t + u)) =>
    tripleInject U K (a + (b + c)) (r + (s + v)) (q + (t + u)) (n + (m + l)) (by omega) w)
      (cechGodementBidegreePairing_assoc U A a r q b s t c v u x y z)

private def cechGodementPairing_assoc_left (U : FinOpenCover T I) (A : SectionDGA K) (a b c : Nat) :
    (cechGodement U K).X a →ₗ[R] (cechGodement U K).X b →ₗ[R]
      (cechGodement U K).X c →ₗ[R] (cechGodement U K).X (a + (b + c)) :=
  LinearMap.mk₂ R (fun x y =>
    (eqToHom (congrArg (cechGodement U K).X (Nat.add_assoc a b c))).hom.comp
      (cechGodementPairing U A.toSectionPairing (a + b) c
        (cechGodementPairing U A.toSectionPairing a b x y)))
    (by
      intro x x' y
      ext z
      simp only [LinearMap.comp_apply, _root_.map_add, LinearMap.add_apply])
    (by
      intro d x y
      ext z
      simp only [LinearMap.comp_apply, _root_.map_smul, LinearMap.smul_apply])
    (by
      intro x y y'
      ext z
      simp only [LinearMap.comp_apply, _root_.map_add, LinearMap.add_apply])
    (by
      intro d x y
      ext z
      simp only [LinearMap.comp_apply, _root_.map_smul, LinearMap.smul_apply])

private def cechGodementPairing_assoc_right (U : FinOpenCover T I) (A : SectionDGA K)
    (a b c : Nat) :
    (cechGodement U K).X a →ₗ[R] (cechGodement U K).X b →ₗ[R]
      (cechGodement U K).X c →ₗ[R] (cechGodement U K).X (a + (b + c)) :=
  LinearMap.mk₂ R (fun x y => (cechGodementPairing U A.toSectionPairing a (b + c) x).comp
    (cechGodementPairing U A.toSectionPairing b c y))
    (by
      intro x x' y
      ext z
      simp only [LinearMap.comp_apply, _root_.map_add, LinearMap.add_apply])
    (by
      intro d x y
      ext z
      simp only [LinearMap.comp_apply, _root_.map_smul, LinearMap.smul_apply])
    (by
      intro x y y'
      ext z
      simp only [LinearMap.comp_apply, _root_.map_add, LinearMap.add_apply])
    (by
      intro d x y
      ext z
      simp only [LinearMap.comp_apply, _root_.map_smul, LinearMap.smul_apply])
theorem cechGodementPairing_assoc (U : FinOpenCover T I) (A : SectionDGA K) (a b c : Nat)
    (x : (cechGodement U K).X a) (y : (cechGodement U K).X b) (z : (cechGodement U K).X c) :
    eqToHom (congrArg (cechGodement U K).X (Nat.add_assoc a b c))
      (cechGodementPairing U A.toSectionPairing (a + b) c
        (cechGodementPairing U A.toSectionPairing a b x y) z) =
      cechGodementPairing U A.toSectionPairing a (b + c) x
        (cechGodementPairing U A.toSectionPairing b c y z) := by
  have h : cechGodementPairing_assoc_left U A a b c =
    cechGodementPairing_assoc_right U A a b c := by
    apply triple_linear_ext U K a
      (A := ModuleCat.of R ((cechGodement U K).X b →ₗ[R]
        (cechGodement U K).X c →ₗ[R] (cechGodement U K).X (a + (b + c))))
    intro ca ra qa hx x'
    apply triple_linear_ext U K b
      (A := ModuleCat.of R ((cechGodement U K).X c →ₗ[R] (cechGodement U K).X (a + (b + c))))
    intro cb rb qb hy y'
    apply triple_linear_ext U K c (A := (cechGodement U K).X (a + (b + c)))
    intro cc rc qc hz z'
    exact triplePairing_assoc_summands U A a b c ca ra qa cb rb qb cc rc qc hx hy hz x' y' z'
  exact congrArg (fun f => f x y z) h

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K : RSheafComplex R T}

private lemma resolved_unit_left (A : SectionDGA K) (r q : Nat) (V : Opens T)
    (x : ((Godement.resolution (K.X q)).X r).obj.obj (op V)) :
    sectionDegreeTransport (Godement.resolution (K.X q)) (Nat.zero_add r) V
      (sectionDegreeTransport (CechProducts.iteratedComplex K (0 + r)) (Nat.zero_add q) V
        ((CechProducts.resolvedPairing (A.pairing 0 q) 0 r).app V
          (SectionBilinear.unitSection A.unit 1 V) x)) = x := by
  have hc (W : Opens T) (b : (K.X q).obj.obj (op W)) :
      (eqToHom (congrArg K.X (Nat.zero_add q))).hom.app (op W)
        ((A.pairing 0 q).app W (A.unit W) b) = b := by
    rw [sectionTransport_map K (Nat.zero_add q) W]
    exact A.unit_left q W b
  have h := CechProducts.Resolved.awAt_unit_left V (A.pairing 0 q) A.unit A.unit_naturality
    (eqToHom (congrArg K.X (Nat.zero_add q))) hc r x
  erw [CechProducts.Resolved.iterate_transport K (0 + r + 1) (Nat.zero_add q) V] at h
  exact h

private lemma resolved_unit_right (A : SectionDGA K) (r q : Nat) (V : Opens T)
    (x : ((Godement.resolution (K.X q)).X r).obj.obj (op V)) :
    sectionDegreeTransport (Godement.resolution (K.X q)) (Nat.add_zero r) V
      (sectionDegreeTransport (CechProducts.iteratedComplex K (r + 0)) (Nat.add_zero q) V
        ((CechProducts.resolvedPairing (A.pairing q 0) r 0).app V x
          (SectionBilinear.unitSection A.unit 1 V))) = x := by
  have hc (W : Opens T) (b : (K.X q).obj.obj (op W)) :
      (eqToHom (congrArg K.X (Nat.add_zero q))).hom.app (op W)
        ((A.pairing q 0).app W b (A.unit W)) = b := by
    rw [sectionTransport_map K (Nat.add_zero q) W]
    exact A.unit_right q W b
  have h := CechProducts.Resolved.awAt_unit_right V (A.pairing q 0) A.unit A.unit_naturality
    (eqToHom (congrArg K.X (Nat.add_zero q))) hc r x
  erw [CechProducts.Resolved.iterate_transport K (r + 0 + 1) (Nat.add_zero q) V] at h
  exact h

lemma cechGodementUnitCochain_inject (U : FinOpenCover T I) (A : SectionDGA K) :
    cechGodementUnitCochain U A = tripleInject U K 0 0 0 0 rfl
      (fun J => SectionBilinear.unitSection A.unit 1 (inter U J)) := by
  unfold cechGodementUnitCochain
  congr 1
  funext J
  exact (SectionBilinear.unitSection_succ A.unit 0 (inter U J)).symm

lemma cechGodementBidegreePairing_unit_left (U : FinOpenCover T I) (A : SectionDGA K)
    (a r q : Nat) (x : tripleTerm U K a r q) :
    CechProducts.internalTransport U (Godement.resolution (K.X q)) a (Nat.zero_add r)
      (CechProducts.internalTransport U (CechProducts.iteratedComplex K (0 + r)) a (Nat.zero_add q)
        (eqToHom (congrArg (fun n => ModuleCat.of R (tripleTerm U K n (0 + r) (0 + q)))
          (Nat.zero_add a))
          (cechGodementBidegreePairing U A.toSectionPairing 0 0 0 a r q
            (fun J => SectionBilinear.unitSection A.unit 1 (inter U J)) x))) = x := by
  simp only [cechGodementBidegreePairing, zero_add, zero_mul, add_zero, pow_zero, one_smul]
  funext J
  rw [CechProducts.internalTransport_apply, CechProducts.internalTransport_apply,
    CechProducts.orderedPairing_cast]
  · change sectionDegreeTransport (Godement.resolution (K.X q)) (Nat.zero_add r) (inter U J)
      (sectionDegreeTransport (CechProducts.iteratedComplex K (0 + r)) (Nat.zero_add q) (inter U J)
        ((CechProducts.resolvedPairing (A.pairing 0 q) 0 r).app (inter U J)
          (OrderedSections.restrict U ((Godement.resolution (K.X 0)).X 0)
            (CechProducts.subinterval_subset J 0 0 (by omega))
            (SectionBilinear.unitSection A.unit 1
              (inter U (CechProducts.subinterval J 0 0 (by omega)))))
          (OrderedSections.restrict U ((Godement.resolution (K.X q)).X r)
            (CechProducts.subinterval_subset J 0 a (by omega))
            (x (CechProducts.subinterval J 0 a (by omega)))))) = x J
    have hu := SectionBilinear.unitSection_naturality A.unit A.unit_naturality 1
      (homOfLE (OrderedSections.inter_le U (CechProducts.subinterval_subset J 0 0 (by omega))))
    change OrderedSections.restrict U ((Godement.resolution (K.X 0)).X 0)
      (CechProducts.subinterval_subset J 0 0 (by omega))
      (SectionBilinear.unitSection A.unit 1 (inter U (CechProducts.subinterval J 0 0 (by omega)))) =
      SectionBilinear.unitSection A.unit 1 (inter U J) at hu
    have hx := CechProducts.restrict_value_self (M := (Godement.resolution (K.X q)).X r)
      U _ J (CechProducts.subinterval_subset J 0 a (by omega)) (CechProducts.subinterval_full J) x
    rw [hu, hx]
    exact resolved_unit_left A r q (inter U J) (x J)
  all_goals omega

lemma cechGodementBidegreePairing_unit_right (U : FinOpenCover T I) (A : SectionDGA K)
    (a r q : Nat) (x : tripleTerm U K a r q) :
    CechProducts.internalTransport U (Godement.resolution (K.X q)) a (Nat.add_zero r)
      (CechProducts.internalTransport U (CechProducts.iteratedComplex K (r + 0)) a (Nat.add_zero q)
        (eqToHom (congrArg (fun n => ModuleCat.of R (tripleTerm U K n (r + 0) (q + 0)))
          (Nat.add_zero a))
          (cechGodementBidegreePairing U A.toSectionPairing a r q 0 0 0 x
            (fun J => SectionBilinear.unitSection A.unit 1 (inter U J))))) = x := by
  simp only [cechGodementBidegreePairing, mul_zero, add_zero, pow_zero, one_smul]
  funext J
  rw [CechProducts.internalTransport_apply, CechProducts.internalTransport_apply,
    CechProducts.orderedPairing_cast]
  · change sectionDegreeTransport (Godement.resolution (K.X q)) (Nat.add_zero r) (inter U J)
      (sectionDegreeTransport (CechProducts.iteratedComplex K (r + 0)) (Nat.add_zero q) (inter U J)
        ((CechProducts.resolvedPairing (A.pairing q 0) r 0).app (inter U J)
          (OrderedSections.restrict U ((Godement.resolution (K.X q)).X r)
            (CechProducts.subinterval_subset J 0 a (by omega))
            (x (CechProducts.subinterval J 0 a (by omega))))
          (OrderedSections.restrict U ((Godement.resolution (K.X 0)).X 0)
            (CechProducts.subinterval_subset J a 0 (by omega))
            (SectionBilinear.unitSection A.unit 1
              (inter U (CechProducts.subinterval J a 0 (by omega))))))) = x J
    have hx := CechProducts.restrict_value_self (M := (Godement.resolution (K.X q)).X r)
      U _ J (CechProducts.subinterval_subset J 0 a (by omega)) (CechProducts.subinterval_full J) x
    have hu := SectionBilinear.unitSection_naturality A.unit A.unit_naturality 1
      (homOfLE (OrderedSections.inter_le U (CechProducts.subinterval_subset J a 0 (by omega))))
    change OrderedSections.restrict U ((Godement.resolution (K.X 0)).X 0)
      (CechProducts.subinterval_subset J a 0 (by omega))
      (SectionBilinear.unitSection A.unit 1 (inter U (CechProducts.subinterval J a 0 (by omega)))) =
      SectionBilinear.unitSection A.unit 1 (inter U J) at hu
    rw [hx, hu]
    exact resolved_unit_right A r q (inter U J) (x J)
  all_goals omega

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K : RSheafComplex R T}

private lemma triplePairing_unit_left_summand (U : FinOpenCover T I) (A : SectionDGA K)
    (n a r q : Nat) (h : a + (r + q) = n) (x : tripleTerm U K a r q) :
    eqToHom (congrArg (cechGodement U K).X (Nat.zero_add n))
      (cechGodementPairing U A.toSectionPairing 0 n (cechGodementUnitCochain U A)
        (tripleInject U K a r q n h x)) = tripleInject U K a r q n h x := by
  rw [cechGodementUnitCochain_inject, cechGodementPairing_inject]
  erw [triple_assoc_total_cast U K (Nat.zero_add a) (Nat.zero_add r) (Nat.zero_add q)
    (Nat.zero_add n) _ h]
  exact congrArg (fun w : tripleTerm U K a r q => tripleInject U K a r q n h w)
    (cechGodementBidegreePairing_unit_left U A a r q x)

private lemma triplePairing_unit_right_summand (U : FinOpenCover T I) (A : SectionDGA K)
    (n a r q : Nat) (h : a + (r + q) = n) (x : tripleTerm U K a r q) :
    eqToHom (congrArg (cechGodement U K).X (Nat.add_zero n))
      (cechGodementPairing U A.toSectionPairing n 0 (tripleInject U K a r q n h x)
        (cechGodementUnitCochain U A)) = tripleInject U K a r q n h x := by
  rw [cechGodementUnitCochain_inject, cechGodementPairing_inject]
  erw [triple_assoc_total_cast U K (Nat.add_zero a) (Nat.add_zero r) (Nat.add_zero q)
    (Nat.add_zero n) _ h]
  exact congrArg (fun w : tripleTerm U K a r q => tripleInject U K a r q n h w)
    (cechGodementBidegreePairing_unit_right U A a r q x)

theorem cechGodementPairing_unit_left (U : FinOpenCover T I) (A : SectionDGA K)
    (n : Nat) (x : (cechGodement U K).X n) :
    eqToHom (congrArg (cechGodement U K).X (Nat.zero_add n))
      (cechGodementPairing U A.toSectionPairing 0 n (cechGodementUnitCochain U A) x) = x := by
  let f := (eqToHom (congrArg (cechGodement U K).X (Nat.zero_add n))).hom.comp
    (cechGodementPairing U A.toSectionPairing 0 n (cechGodementUnitCochain U A))
  have he : f = LinearMap.id := by
    apply triple_linear_ext U K n (A := (cechGodement U K).X n) f LinearMap.id
    intro a r q haq y
    change eqToHom (congrArg (cechGodement U K).X (Nat.zero_add n))
      (cechGodementPairing U A.toSectionPairing 0 n (cechGodementUnitCochain U A)
        (tripleInject U K a r q n haq y)) = _
    exact triplePairing_unit_left_summand U A n a r q haq y
  exact LinearMap.congr_fun he x

theorem cechGodementPairing_unit_right (U : FinOpenCover T I) (A : SectionDGA K)
    (n : Nat) (x : (cechGodement U K).X n) :
    eqToHom (congrArg (cechGodement U K).X (Nat.add_zero n))
      (cechGodementPairing U A.toSectionPairing n 0 x (cechGodementUnitCochain U A)) = x := by
  let f := (eqToHom (congrArg (cechGodement U K).X (Nat.add_zero n))).hom.comp
    ((cechGodementPairing U A.toSectionPairing n 0).flip (cechGodementUnitCochain U A))
  have he : f = LinearMap.id := by
    apply triple_linear_ext U K n (A := (cechGodement U K).X n) f LinearMap.id
    intro a r q haq y
    change eqToHom (congrArg (cechGodement U K).X (Nat.add_zero n))
      (cechGodementPairing U A.toSectionPairing n 0 (tripleInject U K a r q n haq y)
        (cechGodementUnitCochain U A)) = _
    exact triplePairing_unit_right_summand U A n a r q haq y
  exact LinearMap.congr_fun he x

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology.CechProducts

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]

lemma orderedPairing_naturality (U : FinOpenCover T I)
    {M N P M' N' P' : RSheaf R T}
    (mu : SectionBilinear M N P) (nu : SectionBilinear M' N' P')
    (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P')
    (hc : ∀ V x y, h.hom.app (op V) (mu.app V x y) =
      nu.app V (f.hom.app (op V) x) (g.hom.app (op V) y))
    (a b : Nat) (x : coverTerm U M a) (y : coverTerm U N b) :
    OrderedSections.map U h (a + b) (orderedPairing U mu a b x y) =
      orderedPairing U nu a b (OrderedSections.map U f a x) (OrderedSections.map U g b y) := by
  funext J
  let i : inter U J ⟶ inter U (front a b J) :=
    homOfLE (OrderedSections.inter_le U (subinterval_subset J 0 a (by omega)))
  let j : inter U J ⟶ inter U (back a b J) :=
    homOfLE (OrderedSections.inter_le U (subinterval_subset J a b (le_refl _)))
  change h.hom.app (op (inter U J))
    (mu.app (inter U J) (M.obj.map i.op (x (front a b J)))
      (N.obj.map j.op (y (back a b J)))) =
    nu.app (inter U J)
      (M'.obj.map i.op (f.hom.app (op (inter U (front a b J))) (x (front a b J))))
      (N'.obj.map j.op (g.hom.app (op (inter U (back a b J))) (y (back a b J))))
  rw [hc]
  exact congrArg₂ (fun x y => nu.app (inter U J) x y)
    (ConcreteCategory.congr_hom (f.hom.naturality i.op) (x (front a b J)))
    (ConcreteCategory.congr_hom (g.hom.naturality j.op) (y (back a b J)))

end Projective.GeometricCohomology.CechProducts

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K L P K' L' P' : RSheafComplex R T}

theorem cechBidegreePairing_naturality (U : FinOpenCover T I)
    (mu : SectionPairing K L P) (nu : SectionPairing K' L' P')
    (alpha : K ⟶ K') (beta : L ⟶ L') (gamma : P ⟶ P')
    (hc : ∀ (q t : Nat) (V : Opens T) (x : (K.X q).obj.obj (op V))
      (y : (L.X t).obj.obj (op V)),
      (gamma.f (q + t)).hom.app (op V) (mu.app q t V x y) =
        nu.app q t V ((alpha.f q).hom.app (op V) x) ((beta.f t).hom.app (op V) y))
    (a q b t : Nat) (x : doubleTerm U K a q) (y : doubleTerm U L b t) :
    OrderedSections.map U (gamma.f (q + t)) (a + b) (cechBidegreePairing U mu a q b t x y) =
      cechBidegreePairing U nu a q b t
        (OrderedSections.map U (alpha.f q) a x) (OrderedSections.map U (beta.f t) b y) := by
  change OrderedSections.map U _ _ ((-1 : R) ^ (q * b) • _) =
    (-1 : R) ^ (q * b) • _
  rw [map_smul, CechProducts.orderedPairing_naturality U (mu.pairing q t)
    (nu.pairing q t) (alpha.f q) (beta.f t) (gamma.f (q + t)) (hc q t)]

theorem cechPairing_naturality (U : FinOpenCover T I)
    (mu : SectionPairing K L P) (nu : SectionPairing K' L' P')
    (alpha : K ⟶ K') (beta : L ⟶ L') (gamma : P ⟶ P')
    (hc : ∀ (q t : Nat) (V : Opens T) (x : (K.X q).obj.obj (op V))
      (y : (L.X t).obj.obj (op V)),
      (gamma.f (q + t)).hom.app (op V) (mu.app q t V x y) =
        nu.app q t V ((alpha.f q).hom.app (op V) x) ((beta.f t).hom.app (op V) y))
    (n m : Nat) (x : (cech U K).X n) (y : (cech U L).X m) :
    (cechMap U gamma).f (n + m) (cechPairing U mu n m x y) =
      cechPairing U nu n m ((cechMap U alpha).f n x) ((cechMap U beta).f m y) := by
  let f := (cechPairing U mu n m).compr₂ ((cechMap U gamma).f (n + m)).hom
  let g := (cechPairing U nu n m).compl₁₂
    ((cechMap U alpha).f n).hom ((cechMap U beta).f m).hom
  have he : f = g := by
    apply CechProducts.total_linear_ext (cechBicomplex U K) n
      (A := ModuleCat.of R ((cech U L).X m →ₗ[R] (cech U P').X (n + m))) f g
    intro a q haq x'
    apply CechProducts.total_linear_ext (cechBicomplex U L) m
      (A := (cech U P').X (n + m))
    intro b t hbt y'
    change (cechMap U gamma).f (n + m)
      (cechPairing U mu n m (cechInject U K a q n haq x')
        (cechInject U L b t m hbt y')) = _
    rw [cechPairing_inject]
    change (cechInject U P (a + b) (q + t) (n + m) _ ≫
      (cechMap U gamma).f (n + m)) _ = _
    rw [cechInject_map]
    have hx := ConcreteCategory.congr_hom (cechInject_map U alpha a q n haq) x'
    have hy := ConcreteCategory.congr_hom (cechInject_map U beta b t m hbt) y'
    simp only [ConcreteCategory.comp_apply] at hx hy ⊢
    change _ = cechPairing U nu n m
      ((cechMap U alpha).f n (cechInject U K a q n haq x'))
      ((cechMap U beta).f m (cechInject U L b t m hbt y'))
    rw [hx, hy, cechPairing_inject, cechBidegreePairing_naturality U mu nu alpha beta gamma hc]
  exact congrArg (fun h => h x y) he

theorem cechCup_naturality (U : FinOpenCover T I)
    (mu : SectionPairing K L P) (nu : SectionPairing K' L' P')
    (alpha : K ⟶ K') (beta : L ⟶ L') (gamma : P ⟶ P')
    (hc : ∀ (q t : Nat) (V : Opens T) (x : (K.X q).obj.obj (op V))
      (y : (L.X t).obj.obj (op V)),
      (gamma.f (q + t)).hom.app (op V) (mu.app q t V x y) =
        nu.app q t V ((alpha.f q).hom.app (op V) x) ((beta.f t).hom.app (op V) y))
    (a b : Nat) (x : (cech U K).homology a) (y : (cech U L).homology b) :
    HomologicalComplex.homologyMap (cechMap U gamma) (a + b) (cechCup U mu a b x y) =
      cechCup U nu a b (HomologicalComplex.homologyMap (cechMap U alpha) a x)
        (HomologicalComplex.homologyMap (cechMap U beta) b y) :=
  CechProducts.gradedCup_naturality (cechGradedPairing U mu) (cechGradedPairing U nu)
    (cechMap U alpha) (cechMap U beta) (cechMap U gamma)
    (cechPairing_naturality U mu nu alpha beta gamma hc) a b x y

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology.CechProducts

variable {R : Type} [CommRing R] {T : TopCat.{0}}

lemma resolvedPairing_naturality {M N P M' N' P' : RSheaf R T}
    (mu : SectionBilinear M N P) (nu : SectionBilinear M' N' P')
    (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P')
    (hc : ∀ V x y, h.hom.app (op V) (mu.app V x y) =
      nu.app V (f.hom.app (op V) x) (g.hom.app (op V) y))
    (r s : Nat) (V : Opens T)
    (x : ((Godement.resolution M).X r).obj.obj (op V))
    (y : ((Godement.resolution N).X s).obj.obj (op V)) :
    (((Godement.MonadResolution.complexFunctor (Godement.stalkMonad (ModuleCat R) T)).map h).f
      (r + s)).hom.app (op V) ((resolvedPairing mu r s).app V x y) =
      (resolvedPairing nu r s).app V
        ((((Godement.MonadResolution.complexFunctor
          (Godement.stalkMonad (ModuleCat R) T)).map f).f r).hom.app (op V) x)
        ((((Godement.MonadResolution.complexFunctor
          (Godement.stalkMonad (ModuleCat R) T)).map g).f s).hom.app (op V) y) := by
  change ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T)
    (r + s + 1)).map h).hom.app (op V)
      ((mu.iterate (r + s + 1)).app V
        (((godement M).map (SimplexCategory.subinterval 0 r (by omega))).hom.app (op V) x)
        (((godement N).map (SimplexCategory.subinterval r s (le_refl _))).hom.app (op V) y)) = _
  rw [mu.iterate_naturality nu f g h hc, godement_map_sections_naturality,
    godement_map_sections_naturality]
  rfl

end Projective.GeometricCohomology.CechProducts

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K L P K' L' P' : RSheafComplex R T}

theorem cechGodementBidegreePairing_naturality (U : FinOpenCover T I)
    (mu : SectionPairing K L P) (nu : SectionPairing K' L' P')
    (alpha : K ⟶ K') (beta : L ⟶ L') (gamma : P ⟶ P')
    (hc : ∀ (q t : Nat) (V : Opens T) (x : (K.X q).obj.obj (op V))
      (y : (L.X t).obj.obj (op V)),
      (gamma.f (q + t)).hom.app (op V) (mu.app q t V x y) =
        nu.app q t V ((alpha.f q).hom.app (op V) x) ((beta.f t).hom.app (op V) y))
    (a r q b s t : Nat) (x : tripleTerm U K a r q) (y : tripleTerm U L b s t) :
    OrderedSections.map U (((Godement.MonadResolution.complexFunctor
      (Godement.stalkMonad (ModuleCat R) T)).map (gamma.f (q + t))).f (r + s))
      (a + b) (cechGodementBidegreePairing U mu a r q b s t x y) =
      cechGodementBidegreePairing U nu a r q b s t
        (OrderedSections.map U (((Godement.MonadResolution.complexFunctor
          (Godement.stalkMonad (ModuleCat R) T)).map (alpha.f q)).f r) a x)
        (OrderedSections.map U (((Godement.MonadResolution.complexFunctor
          (Godement.stalkMonad (ModuleCat R) T)).map (beta.f t)).f s) b y) := by
  change OrderedSections.map U _ _ ((-1 : R) ^ ((r + q) * b + q * s) • _) =
    (-1 : R) ^ ((r + q) * b + q * s) • _
  rw [map_smul]
  erw [CechProducts.orderedPairing_naturality U
    (CechProducts.resolvedPairing (mu.pairing q t) r s)
    (CechProducts.resolvedPairing (nu.pairing q t) r s) _ _ _
    (CechProducts.resolvedPairing_naturality (mu.pairing q t) (nu.pairing q t)
      (alpha.f q) (beta.f t) (gamma.f (q + t)) (hc q t) r s)]
  rfl

private lemma triplePairing_naturality_summands (U : FinOpenCover T I)
    (mu : SectionPairing K L P) (nu : SectionPairing K' L' P')
    (alpha : K ⟶ K') (beta : L ⟶ L') (gamma : P ⟶ P')
    (hc : ∀ (q t : Nat) (V : Opens T) (x : (K.X q).obj.obj (op V))
      (y : (L.X t).obj.obj (op V)),
      (gamma.f (q + t)).hom.app (op V) (mu.app q t V x y) =
        nu.app q t V ((alpha.f q).hom.app (op V) x) ((beta.f t).hom.app (op V) y))
    (n m a r q b s t : Nat) (haq : a + (r + q) = n) (hbt : b + (s + t) = m)
    (x : tripleTerm U K a r q) (y : tripleTerm U L b s t) :
    (cechGodementMap U gamma).f (n + m)
      (cechGodementPairing U mu n m (tripleInject U K a r q n haq x)
        (tripleInject U L b s t m hbt y)) =
      cechGodementPairing U nu n m
        ((cechGodementMap U alpha).f n (tripleInject U K a r q n haq x))
        ((cechGodementMap U beta).f m (tripleInject U L b s t m hbt y)) := by
  rw [cechGodementPairing_inject]
  have hx := ConcreteCategory.congr_hom (tripleInject_map U alpha a r q n haq) x
  have hy := ConcreteCategory.congr_hom (tripleInject_map U beta b s t m hbt) y
  have hz := ConcreteCategory.congr_hom
    (tripleInject_map U gamma (a + b) (r + s) (q + t) (n + m) (by omega))
    (cechGodementBidegreePairing U mu a r q b s t x y)
  simp only [ConcreteCategory.comp_apply] at hx hy hz
  rw [hx, hy, hz]
  erw [cechGodementPairing_inject]
  exact congrArg (fun w : tripleTerm U P' (a + b) (r + s) (q + t) =>
    tripleInject U P' (a + b) (r + s) (q + t) (n + m) (by omega) w)
      (cechGodementBidegreePairing_naturality U mu nu alpha beta gamma hc a r q b s t x y)

theorem cechGodementPairing_naturality (U : FinOpenCover T I)
    (mu : SectionPairing K L P) (nu : SectionPairing K' L' P')
    (alpha : K ⟶ K') (beta : L ⟶ L') (gamma : P ⟶ P')
    (hc : ∀ (q t : Nat) (V : Opens T) (x : (K.X q).obj.obj (op V))
      (y : (L.X t).obj.obj (op V)),
      (gamma.f (q + t)).hom.app (op V) (mu.app q t V x y) =
        nu.app q t V ((alpha.f q).hom.app (op V) x) ((beta.f t).hom.app (op V) y))
    (n m : Nat) (x : (cechGodement U K).X n) (y : (cechGodement U L).X m) :
    (cechGodementMap U gamma).f (n + m) (cechGodementPairing U mu n m x y) =
      cechGodementPairing U nu n m
        ((cechGodementMap U alpha).f n x) ((cechGodementMap U beta).f m y) := by
  let f := (cechGodementPairing U mu n m).compr₂ ((cechGodementMap U gamma).f (n + m)).hom
  let g := (cechGodementPairing U nu n m).compl₁₂
    ((cechGodementMap U alpha).f n).hom ((cechGodementMap U beta).f m).hom
  have he : f = g := by
    apply triple_linear_ext U K n
      (A := ModuleCat.of R ((cechGodement U L).X m →ₗ[R] (cechGodement U P').X (n + m))) f g
    intro a r q haq x'
    apply triple_linear_ext U L m (A := (cechGodement U P').X (n + m))
    intro b s t hbt y'
    exact triplePairing_naturality_summands U mu nu alpha beta gamma hc
      n m a r q b s t haq hbt x' y'
  exact congrArg (fun h => h x y) he

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K L P : RSheafComplex R T}

@[simp] theorem cechHDegreeTransport_trans (U : FinOpenCover T I) (K : RSheafComplex R T)
    {a b c : Nat} (e : a = b) (f : b = c) (x : (cech U K).homology a) :
    cechHDegreeTransport U K f (cechHDegreeTransport U K e x) =
      cechHDegreeTransport U K (e.trans f) x := by subst b; subst c; rfl

theorem cechCup_transport (U : FinOpenCover T I) (mu : SectionPairing K L P)
    {a a' b b' : Nat} (e : a = a') (f : b = b')
    (x : (cech U K).homology a) (y : (cech U L).homology b) :
    cechCup U mu a' b' (cechHDegreeTransport U K e x) (cechHDegreeTransport U L f y) =
      cechHDegreeTransport U P (congrArg₂ (· + ·) e f) (cechCup U mu a b x y) := by
  subst a'; subst b'; rfl

theorem cechCupPowerTwo_transport (U : FinOpenCover T I) (A : SectionDGA K)
    (x : (cech U K).homology 2) (j : Nat) :
    cechCupPowerTwo U A x j =
      cechHDegreeTransport U K (Nat.mul_comm j 2) (cechCupPower U A 2 x j) := rfl

@[simp] theorem cechCupPowerTwo_zero (U : FinOpenCover T I) (A : SectionDGA K)
    (x : (cech U K).homology 2) : cechCupPowerTwo U A x 0 = cechHUnit U A := rfl

@[simp] theorem cechCupPowerTwo_succ (U : FinOpenCover T I) (A : SectionDGA K)
    (x : (cech U K).homology 2) (j : Nat) :
    cechCupPowerTwo U A x (j + 1) =
      cechHDegreeTransport U K (by omega : 2 * j + 2 = 2 * (j + 1))
        (cechCup U A.toSectionPairing (2 * j) 2 (cechCupPowerTwo U A x j) x) := by
  unfold cechCupPowerTwo
  rw [cechCupPower_succ]
  have h := cechCup_transport U A.toSectionPairing (Nat.mul_comm j 2) (rfl : 2 = 2)
    (cechCupPower U A 2 x j) x
  change _ = cechHDegreeTransport U K _
    (cechCup U A.toSectionPairing (2 * j) 2
      (cechHDegreeTransport U K (Nat.mul_comm j 2) (cechCupPower U A 2 x j))
      (cechHDegreeTransport U K (rfl : 2 = 2) x))
  rw [h, cechHDegreeTransport_trans, cechHDegreeTransport_trans]

lemma cechMap_degreeTransport (U : FinOpenCover T I) (alpha : K ⟶ L)
    {a b : Nat} (e : a = b) (x : (cech U K).homology a) :
    HomologicalComplex.homologyMap (cechMap U alpha) b (cechHDegreeTransport U K e x) =
      cechHDegreeTransport U L e (HomologicalComplex.homologyMap (cechMap U alpha) a x) := by
  subst b; rfl

theorem cechMap_unitCochain (U : FinOpenCover T I) (A : SectionDGA K) (B : SectionDGA L)
    (alpha : K ⟶ L)
    (hu : ∀ V : Opens T, (alpha.f 0).hom.app (op V) (A.unit V) = B.unit V) :
    (cechMap U alpha).f 0 (cechUnitCochain U A) = cechUnitCochain U B := by
  have h := ConcreteCategory.congr_hom (cechInject_map U alpha 0 0 0 rfl)
    (fun J => A.unit (inter U J))
  change (cechMap U alpha).f 0 (cechUnitCochain U A) =
    cechInject U L 0 0 0 rfl (OrderedSections.map U (alpha.f 0) 0
      (fun J => A.unit (inter U J))) at h
  rw [h]
  apply congrArg (cechInject U L 0 0 0 rfl)
  funext J
  exact hu (inter U J)

theorem cechMap_unit (U : FinOpenCover T I) (A : SectionDGA K) (B : SectionDGA L)
    (alpha : K ⟶ L)
    (hu : ∀ V : Opens T, (alpha.f 0).hom.app (op V) (A.unit V) = B.unit V) :
    HomologicalComplex.homologyMap (cechMap U alpha) 0 (cechHUnit U A) = cechHUnit U B := by
  rw [cechHUnit, cochainClass_naturality]
  apply congrArg (cochainClass (cech U L) 0)
  apply Subtype.ext
  exact cechMap_unitCochain U A B alpha hu

theorem cechMap_cupPower (U : FinOpenCover T I) (A : SectionDGA K) (B : SectionDGA L)
    (alpha : K ⟶ L)
    (hc : ∀ (q t : Nat) (V : Opens T) (x : (K.X q).obj.obj (op V))
      (y : (K.X t).obj.obj (op V)),
      (alpha.f (q + t)).hom.app (op V) (A.toSectionPairing.app q t V x y) =
        B.toSectionPairing.app q t V
          ((alpha.f q).hom.app (op V) x) ((alpha.f t).hom.app (op V) y))
    (hu : ∀ V : Opens T, (alpha.f 0).hom.app (op V) (A.unit V) = B.unit V)
    (d : Nat) (x : (cech U K).homology d) (j : Nat) :
    HomologicalComplex.homologyMap (cechMap U alpha) (j * d) (cechCupPower U A d x j) =
      cechCupPower U B d (HomologicalComplex.homologyMap (cechMap U alpha) d x) j := by
  induction j with
  | zero => rw
      [cechCupPower_zero, cechCupPower_zero, cechMap_degreeTransport, cechMap_unit U A B alpha hu]
  | succ j ih =>
    rw [cechCupPower_succ, cechCupPower_succ, cechMap_degreeTransport,
      cechCup_naturality U A.toSectionPairing B.toSectionPairing alpha alpha alpha hc, ih]

theorem cechMap_cupPowerTwo (U : FinOpenCover T I) (A : SectionDGA K) (B : SectionDGA L)
    (alpha : K ⟶ L)
    (hc : ∀ (q t : Nat) (V : Opens T) (x : (K.X q).obj.obj (op V))
      (y : (K.X t).obj.obj (op V)),
      (alpha.f (q + t)).hom.app (op V) (A.toSectionPairing.app q t V x y) =
        B.toSectionPairing.app q t V
          ((alpha.f q).hom.app (op V) x) ((alpha.f t).hom.app (op V) y))
    (hu : ∀ V : Opens T, (alpha.f 0).hom.app (op V) (A.unit V) = B.unit V)
    (x : (cech U K).homology 2) (j : Nat) :
    HomologicalComplex.homologyMap (cechMap U alpha) (2 * j) (cechCupPowerTwo U A x j) =
      cechCupPowerTwo U B (HomologicalComplex.homologyMap (cechMap U alpha) 2 x) j := by
  rw [cechCupPowerTwo, cechCupPowerTwo, cechMap_degreeTransport,
    cechMap_cupPower U A B alpha hc hu]

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {K L P : RSheafComplex R T}

def SectionBilinear.restrict {M N P : RSheaf R T} (mu : SectionBilinear M N P)
    (V : Opens T) : SectionBilinear (R := R) (T := TopCat.of V) (V.sheafRestrict.obj M)
      (V.sheafRestrict.obj N) (V.sheafRestrict.obj P) where
  app W := mu.app (V.isOpenEmbedding.functor.obj W)
  naturality i x y := mu.naturality (V.isOpenEmbedding.functor.map i) x y

lemma restrict_sectionDegreeTransport (K : RSheafComplex R T) (V : Opens T)
    {a b : Nat} (e : a = b) (W : Opens (TopCat.of V))
    (x : ((restrictComplex V K).X a).obj.obj (op W)) :
    sectionDegreeTransport (restrictComplex V K) e W x =
      sectionDegreeTransport K e (V.isOpenEmbedding.functor.obj W) x := by
  subst b; rfl

def SectionPairing.restrict (mu : SectionPairing K L P) (V : Opens T) :
    SectionPairing (restrictComplex V K) (restrictComplex V L) (restrictComplex V P) where
  pairing q t := (mu.pairing q t).restrict V
  leibniz q t W x y := by
    change ((P.d (q + t) (q + t + 1)).hom.app
      (op (V.isOpenEmbedding.functor.obj W))) (mu.app q t (V.isOpenEmbedding.functor.obj W) x y) = _
    rw [restrict_sectionDegreeTransport, restrict_sectionDegreeTransport]
    exact mu.leibniz q t (V.isOpenEmbedding.functor.obj W) x y

lemma SectionPairing.restrict_compatible (mu : SectionPairing K L P) (V : Opens T) :
    mu.PullbackCompatible (mu.restrict V) (CechOpenResolution.inclusion V)
      (restrictionUnitComplex V K) (restrictionUnitComplex V L) (restrictionUnitComplex V P) := by
  intro q t W x y
  exact (mu.pairing q t).naturality (homOfLE (show V.isOpenEmbedding.functor.obj
      ((Opens.map (CechOpenResolution.inclusion V)).obj W) ≤ W from by
    rintro z ⟨w, hw, rfl⟩
    exact hw)) x y

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K L P : RSheafComplex R T}

lemma cechComparison_restrict_apply (U : FinOpenCover T I) (V : Opens T)
    (K : RSheafComplex R T) (hK : AcyclicOn U K)
    (hV : AcyclicOn (U.restrict V) (restrictComplex V K)) (n : Nat)
    (x : (cech U K).homology n) :
    (cechComparison (U.restrict V) (restrictComplex V K) hV n).hom
      (HomologicalComplex.homologyMap (cechRestrict U V K) n x) =
        hyperHPullback (CechOpenResolution.inclusion V) (restrictionUnitComplex V K) n
          ((cechComparison U K hK n).hom x) :=
  ConcreteCategory.congr_hom (cechComparison_restrict U V K hK hV n) x

theorem cechCup_restrict (U : FinOpenCover T I) (V : Opens T)
    (mu : SectionPairing K L P)
    (hK : AcyclicOn U K) (hL : AcyclicOn U L) (hP : AcyclicOn U P)
    (hKV : AcyclicOn (U.restrict V) (restrictComplex V K))
    (hLV : AcyclicOn (U.restrict V) (restrictComplex V L))
    (hPV : AcyclicOn (U.restrict V) (restrictComplex V P))
    (a b : Nat) (x : (cech U K).homology a) (y : (cech U L).homology b) :
    HomologicalComplex.homologyMap (cechRestrict U V P) (a + b) (cechCup U mu a b x y) =
      cechCup (U.restrict V) (mu.restrict V) a b
        (HomologicalComplex.homologyMap (cechRestrict U V K) a x)
        (HomologicalComplex.homologyMap (cechRestrict U V L) b y) := by
  apply (cechComparison (U.restrict V) (restrictComplex V P) hPV (a + b)).toLinearEquiv.injective
  change (cechComparison (U.restrict V) (restrictComplex V P) hPV (a + b)).hom _ =
    (cechComparison (U.restrict V) (restrictComplex V P) hPV (a + b)).hom _
  rw [cechComparison_restrict_apply U V P hP hPV, cechComparison_cup U mu hK hL hP,
    hyperHPullback_cup mu (mu.restrict V) (CechOpenResolution.inclusion V)
      (restrictionUnitComplex V K) (restrictionUnitComplex V L) (restrictionUnitComplex V P)
      (mu.restrict_compatible V),
    cechComparison_cup (U.restrict V) (mu.restrict V) hKV hLV hPV,
    cechComparison_restrict_apply U V K hK hKV, cechComparison_restrict_apply U V L hL hLV]

variable {J : Type} [Fintype J] [LinearOrder J]

lemma cechComparison_reindex_apply (U : FinOpenCover T I) (e : I ≃o J)
    (K : RSheafComplex R T) (hK : AcyclicOn U K) (n : Nat)
    (x : (cech U K).homology n) :
    (cechComparison (U.reindex e) K ((acyclicOn_reindex_iff U e K).2 hK) n).hom
      (HomologicalComplex.homologyMap (cechReindexIso U e K).hom n x) =
        (cechComparison U K hK n).hom x :=
  ConcreteCategory.congr_hom (cechComparison_reindex U e K hK n) x

theorem cechCup_reindex (U : FinOpenCover T I) (e : I ≃o J)
    (mu : SectionPairing K L P)
    (hK : AcyclicOn U K) (hL : AcyclicOn U L) (hP : AcyclicOn U P)
    (a b : Nat) (x : (cech U K).homology a) (y : (cech U L).homology b) :
    HomologicalComplex.homologyMap (cechReindexIso U e P).hom (a + b) (cechCup U mu a b x y) =
      cechCup (U.reindex e) mu a b
        (HomologicalComplex.homologyMap (cechReindexIso U e K).hom a x)
        (HomologicalComplex.homologyMap (cechReindexIso U e L).hom b y) := by
  apply (cechComparison (U.reindex e) P ((acyclicOn_reindex_iff U e P).2 hP)
    (a + b)).toLinearEquiv.injective
  change (cechComparison (U.reindex e) P _ (a + b)).hom _ =
    (cechComparison (U.reindex e) P _ (a + b)).hom _
  rw [cechComparison_reindex_apply U e P hP, cechComparison_cup U mu hK hL hP,
    cechComparison_cup (U.reindex e) mu ((acyclicOn_reindex_iff U e K).2 hK)
      ((acyclicOn_reindex_iff U e L).2 hL) ((acyclicOn_reindex_iff U e P).2 hP),
    cechComparison_reindex_apply U e K hK, cechComparison_reindex_apply U e L hL]

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K : RSheafComplex R T}

def SectionDGA.restrict (A : SectionDGA K) (V : Opens T) :
    SectionDGA (restrictComplex V K) where
  toSectionPairing := A.toSectionPairing.restrict V
  unit W := A.unit (V.isOpenEmbedding.functor.obj W)
  unit_naturality i := A.unit_naturality (V.isOpenEmbedding.functor.map i)
  unit_closed W := A.unit_closed (V.isOpenEmbedding.functor.obj W)
  unit_left q W x := by
    rw [restrict_sectionDegreeTransport]
    exact A.unit_left q (V.isOpenEmbedding.functor.obj W) x
  unit_right q W x := by
    rw [restrict_sectionDegreeTransport]
    exact A.unit_right q (V.isOpenEmbedding.functor.obj W) x
  assoc q t u W x y z := by
    rw [restrict_sectionDegreeTransport]
    exact A.assoc q t u (V.isOpenEmbedding.functor.obj W) x y z

theorem cechHUnit_restrict (U : FinOpenCover T I) (V : Opens T) (A : SectionDGA K)
    (hK : AcyclicOn U K) (hV : AcyclicOn (U.restrict V) (restrictComplex V K)) :
    HomologicalComplex.homologyMap (cechRestrict U V K) 0 (cechHUnit U A) =
      cechHUnit (U.restrict V) (A.restrict V) := by
  apply (cechComparison (U.restrict V) (restrictComplex V K) hV 0).toLinearEquiv.injective
  change (cechComparison (U.restrict V) (restrictComplex V K) hV 0).hom _ =
    (cechComparison (U.restrict V) (restrictComplex V K) hV 0).hom _
  rw [cechComparison_restrict_apply U V K hK hV, cechComparison_unit,
    cechComparison_unit]
  apply hyperHPullback_unit A (A.restrict V) (CechOpenResolution.inclusion V)
    (restrictionUnitComplex V K)
  intro W
  exact A.unit_naturality (homOfLE (show V.isOpenEmbedding.functor.obj
    ((Opens.map (CechOpenResolution.inclusion V)).obj W) ≤ W from by
      rintro z ⟨w, hw, rfl⟩
      exact hw))

variable {J : Type} [Fintype J] [LinearOrder J]

theorem cechHUnit_reindex (U : FinOpenCover T I) (e : I ≃o J) (A : SectionDGA K)
    (hK : AcyclicOn U K) :
    HomologicalComplex.homologyMap (cechReindexIso U e K).hom 0 (cechHUnit U A) =
      cechHUnit (U.reindex e) A := by
  apply (cechComparison (U.reindex e) K ((acyclicOn_reindex_iff U e K).2 hK)
    0).toLinearEquiv.injective
  change (cechComparison (U.reindex e) K _ 0).hom _ =
    (cechComparison (U.reindex e) K _ 0).hom _
  rw [cechComparison_reindex_apply U e K hK, cechComparison_unit, cechComparison_unit]

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology.CechProducts
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]

lemma restriction_inter_le (U : FinOpenCover T I) (V : Opens T)
    {a : Nat} (J : FiniteOrderedCech.Index I a) :
    V.isOpenEmbedding.functor.obj (inter (U.restrict V) J) ≤ inter U J := by
  rintro x ⟨y, hy, rfl⟩
  change y.val ∈ J.val.val.inf U.opens
  have h := congrArg (fun W : Opens (TopCat.of V) => y ∈ W) (inter_restrict U V a J)
  exact h.mp hy

def restrictionTerm (U : FinOpenCover T I) (V : Opens T) (M : RSheaf R T) (a : Nat) :
    coverTerm U M a →ₗ[R] coverTerm (U.restrict V) (V.sheafRestrict.obj M) a where
  toFun x J := M.obj.map (homOfLE (restriction_inter_le U V J)).op (x J)
  map_add' x y := by ext J; exact map_add _ _ _
  map_smul' c x := by ext J; exact map_smul _ _ _

lemma restriction_inject (U : FinOpenCover T I) (V : Opens T) (K : RSheafComplex R T)
    (a q n : Nat) (h : a + q = n) (x : doubleTerm U K a q) :
    (cechRestrict U V K).f n (cechInject U K a q n h x) =
      cechInject (U.restrict V) (restrictComplex V K) a q n h
        (restrictionTerm U V (K.X q) a x) := by
  have he := congrArg (fun f => f.hom x) (cechInject_restrict U V K a q n h)
  refine he.trans ?_
  apply congrArg (fun z : doubleTerm (U.restrict V) (restrictComplex V K) a q =>
    cechInject (U.restrict V) (restrictComplex V K) a q n h z)
  funext J
  change (K.X q).obj.map _ ((K.X q).obj.map _ (x J)) = (K.X q).obj.map _ (x J)
  rw [← ConcreteCategory.comp_apply, ← (K.X q).obj.map_comp]
  rfl

lemma orderedPairing_restrict (U : FinOpenCover T I) (V : Opens T)
    {M N P : RSheaf R T} (mu : SectionBilinear M N P) (a b : Nat)
    (x : coverTerm U M a) (y : coverTerm U N b) :
    restrictionTerm U V P (a + b) (orderedPairing U mu a b x y) =
      orderedPairing (U.restrict V) (mu.restrict V) a b
        (restrictionTerm U V M a x) (restrictionTerm U V N b y) := by
  funext J
  change P.obj.map _ (mu.app _ _ _) = _
  rw [mu.naturality]
  change mu.app _ (M.obj.map _ (M.obj.map _ _)) (N.obj.map _ (N.obj.map _ _)) =
    mu.app _ (M.obj.map _ (M.obj.map _ _)) (N.obj.map _ (N.obj.map _ _))
  congr 1 <;>
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp] <;> rfl

lemma total_pairing_ext (U : FinOpenCover T I) {K L : RSheafComplex R T}
    {n m : Nat} {M : ModuleCat.{0} R}
    (f g : (cech U K).X n →ₗ[R] (cech U L).X m →ₗ[R] M)
    (h : ∀ (a q b t : Nat) (ha : a + q = n) (hb : b + t = m)
      (x : doubleTerm U K a q) (y : doubleTerm U L b t),
      f (cechInject U K a q n ha x) (cechInject U L b t m hb y) =
        g (cechInject U K a q n ha x) (cechInject U L b t m hb y)) : f = g := by
  apply total_linear_ext (cechBicomplex U K) n
    (A := ModuleCat.of R ((cech U L).X m →ₗ[R] M)) f g
  intro a q ha x
  apply total_linear_ext (cechBicomplex U L) m (A := M)
  intro b t hb y
  exact h a q b t ha hb x y

end Projective.GeometricCohomology.CechProducts
namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K L P : RSheafComplex R T}

lemma cechBidegreePairing_restrict (U : FinOpenCover T I) (V : Opens T)
    (mu : SectionPairing K L P) (a q b t : Nat)
    (x : doubleTerm U K a q) (y : doubleTerm U L b t) :
    CechProducts.restrictionTerm U V (P.X (q + t)) (a + b)
      (cechBidegreePairing U mu a q b t x y) =
      cechBidegreePairing (U.restrict V) (mu.restrict V) a q b t
        (CechProducts.restrictionTerm U V (K.X q) a x)
        (CechProducts.restrictionTerm U V (L.X t) b y) := by
  change CechProducts.restrictionTerm U V _ _ ((-1 : R) ^ (q * b) • _) =
    (-1 : R) ^ (q * b) • _
  rw [map_smul, CechProducts.orderedPairing_restrict]
  rfl

theorem cechPairing_restrict (U : FinOpenCover T I) (V : Opens T)
    (mu : SectionPairing K L P) (n m : Nat)
    (x : (cech U K).X n) (y : (cech U L).X m) :
    (cechRestrict U V P).f (n + m) (cechPairing U mu n m x y) =
      cechPairing (U.restrict V) (mu.restrict V) n m
        ((cechRestrict U V K).f n x) ((cechRestrict U V L).f m y) := by
  have h := CechProducts.total_pairing_ext U
    ((cechPairing U mu n m).compr₂ ((cechRestrict U V P).f (n + m)).hom)
    ((cechPairing (U.restrict V) (mu.restrict V) n m).compl₁₂
      ((cechRestrict U V K).f n).hom ((cechRestrict U V L).f m).hom) (by
      intro a q b t ha hb x y
      change (cechRestrict U V P).f (n + m)
        (cechPairing U mu n m (cechInject U K a q n ha x) (cechInject U L b t m hb y)) =
        cechPairing (U.restrict V) (mu.restrict V) n m
          ((cechRestrict U V K).f n (cechInject U K a q n ha x))
          ((cechRestrict U V L).f m (cechInject U L b t m hb y))
      erw [cechPairing_inject, CechProducts.restriction_inject,
        CechProducts.restriction_inject, CechProducts.restriction_inject,
        cechPairing_inject, cechBidegreePairing_restrict])
  exact congrArg (fun f => f x y) h

theorem cechRestrict_unitCochain (U : FinOpenCover T I) (V : Opens T) (A : SectionDGA K) :
    (cechRestrict U V K).f 0 (cechUnitCochain U A) =
      cechUnitCochain (U.restrict V) (A.restrict V) := by
  rw [cechUnitCochain, CechProducts.restriction_inject]
  apply congrArg (cechInject (U.restrict V) (restrictComplex V K) 0 0 0 rfl)
  funext J
  exact A.unit_naturality (homOfLE (CechProducts.restriction_inter_le U V J))

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology.CechProducts
open CechAdditiveComparison
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I J : Type} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]

lemma reindex_inter (U : FinOpenCover T I) (e : I ≃o J) (a : Nat)
    (s : FiniteOrderedCech.Index J a) :
    inter (U.reindex e) s = inter U ((indexReindex e a).symm s) := by
  simpa using inter_reindex U e a ((indexReindex e a).symm s)

def reindexTerm (U : FinOpenCover T I) (e : I ≃o J) (M : RSheaf R T) (a : Nat) :
    coverTerm U M a →ₗ[R] coverTerm (U.reindex e) M a :=
  ((LinearEquiv.piCongrLeft' R (fun s : FiniteOrderedCech.Index I a =>
    sections M (inter U s)) (indexReindex e a)).trans
      (LinearEquiv.piCongrRight fun s =>
        (M.obj.mapIso (eqToIso (reindex_inter U e a s)).op).toLinearEquiv)).toLinearMap

lemma reindexTerm_apply (U : FinOpenCover T I) (e : I ≃o J) (M : RSheaf R T) (a : Nat)
    (x : coverTerm U M a) (s : FiniteOrderedCech.Index I a) :
    reindexTerm U e M a x (indexReindex e a s) =
      M.obj.map (eqToHom (inter_reindex U e a s)).op (x s) := by
  have aux (s t : FiniteOrderedCech.Index I a) (h : t = s)
      (A : Opens T) (ht : A = inter U t) (hs : A = inter U s) :
      M.obj.map (eqToHom ht).op (x t) = M.obj.map (eqToHom hs).op (x s) := by
    subst t
    rfl
  exact aux s _ ((indexReindex e a).symm_apply_apply s) _
    (reindex_inter U e a ((indexReindex e a) s)) (inter_reindex U e a s)

lemma reindex_inject (U : FinOpenCover T I) (e : I ≃o J) (K : RSheafComplex R T)
    (a q n : Nat) (h : a + q = n) (x : doubleTerm U K a q) :
    (cechReindexIso U e K).hom.f n (cechInject U K a q n h x) =
      cechInject (U.reindex e) K a q n h (reindexTerm U e (K.X q) a x) :=
  congrArg (fun f => f.hom x) (cechInject_reindex U e K a q n h)

omit [Fintype I] [Fintype J] in
lemma enum_reindex (e : I ≃o J) {n : Nat} (s : FiniteOrderedCech.Index I n) :
    (indexReindex e n s).val.val.orderEmbOfFin (indexReindex e n s).property =
      (s.val.val.orderEmbOfFin s.property).trans e.toOrderEmbedding := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro i
  exact Finset.mem_map.mpr ⟨s.val.val.orderEmbOfFin s.property i,
    Finset.orderEmbOfFin_mem s.val.val s.property i, rfl⟩

omit [Fintype I] [Fintype J] in
lemma subinterval_reindex (e : I ≃o J) {n : Nat} (s : FiniteOrderedCech.Index I n)
    (start len : Nat) (h : start + len ≤ n) :
    subinterval (indexReindex e n s) start len h =
      indexReindex e len (subinterval s start len h) := by
  apply Subtype.ext
  apply Subtype.ext
  change Finset.univ.map _ = (Finset.univ.map _).map e.toEquiv.toEmbedding
  rw [Finset.map_map]
  apply congrArg (fun f => Finset.univ.map f)
  apply Function.Embedding.ext
  intro i
  exact congrArg (fun f : Fin (n + 1) ↪o J => f ⟨start + i.val, by omega⟩) (enum_reindex e s)

lemma reindex_restrict_subinterval (U : FinOpenCover T I) (e : I ≃o J) (M : RSheaf R T)
    {n : Nat} (s : FiniteOrderedCech.Index I n) (start len : Nat) (h : start + len ≤ n)
    (x : coverTerm U M len) :
    OrderedSections.restrict (U.reindex e) M
      (subinterval_subset (indexReindex e n s) start len h)
      (reindexTerm U e M len x (subinterval (indexReindex e n s) start len h)) =
      M.obj.map (eqToHom (inter_reindex U e n s)).op
        (OrderedSections.restrict U M (subinterval_subset s start len h)
          (x (subinterval s start len h))) := by
  have aux (A : FiniteOrderedCech.Index J len)
      (hA : A.val.val ⊆ (indexReindex e n s).val.val)
      (he : A = indexReindex e len (subinterval s start len h)) :
      M.obj.map (homOfLE (OrderedSections.inter_le (U.reindex e) hA)).op
        (reindexTerm U e M len x A) =
      M.obj.map (eqToHom (inter_reindex U e n s)).op
        (OrderedSections.restrict U M (subinterval_subset s start len h)
          (x (subinterval s start len h))) := by
    subst A
    rw [reindexTerm_apply]
    change M.obj.map _ (M.obj.map _ _) = M.obj.map _ (M.obj.map _ _)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← M.obj.map_comp, ← M.obj.map_comp]
    rfl
  exact aux _ (subinterval_subset (indexReindex e n s) start len h)
    (subinterval_reindex e s start len h)

lemma orderedPairing_reindex (U : FinOpenCover T I) (e : I ≃o J)
    {M N P : RSheaf R T} (mu : SectionBilinear M N P) (a b : Nat)
    (x : coverTerm U M a) (y : coverTerm U N b) :
    reindexTerm U e P (a + b) (orderedPairing U mu a b x y) =
      orderedPairing (U.reindex e) mu a b
        (reindexTerm U e M a x) (reindexTerm U e N b y) := by
  funext s
  obtain ⟨s, rfl⟩ := (indexReindex e (a + b)).surjective s
  rw [reindexTerm_apply]
  change P.obj.map _ (mu.app _ _ _) = mu.app _ _ _
  rw [mu.naturality]
  rw [reindex_restrict_subinterval, reindex_restrict_subinterval]

end Projective.GeometricCohomology.CechProducts

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I J : Type} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
variable {K L P : RSheafComplex R T}

lemma cechBidegreePairing_reindex (U : FinOpenCover T I) (e : I ≃o J)
    (mu : SectionPairing K L P) (a q b t : Nat)
    (x : doubleTerm U K a q) (y : doubleTerm U L b t) :
    CechProducts.reindexTerm U e (P.X (q + t)) (a + b)
      (cechBidegreePairing U mu a q b t x y) =
      cechBidegreePairing (U.reindex e) mu a q b t
        (CechProducts.reindexTerm U e (K.X q) a x)
        (CechProducts.reindexTerm U e (L.X t) b y) := by
  change CechProducts.reindexTerm U e _ _ ((-1 : R) ^ (q * b) • _) =
    (-1 : R) ^ (q * b) • _
  rw [map_smul, CechProducts.orderedPairing_reindex]

theorem cechPairing_reindex (U : FinOpenCover T I) (e : I ≃o J)
    (mu : SectionPairing K L P) (n m : Nat)
    (x : (cech U K).X n) (y : (cech U L).X m) :
    (cechReindexIso U e P).hom.f (n + m) (cechPairing U mu n m x y) =
      cechPairing (U.reindex e) mu n m
        ((cechReindexIso U e K).hom.f n x) ((cechReindexIso U e L).hom.f m y) := by
  have h := CechProducts.total_pairing_ext U
    ((cechPairing U mu n m).compr₂ ((cechReindexIso U e P).hom.f (n + m)).hom)
    ((cechPairing (U.reindex e) mu n m).compl₁₂
      ((cechReindexIso U e K).hom.f n).hom ((cechReindexIso U e L).hom.f m).hom) (by
      intro a q b t ha hb x y
      change (cechReindexIso U e P).hom.f (n + m)
        (cechPairing U mu n m (cechInject U K a q n ha x) (cechInject U L b t m hb y)) =
        cechPairing (U.reindex e) mu n m
          ((cechReindexIso U e K).hom.f n (cechInject U K a q n ha x))
          ((cechReindexIso U e L).hom.f m (cechInject U L b t m hb y))
      erw [cechPairing_inject, CechProducts.reindex_inject,
        CechProducts.reindex_inject, CechProducts.reindex_inject,
        cechPairing_inject, cechBidegreePairing_reindex])
  exact congrArg (fun f => f x y) h

theorem cechReindex_unitCochain (U : FinOpenCover T I) (e : I ≃o J) (A : SectionDGA K) :
    (cechReindexIso U e K).hom.f 0 (cechUnitCochain U A) = cechUnitCochain (U.reindex e) A := by
  rw [cechUnitCochain, CechProducts.reindex_inject]
  apply congrArg (cechInject (U.reindex e) K 0 0 0 rfl)
  funext s
  obtain ⟨s, rfl⟩ := (CechAdditiveComparison.indexReindex e 0).surjective s
  rw [CechProducts.reindexTerm_apply]
  exact A.unit_naturality (eqToHom (CechAdditiveComparison.inter_reindex U e 0 s))

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {K L P : RSheafComplex R T}

theorem cechRestrict_cup (U : FinOpenCover T I) (V : Opens T)
    (mu : SectionPairing K L P) (a b : Nat)
    (x : (cech U K).homology a) (y : (cech U L).homology b) :
    HomologicalComplex.homologyMap (cechRestrict U V P) (a + b) (cechCup U mu a b x y) =
      cechCup (U.restrict V) (mu.restrict V) a b
        (HomologicalComplex.homologyMap (cechRestrict U V K) a x)
        (HomologicalComplex.homologyMap (cechRestrict U V L) b y) :=
  CechProducts.gradedCup_naturality (cechGradedPairing U mu)
    (cechGradedPairing (U.restrict V) (mu.restrict V))
    (cechRestrict U V K) (cechRestrict U V L) (cechRestrict U V P)
    (cechPairing_restrict U V mu) a b x y

theorem cechRestrict_unit (U : FinOpenCover T I) (V : Opens T) (A : SectionDGA K) :
    HomologicalComplex.homologyMap (cechRestrict U V K) 0 (cechHUnit U A) =
      cechHUnit (U.restrict V) (A.restrict V) := by
  rw [cechHUnit, cochainClass_naturality]
  apply congrArg (cochainClass (cech (U.restrict V) (restrictComplex V K)) 0)
  apply Subtype.ext
  exact cechRestrict_unitCochain U V A

lemma cechHMap_degreeTransport {S : TopCat.{0}} {J : Type} [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (V : FinOpenCover S J) {K : RSheafComplex R T}
    {L : RSheafComplex R S} (f : cech U K ⟶ cech V L) {a b : Nat}
    (e : a = b) (x : (cech U K).homology a) :
    HomologicalComplex.homologyMap f b (cechHDegreeTransport U K e x) =
      cechHDegreeTransport V L e (HomologicalComplex.homologyMap f a x) := by
  subst b; rfl

theorem cechRestrict_cupPower (U : FinOpenCover T I) (V : Opens T) (A : SectionDGA K)
    (d : Nat) (x : (cech U K).homology d) (j : Nat) :
    HomologicalComplex.homologyMap (cechRestrict U V K) (j * d) (cechCupPower U A d x j) =
      cechCupPower (U.restrict V) (A.restrict V) d
        (HomologicalComplex.homologyMap (cechRestrict U V K) d x) j := by
  induction j with
  | zero =>
    rw [cechCupPower_zero, cechCupPower_zero, cechHMap_degreeTransport,
      cechRestrict_unit]
  | succ j ih =>
    rw [cechCupPower_succ, cechCupPower_succ, cechHMap_degreeTransport,
      cechRestrict_cup, ih]
    rfl

theorem cechRestrict_cupPowerTwo (U : FinOpenCover T I) (V : Opens T) (A : SectionDGA K)
    (x : (cech U K).homology 2) (j : Nat) :
    HomologicalComplex.homologyMap (cechRestrict U V K) (2 * j) (cechCupPowerTwo U A x j) =
      cechCupPowerTwo (U.restrict V) (A.restrict V)
        (HomologicalComplex.homologyMap (cechRestrict U V K) 2 x) j := by
  rw [cechCupPowerTwo, cechCupPowerTwo, cechHMap_degreeTransport, cechRestrict_cupPower]

variable {J : Type} [Fintype J] [LinearOrder J]

theorem cechReindex_cup (U : FinOpenCover T I) (e : I ≃o J)
    (mu : SectionPairing K L P) (a b : Nat)
    (x : (cech U K).homology a) (y : (cech U L).homology b) :
    HomologicalComplex.homologyMap (cechReindexIso U e P).hom (a + b) (cechCup U mu a b x y) =
      cechCup (U.reindex e) mu a b
        (HomologicalComplex.homologyMap (cechReindexIso U e K).hom a x)
        (HomologicalComplex.homologyMap (cechReindexIso U e L).hom b y) :=
  CechProducts.gradedCup_naturality (cechGradedPairing U mu)
    (cechGradedPairing (U.reindex e) mu)
    (cechReindexIso U e K).hom (cechReindexIso U e L).hom (cechReindexIso U e P).hom
    (cechPairing_reindex U e mu) a b x y

theorem cechReindex_unit (U : FinOpenCover T I) (e : I ≃o J) (A : SectionDGA K) :
    HomologicalComplex.homologyMap (cechReindexIso U e K).hom 0 (cechHUnit U A) =
      cechHUnit (U.reindex e) A := by
  rw [cechHUnit, cochainClass_naturality]
  apply congrArg (cochainClass (cech (U.reindex e) K) 0)
  apply Subtype.ext
  exact cechReindex_unitCochain U e A

theorem cechReindex_cupPower (U : FinOpenCover T I) (e : I ≃o J) (A : SectionDGA K)
    (d : Nat) (x : (cech U K).homology d) (j : Nat) :
    HomologicalComplex.homologyMap (cechReindexIso U e K).hom (j * d) (cechCupPower U A d x j) =
      cechCupPower (U.reindex e) A d
        (HomologicalComplex.homologyMap (cechReindexIso U e K).hom d x) j := by
  induction j with
  | zero =>
    rw [cechCupPower_zero, cechCupPower_zero, cechHMap_degreeTransport, cechReindex_unit]
  | succ j ih =>
    rw [cechCupPower_succ, cechCupPower_succ, cechHMap_degreeTransport, cechReindex_cup, ih]

theorem cechReindex_cupPowerTwo (U : FinOpenCover T I) (e : I ≃o J) (A : SectionDGA K)
    (x : (cech U K).homology 2) (j : Nat) :
    HomologicalComplex.homologyMap (cechReindexIso U e K).hom (2 * j) (cechCupPowerTwo U A x j) =
      cechCupPowerTwo (U.reindex e) A
        (HomologicalComplex.homologyMap (cechReindexIso U e K).hom 2 x) j := by
  rw [cechCupPowerTwo, cechCupPowerTwo, cechHMap_degreeTransport, cechReindex_cupPower]

end Projective.GeometricCohomology


section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace
  TopCat.Presheaf
namespace Projective.GeometricCohomology.CechCoefficients
variable {R B : Type} [CommRing R] [CommRing B] (rho : R →+* B) (T : TopCat.{0})
abbrev res := ModuleCat.restrictScalars rho
abbrev forgetSheaf : RSheaf B T ⥤ RSheaf R T :=
    sheafCompose (Opens.grothendieckTopology T) (res rho)
instance : (forgetSheaf rho T).Additive where
  map_add := by intros; rfl
abbrev forgetComplex := (forgetSheaf rho T).mapHomologicalComplex (ComplexShape.up Nat)
abbrev resComplex := (res rho).mapHomologicalComplex (ComplexShape.up Nat)

def stalkIso (M : RSheaf B T) (x : T) :
    (stalkFunctor (ModuleCat R) x).obj ((forgetSheaf rho T).obj M).obj ≅
      (res rho).obj ((stalkFunctor (ModuleCat B) x).obj M.obj) :=
  (preservesColimitIso (res rho) ((OpenNhds.inclusion x).op ⋙ M.obj)).symm

@[reassoc (attr := simp)] theorem germ_stalkIso (M : RSheaf B T) (V : Opens T)
    (x : T) (hx : x ∈ V) :
    germ ((forgetSheaf rho T).obj M).obj V x hx ≫ (stalkIso rho T M x).hom =
      (res rho).map (germ M.obj V x hx) := by
  exact ι_preservesColimitIso_inv (res rho) ((OpenNhds.inclusion x).op ⋙ M.obj) (op ⟨V, hx⟩)

@[reassoc] theorem stalkIso_naturality {M N : RSheaf B T} (f : M ⟶ N) (x : T) :
    (stalkFunctor (ModuleCat R) x).map ((forgetSheaf rho T).map f).hom ≫
        (stalkIso rho T N x).hom =
      (stalkIso rho T M x).hom ≫ (res rho).map ((stalkFunctor (ModuleCat B) x).map f.hom) := by
  apply stalk_hom_ext
  intro V hx
  rw [stalkFunctor_map_germ_assoc, germ_stalkIso]
  rw [germ_stalkIso_assoc, ← Functor.map_comp]
  rw [stalkFunctor_map_germ]
  rfl

open Classical in
def skyscraperSectionIso (x : T) (A : ModuleCat B) (V : Opens T) :
    (skyscraperSheaf x ((res rho).obj A)).obj.obj (op V) ≅
      ((forgetSheaf rho T).obj (skyscraperSheaf x A)).obj.obj (op V) := by
  by_cases h : x ∈ V
  · exact eqToIso (ite_eq_left h) ≪≫
      ((res rho).mapIso (eqToIso (ite_eq_left h))).symm
  · exact eqToIso (ite_eq_right h) ≪≫ (PreservesTerminal.iso (res rho)).symm ≪≫
      ((res rho).mapIso (eqToIso (ite_eq_right h))).symm

open Classical in
def skyscraperIso (x : T) (A : ModuleCat B) :
    skyscraperSheaf x ((res rho).obj A) ≅ (forgetSheaf rho T).obj (skyscraperSheaf x A) := by
  apply (fullyFaithfulSheafToPresheaf _ _).preimageIso
  refine NatIso.ofComponents (fun V => skyscraperSectionIso rho T x A V.unop) ?_
  intro V W i
  by_cases h : x ∈ W.unop
  · have hV : x ∈ V.unop := i.unop.le h
    dsimp [skyscraperSectionIso, forgetSheaf, sheafCompose, skyscraperSheaf,
      skyscraperPresheaf]
    simp only [h, hV, dite_true, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
      Functor.mapIso_inv, eqToIso.inv, eqToHom_map, eqToHom_trans, Category.assoc,
      eqToHom_trans_assoc]
  · have hz : IsZero ((res rho).obj (⊤_ (ModuleCat B))) :=
      (res rho).map_isZero (show IsTerminal (⊤_ (ModuleCat B)) from terminalIsTerminal).isZero
    have hz' : IsZero ((res rho).obj (if x ∈ W.unop then A else ⊤_ (ModuleCat B))) := by
      simpa only [ite_eq_right h] using hz
    exact hz'.eq_of_tgt _ _

instance : (forgetSheaf rho T).IsRightAdjoint :=
  (CategoryTheory.Sheaf.adjunction (Opens.grothendieckTopology T)
    (ModuleCat.extendRestrictScalarsAdj rho)).isRightAdjoint

open Classical in
def stepIso (M : RSheaf B T) :
    (Godement.stalkProduct (ModuleCat R) T).obj ((forgetSheaf rho T).obj M) ≅
      (forgetSheaf rho T).obj ((Godement.stalkProduct (ModuleCat B) T).obj M) :=
  Pi.mapIso (fun x : T =>
    (skyscraperSheafFunctor x).mapIso (stalkIso rho T M x) ≪≫
      skyscraperIso rho T x ((stalkFunctor (ModuleCat B) x).obj M.obj)) ≪≫
    (asIso (piComparison (forgetSheaf rho T) (fun x : T =>
      skyscraperSheaf x ((stalkFunctor (ModuleCat B) x).obj M.obj)))).symm

open Classical in
@[reassoc (attr := simp)] theorem stepIso_projection (M : RSheaf B T) (x : T) :
    (stepIso rho T M).hom ≫ (forgetSheaf rho T).map
      (Pi.π (fun y : T => skyscraperSheaf y
        ((stalkFunctor (ModuleCat B) y).obj M.obj)) x) =
    Pi.π (fun y : T => skyscraperSheaf y
      ((stalkFunctor (ModuleCat R) y).obj ((forgetSheaf rho T).obj M).obj)) x ≫
      (skyscraperSheafFunctor x).map (stalkIso rho T M x).hom ≫
        (skyscraperIso rho T x ((stalkFunctor (ModuleCat B) x).obj M.obj)).hom := by
  simp [stepIso, Godement.stalkFamily, Category.assoc]

open Classical in
@[reassoc (attr := simp)] theorem skyscraperIso_evaluation (x : T) (A : ModuleCat B)
    (V : Opens T) (hx : x ∈ V) :
    (skyscraperIso rho T x A).hom.hom.app (op V) ≫
      (res rho).map (eqToHom (ite_eq_left hx)) = eqToHom (ite_eq_left hx) := by
  simp [skyscraperIso, skyscraperSectionIso, hx, eqToHom_map]

@[reassoc (attr := simp)] theorem stepIso_evaluation (M : RSheaf B T)
    (V : Opens T) (x : T) (hx : x ∈ V) :
    (stepIso rho T M).hom.hom.app (op V) ≫
        (res rho).map (Godement.stalkProductEvaluation M V x hx) =
      Godement.stalkProductEvaluation ((forgetSheaf rho T).obj M) V x hx ≫
        (stalkIso rho T M x).hom := by
  classical
  have hp := congrArg (fun f => f.hom.app (op V)) (stepIso_projection rho T M x)
  change (stepIso rho T M).hom.hom.app (op V) ≫
    (res rho).map ((Pi.π (fun y : T => skyscraperSheaf y
      ((stalkFunctor (ModuleCat B) y).obj M.obj)) x).hom.app (op V)) =
    (Pi.π (fun y : T => skyscraperSheaf y
      ((stalkFunctor (ModuleCat R) y).obj ((forgetSheaf rho T).obj M).obj)) x).hom.app (op V) ≫
    ((skyscraperSheafFunctor x).map (stalkIso rho T M x).hom).hom.app (op V) ≫
    (skyscraperIso rho T x ((stalkFunctor (ModuleCat B) x).obj M.obj)).hom.hom.app (op V) at hp
  dsimp only [Godement.stalkProductEvaluation]
  change _ ≫ ((forgetSheaf rho T).map
    (Pi.π (fun y : T => skyscraperSheaf y ((stalkFunctor (ModuleCat B) y).obj M.obj)) x)).hom.app
      (op V) ≫ (res rho).map (eqToHom (ite_eq_left hx)) = _
  erw [← Category.assoc, hp, Category.assoc, Category.assoc,
    skyscraperIso_evaluation rho T x _ V hx]
  simp [skyscraperSheafFunctor, SkyscraperPresheafFunctor.map', hx, Category.assoc]

theorem forgetProduct_hom_ext {A : RSheaf R T} {M : RSheaf B T}
    {f g : A ⟶ (forgetSheaf rho T).obj ((Godement.stalkProduct (ModuleCat B) T).obj M)}
    (h : ∀ (V : Opens T) (x : T) (hx : x ∈ V),
      f.hom.app (op V) ≫ (res rho).map (Godement.stalkProductEvaluation M V x hx) =
      g.hom.app (op V) ≫ (res rho).map (Godement.stalkProductEvaluation M V x hx)) : f = g := by
  classical
  apply (cancel_mono (piComparison (forgetSheaf rho T) (fun x : T =>
    skyscraperSheaf x ((stalkFunctor (ModuleCat B) x).obj M.obj)))).mp
  apply Pi.hom_ext
  intro x
  simp only [Category.assoc, piComparison_comp_π]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  induction V with | op V =>
  by_cases hx : x ∈ V
  · apply (cancel_mono ((res rho).map (eqToHom (ite_eq_left hx)))).mp
    exact h V x hx
  · have hz : IsZero ((res rho).obj (⊤_ (ModuleCat B))) :=
      (res rho).map_isZero (show IsTerminal (⊤_ (ModuleCat B)) from terminalIsTerminal).isZero
    have hz' : IsZero ((res rho).obj (if x ∈ V then
        (stalkFunctor (ModuleCat B) x).obj M.obj else ⊤_ (ModuleCat B))) := by
      simpa only [ite_eq_right hx] using hz
    exact hz'.eq_of_tgt _ _

@[reassoc] theorem stepIso_naturality {M N : RSheaf B T} (f : M ⟶ N) :
    (Godement.stalkProduct (ModuleCat R) T).map ((forgetSheaf rho T).map f) ≫
        (stepIso rho T N).hom =
      (stepIso rho T M).hom ≫ (forgetSheaf rho T).map
        ((Godement.stalkProduct (ModuleCat B) T).map f) := by
  apply forgetProduct_hom_ext rho T
  intro V x hx
  change (((Godement.stalkProduct (ModuleCat R) T).map
    ((forgetSheaf rho T).map f)).hom.app (op V) ≫ (stepIso rho T N).hom.hom.app (op V)) ≫
    (res rho).map (Godement.stalkProductEvaluation N V x hx) =
    ((stepIso rho T M).hom.hom.app (op V) ≫
      (res rho).map (((Godement.stalkProduct (ModuleCat B) T).map f).hom.app (op V))) ≫
        (res rho).map (Godement.stalkProductEvaluation N V x hx)
  rw [Category.assoc, stepIso_evaluation, ← Category.assoc,
    Godement.stalkProductEvaluation_map, Category.assoc, stalkIso_naturality,
    ← Category.assoc, ← stepIso_evaluation]
  simpa only [Category.assoc, Functor.map_comp] using
    congrArg (fun k => (stepIso rho T M).hom.hom.app (op V) ≫ (res rho).map k)
      (Godement.stalkProductEvaluation_map f V x hx).symm

@[reassoc] theorem stepIso_unit (M : RSheaf B T) :
    (Godement.unit T).app ((forgetSheaf rho T).obj M) ≫ (stepIso rho T M).hom =
      (forgetSheaf rho T).map ((Godement.unit T).app M) := by
  apply forgetProduct_hom_ext rho T
  intro V x hx
  change (((Godement.unit T).app ((forgetSheaf rho T).obj M)).hom.app (op V) ≫
      (stepIso rho T M).hom.hom.app (op V)) ≫
      (res rho).map (Godement.stalkProductEvaluation M V x hx) =
    (res rho).map (((Godement.unit T).app M).hom.app (op V)) ≫
      (res rho).map (Godement.stalkProductEvaluation M V x hx)
  rw [Category.assoc, stepIso_evaluation, ← Category.assoc,
    Godement.unit_stalkProductEvaluation, germ_stalkIso, ← Functor.map_comp,
    Godement.unit_stalkProductEvaluation]

def step : forgetSheaf rho T ⋙ Godement.stalkProduct (ModuleCat R) T ≅
    Godement.stalkProduct (ModuleCat B) T ⋙ forgetSheaf rho T :=
  NatIso.ofComponents (stepIso rho T) (fun f => stepIso_naturality rho T f)

abbrev iterateComparison (n : Nat) :=
  Godement.MonadResolution.iterateComparison
    (Godement.stalkMonad (ModuleCat B) T) (Godement.stalkMonad (ModuleCat R) T)
    (forgetSheaf rho T) (step rho T).hom n

instance iterateComparison_isIso (n : Nat) (M : RSheaf B T) :
    IsIso ((iterateComparison rho T n).app M) := by
  induction n with
  | zero => change IsIso (𝟙 _); infer_instance
  | succ n ih =>
    change IsIso ((Godement.stalkProduct (ModuleCat R) T).map
      ((iterateComparison rho T n).app M) ≫
      (stepIso rho T ((Godement.MonadResolution.iterate
        (Godement.stalkMonad (ModuleCat B) T) n).obj M)).hom)
    infer_instance

def iterateIso (n : Nat) :
    forgetSheaf rho T ⋙ Godement.MonadResolution.iterate
      (Godement.stalkMonad (ModuleCat R) T) n ≅
    Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat B) T) n ⋙
      forgetSheaf rho T :=
  NatIso.ofComponents (fun (M : RSheaf B T) => by
    letI := iterateComparison_isIso rho T n M
    exact asIso ((iterateComparison rho T n).app M))
    (fun f => (iterateComparison rho T n).naturality f)

theorem monad_unit (M : RSheaf B T) :
    (Godement.stalkMonad (ModuleCat R) T).η.app ((forgetSheaf rho T).obj M) ≫
        (step rho T).hom.app M =
      (forgetSheaf rho T).map ((Godement.stalkMonad (ModuleCat B) T).η.app M) := by
  change (Godement.adjunction (ModuleCat R) T).unit.app _ ≫ _ =
    (forgetSheaf rho T).map ((Godement.adjunction (ModuleCat B) T).unit.app _)
  rw [Godement.adjunction_unit, Godement.adjunction_unit]
  exact stepIso_unit rho T M

@[reassoc] theorem iterate_coface (n : Nat) (i : Fin (n + 1)) (M : RSheaf B T) :
    (Godement.MonadResolution.coface (Godement.stalkMonad (ModuleCat R) T) n i).app
        ((forgetSheaf rho T).obj M) ≫ (iterateIso rho T (n + 1)).hom.app M =
      (iterateIso rho T n).hom.app M ≫ (forgetSheaf rho T).map
        ((Godement.MonadResolution.coface (Godement.stalkMonad (ModuleCat B) T) n i).app M) :=
  Godement.MonadResolution.iterateComparison_coface
    (Godement.stalkMonad (ModuleCat B) T) (Godement.stalkMonad (ModuleCat R) T)
    (forgetSheaf rho T) (step rho T).hom (monad_unit rho T) n i M

@[reassoc] theorem iterate_differential (n : Nat) (M : RSheaf B T) :
    (Godement.MonadResolution.differential (Godement.stalkMonad (ModuleCat R) T) n).app
        ((forgetSheaf rho T).obj M) ≫ (iterateIso rho T (n + 1)).hom.app M =
      (iterateIso rho T n).hom.app M ≫ (forgetSheaf rho T).map
        ((Godement.MonadResolution.differential (Godement.stalkMonad (ModuleCat B) T) n).app M) :=
  Godement.MonadResolution.iterateComparison_differential
    (Godement.stalkMonad (ModuleCat B) T) (Godement.stalkMonad (ModuleCat R) T)
    (forgetSheaf rho T) (step rho T).hom (monad_unit rho T) n M

def resolutionIso (M : RSheaf B T) :
    Godement.resolution ((forgetSheaf rho T).obj M) ≅
      (forgetComplex rho T).obj (Godement.resolution M) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n =>
    asIso ((iterateComparison rho T (n + 1)).app M)) ?_
  intro n m hnm
  obtain rfl : n + 1 = m := hnm
  dsimp only [Godement.resolution, Godement.MonadResolution.complex,
    forgetComplex, Functor.mapHomologicalComplex]
  erw [CochainComplex.of_d, CochainComplex.of_d]
  exact (iterate_differential rho T (n + 1) M).symm

def sectionResolutionIso (M : RSheaf B T) :
    (sectionResolutionFunctor R T).obj ((forgetSheaf rho T).obj M) ≅
      (resComplex rho).obj ((sectionResolutionFunctor B T).obj M) :=
  ((rSections R T).mapHomologicalComplex (ComplexShape.up Nat)).mapIso (resolutionIso rho T M)

def sectionResolution : forgetSheaf rho T ⋙ sectionResolutionFunctor R T ≅
    sectionResolutionFunctor B T ⋙ resComplex rho :=
  NatIso.ofComponents (sectionResolutionIso rho T) (by
    intro M N f
    ext n : 1
    change (rSections R T).map
      ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T)
        (n + 1)).map ((forgetSheaf rho T).map f)) ≫
      (rSections R T).map ((iterateComparison rho T (n + 1)).app N) =
      (rSections R T).map ((iterateComparison rho T (n + 1)).app M) ≫
      (rSections R T).map ((forgetSheaf rho T).map
        ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat B) T)
          (n + 1)).map f))
    simp only [← Functor.map_comp]
    exact congrArg ((rSections R T).map) ((iterateComparison rho T (n + 1)).naturality f))

end Projective.GeometricCohomology.CechCoefficients

end

section

open CategoryTheory CategoryTheory.Limits
namespace Projective.GeometricCohomology.CechCoefficientTotal
variable {R : Type} [CommRing R]
theorem totalInject_d
    (B : HomologicalComplex₂ (ModuleCat R) (ComplexShape.up Nat) (ComplexShape.up Nat))
    (a q n : Nat) (h : a + q = n) :
    B.ιTotal (ComplexShape.up Nat) a q n h ≫ (B.total (ComplexShape.up Nat)).d n (n + 1) =
      (B.d a (a + 1)).f q ≫ B.ιTotal (ComplexShape.up Nat) (a + 1) q (n + 1) (by
        change a + 1 + q = n + 1
        omega) +
      (-1 : Int) ^ a • ((B.X a).d q (q + 1) ≫
        B.ιTotal (ComplexShape.up Nat) a (q + 1) (n + 1) (by
          change a + (q + 1) = n + 1
          omega)) := by
  change _ ≫ (B.D₁ _ _ _ + B.D₂ _ _ _) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ _ (show a + 1 = a + 1 from rfl) q (n + 1) (by
        change a + 1 + q = n + 1
        omega),
    HomologicalComplex₂.d₂_eq _ _ a (show q + 1 = q + 1 from rfl) (n + 1) (by
          change a + (q + 1) = n + 1
          omega)]
  change (1 : Intˣ) • _ + (-1 : Intˣ) ^ a • _ = _
  simp only [one_smul, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

variable {B : Type} [CommRing B] (rho : R →+* B)
abbrev res := ModuleCat.restrictScalars rho
abbrev resComplex := (res rho).mapHomologicalComplex (ComplexShape.up Nat)
abbrev mapBi (C : HomologicalComplex₂ (ModuleCat B) (ComplexShape.up Nat)
    (ComplexShape.up Nat)) : HomologicalComplex₂ (ModuleCat R)
    (ComplexShape.up Nat) (ComplexShape.up Nat) :=
    ((resComplex rho).mapHomologicalComplex (ComplexShape.up Nat)).obj C

def totalDegreeIso (C : HomologicalComplex₂ (ModuleCat B) (ComplexShape.up Nat)
    (ComplexShape.up Nat)) (n : Nat) :
    ((mapBi rho C).total (ComplexShape.up Nat)).X n ≅
      (res rho).obj ((C.total (ComplexShape.up Nat)).X n) :=
  (PreservesCoproduct.iso (res rho) (C.toGradedObject.mapObjFun
    (ComplexShape.π (ComplexShape.up Nat) (ComplexShape.up Nat) (ComplexShape.up Nat)) n)).symm

@[reassoc (attr := simp)] theorem inject_totalDegreeIso
    (C : HomologicalComplex₂ (ModuleCat B) (ComplexShape.up Nat) (ComplexShape.up Nat))
    (a q n : Nat) (h : a + q = n) :
    (mapBi rho C).ιTotal (ComplexShape.up Nat) a q n h ≫ (totalDegreeIso rho C n).hom =
      (res rho).map (C.ιTotal (ComplexShape.up Nat) a q n h) := by
  exact ι_comp_sigmaComparison (res rho) (C.toGradedObject.mapObjFun
    (ComplexShape.π (ComplexShape.up Nat) (ComplexShape.up Nat) (ComplexShape.up Nat)) n)
    ⟨(a, q), h⟩

def totalIso (C : HomologicalComplex₂ (ModuleCat B) (ComplexShape.up Nat)
    (ComplexShape.up Nat)) :
    (mapBi rho C).total (ComplexShape.up Nat) ≅
      (resComplex rho).obj (C.total (ComplexShape.up Nat)) := by
  refine HomologicalComplex.Hom.isoOfComponents (totalDegreeIso rho C) ?_
  intro n m hnm
  obtain rfl : n + 1 = m := hnm
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q h
  rw [← Category.assoc, inject_totalDegreeIso]
  change (res rho).map (C.ιTotal _ a q n h) ≫
    (res rho).map ((C.total (ComplexShape.up Nat)).d n (n + 1)) = _
  rw [← Functor.map_comp, totalInject_d, Functor.map_add, Functor.map_zsmul,
    Functor.map_comp, Functor.map_comp]
  symm
  rw [← Category.assoc, totalInject_d]
  simp only [Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc,
    inject_totalDegreeIso]
  rfl

@[reassoc (attr := simp)] theorem inject_totalIso
    (C : HomologicalComplex₂ (ModuleCat B) (ComplexShape.up Nat) (ComplexShape.up Nat))
    (a q n : Nat) (h : a + q = n) :
    (mapBi rho C).ιTotal (ComplexShape.up Nat) a q n h ≫ (totalIso rho C).hom.f n =
      (res rho).map (C.ιTotal (ComplexShape.up Nat) a q n h) :=
  inject_totalDegreeIso rho C a q n h

theorem totalIso_naturality
    {C D : HomologicalComplex₂ (ModuleCat B) (ComplexShape.up Nat) (ComplexShape.up Nat)}
    (f : C ⟶ D) :
    HomologicalComplex₂.total.map
        (((resComplex rho).mapHomologicalComplex (ComplexShape.up Nat)).map f)
        (ComplexShape.up Nat) ≫ (totalIso rho D).hom =
      (totalIso rho C).hom ≫ (resComplex rho).map
        (HomologicalComplex₂.total.map f (ComplexShape.up Nat)) := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q h
  simp only [HomologicalComplex.comp_f, ← Category.assoc]
  rw [HomologicalComplex₂.ιTotal_map, Category.assoc, inject_totalIso,
    inject_totalIso]
  change (res rho).map ((f.f a).f q) ≫ (res rho).map
      (D.ιTotal (ComplexShape.up Nat) a q n h) =
    (res rho).map (C.ιTotal (ComplexShape.up Nat) a q n h) ≫
      (res rho).map ((HomologicalComplex₂.total.map f (ComplexShape.up Nat)).f n)
  simp only [← Functor.map_comp, HomologicalComplex₂.ιTotal_map]

end Projective.GeometricCohomology.CechCoefficientTotal

end

section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
namespace Projective.GeometricCohomology.CechCoefficients
variable {R B : Type} [CommRing R] [CommRing B] (rho : R →+* B) (T : TopCat.{0})

def godementBicomplexIso (K : RSheafComplex B T) :
    godementBicomplex ((forgetComplex rho T).obj K) ≅
      CechCoefficientTotal.mapBi rho (godementBicomplex K) :=
  (HomologicalComplex₂.flipFunctor _ _ _).mapIso
    ((NatIso.mapHomologicalComplex (sectionResolution rho T) (ComplexShape.up Nat)).app K)

def rGammaIso (K : RSheafComplex B T) :
    RGamma ((forgetComplex rho T).obj K) ≅ (resComplex rho).obj (RGamma K) :=
  HomologicalComplex₂.total.mapIso (godementBicomplexIso rho T K) (ComplexShape.up Nat) ≪≫
    CechCoefficientTotal.totalIso rho (godementBicomplex K)

def homologyRestrictionIso (C : CochainComplex (ModuleCat B) Nat) (n : Nat) :
    ((resComplex rho).obj C).homology n ≅ (res rho).obj (C.homology n) :=
  (C.sc n).mapHomologyIso (res rho)

def hyperHRestrictionIso (K : RSheafComplex B T) (n : Nat) :
    HyperH ((forgetComplex rho T).obj K) n ≅ (res rho).obj (HyperH K n) :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up Nat) n).mapIso
  (rGammaIso rho T K) ≪≫
    homologyRestrictionIso rho (RGamma K) n

def resolution : forgetSheaf rho T ⋙
      Godement.MonadResolution.complexFunctor (Godement.stalkMonad (ModuleCat R) T) ≅
    Godement.MonadResolution.complexFunctor (Godement.stalkMonad (ModuleCat B) T) ⋙
      forgetComplex rho T :=
  NatIso.ofComponents (resolutionIso rho T) (by
    intro M N f
    ext n : 1
    exact (iterateComparison rho T (n + 1)).naturality f)

end Projective.GeometricCohomology.CechCoefficients

end

section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace
open scoped BigOperators
namespace Projective.GeometricCohomology.CechCoefficients
variable {R B : Type} [CommRing R] [CommRing B] (rho : R →+* B) {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I] (U : FinOpenCover T I)

def orderedTermIso (M : RSheaf B T) (a : Nat) :
    (OrderedSections.functor U a).obj ((forgetSheaf rho T).obj M) ≅
      (res rho).obj ((OrderedSections.functor U a).obj M) := by
  let e : (OrderedSections.functor U a).obj ((forgetSheaf rho T).obj M) ≃ₗ[R]
      (res rho).obj ((OrderedSections.functor U a).obj M) :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.toModuleIso

@[reassoc] theorem orderedTerm_naturality {M N : RSheaf B T} (f : M ⟶ N) (a : Nat) :
    OrderedSections.map U ((forgetSheaf rho T).map f) a ≫ (orderedTermIso rho U N a).hom =
      (orderedTermIso rho U M a).hom ≫ (res rho).map (OrderedSections.map U f a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext J
  rfl

@[reassoc] theorem orderedTerm_delta (M : RSheaf B T) (a : Nat) :
    OrderedSections.delta U ((forgetSheaf rho T).obj M) a ≫
        (orderedTermIso rho U M (a + 1)).hom =
      (orderedTermIso rho U M a).hom ≫ (res rho).map (OrderedSections.delta U M a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext J
  change (∑ i : J.val.val,
    rho (FiniteOrderedCech.sign R J.val.val i.val) •
      OrderedSections.restrict U M (J.face_subset i) (z (J.face i))) =
    ∑ i : J.val.val, FiniteOrderedCech.sign B J.val.val i.val •
      OrderedSections.restrict U M (J.face_subset i) (z (J.face i))
  simp only [FiniteOrderedCech.sign, map_pow, _root_.map_neg, map_one]

def orderedComplexIso (M : RSheaf B T) :
    OrderedSections.complex U ((forgetSheaf rho T).obj M) ≅
      (resComplex rho).obj (OrderedSections.complex U M) := by
  refine HomologicalComplex.Hom.isoOfComponents (orderedTermIso rho U M) ?_
  intro a b hab
  obtain rfl : a + 1 = b := hab
  dsimp only [OrderedSections.complex, resComplex, Functor.mapHomologicalComplex]
  erw [CochainComplex.of_d, CochainComplex.of_d]
  exact (orderedTerm_delta rho U M a).symm

def orderedComplex : forgetSheaf rho T ⋙ OrderedSections.complexFunctor U ≅
    OrderedSections.complexFunctor U ⋙ resComplex rho :=
  NatIso.ofComponents (orderedComplexIso rho U) (by
    intro M N f
    ext a : 1
    exact orderedTerm_naturality rho U f a)

def cechBicomplexIso (K : RSheafComplex B T) :
    cechBicomplex U ((forgetComplex rho T).obj K) ≅
      CechCoefficientTotal.mapBi rho (cechBicomplex U K) :=
  (HomologicalComplex₂.flipFunctor _ _ _).mapIso
    ((NatIso.mapHomologicalComplex (orderedComplex rho U) (ComplexShape.up Nat)).app K)

def cechIso (K : RSheafComplex B T) :
    cech U ((forgetComplex rho T).obj K) ≅ (resComplex rho).obj (cech U K) :=
  HomologicalComplex₂.total.mapIso (cechBicomplexIso rho U K) (ComplexShape.up Nat) ≪≫
    CechCoefficientTotal.totalIso rho (cechBicomplex U K)

def orderedTerm (a : Nat) :
    forgetSheaf rho T ⋙ OrderedSections.functor U a ≅
      OrderedSections.functor U a ⋙ res rho :=
  NatIso.ofComponents (fun M => orderedTermIso rho U M a)
    (fun f => orderedTerm_naturality rho U f a)

end Projective.GeometricCohomology.CechCoefficients

end

section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
namespace Projective.GeometricCohomology.CechCoefficients
variable {R B : Type} [CommRing R] [CommRing B] (rho : R →+* B) {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I] (U : FinOpenCover T I)

def coverResolution (a : Nat) :
    forgetSheaf rho T ⋙
      (Godement.MonadResolution.complexFunctor (Godement.stalkMonad (ModuleCat R) T) ⋙
        (OrderedSections.functor U a).mapHomologicalComplex (ComplexShape.up Nat)) ≅
    (Godement.MonadResolution.complexFunctor (Godement.stalkMonad (ModuleCat B) T) ⋙
        (OrderedSections.functor U a).mapHomologicalComplex (ComplexShape.up Nat)) ⋙
      resComplex rho :=
  isoWhiskerRight (resolution rho T)
      ((OrderedSections.functor U a).mapHomologicalComplex (ComplexShape.up Nat)) ≪≫
    isoWhiskerLeft (Godement.MonadResolution.complexFunctor (Godement.stalkMonad (ModuleCat B) T))
      (NatIso.mapHomologicalComplex (orderedTerm rho U a) (ComplexShape.up Nat))

def resolvedColumnIso (K : RSheafComplex B T) (a : Nat) :
    resolvedColumn U ((forgetComplex rho T).obj K) a ≅
      CechCoefficientTotal.mapBi rho (resolvedColumn U K a) :=
  (HomologicalComplex₂.flipFunctor _ _ _).mapIso
    ((NatIso.mapHomologicalComplex (coverResolution rho U a) (ComplexShape.up Nat)).app K)

@[reassoc] theorem resolvedColumn_delta (K : RSheafComplex B T) (a : Nat) :
    (resolvedColumnIso rho U K a).hom ≫
        ((resComplex rho).mapHomologicalComplex (ComplexShape.up Nat)).map (resolvedDelta U K a) =
      resolvedDelta U ((forgetComplex rho T).obj K) a ≫
        (resolvedColumnIso rho U K (a + 1)).hom := by
  ext r q : 2
  change (OrderedSections.map U ((iterateIso rho T (r + 1)).hom.app (K.X q)) a ≫
      (orderedTermIso rho U
        ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat B) T) (r + 1)).obj
          (K.X q)) a).hom) ≫
      (res rho).map (OrderedSections.delta U _ a) =
    OrderedSections.delta U _ a ≫
      (OrderedSections.map U ((iterateIso rho T (r + 1)).hom.app (K.X q)) (a + 1) ≫
        (orderedTermIso rho U _ (a + 1)).hom)
  rw [Category.assoc, ← orderedTerm_delta]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ (orderedTermIso rho U
      ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat B) T) (r + 1)).obj
        (K.X q)) (a + 1)).hom)
      (OrderedSections.delta_map (R := R) U
        ((iterateIso rho T (r + 1)).hom.app (K.X q)) a)).trans (Category.assoc _ _ _))

def resolvedTotalIso (K : RSheafComplex B T) (a : Nat) :
    (resolvedColumn U ((forgetComplex rho T).obj K) a).total (ComplexShape.up Nat) ≅
      (resComplex rho).obj ((resolvedColumn U K a).total (ComplexShape.up Nat)) :=
  HomologicalComplex₂.total.mapIso (resolvedColumnIso rho U K a) (ComplexShape.up Nat) ≪≫
    CechCoefficientTotal.totalIso rho (resolvedColumn U K a)

def tripleBicomplexIso (K : RSheafComplex B T) :
    tripleBicomplex U ((forgetComplex rho T).obj K) ≅
      CechCoefficientTotal.mapBi rho (tripleBicomplex U K) := by
  refine HomologicalComplex.Hom.isoOfComponents (resolvedTotalIso rho U K) ?_
  intro a b hab
  obtain rfl : a + 1 = b := hab
  have hd (S : Type) [CommRing S] (L : RSheafComplex S T) :
      (tripleBicomplex U L).d a (a + 1) =
        HomologicalComplex₂.total.map (resolvedDelta U L a) (ComplexShape.up Nat) := by
    dsimp only [tripleBicomplex, CochainComplex.of]
    erw [CochainComplex.of_d]
  change (resolvedTotalIso rho U K a).hom ≫
      (resComplex rho).map ((tripleBicomplex U K).d a (a + 1)) =
    (tripleBicomplex U ((forgetComplex rho T).obj K)).d a (a + 1) ≫
      (resolvedTotalIso rho U K (a + 1)).hom
  rw [hd, hd]
  change (HomologicalComplex₂.total.map (resolvedColumnIso rho U K a).hom _ ≫
      (CechCoefficientTotal.totalIso rho (resolvedColumn U K a)).hom) ≫
      (resComplex rho).map (HomologicalComplex₂.total.map (resolvedDelta U K a) _) =
    HomologicalComplex₂.total.map (resolvedDelta U ((forgetComplex rho T).obj K) a) _ ≫
      (HomologicalComplex₂.total.map (resolvedColumnIso rho U K (a + 1)).hom _ ≫
        (CechCoefficientTotal.totalIso rho (resolvedColumn U K (a + 1))).hom)
  rw [Category.assoc, ← CechCoefficientTotal.totalIso_naturality, ← Category.assoc,
    ← HomologicalComplex₂.total.map_comp, resolvedColumn_delta,
    HomologicalComplex₂.total.map_comp, Category.assoc]

def tripleIso (K : RSheafComplex B T) :
    cechGodement U ((forgetComplex rho T).obj K) ≅
      (resComplex rho).obj (cechGodement U K) :=
  HomologicalComplex₂.total.mapIso (tripleBicomplexIso rho U K) (ComplexShape.up Nat) ≪≫
    CechCoefficientTotal.totalIso rho (tripleBicomplex U K)

end Projective.GeometricCohomology.CechCoefficients

end

section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
namespace Projective.GeometricCohomology.CechCoefficients
variable {R B : Type} [CommRing R] [CommRing B] (rho : R →+* B) {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I] (U : FinOpenCover T I)

@[reassoc (attr := simp)] theorem cechIso_inject (K : RSheafComplex B T)
    (a q n : Nat) (h : a + q = n) :
    cechInject U ((forgetComplex rho T).obj K) a q n h ≫ (cechIso rho U K).hom.f n =
      (orderedTermIso rho U (K.X q) a).hom ≫ (res rho).map (cechInject U K a q n h) := by
  unfold cechInject
  change _ ≫ ((HomologicalComplex₂.total.map (cechBicomplexIso rho U K).hom _).f n ≫
    (CechCoefficientTotal.totalIso rho (cechBicomplex U K)).hom.f n) = _
  rw [← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc,
    CechCoefficientTotal.inject_totalIso]
  rfl

@[reassoc (attr := simp)] theorem rGammaIso_inject (K : RSheafComplex B T)
    (r q n : Nat) (h : r + q = n) :
    rgInject ((forgetComplex rho T).obj K) r q n h ≫ (rGammaIso rho T K).hom.f n =
      (rSections R T).map ((iterateIso rho T (r + 1)).hom.app (K.X q)) ≫
        (res rho).map (rgInject K r q n h) := by
  unfold rgInject
  change _ ≫ ((HomologicalComplex₂.total.map (godementBicomplexIso rho T K).hom _).f n ≫
    (CechCoefficientTotal.totalIso rho (godementBicomplex K)).hom.f n) = _
  rw [← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc,
    CechCoefficientTotal.inject_totalIso]
  rfl

@[reassoc (attr := simp)] theorem resolvedTotalIso_inject (K : RSheafComplex B T)
    (a r q n : Nat) (h : r + q = n) :
    (resolvedColumn U ((forgetComplex rho T).obj K) a).ιTotal
        (ComplexShape.up Nat) r q n h ≫ (resolvedTotalIso rho U K a).hom.f n =
      (OrderedSections.map U ((iterateIso rho T (r + 1)).hom.app (K.X q)) a ≫
        (orderedTermIso rho U
          ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat B) T) (r + 1)).obj
            (K.X q)) a).hom) ≫
        (res rho).map ((resolvedColumn U K a).ιTotal (ComplexShape.up Nat) r q n h) := by
  change _ ≫ ((HomologicalComplex₂.total.map (resolvedColumnIso rho U K a).hom _).f n ≫
    (CechCoefficientTotal.totalIso rho (resolvedColumn U K a)).hom.f n) = _
  rw [← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc,
    CechCoefficientTotal.inject_totalIso]
  rfl

@[reassoc (attr := simp)] theorem tripleIso_inject (K : RSheafComplex B T)
    (a r q n : Nat) (h : a + (r + q) = n) :
    tripleInject U ((forgetComplex rho T).obj K) a r q n h ≫ (tripleIso rho U K).hom.f n =
      (OrderedSections.map U ((iterateIso rho T (r + 1)).hom.app (K.X q)) a ≫
        (orderedTermIso rho U
          ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat B) T) (r + 1)).obj
            (K.X q)) a).hom) ≫ (res rho).map (tripleInject U K a r q n h) := by
  change (_ ≫ _) ≫
    ((HomologicalComplex₂.total.map (tripleBicomplexIso rho U K).hom _).f n ≫
      (CechCoefficientTotal.totalIso rho (tripleBicomplex U K)).hom.f n) = _
  simp only [Category.assoc, HomologicalComplex₂.ιTotal_map_assoc,
    CechCoefficientTotal.inject_totalIso]
  change _ ≫ ((resolvedTotalIso rho U K a).hom.f (r + q) ≫ _) = _
  rw [← Category.assoc, resolvedTotalIso_inject]
  simp only [Category.assoc, ← Functor.map_comp]
  rfl

theorem iterateIso_one (M : RSheaf B T) :
    (iterateIso rho T 1).hom.app M = (stepIso rho T M).hom := by
  simp [iterateIso, iterateComparison, Godement.MonadResolution.iterateComparison,
    Godement.MonadResolution.iterate, step]

theorem unit_iterate (M : RSheaf B T) :
    (Godement.unit T).app ((forgetSheaf rho T).obj M) ≫
        (iterateIso rho T 1).hom.app M =
      (forgetSheaf rho T).map ((Godement.unit T).app M) := by
  rw [iterateIso_one]
  exact stepIso_unit rho T M

@[reassoc] theorem germCoefficient (K : RSheafComplex B T) (a q : Nat) :
    germComponent U ((forgetComplex rho T).obj K) a q ≫
      OrderedSections.map U ((iterateIso rho T 1).hom.app (K.X q)) a ≫
        (orderedTermIso rho U ((Godement.resolution (K.X q)).X 0) a).hom =
    (orderedTermIso rho U (K.X q) a).hom ≫ (res rho).map (germComponent U K a q) := by
  change (OrderedSections.functor U a).map
    ((Godement.unit T).app ((forgetSheaf rho T).obj (K.X q))) ≫
    (OrderedSections.functor U a).map ((iterateIso rho T 1).hom.app (K.X q)) ≫ _ = _
  rw [← Category.assoc, ← Functor.map_comp, unit_iterate]
  exact orderedTerm_naturality rho U ((Godement.unit T).app (K.X q)) a

@[reassoc] theorem augmentCoefficient (M : RSheaf B T) :
    OrderedSections.augment U ((forgetSheaf rho T).obj M) ≫ (orderedTermIso rho U M 0).hom =
      (res rho).map (OrderedSections.augment U M) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext J
  rfl

theorem cechUnit_square (K : RSheafComplex B T) :
    (cechIso rho U K).hom ≫ (resComplex rho).map (cechUnit U K) =
      cechUnit U ((forgetComplex rho T).obj K) ≫ (tripleIso rho U K).hom := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q h
  change a + q = n at h
  simp only [HomologicalComplex.comp_f, ← Category.assoc]
  change (cechInject U ((forgetComplex rho T).obj K) a q n h ≫ _) ≫ _ =
    (cechInject U ((forgetComplex rho T).obj K) a q n h ≫ _) ≫ _
  rw [cechIso_inject rho U K a q n h]
  change ((orderedTermIso rho U (K.X q) a).hom ≫
      (res rho).map (cechInject U K a q n h)) ≫ (res rho).map ((cechUnit U K).f n) = _
  rw [Category.assoc, ← Functor.map_comp, cechInject_unit,
    Functor.map_comp, ← Category.assoc]
  rw [cechInject_unit]
  simp only [Category.assoc]
  rw [tripleIso_inject]
  simpa only [Category.assoc, Godement.resolution, Godement.MonadResolution.complex,
    CochainComplex.of, Nat.zero_add] using
    congrArg (fun f => f ≫ (res rho).map (tripleInject U K a 0 q n (by omega)))
      (germCoefficient rho U K a q).symm

theorem godementRestriction_square (K : RSheafComplex B T) :
    (rGammaIso rho T K).hom ≫ (resComplex rho).map (godementRestriction U K) =
      godementRestriction U ((forgetComplex rho T).obj K) ≫ (tripleIso rho U K).hom := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q h
  change r + q = n at h
  simp only [HomologicalComplex.comp_f, ← Category.assoc]
  change (rgInject ((forgetComplex rho T).obj K) r q n h ≫ _) ≫ _ =
    (rgInject ((forgetComplex rho T).obj K) r q n h ≫ _) ≫ _
  rw [rGammaIso_inject rho K r q n h]
  change ((rSections R T).map ((iterateIso rho T (r + 1)).hom.app (K.X q)) ≫
      (res rho).map (rgInject K r q n h)) ≫
      (res rho).map ((godementRestriction U K).f n) = _
  rw [Category.assoc, ← Functor.map_comp, rgInject_restriction,
    Functor.map_comp, rgInject_restriction, Category.assoc, tripleIso_inject]
  simp only [Category.assoc]
  have hc : (rSections R T).map ((iterateIso rho T (r + 1)).hom.app (K.X q)) ≫
      (res rho).map (restrictionComponent U K r q) =
    restrictionComponent U ((forgetComplex rho T).obj K) r q ≫
      OrderedSections.map U ((iterateIso rho T (r + 1)).hom.app (K.X q)) 0 ≫
        (orderedTermIso rho U ((Godement.resolution (K.X q)).X r) 0).hom := by
    unfold restrictionComponent
    rw [← augmentCoefficient, ← Category.assoc]
    exact congrArg (fun f => f ≫ (orderedTermIso rho U
      ((Godement.resolution (K.X q)).X r) 0).hom)
      (OrderedSections.augment_naturality U ((iterateIso rho T (r + 1)).hom.app (K.X q)))
  simpa only [Category.assoc, Godement.resolution, Godement.MonadResolution.complex,
    CochainComplex.of, Nat.zero_add] using
    congrArg (fun f => f ≫ (res rho).map (tripleInject U K 0 r q n (by omega))) hc

end Projective.GeometricCohomology.CechCoefficients

end

section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
namespace Projective.GeometricCohomology.CechCoefficients
variable {R B : Type} [CommRing R] [CommRing B] (rho : R →+* B) {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I] (U : FinOpenCover T I)

@[reassoc] theorem homologyRestriction_naturality
    {C D : CochainComplex (ModuleCat B) Nat} (f : C ⟶ D) (n : Nat) :
    HomologicalComplex.homologyMap ((resComplex rho).map f) n ≫
        (homologyRestrictionIso rho D n).hom =
      (homologyRestrictionIso rho C n).hom ≫ (res rho).map
        (HomologicalComplex.homologyMap f n) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat B) (ComplexShape.up Nat) n).map f) (res rho)

def cechHomologyIso (K : RSheafComplex B T) (n : Nat) :
    (cech U ((forgetComplex rho T).obj K)).homology n ≅
      (res rho).obj ((cech U K).homology n) :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up Nat) n).mapIso
    (cechIso rho U K) ≪≫ homologyRestrictionIso rho (cech U K) n

def tripleHomologyIso (K : RSheafComplex B T) (n : Nat) :
    (cechGodement U ((forgetComplex rho T).obj K)).homology n ≅
      (res rho).obj ((cechGodement U K).homology n) :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up Nat) n).mapIso
    (tripleIso rho U K) ≪≫ homologyRestrictionIso rho (cechGodement U K) n

@[reassoc] theorem unit_homology_square (K : RSheafComplex B T) (n : Nat) :
    (cechHomologyIso rho U K n).hom ≫
        (res rho).map (HomologicalComplex.homologyMap (cechUnit U K) n) =
      HomologicalComplex.homologyMap (cechUnit U ((forgetComplex rho T).obj K)) n ≫
        (tripleHomologyIso rho U K n).hom := by
  have hs := congrArg (fun f => HomologicalComplex.homologyMap f n) (cechUnit_square rho U K)
  simp only [HomologicalComplex.homologyMap_comp] at hs
  change (HomologicalComplex.homologyMap (cechIso rho U K).hom n ≫ _) ≫ _ =
    _ ≫ (HomologicalComplex.homologyMap (tripleIso rho U K).hom n ≫ _)
  rw [Category.assoc, ← homologyRestriction_naturality, ← Category.assoc, hs, Category.assoc]

@[reassoc] theorem restriction_homology_square (K : RSheafComplex B T) (n : Nat) :
    (hyperHRestrictionIso rho T K n).hom ≫
        (res rho).map (HomologicalComplex.homologyMap (godementRestriction U K) n) =
      HomologicalComplex.homologyMap (godementRestriction U ((forgetComplex rho T).obj K)) n ≫
        (tripleHomologyIso rho U K n).hom := by
  have hs := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (godementRestriction_square rho U K)
  simp only [HomologicalComplex.homologyMap_comp] at hs
  change (HomologicalComplex.homologyMap (rGammaIso rho T K).hom n ≫ _) ≫ _ =
    _ ≫ (HomologicalComplex.homologyMap (tripleIso rho U K).hom n ≫ _)
  rw [Category.assoc, ← homologyRestriction_naturality, ← Category.assoc, hs, Category.assoc]

attribute [local instance] godementRestriction_isQIso

def comparisonMap {S : Type} [CommRing S] (L : RSheafComplex S T) (n : Nat) :
    (cech U L).homology n ⟶ HyperH L n :=
  HomologicalComplex.homologyMap (cechUnit U L) n ≫
    inv (HomologicalComplex.homologyMap (godementRestriction U L) n)

theorem comparisonMap_eq {S : Type} [CommRing S] (L : RSheafComplex S T)
    (h : AcyclicOn U L) (n : Nat) : comparisonMap U L n = (cechComparison U L h n).hom := rfl

theorem comparison_square (K : RSheafComplex B T) (n : Nat) :
    (cechHomologyIso rho U K n).hom ≫ (res rho).map (comparisonMap U K n) =
      comparisonMap U ((forgetComplex rho T).obj K) n ≫
        (hyperHRestrictionIso rho T K n).hom := by
  apply (cancel_mono ((res rho).map
    (HomologicalComplex.homologyMap (godementRestriction U K) n))).mp
  simp only [comparisonMap, Functor.map_comp, Category.assoc, ← Functor.map_comp,
    IsIso.inv_hom_id, Functor.map_id, Category.comp_id]
  rw [restriction_homology_square, IsIso.inv_hom_id_assoc]
  exact unit_homology_square rho U K n

theorem acyclicOn_restriction_iff (K : RSheafComplex B T) :
    AcyclicOn U ((forgetComplex rho T).obj K) ↔ AcyclicOn U K := by
  rw [acyclicOn_iff_ext, acyclicOn_iff_ext]
  rfl

theorem comparison_iso_square (K : RSheafComplex B T) (hK : AcyclicOn U K) (n : Nat) :
    (cechHomologyIso rho U K n).hom ≫ (res rho).map (cechComparison U K hK n).hom =
      (cechComparison U ((forgetComplex rho T).obj K)
        ((acyclicOn_restriction_iff rho U K).mpr hK) n).hom ≫
          (hyperHRestrictionIso rho T K n).hom :=
  comparison_square rho U K n

end Projective.GeometricCohomology.CechCoefficients

end

section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace
open scoped ChangeOfRings
namespace Projective.GeometricCohomology.CechCoefficients
variable {R B : Type} [CommRing R] [CommRing B] (rho : R →+* B) (T : TopCat.{0})

abbrev extendSheaf : RSheaf R T ⥤ RSheaf B T :=
  CategoryTheory.Sheaf.composeAndSheafify (Opens.grothendieckTopology T)
    (ModuleCat.extendScalars rho)
def scalarAdjunction : extendSheaf rho T ⊣ forgetSheaf rho T :=
  CategoryTheory.Sheaf.adjunction _ (ModuleCat.extendRestrictScalarsAdj rho)
instance : (extendSheaf rho T).IsLeftAdjoint := (scalarAdjunction rho T).isLeftAdjoint
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts
instance : (extendSheaf rho T).Additive := by
  apply Functor.additive_of_preservesBinaryBiproducts

abbrev extendComplex := (extendSheaf rho T).mapHomologicalComplex (ComplexShape.up Nat)
def coefficientUnit (K : RSheafComplex R T) :
    K ⟶ (forgetComplex rho T).obj ((extendComplex rho T).obj K) :=
  (NatTrans.mapHomologicalComplex
    (scalarAdjunction rho T).unit (ComplexShape.up Nat)).app K

theorem coefficientUnit_presheaf (K : RSheafComplex R T) (q : Nat) :
    ((coefficientUnit rho T K).f q).hom =
      ((ModuleCat.extendRestrictScalarsAdj rho).whiskerRight (Opens T)ᵒᵖ).unit.app (K.X q).obj ≫
        whiskerRight (toSheafify (Opens.grothendieckTopology T)
          ((K.X q).obj ⋙ ModuleCat.extendScalars rho)) (ModuleCat.restrictScalars rho) :=
  CategoryTheory.Sheaf.adjunction_unit_app_hom _ (ModuleCat.extendRestrictScalarsAdj rho) _

theorem coefficientUnit_apply (K : RSheafComplex R T) (q : Nat) (V : Opens T)
    (x : (K.X q).obj.obj (op V)) :
    ((coefficientUnit rho T K).f q).hom.app (op V) x =
      (toSheafify (Opens.grothendieckTopology T)
        ((K.X q).obj ⋙ ModuleCat.extendScalars rho)).app (op V) ((1 : B) ⊗ₜ[R,rho] x) := by
  rw [coefficientUnit_presheaf]
  rfl

variable {I : Type} [Fintype I] [LinearOrder I] (U : FinOpenCover T I)
attribute [local instance] godementRestriction_isQIso

theorem comparisonMap_naturality {S : Type} [CommRing S] {K L : RSheafComplex S T}
    (f : K ⟶ L) (n : Nat) :
    HomologicalComplex.homologyMap (cechMap U f) n ≫ comparisonMap U L n =
      comparisonMap U K n ≫ HomologicalComplex.homologyMap ((RGammaFunctor S T).map f) n := by
  apply (cancel_mono (HomologicalComplex.homologyMap (godementRestriction U L) n)).mp
  simp only [comparisonMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hG := congrArg (fun k => HomologicalComplex.homologyMap k n)
    (godementRestriction_naturality U f)
  have hC := congrArg (fun k => HomologicalComplex.homologyMap k n)
    (cechUnit_naturality U f)
  simp only [HomologicalComplex.homologyMap_comp] at hG hC
  rw [hG, IsIso.inv_hom_id_assoc]
  exact hC

def coefficientCech (K : RSheafComplex R T) (n : Nat) :
    (cech U K).homology n ⟶ (res rho).obj ((cech U ((extendComplex rho T).obj K)).homology n) :=
  HomologicalComplex.homologyMap (cechMap U (coefficientUnit rho T K)) n ≫
    (cechHomologyIso rho U ((extendComplex rho T).obj K) n).hom

def coefficientHyperH (K : RSheafComplex R T) (n : Nat) :
    HyperH K n ⟶ (res rho).obj (HyperH ((extendComplex rho T).obj K) n) :=
  HomologicalComplex.homologyMap ((RGammaFunctor R T).map (coefficientUnit rho T K)) n ≫
    (hyperHRestrictionIso rho T ((extendComplex rho T).obj K) n).hom

theorem coefficient_comparison (K : RSheafComplex R T) (n : Nat) :
    coefficientCech rho T U K n ≫ (res rho).map
        (comparisonMap U ((extendComplex rho T).obj K) n) =
      comparisonMap U K n ≫ coefficientHyperH rho T K n := by
  unfold coefficientCech coefficientHyperH
  rw [Category.assoc, comparison_square, ← Category.assoc, comparisonMap_naturality,
    Category.assoc]

theorem coefficient_comparison_isos (K : RSheafComplex R T) (hK : AcyclicOn U K)
    (hB : AcyclicOn U ((extendComplex rho T).obj K)) (n : Nat) :
    coefficientCech rho T U K n ≫ (res rho).map
        (cechComparison U ((extendComplex rho T).obj K) hB n).hom =
      (cechComparison U K hK n).hom ≫ coefficientHyperH rho T K n :=
  coefficient_comparison rho T U K n

theorem coefficientUnit_naturality {K L : RSheafComplex R T} (f : K ⟶ L) :
    f ≫ coefficientUnit rho T L = coefficientUnit rho T K ≫
      (forgetComplex rho T).map ((extendComplex rho T).map f) :=
  (NatTrans.mapHomologicalComplex (scalarAdjunction rho T).unit
    (ComplexShape.up Nat)).naturality f

section Flat
variable [Algebra R B]

theorem coefficient_comparison_flatBaseChange [Module.Flat R B] (K : RSheafComplex R T) (n : Nat) :
    coefficientCech (algebraMap R B) T U K n ≫
        (res (algebraMap R B)).map
          (comparisonMap U ((extendComplex (algebraMap R B) T).obj K) n) =
      comparisonMap U K n ≫ coefficientHyperH (algebraMap R B) T K n :=
  coefficient_comparison (algebraMap R B) T U K n

end Flat

end Projective.GeometricCohomology.CechCoefficients

end

section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace
  TopCat.Presheaf
namespace Projective.GeometricCohomology.CechCoefficients
variable {R B : Type} [CommRing R] [CommRing B] (rho : R →+* B) {T S : TopCat.{0}}

@[reassoc] theorem stalkPushforward_scalar (g : S ⟶ T) (N : RSheaf B S) (x : S) :
    stalkPushforward (ModuleCat R) g ((forgetSheaf rho S).obj N).obj x ≫
        (stalkIso rho S N x).hom =
      (stalkIso rho T ((TopCat.Sheaf.pushforward (ModuleCat B) g).obj N) (g x)).hom ≫
        (res rho).map (stalkPushforward (ModuleCat B) g N.obj x) := by
  apply stalk_hom_ext
  intro V hx
  rw [stalkPushforward_germ_assoc, germ_stalkIso]
  change (res rho).map (germ N.obj ((Opens.map g).obj V) x hx) =
    germ ((forgetSheaf rho T).obj ((TopCat.Sheaf.pushforward (ModuleCat B) g).obj N)).obj
      V (g x) hx ≫ _ ≫ _
  rw [germ_stalkIso_assoc, ← Functor.map_comp]
  exact congrArg ((res rho).map) (stalkPushforward_germ (ModuleCat B) g N.obj V x hx).symm

theorem pushforwardForgetProduct_hom_ext (g : S ⟶ T) {A : RSheaf R T} {M : RSheaf B S}
    {f k : A ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj
      ((forgetSheaf rho S).obj ((Godement.stalkProduct (ModuleCat B) S).obj M))}
    (h : ∀ (V : Opens T) (x : S) (hx : g x ∈ V),
      f.hom.app (op V) ≫ (res rho).map
        (Godement.stalkProductEvaluation M ((Opens.map g).obj V) x hx) =
      k.hom.app (op V) ≫ (res rho).map
        (Godement.stalkProductEvaluation M ((Opens.map g).obj V) x hx)) : f = k := by
  classical
  let P : RSheaf B S ⥤ RSheaf R T := forgetSheaf rho S ⋙
    TopCat.Sheaf.pushforward (ModuleCat R) g
  apply (cancel_mono (piComparison P (fun x : S =>
    skyscraperSheaf x ((stalkFunctor (ModuleCat B) x).obj M.obj)))).mp
  apply Pi.hom_ext
  intro x
  simp only [Category.assoc, piComparison_comp_π]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  induction V with | op V =>
  by_cases hx : g x ∈ V
  · apply (cancel_mono ((res rho).map (eqToHom (ite_eq_left hx)))).mp
    exact h V x hx
  · have hz : IsZero ((res rho).obj (⊤_ (ModuleCat B))) :=
      (res rho).map_isZero (show IsTerminal (⊤_ (ModuleCat B)) from terminalIsTerminal).isZero
    have hz' : IsZero ((res rho).obj (if x ∈ (Opens.map g).obj V then
        (stalkFunctor (ModuleCat B) x).obj M.obj else ⊤_ (ModuleCat B))) := by
      have hx' : x ∉ (Opens.map g).obj V := hx
      simpa only [ite_eq_right hx'] using hz
    exact hz'.eq_of_tgt _ _

theorem pushforward_forget_obj (g : S ⟶ T) (N : RSheaf B S) :
    (forgetSheaf rho T).obj ((TopCat.Sheaf.pushforward (ModuleCat B) g).obj N) =
      (TopCat.Sheaf.pushforward (ModuleCat R) g).obj ((forgetSheaf rho S).obj N) := by
  rfl

@[reassoc] theorem step_pushforward (g : S ⟶ T) (N : RSheaf B S) :
    (stepIso rho T ((TopCat.Sheaf.pushforward (ModuleCat B) g).obj N)).hom ≫
        (forgetSheaf rho T).map ((Godement.godementPushforwardStep g).app N) =
      (Godement.godementPushforwardStep g).app ((forgetSheaf rho S).obj N) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map (stepIso rho S N).hom := by
  apply pushforwardForgetProduct_hom_ext rho g
  intro V x hx
  change ((stepIso rho T ((TopCat.Sheaf.pushforward (ModuleCat B) g).obj N)).hom.hom.app (op V) ≫
      (res rho).map ((Godement.godementPushforwardStepApp g N).hom.app (op V))) ≫
        (res rho).map (Godement.stalkProductEvaluation N ((Opens.map g).obj V) x hx) =
    ((Godement.godementPushforwardStepApp g ((forgetSheaf rho S).obj N)).hom.app (op V) ≫
      (stepIso rho S N).hom.hom.app (op ((Opens.map g).obj V))) ≫
        (res rho).map (Godement.stalkProductEvaluation N ((Opens.map g).obj V) x hx)
  rw [Category.assoc, ← Functor.map_comp, Godement.godementPushforwardStepApp_evaluation,
    Functor.map_comp, ← Category.assoc, stepIso_evaluation, Category.assoc,
    ← stalkPushforward_scalar]
  rw [Category.assoc, stepIso_evaluation]
  change (Godement.stalkProductEvaluation
    ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj ((forgetSheaf rho S).obj N)) V (g x) hx ≫
      stalkPushforward (ModuleCat R) g ((forgetSheaf rho S).obj N).obj x) ≫
        (stalkIso rho S N x).hom = _
  simpa only [Category.assoc] using
    congrArg (fun f => f ≫ (stalkIso rho S N x).hom)
      (Godement.godementPushforwardStepApp_evaluation g ((forgetSheaf rho S).obj N) V x hx).symm

@[reassoc] theorem iterate_pushforward (g : S ⟶ T) (N : RSheaf B S) (n : Nat) :
    (iterateIso rho T n).hom.app ((TopCat.Sheaf.pushforward (ModuleCat B) g).obj N) ≫
        (forgetSheaf rho T).map ((Godement.godementPushforwardIterate g n).app N) =
      (Godement.godementPushforwardIterate g n).app ((forgetSheaf rho S).obj N) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map ((iterateIso rho S n).hom.app N) := by
  let A := Godement.stalkMonad (ModuleCat B) S
  let BR := Godement.stalkMonad (ModuleCat R) S
  let BB := Godement.stalkMonad (ModuleCat B) T
  let C := Godement.stalkMonad (ModuleCat R) T
  have he : Godement.MonadResolution.comparisonComp A BR (forgetSheaf rho S)
      (step rho S).hom C (TopCat.Sheaf.pushforward (ModuleCat R) g)
      (Godement.godementPushforwardStep g) =
    Godement.MonadResolution.comparisonComp A BB (TopCat.Sheaf.pushforward (ModuleCat B) g)
      (Godement.godementPushforwardStep g) C (forgetSheaf rho T) (step rho T).hom := by
    ext M
    exact (step_pushforward rho g M).symm
  have hR := Godement.MonadResolution.iterateComparison_comp A BR (forgetSheaf rho S)
    (step rho S).hom C (TopCat.Sheaf.pushforward (ModuleCat R) g)
      (Godement.godementPushforwardStep g) n N
  have hB := Godement.MonadResolution.iterateComparison_comp A BB
    (TopCat.Sheaf.pushforward (ModuleCat B) g) (Godement.godementPushforwardStep g) C
      (forgetSheaf rho T) (step rho T).hom n N
  rw [he] at hR
  exact hB.symm.trans hR

theorem sectionResolution_pushforward (g : S ⟶ T) (N : RSheaf B S) :
    (Godement.sectionResolutionPushforward g).app ((forgetSheaf rho S).obj N) ≫
        (sectionResolutionIso rho S N).hom =
      (sectionResolutionIso rho T ((TopCat.Sheaf.pushforward (ModuleCat B) g).obj N)).hom ≫
        (resComplex rho).map ((Godement.sectionResolutionPushforward g).app N) := by
  ext r : 1
  change ((rSections R T).map
      ((Godement.godementPushforwardIterate g (r + 1)).app ((forgetSheaf rho S).obj N)) ≫
      (Godement.pushforwardSectionsIso g _).hom) ≫
        (rSections R S).map ((iterateIso rho S (r + 1)).hom.app N) =
    (rSections R T).map ((iterateIso rho T (r + 1)).hom.app
      ((TopCat.Sheaf.pushforward (ModuleCat B) g).obj N)) ≫
      (res rho).map ((rSections B T).map
        ((Godement.godementPushforwardIterate g (r + 1)).app N) ≫
          (Godement.pushforwardSectionsIso g _).hom)
  rw [Category.assoc, ← Godement.pushforwardSectionsIso_naturality,
    ← Category.assoc, ← Functor.map_comp, ← iterate_pushforward,
    Functor.map_comp, Category.assoc, Functor.map_comp]
  simp [Godement.pushforwardSectionsIso]
  rfl

theorem sectionPullback_scalar (g : S ⟶ T) {M : RSheaf B T} {N : RSheaf B S}
    (alpha : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat B) g).obj N) :
    (sectionResolutionFunctor R T).map ((forgetSheaf rho T).map alpha) ≫
      (Godement.sectionResolutionPushforward g).app ((forgetSheaf rho S).obj N) ≫
        (sectionResolutionIso rho S N).hom =
    (sectionResolutionIso rho T M).hom ≫ (resComplex rho).map
      ((sectionResolutionFunctor B T).map alpha ≫
        (Godement.sectionResolutionPushforward g).app N) := by
  rw [sectionResolution_pushforward, ← Category.assoc]
  simpa only [Functor.comp_map, Category.assoc, Functor.map_comp,
    sectionResolution, NatIso.ofComponents] using
    congrArg (fun f => f ≫ (resComplex rho).map
      ((Godement.sectionResolutionPushforward g).app N))
      ((sectionResolution rho T).hom.naturality alpha)

theorem bicomplexPullback_scalar (g : S ⟶ T) {K : RSheafComplex B T} {L : RSheafComplex B S}
    (alpha : K ⟶ (rSheafComplexPushforward B g).obj L) :
    Godement.godementBicomplexPullback g ((forgetComplex rho T).map alpha) ≫
        (godementBicomplexIso rho S L).hom =
      (godementBicomplexIso rho T K).hom ≫
        ((resComplex rho).mapHomologicalComplex (ComplexShape.up Nat)).map
          (Godement.godementBicomplexPullback g alpha) := by
  ext r q : 2
  exact congrArg (fun f => f.f r) (sectionPullback_scalar rho g (alpha.f q))

theorem rGammaPullback_scalar (g : S ⟶ T) {K : RSheafComplex B T} {L : RSheafComplex B S}
    (alpha : K ⟶ (rSheafComplexPushforward B g).obj L) :
    Godement.rGammaPullback g ((forgetComplex rho T).map alpha) ≫ (rGammaIso rho S L).hom =
      (rGammaIso rho T K).hom ≫ (resComplex rho).map (Godement.rGammaPullback g alpha) := by
  change HomologicalComplex₂.total.map _ _ ≫
      (HomologicalComplex₂.total.map (godementBicomplexIso rho S L).hom _ ≫
        (CechCoefficientTotal.totalIso rho (godementBicomplex L)).hom) =
    (HomologicalComplex₂.total.map (godementBicomplexIso rho T K).hom _ ≫
        (CechCoefficientTotal.totalIso rho (godementBicomplex K)).hom) ≫ _
  rw [← Category.assoc, ← HomologicalComplex₂.total.map_comp, bicomplexPullback_scalar,
    HomologicalComplex₂.total.map_comp, Category.assoc, CechCoefficientTotal.totalIso_naturality,
    ← Category.assoc]
  rfl

theorem hyperHPullback_scalar (g : S ⟶ T) {K : RSheafComplex B T} {L : RSheafComplex B S}
    (alpha : K ⟶ (rSheafComplexPushforward B g).obj L) (n : Nat) :
    ModuleCat.ofHom (hyperHPullback g ((forgetComplex rho T).map alpha) n) ≫
        (hyperHRestrictionIso rho S L n).hom =
      (hyperHRestrictionIso rho T K n).hom ≫
        (res rho).map (ModuleCat.ofHom (hyperHPullback g alpha n)) := by
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (rGammaPullback_scalar rho g alpha)
  simp only [HomologicalComplex.homologyMap_comp] at h
  change HomologicalComplex.homologyMap _ n ≫
      (HomologicalComplex.homologyMap (rGammaIso rho S L).hom n ≫ _) =
    (HomologicalComplex.homologyMap (rGammaIso rho T K).hom n ≫ _) ≫ _
  rw [← Category.assoc, h, Category.assoc, homologyRestriction_naturality,
    ← Category.assoc]
  rfl

end Projective.GeometricCohomology.CechCoefficients

end

section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace Opposite
namespace Projective.GeometricCohomology.CechCoefficients
variable {R B : Type} [CommRing R] [CommRing B] (rho : R →+* B) {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I] (U : FinOpenCover T I)

theorem cechRestrict_scalar (V : Opens T) (K : RSheafComplex B T) :
    (cechIso rho U K).hom ≫ (resComplex rho).map (cechRestrict U V K) =
      cechRestrict U V ((forgetComplex rho T).obj K) ≫
        (cechIso rho (U.restrict V) (restrictComplex V K)).hom := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q h
  change a + q = n at h
  simp only [HomologicalComplex.comp_f, ← Category.assoc]
  change (cechInject U ((forgetComplex rho T).obj K) a q n h ≫ _) ≫ _ =
    (cechInject U ((forgetComplex rho T).obj K) a q n h ≫ _) ≫ _
  rw [cechIso_inject rho U K a q n h]
  change ((orderedTermIso rho U (K.X q) a).hom ≫
      (res rho).map (cechInject U K a q n h)) ≫ (res rho).map ((cechRestrict U V K).f n) = _
  rw [Category.assoc, ← Functor.map_comp, cechInject_restrict,
    Functor.map_comp, cechInject_restrict]
  simp only [Category.assoc]
  change _ = _ ≫
    (cechInject (U.restrict V) ((forgetComplex rho (TopCat.of V)).obj (restrictComplex V K))
      a q n h ≫ (cechIso rho (U.restrict V) (restrictComplex V K)).hom.f n)
  rw [cechIso_inject rho (U.restrict V) (restrictComplex V K) a q n h]
  simp only [← Category.assoc]
  congr 1

theorem hyperHRestrict_scalar (V : Opens T) (K : RSheafComplex B T) (n : Nat) :
    ModuleCat.ofHom (hyperHPullback (CechOpenResolution.inclusion V)
      (restrictionUnitComplex V ((forgetComplex rho T).obj K)) n) ≫
        (hyperHRestrictionIso rho (TopCat.of V) (restrictComplex V K) n).hom =
      (hyperHRestrictionIso rho T K n).hom ≫ (res rho).map
        (ModuleCat.ofHom (hyperHPullback (CechOpenResolution.inclusion V)
          (restrictionUnitComplex V K) n)) :=
  hyperHPullback_scalar rho (CechOpenResolution.inclusion V) (restrictionUnitComplex V K) n

theorem iterateRestriction_scalar (V : Opens T) (M : RSheaf B T) (n : Nat) :
    (iterateIso rho T n).hom.app M ≫
        (forgetSheaf rho T).map (CechOpenResolution.iterateRestriction V M n) =
      CechOpenResolution.iterateRestriction V ((forgetSheaf rho T).obj M) n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) (CechOpenResolution.inclusion V)).map
          ((iterateIso rho (TopCat.of V) n).hom.app (CechOpenResolution.restrictedSheaf V M)) := by
  unfold CechOpenResolution.iterateRestriction
  rw [Functor.map_comp]
  have hn := congrArg (fun f => f ≫ (forgetSheaf rho T).map
    ((Godement.godementPushforwardIterate (CechOpenResolution.inclusion V) n).app
      (CechOpenResolution.restrictedSheaf V M)))
    ((iterateIso rho T n).hom.naturality (CechOpenResolution.restrictionUnit V M))
  simp only [Functor.comp_map, Category.assoc] at hn
  rw [← hn, iterate_pushforward]
  rfl

theorem tripleHom_ext {Q : Type} [CommRing Q] (L : RSheafComplex Q T)
    {D : CochainComplex (ModuleCat Q) Nat} (f g : cechGodement U L ⟶ D)
    (h : ∀ (a r q n : Nat) (e : a + (r + q) = n),
      tripleInject U L a r q n e ≫ f.f n = tripleInject U L a r q n e ≫ g.f n) : f = g := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a m ham
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q hrq
  change a + m = n at ham
  change r + q = m at hrq
  change ((resolvedColumn U L a).ιTotal (ComplexShape.up Nat) r q m hrq ≫
    (tripleBicomplex U L).ιTotal (ComplexShape.up Nat) a m n ham) ≫ f.f n =
    ((resolvedColumn U L a).ιTotal (ComplexShape.up Nat) r q m hrq ≫
    (tripleBicomplex U L).ιTotal (ComplexShape.up Nat) a m n ham) ≫ g.f n
  rw [tripleInject_via]
  exact h a r q n (by omega)

theorem cechGodementRestrict_scalar (V : Opens T) (K : RSheafComplex B T) :
    (tripleIso rho U K).hom ≫ (resComplex rho).map (cechGodementRestrict U V K) =
      cechGodementRestrict U V ((forgetComplex rho T).obj K) ≫
        (tripleIso rho (U.restrict V) (restrictComplex V K)).hom := by
  apply tripleHom_ext U ((forgetComplex rho T).obj K)
  intro a r q n h
  simp only [HomologicalComplex.comp_f, ← Category.assoc]
  rw [tripleIso_inject]
  change (_ ≫ (res rho).map (tripleInject U K a r q n h)) ≫
    (res rho).map ((cechGodementRestrict U V K).f n) = _
  rw [Category.assoc, ← Functor.map_comp, tripleInject_restrict, Functor.map_comp,
    tripleInject_restrict]
  simp only [Category.assoc]
  change _ = _ ≫ (tripleInject (U.restrict V)
    ((forgetComplex rho (TopCat.of V)).obj (restrictComplex V K)) a r q n h ≫
      (tripleIso rho (U.restrict V) (restrictComplex V K)).hom.f n)
  rw [tripleIso_inject]
  simp only [← Category.assoc]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext J
  let A := inter U J
  let D := inter (U.restrict V) J
  let hinf : D = (Opens.map (CechOpenResolution.inclusion V)).obj A :=
    (map_finset_inf (CechOpenResolution.inclusion V).frameHom J.val.val U.opens).symm
  let i := (eqToHom hinf).op
  let eS := (iterateIso rho (TopCat.of V) (r + 1)).hom.app
    (CechOpenResolution.restrictedSheaf V (K.X q))
  have hi := congrArg (fun f => f.hom.app (op A))
    (iterateRestriction_scalar rho V (K.X q) (r + 1))
  have hn := eS.hom.naturality i
  change (res rho).map
      (((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat B) (TopCat.of V))
        (r + 1)).obj (CechOpenResolution.restrictedSheaf V (K.X q))).obj.map i)
      (((iterateIso rho T (r + 1)).hom.app (K.X q) ≫
        (forgetSheaf rho T).map (CechOpenResolution.iterateRestriction V (K.X q) (r + 1))).hom.app
          (op A) (z J)) =
    eS.hom.app (op D)
      (((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) (TopCat.of V))
          (r + 1)).obj ((forgetSheaf rho (TopCat.of V)).obj
            (CechOpenResolution.restrictedSheaf V (K.X q)))).obj.map i
        ((CechOpenResolution.iterateRestriction V ((forgetSheaf rho T).obj (K.X q))
          (r + 1)).hom.app (op A) (z J)))
  rw [hi]
  exact (ConcreteCategory.congr_hom hn
    ((CechOpenResolution.iterateRestriction V ((forgetSheaf rho T).obj (K.X q))
      (r + 1)).hom.app (op A) (z J))).symm

end Projective.GeometricCohomology.CechCoefficients

end

section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open scoped ChangeOfRings
namespace Projective.GeometricCohomology.CechCoefficients
variable {R B : Type} [CommRing R] [CommRing B] (rho : R →+* B) (T : TopCat.{0})
variable {I : Type} [Fintype I] [LinearOrder I] (U : FinOpenCover T I)

def coefficientCechB (K : RSheafComplex R T) (n : Nat) :
    (ModuleCat.extendScalars rho).obj ((cech U K).homology n) ⟶
      (cech U ((extendComplex rho T).obj K)).homology n :=
  ((ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _).symm (coefficientCech rho T U K n)

def coefficientHyperHB (K : RSheafComplex R T) (n : Nat) :
    (ModuleCat.extendScalars rho).obj (HyperH K n) ⟶ HyperH ((extendComplex rho T).obj K) n :=
  ((ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _).symm (coefficientHyperH rho T K n)

theorem coefficient_tensor_comparison (K : RSheafComplex R T) (n : Nat) :
    coefficientCechB rho T U K n ≫ comparisonMap U ((extendComplex rho T).obj K) n =
      (ModuleCat.extendScalars rho).map (comparisonMap U K n) ≫ coefficientHyperHB rho T K n := by
  apply ((ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [coefficientCechB, coefficientHyperHB, Equiv.apply_symm_apply]
  exact coefficient_comparison rho T U K n

theorem coefficient_tensor_comparison_isos (K : RSheafComplex R T) (hK : AcyclicOn U K)
    (hB : AcyclicOn U ((extendComplex rho T).obj K)) (n : Nat) :
    coefficientCechB rho T U K n ≫ (cechComparison U ((extendComplex rho T).obj K) hB n).hom =
      (ModuleCat.extendScalars rho).map (cechComparison U K hK n).hom ≫
      coefficientHyperHB rho T K n :=
  coefficient_tensor_comparison rho T U K n

theorem coefficient_tensor_flatBaseChange [Algebra R B] [Module.Flat R B]
    (K : RSheafComplex R T) (n : Nat) :
    coefficientCechB (algebraMap R B) T U K n ≫
        comparisonMap U ((extendComplex (algebraMap R B) T).obj K) n =
      (ModuleCat.extendScalars (algebraMap R B)).map (comparisonMap U K n) ≫
        coefficientHyperHB (algebraMap R B) T K n :=
  coefficient_tensor_comparison (algebraMap R B) T U K n

theorem coefficientCechB_unit (K : RSheafComplex R T) (n : Nat)
    (x : (cech U K).homology n) :
    coefficientCechB rho T U K n ((1 : B) ⊗ₜ[R,rho] x) = coefficientCech rho T U K n x := by
  exact ConcreteCategory.congr_hom
    (((ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _).apply_symm_apply
      (coefficientCech rho T U K n)) x

theorem coefficientHyperHB_unit (K : RSheafComplex R T) (n : Nat) (x : HyperH K n) :
    coefficientHyperHB rho T K n ((1 : B) ⊗ₜ[R,rho] x) = coefficientHyperH rho T K n x := by
  exact ConcreteCategory.congr_hom
    (((ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _).apply_symm_apply
      (coefficientHyperH rho T K n)) x

end Projective.GeometricCohomology.CechCoefficients

end
