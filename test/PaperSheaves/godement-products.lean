import PoleReduction.DifferentialForms.SheafGodementProducts

/-! Public assertions for the constructed section, stalk, total pairing, and unit data. -/

open CategoryTheory Opposite TopologicalSpace TopCat.Presheaf
open Projective.GeometricCohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {T : TopCat.{0}}
  {K L P : RSheafComplex R T}

example (mu : SectionPairing K L P) (q t : Nat) (V : Opens T)
    (x : (K.X q).obj.obj (op V)) (y : (L.X t).obj.obj (op V)) :
    (P.X (q + t)).obj.obj (op V) := mu.app q t V x y

example (mu : SectionPairing K L P) (q t : Nat) {V W : Opens T} (i : V ⟶ W)
    (x : (K.X q).obj.obj (op W)) (y : (L.X t).obj.obj (op W)) :
    (P.X (q + t)).obj.map i.op (mu.app q t W x y) =
      mu.app q t V ((K.X q).obj.map i.op x) ((L.X t).obj.map i.op y) :=
  (mu.pairing q t).naturality i x y

example (mu : SectionPairing K L P) (q t : Nat) (V : Opens T) (z : T) (hz : z ∈ V)
    (x : (K.X q).obj.obj (op V)) (y : (L.X t).obj.obj (op V)) :
    (mu.pairing q t).stalk z (germ (K.X q).obj V z hz x)
      (germ (L.X t).obj V z hz y) = germ (P.X (q + t)).obj V z hz (mu.app q t V x y) :=
  (mu.pairing q t).stalk_germ_same z V hz x y

example (mu : SectionPairing K L P) (q t : Nat) (V : Opens T) (z : T) (hz : z ∈ V)
    (x : ((Godement.stalkProduct (ModuleCat R) T).obj (K.X q)).obj.obj (op V))
    (y : ((Godement.stalkProduct (ModuleCat R) T).obj (L.X t)).obj.obj (op V)) :
    Godement.stalkProductEvaluation (P.X (q + t)) V z hz
      ((mu.pairing q t).stalkProductApp V x y) =
      (mu.pairing q t).stalk z (Godement.stalkProductEvaluation (K.X q) V z hz x)
        (Godement.stalkProductEvaluation (L.X t) V z hz y) :=
  (mu.pairing q t).stalkProductApp_evaluation V z hz x y

example (mu : SectionPairing K L P) (r q s t : Nat) :
    godementBidegreePairing mu r q s t =
      (-1 : R) ^ (q * s) •
        (((mu.pairing q t).iterate (r + s + 1)).app ⊤).compl₁₂
          (((godement (K.X q)).map (SimplexCategory.subinterval 0 r
            (by omega : 0 + r ≤ r + s))).hom.app (op ⊤)).hom
          (((godement (L.X t)).map (SimplexCategory.subinterval r s
            (le_refl (r + s)))).hom.app (op ⊤)).hom := rfl

example (mu : SectionPairing K L P) (a b r q s t : Nat) (hrq : r + q = a) (hst : s + t = b)
    (x : ((godementBicomplex K).X r).X q) (y : ((godementBicomplex L).X s).X t) :
    godementPairing mu a b
      ((godementBicomplex K).ιTotal (ComplexShape.up Nat) r q a hrq x)
      ((godementBicomplex L).ιTotal (ComplexShape.up Nat) s t b hst y) =
      (godementBicomplex P).ιTotal (ComplexShape.up Nat) (r + s) (q + t) (a + b)
        (by change (r + s) + (q + t) = a + b; omega)
        (godementBidegreePairing mu r q s t x y) :=
  godementPairing_ιTotal mu a b r q s t hrq hst x y

example (mu : SectionPairing K L P) (a b : Nat) (c : R)
    (x x' : (RGamma K).X a) (y y' : (RGamma L).X b) :
    godementPairing mu a b (x + c • x') (y + y') =
      godementPairing mu a b x y + godementPairing mu a b x y' +
        c • (godementPairing mu a b x' y + godementPairing mu a b x' y') := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  module

example (A : SectionDGA K) :
    (Godement.hyperHZeroCyclesEquiv K) (hyperHUnit A) =
      ⟨A.unit ⊤, A.unit_closed ⊤⟩ := hyperHUnit_sections A

example {a b c : Nat} (e : a = b) (f : b = c) (x : HyperH K a) :
    hyperHDegreeTransport K f (hyperHDegreeTransport K e x) =
      hyperHDegreeTransport K (e.trans f) x := hyperHDegreeTransport_trans K e f x

example {a b : Nat} (e : a = b) (x : HyperH K a) :
    hyperHDegreeTransport K e.symm (hyperHDegreeTransport K e x) = x :=
  hyperHDegreeTransport_symm K e x

open Godement.MonadResolution in
example {M N P : RSheaf R T} (mu : SectionBilinear M N P) (n : Nat) (i : Fin (n + 1))
    (V : Opens T)
    (a : ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) n).obj M).obj.obj (op V))
    (b : ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) n).obj N).obj.obj (op V)) :
    ((coface (Godement.stalkMonad (ModuleCat R) T) n i).app P).hom.app (op V)
      ((mu.iterate n).app V a b) =
    (mu.iterate (n + 1)).app V
      (((coface (Godement.stalkMonad (ModuleCat R) T) n i).app M).hom.app (op V) a)
      (((coface (Godement.stalkMonad (ModuleCat R) T) n i).app N).hom.app (op V) b) :=
  mu.iterate_coface n i V a b

example {M N P : RSheaf R T} (mu : SectionBilinear M N P)
    {a b : SimplexCategory} (f : a ⟶ b) (V : Opens T)
    (x : ((godement M).obj a).obj.obj (op V))
    (y : ((godement N).obj a).obj.obj (op V)) :
    ((godement P).map f).hom.app (op V)
      ((mu.iterate (a.len + 1)).app V x y) =
    (mu.iterate (b.len + 1)).app V
      (((godement M).map f).hom.app (op V) x)
      (((godement N).map f).hom.app (op V) y) :=
  mu.godement_map_pairing f V x y

example (mu : SectionPairing K L P) (r q s t : Nat)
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
            ((((godementBicomplex L).d s (s + 1)).f t) y)) :=
  godementBidegreePairing_horizontal_leibniz mu r q s t x y

example {K L P : RSheafComplex R T}
    (mu : SectionPairing K L P) (a b : Nat)
    (x : (RGamma K).X a) (y : (RGamma L).X b) :
    (RGamma P).d (a + b) (a + b + 1) (godementPairing mu a b x y) =
    eqToHom (congrArg (RGamma P).X (by omega : a + 1 + b = a + b + 1))
      (godementPairing mu (a + 1) b ((RGamma K).d a (a + 1) x) y) +
    (-1 : R) ^ a •
      eqToHom (congrArg (RGamma P).X (by omega : a + (b + 1) = a + b + 1))
        (godementPairing mu a (b + 1) x ((RGamma L).d b (b + 1) y)) :=
  godementPairing_leibniz mu a b x y

example (mu : SectionPairing K L P) (a b : Nat) :
    HyperH K a →ₗ[R] HyperH L b →ₗ[R] HyperH P (a + b) := hyperHCup mu a b

example (A : SectionDGA K) (d : Nat) (x : HyperH K d) :
    cupPower A d x 0 = hyperHDegreeTransport K (Nat.zero_mul d).symm (hyperHUnit A) :=
  cupPower_zero A d x

example (A : SectionDGA K) (d j : Nat) (x : HyperH K d) :
    cupPower A d x (j + 1) = hyperHDegreeTransport K (Nat.succ_mul j d).symm
      (hyperHCup A.toSectionPairing (j * d) d (cupPower A d x j) x) :=
  cupPower_succ A d x j

example (A : SectionDGA K) (x : HyperH K 2) (j : Nat) :
    cupPowerTwo A x j = hyperHDegreeTransport K (Nat.mul_comm j 2) (cupPower A 2 x j) := rfl
