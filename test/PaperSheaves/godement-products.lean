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
