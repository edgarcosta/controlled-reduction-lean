import PoleReduction.DifferentialForms.SheafGodementProducts

/-! Public assertions for Godement cup products, units, powers, and compatible pullbacks. -/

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
    (a : ((Godement.MonadResolution.iterate
      (Godement.stalkMonad (ModuleCat R) T) n).obj M).obj.obj (op V))
    (b : ((Godement.MonadResolution.iterate
      (Godement.stalkMonad (ModuleCat R) T) n).obj N).obj.obj (op V)) :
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

example (A : SectionDGA K) (a : Nat) (x : HyperH K a) :
    hyperHDegreeTransport K (Nat.zero_add a)
      (hyperHCup A.toSectionPairing 0 a (hyperHUnit A) x) = x :=
  hyperHCup_unit_left A a x

example (A : SectionDGA K) (a : Nat) (x : HyperH K a) :
    hyperHDegreeTransport K (Nat.add_zero a)
      (hyperHCup A.toSectionPairing a 0 x (hyperHUnit A)) = x :=
  hyperHCup_unit_right A a x

example (mu : SectionPairing K L P) (a b : Nat)
    (x : LinearMap.ker ((RGamma K).d a (a + 1)).hom)
    (y : LinearMap.ker ((RGamma L).d b (b + 1)).hom) :
    hyperHCup mu a b (cochainClass (RGamma K) a x) (cochainClass (RGamma L) b y) =
      cochainClass (RGamma P) (a + b)
        ⟨godementPairing mu a b x.val y.val,
          godementPairing_closed mu a b x.val y.val x.property y.property⟩ :=
  hyperHCup_cochainClass mu a b x y

section Pullback
variable {S : TopCat.{0}} {Ksrc Lsrc Psrc : RSheafComplex R S}

example (mu : SectionPairing Ksrc Lsrc Psrc) (nu : SectionPairing K L P) (g : T ⟶ S)
    (alpha : Ksrc ⟶ (rSheafComplexPushforward R g).obj K)
    (beta : Lsrc ⟶ (rSheafComplexPushforward R g).obj L)
    (gamma : Psrc ⟶ (rSheafComplexPushforward R g).obj P)
    (hc : mu.PullbackCompatible nu g alpha beta gamma) (a b : Nat)
    (x : HyperH Ksrc a) (y : HyperH Lsrc b) :
    hyperHPullback g gamma (a + b) (hyperHCup mu a b x y) =
      hyperHCup nu a b (hyperHPullback g alpha a x) (hyperHPullback g beta b y) :=
  hyperHPullback_cup mu nu g alpha beta gamma hc a b x y
end Pullback

section PowerPullback
variable {S : TopCat.{0}} {Ksrc : RSheafComplex R S}

example (A : SectionDGA Ksrc) (B : SectionDGA K) (g : T ⟶ S)
    (alpha : Ksrc ⟶ (rSheafComplexPushforward R g).obj K)
    (hc : A.toSectionPairing.PullbackCompatible B.toSectionPairing g alpha alpha alpha)
    (hu : ∀ V : Opens S, (alpha.f 0).hom.app (op V) (A.unit V) =
      B.unit ((Opens.map g).obj V)) (d : Nat) (x : HyperH Ksrc d) (j : Nat) :
    hyperHPullback g alpha (j * d) (cupPower A d x j) =
      cupPower B d (hyperHPullback g alpha d x) j :=
  cupPower_pullback A B g alpha hc hu d x j

example (A : SectionDGA Ksrc) (B : SectionDGA K) (g : T ⟶ S)
    (alpha : Ksrc ⟶ (rSheafComplexPushforward R g).obj K)
    (hc : A.toSectionPairing.PullbackCompatible B.toSectionPairing g alpha alpha alpha)
    (hu : ∀ V : Opens S, (alpha.f 0).hom.app (op V) (A.unit V) =
      B.unit ((Opens.map g).obj V)) (x : HyperH Ksrc 2) (j : Nat) :
    hyperHPullback g alpha (2 * j) (cupPowerTwo A x j) =
      cupPowerTwo B (hyperHPullback g alpha 2 x) j :=
  cupPowerTwo_pullback A B g alpha hc hu x j
end PowerPullback

example (U : Opens T) {K' L' P' : RSheafComplex R ((Opens.toTopCat T).obj U)}
    (mu : SectionPairing K L P) (nu : SectionPairing K' L' P')
    (alpha : K ⟶ (rSheafComplexPushforward R U.inclusion').obj K')
    (beta : L ⟶ (rSheafComplexPushforward R U.inclusion').obj L')
    (gamma : P ⟶ (rSheafComplexPushforward R U.inclusion').obj P')
    (hc : mu.PullbackCompatible nu U.inclusion' alpha beta gamma) (a b : Nat)
    (x : HyperH K a) (y : HyperH L b) :
    hyperHPullback U.inclusion' gamma (a + b) (hyperHCup mu a b x y) =
      hyperHCup nu a b (hyperHPullback U.inclusion' alpha a x)
        (hyperHPullback U.inclusion' beta b y) :=
  hyperHCup_openRestriction U mu nu alpha beta gamma hc a b x y

example {K' L' P' : RSheafComplex R T}
    (mu : SectionPairing K L P) (nu : SectionPairing K' L' P')
    (alpha : K ⟶ K') (beta : L ⟶ L') (gamma : P ⟶ P')
    (hc : ∀ (q t : Nat) (V : Opens T) (a : (K.X q).obj.obj (op V))
      (b : (L.X t).obj.obj (op V)),
      (gamma.f (q + t)).hom.app (op V) (mu.app q t V a b) =
        nu.app q t V ((alpha.f q).hom.app (op V) a) ((beta.f t).hom.app (op V) b))
    (a b : Nat) (x : HyperH K a) (y : HyperH L b) :
    HomologicalComplex.homologyMap ((RGammaFunctor R T).map gamma) (a + b)
      (hyperHCup mu a b x y) =
    hyperHCup nu a b
      (HomologicalComplex.homologyMap ((RGammaFunctor R T).map alpha) a x)
      (HomologicalComplex.homologyMap ((RGammaFunctor R T).map beta) b y) :=
  hyperHCup_naturality mu nu alpha beta gamma hc a b x y

example (A : SectionDGA K) (d : Nat) (x : HyperH K d) :
    hyperHDegreeTransport K (Nat.zero_mul d) (cupPower A d x 0) = hyperHUnit A :=
  cupPower_degree_zero A d x

example (A : SectionDGA K) (d j : Nat) (x : HyperH K d) :
    hyperHDegreeTransport K (Nat.succ_mul j d) (cupPower A d x (j + 1)) =
      hyperHCup A.toSectionPairing (j * d) d (cupPower A d x j) x :=
  cupPower_degree_succ A d j x

example (A : SectionDGA K) (x : HyperH K 2) (j : Nat) :
    cupPowerTwo A x (j + 1) =
      hyperHDegreeTransport K (by omega : 2 * j + 2 = 2 * (j + 1))
        (hyperHCup A.toSectionPairing (2 * j) 2 (cupPowerTwo A x j) x) :=
  cupPowerTwo_succ A x j


example (A : SectionDGA K) (a b c : Nat)
    (x : (RGamma K).X a) (y : (RGamma K).X b) (z : (RGamma K).X c) :
    eqToHom (congrArg (RGamma K).X (Nat.add_assoc a b c))
      (godementPairing A.toSectionPairing (a + b) c
        (godementPairing A.toSectionPairing a b x y) z) =
    godementPairing A.toSectionPairing a (b + c) x
      (godementPairing A.toSectionPairing b c y z) :=
  godementPairing_assoc A a b c x y z

example (A : SectionDGA K) (a b c : Nat)
    (x : HyperH K a) (y : HyperH K b) (z : HyperH K c) :
    hyperHDegreeTransport K (Nat.add_assoc a b c)
      (hyperHCup A.toSectionPairing (a + b) c
        (hyperHCup A.toSectionPairing a b x y) z) =
    hyperHCup A.toSectionPairing a (b + c) x
      (hyperHCup A.toSectionPairing b c y z) :=
  hyperHCup_assoc A a b c x y z
