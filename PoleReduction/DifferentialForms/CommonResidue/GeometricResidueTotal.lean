import PoleReduction.DifferentialForms.CommonResidue.GeometricSheafCover
import PoleReduction.DifferentialForms.CommonResidue.IntegralResidues

/-!
# Actual sheaf totals and signed residue

The logarithmic total is built from the actual LSK section modules on the
intersections of an arbitrary finite affine cover. Its inclusion identifies
it with the TotalLogarithmic subtype of the actual meromorphic total.
The signed residue uses resK on these logarithmic sections and omits the
terminal function component. The abstract residue extension is evaluated
only through residueMap_eq on a proved logarithmic input.

The five target theorems retain [CharZero K] explicitly. No
characteristic-zero fact is used by their totalization arguments.

The totalization uses the actual sheaves and maps constructed in .5.5 and .5.6.
-/

noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.FiniteOrderedCech
open scoped BigOperators

variable {R : Type} [CommRing R] {n : Nat}
  (G : RelativeStrictSNCPair R n) (A : FiniteAffineCover G)
  (K : Type) [Field K] [Algebra R K]
  [IsDomain R] [IsFractionRing R K]

/-- Actual logarithmic cochains on the finite ordered intersections. -/
abbrev logCochainFrom (a q : Nat) :=
  CechTotal.Cochain
    (fun q sigma => LSK G K (inter G A sigma) q) a q

/-- Actual logarithmic sections, before applying their inclusion in E. -/
abbrev logTotalFrom (a q : Nat) :=
  CechTotal.Total
    (fun q sigma => LSK G K (inter G A sigma) q) a q

abbrev LTot (r : Nat) := logTotalFrom G A K 0 r

abbrev ETot (r : Nat) :=
  CechTotal.Total
    (fun q sigma => ESK G K (inter G A sigma) q) 0 r

abbrev DTot (r : Nat) :=
  CechTotal.Total
    (fun q sigma => NS G (inter G A sigma).val q) 0 r

abbrev DTotK (r : Nat) :=
  CechTotal.Total
    (fun q sigma => NSK G K (inter G A sigma) q) 0 r

/-- The logarithmic inclusion applied independently on each intersection. -/
def includeLogCochain (a q : Nat) :
    LinearMap (RingHom.id K) (logCochainFrom G A K a q)
      ((geometricSheafCover G A K).GenCochain a q) where
  toFun x I := logToEK G (inter G A I.val) K q (x I)
  map_add' x y := by
    funext I
    exact map_add _ (x I) (y I)
  map_smul' c x := by
    funext I
    exact map_smul _ c (x I)

/-- The logarithmic inclusion on each finite total diagonal. -/
def includeLogDiagonal (a q : Nat) :
    LinearMap (RingHom.id K) (logTotalFrom G A K a q)
      ((geometricSheafCover G A K).GenTotal a q) :=
  match q with
  | 0 => includeLogCochain G A K a 0
  | q + 1 =>
      { toFun := fun x =>
          (includeLogCochain G A K a (q + 1) x.1,
            includeLogDiagonal (a + 1) q x.2)
        map_add' := fun _ _ =>
          Prod.ext (map_add _ _ _) (map_add _ _ _)
        map_smul' := fun _ _ =>
          Prod.ext (map_smul _ _ _) (map_smul _ _ _) }

@[simp]
theorem includeLogDiagonal_zero (a : Nat) (x : logTotalFrom G A K a 0) :
    includeLogDiagonal G A K a 0 x = includeLogCochain G A K a 0 x := rfl

@[simp]
theorem includeLogDiagonal_succ (a q : Nat)
    (x : logTotalFrom G A K a (q + 1)) :
    includeLogDiagonal G A K a (q + 1) x =
      (includeLogCochain G A K a (q + 1) x.1,
        includeLogDiagonal G A K (a + 1) q x.2) := rfl

abbrev includeLogTotal (r : Nat) :
    LinearMap (RingHom.id K) (LTot G A K r) (ETot G A K r) :=
  includeLogDiagonal G A K 0 r

/-- Injectivity does not require the cover indices to be inhabited. -/
theorem includeLogDiagonal_injective (a q : Nat) :
    Function.Injective (includeLogDiagonal G A K a q) := by
  induction q generalizing a with
  | zero =>
      intro x y h
      funext I
      exact logToEK_injective G (inter G A I.val) K 0 (congrFun h I)
  | succ q ih =>
      intro x y h
      apply Prod.ext
      next =>
        funext I
        exact logToEK_injective G (inter G A I.val) K (q + 1)
          (congrFun (congrArg Prod.fst h) I)
      next =>
        exact ih (a + 1) (congrArg Prod.snd h)

theorem includeLogTotal_injective (r : Nat) :
    Function.Injective (includeLogTotal G A K r) :=
  includeLogDiagonal_injective G A K 0 r

private theorem includeLogCochain_logarithmic (a q : Nat)
    (x : logCochainFrom G A K a q) :
    Membership.mem ((geometricSheafCover G A K).genLog a q)
      (includeLogCochain G A K a q x) := by
  intro I
  change Membership.mem
    (LinearMap.range (logToEK G (inter G A I.val) K q))
    (logToEK G (inter G A I.val) K q (x I))
  exact Exists.intro (x I) rfl

/-- Every included logarithmic total has logarithmic actual components. -/
theorem includeLogDiagonal_logarithmic (a q : Nat)
    (x : logTotalFrom G A K a q) :
    (geometricSheafCover G A K).TotalLogarithmic a q
      (includeLogDiagonal G A K a q x) := by
  induction q generalizing a with
  | zero => exact includeLogCochain_logarithmic G A K a 0 x
  | succ q ih =>
      exact And.intro
        (includeLogCochain_logarithmic G A K a (q + 1) x.1)
        (ih (a + 1) x.2)

private theorem includeLogCochain_range_iff (a q : Nat)
    (y : (geometricSheafCover G A K).GenCochain a q) :
    (exists x : logCochainFrom G A K a q,
      includeLogCochain G A K a q x = y) <->
      Membership.mem ((geometricSheafCover G A K).genLog a q) y := by
  classical
  constructor
  next =>
    intro hx
    cases hx with
    | intro x hx =>
        cases hx
        exact includeLogCochain_logarithmic G A K a q x
  next =>
    intro hy
    have hp (I : Index (Fin A.card) a) :
        exists x : LSK G K (inter G A I.val) q,
          logToEK G (inter G A I.val) K q x = y I := hy I
    choose x hx using hp
    refine Exists.intro x ?_
    funext I
    exact hx I

/-- The image consists exactly of the componentwise logarithmic totals. -/
theorem includeLogDiagonal_range_iff (a q : Nat)
    (y : (geometricSheafCover G A K).GenTotal a q) :
    (exists x : logTotalFrom G A K a q,
      includeLogDiagonal G A K a q x = y) <->
      (geometricSheafCover G A K).TotalLogarithmic a q y := by
  induction q generalizing a with
  | zero => exact includeLogCochain_range_iff G A K a 0 y
  | succ q ih =>
      constructor
      next =>
        intro hx
        cases hx with
        | intro x hx =>
            cases hx
            exact includeLogDiagonal_logarithmic G A K a (q + 1) x
      next =>
        intro hy
        have hh := (includeLogCochain_range_iff G A K a (q + 1) y.1).mpr hy.1
        have ht := (ih (a + 1) y.2).mpr hy.2
        cases hh with
        | intro x hx =>
            cases ht with
            | intro z hz =>
                exact Exists.intro (x, z) (Prod.ext hx hz)

theorem includeLogTotal_image (r : Nat) :
    Set.range (includeLogTotal G A K r) =
      {y : ETot G A K r |
        (geometricSheafCover G A K).TotalLogarithmic 0 r y} := by
  ext y
  exact includeLogDiagonal_range_iff G A K 0 r y

/-- An actual logarithmic total and a logarithmic total in E are equivalent. -/
def includeLogTotalEquiv (r : Nat) :
    Equiv (LTot G A K r)
      {y : ETot G A K r |
        (geometricSheafCover G A K).TotalLogarithmic 0 r y} :=
  Equiv.ofBijective
    (fun x => Subtype.mk (includeLogTotal G A K r x)
      (includeLogDiagonal_logarithmic G A K 0 r x))
    (And.intro
      (by
        intro x y h
        exact includeLogTotal_injective G A K r (congrArg Subtype.val h))
      (by
        intro y
        have h := (includeLogDiagonal_range_iff G A K 0 r y.val).mpr y.property
        cases h with
        | intro x hx =>
            exact Exists.intro x (Subtype.ext hx)))

@[simp]
theorem includeLogTotalEquiv_apply (r : Nat) (x : LTot G A K r) :
    (includeLogTotalEquiv G A K r x).val =
      includeLogTotal G A K r x := rfl

/-- Actual logarithmic presheaf restrictions on the intersections. -/
def logTotalRestrict {sigma tau : NonemptySet (Fin A.card)}
    (h : sigma.val <= tau.val) (q : Nat) :
    LinearMap (RingHom.id K)
      (LSK G K (inter G A sigma) q) (LSK G K (inter G A tau) q) :=
  restrictLSK G K (inter_antitone G A h) q

abbrev logTotalDerivative (sigma : NonemptySet (Fin A.card)) (q : Nat) :=
  dLK G (inter G A sigma) K q

abbrev logCechDelta :=
  CechTotal.delta K (fun q sigma => LSK G K (inter G A sigma) q)
    (logTotalRestrict G A K)

abbrev logCechDerivative :=
  CechTotal.derivative K (fun q sigma => LSK G K (inter G A sigma) q)
    (logTotalDerivative G A K)

abbrev logDiagonalHead :=
  CechTotal.head K (fun q sigma => LSK G K (inter G A sigma) q)

abbrev logDiagonalDifferential :=
  CechTotal.differential K (fun q sigma => LSK G K (inter G A sigma) q)
    (logTotalRestrict G A K) (logTotalDerivative G A K)

abbrev T_L (r : Nat) :
    LinearMap (RingHom.id K) (LTot G A K r) (LTot G A K (r + 1)) :=
  logDiagonalDifferential G A K 0 r

abbrev T_E (r : Nat) :
    LinearMap (RingHom.id K) (ETot G A K r) (ETot G A K (r + 1)) :=
  (geometricSheafCover G A K).genDifferential 0 r

/-- The integral total differential uses the actual presheaf restrictions. -/
abbrev T_D (r : Nat) :
    LinearMap (RingHom.id R) (DTot G A r) (DTot G A (r + 1)) :=
  CechTotal.differential R
    (fun q sigma => NS G (inter G A sigma).val q)
    (fun h q => restrictNS G (inter_antitone G A h) q)
    (fun sigma q => dN G (inter G A sigma).val q) 0 r

/-- The integral differential is exactly the one in the actual sheaf cover. -/
theorem T_D_eq_divDifferential (r : Nat) :
    T_D G A r = (geometricSheafCover G A K).divDifferential 0 r := by
  -- The cover uses these same section modules and restriction maps.
  rfl

abbrev T_DK (r : Nat) :
    LinearMap (RingHom.id K) (DTotK G A K r) (DTotK G A K (r + 1)) :=
  (geometricSheafCover G A K).divKDifferential 0 r

private theorem includeLogCochain_derivative (a q : Nat)
    (x : logCochainFrom G A K a q) :
    includeLogCochain G A K a (q + 1) (logCechDerivative G A K a q x) =
      (geometricSheafCover G A K).genDerivative a q
        (includeLogCochain G A K a q x) := by
  funext I
  exact (logToEK_d G K (inter G A I.val) q (x I)).symm

private theorem includeLogCochain_delta (a q : Nat)
    (x : logCochainFrom G A K a q) :
    includeLogCochain G A K (a + 1) q (logCechDelta G A K a q x) =
      (geometricSheafCover G A K).genDelta a q
        (includeLogCochain G A K a q x) := by
  have hcomm : forall {sigma tau : NonemptySet (Fin A.card)}
      (h : sigma.val <= tau.val)
      (z : LSK G K (inter G A sigma) q),
      (geometricSheafCover G A K).restrictGen h q
          (logToEK G (inter G A sigma) K q z) =
        logToEK G (inter G A tau) K q (logTotalRestrict G A K h q z) := by
    intro sigma tau h z
    exact logToEK_restrict G K (inter G A sigma) (inter G A tau)
      (inter_antitone G A h) q z
  -- The cochain inclusion is the componentwise FiniteOrderedCech.map.
  exact (congrArg (fun f => f x)
    (FiniteOrderedCech.delta_map K
      (fun sigma => LSK G K (inter G A sigma) q)
      (fun h => logTotalRestrict G A K h q)
      (fun sigma => (geometricSheafCover G A K).Gen sigma q)
      (fun h => (geometricSheafCover G A K).restrictGen h q)
      (fun sigma => logToEK G (inter G A sigma) K q) hcomm a)).symm

private theorem includeLogDiagonal_head (a q : Nat)
    (x : logCochainFrom G A K a q) :
    includeLogDiagonal G A K a q (logDiagonalHead G A K a q x) =
      (geometricSheafCover G A K).genHead a q
        (includeLogCochain G A K a q x) := by
  cases q with
  | zero => exact includeLogDiagonal_zero G A K a x
  | succ q =>
      change includeLogDiagonal G A K a (q + 1) (x, 0) =
        (includeLogCochain G A K a (q + 1) x, 0)
      exact (includeLogDiagonal_succ G A K a q (x, 0)).trans
        (Prod.ext rfl (map_zero (includeLogDiagonal G A K (a + 1) q)))

/-- Naturality on all diagonals, before starting in Cech degree zero. -/
theorem includeLogDiagonal_d (a q : Nat) (x : logTotalFrom G A K a q) :
    includeLogDiagonal G A K a (q + 1)
        (logDiagonalDifferential G A K a q x) =
      (geometricSheafCover G A K).genDifferential a q
        (includeLogDiagonal G A K a q x) := by
  induction q generalizing a with
  | zero =>
      change
        (includeLogCochain G A K a 1
            (((-1 : K) ^ a) • (logCechDerivative G A K a 0 x)),
          includeLogCochain G A K (a + 1) 0 (logCechDelta G A K a 0 x)) =
        (((-1 : K) ^ a) •
            (geometricSheafCover G A K).genDerivative a 0
              (includeLogCochain G A K a 0 x),
          (geometricSheafCover G A K).genDelta a 0
            (includeLogCochain G A K a 0 x))
      apply Prod.ext
      next =>
        exact ((includeLogCochain G A K a 1).map_smul
          ((-1 : K) ^ a) (logCechDerivative G A K a 0 x)).trans
          (congrArg
            (fun z : (geometricSheafCover G A K).GenCochain a 1 =>
              ((-1 : K) ^ a) • z)
            (includeLogCochain_derivative G A K a 0 x))
      next => exact includeLogCochain_delta G A K a 0 x
  | succ q ih =>
      change
        (includeLogCochain G A K a (q + 2)
            (((-1 : K) ^ a) •
              (logCechDerivative G A K a (q + 1) x.1)),
          includeLogDiagonal G A K (a + 1) (q + 1)
            (logDiagonalHead G A K (a + 1) (q + 1)
                (logCechDelta G A K a (q + 1) x.1) +
              logDiagonalDifferential G A K (a + 1) q x.2)) =
        (((-1 : K) ^ a) •
            (geometricSheafCover G A K).genDerivative a (q + 1)
              (includeLogCochain G A K a (q + 1) x.1),
          (geometricSheafCover G A K).genHead (a + 1) (q + 1)
              ((geometricSheafCover G A K).genDelta a (q + 1)
                (includeLogCochain G A K a (q + 1) x.1)) +
            (geometricSheafCover G A K).genDifferential (a + 1) q
              (includeLogDiagonal G A K (a + 1) q x.2))
      apply Prod.ext
      next =>
        exact ((includeLogCochain G A K a (q + 2)).map_smul
          ((-1 : K) ^ a) (logCechDerivative G A K a (q + 1) x.1)).trans
          (congrArg
            (fun z : (geometricSheafCover G A K).GenCochain a (q + 2) =>
              ((-1 : K) ^ a) • z)
            (includeLogCochain_derivative G A K a (q + 1) x.1))
      next =>
        exact ((includeLogDiagonal G A K (a + 1) (q + 1)).map_add
          (logDiagonalHead G A K (a + 1) (q + 1)
            (logCechDelta G A K a (q + 1) x.1))
          (logDiagonalDifferential G A K (a + 1) q x.2)).trans
          (congrArg₂
            (fun u v : (geometricSheafCover G A K).GenTotal (a + 1) (q + 1) => u + v)
            ((includeLogDiagonal_head G A K (a + 1) (q + 1)
              (logCechDelta G A K a (q + 1) x.1)).trans
                (congrArg ((geometricSheafCover G A K).genHead (a + 1) (q + 1))
                  (includeLogCochain_delta G A K a (q + 1) x.1)))
            (ih (a + 1) x.2))

/-- The characteristic-zero binder is retained from targets.lean.
The proof itself uses no characteristic-zero fact. -/
theorem includeLogTotal_d [CharZero K] (r : Nat) (x : LTot G A K r) :
    T_E G A K r (includeLogTotal G A K r x) =
      includeLogTotal G A K (r + 1) (T_L G A K r x) :=
  (includeLogDiagonal_d G A K 0 r x).symm

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.FiniteOrderedCech
open scoped BigOperators

variable {R : Type} [CommRing R] {n : Nat}
  (G : RelativeStrictSNCPair R n) (A : FiniteAffineCover G)
  (K : Type) [Field K] [Algebra R K]
  [IsDomain R] [IsFractionRing R K]

/-- The actual residue commutes with restriction on cover intersections. -/
theorem residueOnIntersection_restrict
    {sigma tau : NonemptySet (Fin A.card)}
    (h : sigma.val <= tau.val) (q : Nat)
    (x : LSK G K (inter G A sigma) (q + 1)) :
    resK G (inter G A tau) K q
      (restrictLSK G K (inter_antitone G A h) (q + 1) x) =
      restrictNSK G K (inter_antitone G A h) q
        (resK G (inter G A sigma) K q x) :=
  residueK_restrict G (inter G A sigma) K (inter G A tau)
    (inter_antitone G A h) q x

/-- Normal-first residue anticommutes with the exterior differential. -/
theorem residueOnIntersection_d
    (sigma : NonemptySet (Fin A.card)) (q : Nat)
    (x : LSK G K (inter G A sigma) (q + 1)) :
    resK G (inter G A sigma) K (q + 1)
      (dLK G (inter G A sigma) K (q + 1) x) =
      -(dNK G (inter G A sigma) K q
        (resK G (inter G A sigma) K q x)) :=
  residueK_d G (inter G A sigma) K q x

/-- The omitted terminal function contributes zero residue after d. -/
theorem residueOnIntersection_d_zero
    (sigma : NonemptySet (Fin A.card))
    (x : LSK G K (inter G A sigma) 0) :
    resK G (inter G A sigma) K 0
      (dLK G (inter G A sigma) K 0 x) = 0 :=
  residueK_d_zero G (inter G A sigma) K x

/-- Generic pullback is injective on each actual integral divisor module. -/
theorem divisorOnIntersectionGeneric_injective
    (sigma : NonemptySet (Fin A.card)) (q : Nat) :
    Function.Injective (genericN G (inter G A sigma) K q) :=
  divisorGeneric_injective G (inter G A sigma) K q

/-- Generic pullback commutes with each integral divisor differential. -/
theorem divisorOnIntersectionGeneric_d
    (sigma : NonemptySet (Fin A.card)) (q : Nat)
    (x : NS G (inter G A sigma).val q) :
    genericN G (inter G A sigma) K (q + 1)
      (dN G (inter G A sigma).val q x) =
      dNK G (inter G A sigma) K q
        (genericN G (inter G A sigma) K q x) :=
  genericN_d G (inter G A sigma) K q x

/-- Generic pullback commutes with actual divisor restrictions. -/
theorem divisorOnIntersectionGeneric_restrict
    {sigma tau : NonemptySet (Fin A.card)}
    (h : sigma.val <= tau.val) (q : Nat)
    (x : NS G (inter G A sigma).val q) :
    genericN G (inter G A tau) K q
      (restrictNS G (inter_antitone G A h) q x) =
      restrictNSK G K (inter_antitone G A h) q
        (genericN G (inter G A sigma) K q x) :=
  genericN_restrict G (inter G A sigma) K (inter G A tau)
    (inter_antitone G A h) q x

/-- Apply the actual residue to each actual logarithmic section. -/
def residueSheafCochain (a q : Nat) :
    LinearMap (RingHom.id K)
      (logCochainFrom G A K a (q + 1))
      ((geometricSheafCover G A K).DivKCochain a q) :=
  FiniteOrderedCech.map K _ _
    (fun sigma => resK G (inter G A sigma) K q) a

@[simp]
theorem residueSheafCochain_apply (a q : Nat)
    (x : logCochainFrom G A K a (q + 1))
    (I : Index (Fin A.card) a) :
    residueSheafCochain G A K a q x I =
      resK G (inter G A I.val) K q (x I) := rfl

/-- The extension residueMap is used only at a proved logarithmic input. -/
theorem residueSheafCochain_include (a q : Nat)
    (x : logCochainFrom G A K a (q + 1)) :
    (geometricSheafCover G A K).residueCochain a q
      (includeLogCochain G A K a (q + 1) x) =
      residueSheafCochain G A K a q x := by
  funext I
  change (geometricSheafCover G A K).residueMap I.val q
      (logToEK G (inter G A I.val) K (q + 1) (x I)) =
    resK G (inter G A I.val) K q (x I)
  -- Evaluate the extension only on the displayed logarithmic range element.
  rw [AdaptedCover.residueMap_eq (geometricSheafCover G A K) I.val q
    (Subtype.mk (logToEK G (inter G A I.val) K (q + 1) (x I))
      (Exists.intro (x I) rfl))]
  exact geometricSheafCover_res_logToEK G A K I.val q (x I)

/-- Signed actual residue on a diagonal; the last function is omitted. -/
def signedResidueDiagonal (a q : Nat) :
    LinearMap (RingHom.id K)
      (logTotalFrom G A K a (q + 1))
      ((geometricSheafCover G A K).DivKTotal a q) :=
  match q with
  | 0 =>
      (SMul.smul ((-1 : K)^a) (residueSheafCochain G A K a 0)).comp
        (LinearMap.fst K _ _)
  | q + 1 =>
      ((SMul.smul ((-1 : K)^a)
          (residueSheafCochain G A K a (q + 1))).comp
        (LinearMap.fst K _ _)).prod
        ((signedResidueDiagonal (a + 1) q).comp
          (LinearMap.snd K _ _))

@[simp]
theorem signedResidueDiagonal_zero (a : Nat)
    (x : logTotalFrom G A K a 1) :
    signedResidueDiagonal G A K a 0 x =
      SMul.smul ((-1 : K)^a) (residueSheafCochain G A K a 0 x.1) := rfl

@[simp]
theorem signedResidueDiagonal_succ (a q : Nat)
    (x : logTotalFrom G A K a (q + 2)) :
    signedResidueDiagonal G A K a (q + 1) x =
      (SMul.smul ((-1 : K)^a)
        (residueSheafCochain G A K a (q + 1) x.1),
        signedResidueDiagonal G A K (a + 1) q x.2) := rfl

/-- Agreement with the existing signed residue, restricted to its log domain. -/
theorem signedResidueDiagonal_agrees (a q : Nat)
    (x : logTotalFrom G A K a (q + 1)) :
    (geometricSheafCover G A K).signedResidue a q
      (includeLogDiagonal G A K a (q + 1) x) =
      signedResidueDiagonal G A K a q x := by
  induction q generalizing a with
  | zero =>
      change SMul.smul ((-1 : K)^a)
          ((geometricSheafCover G A K).residueCochain a 0
            (includeLogCochain G A K a 1 x.1)) =
        SMul.smul ((-1 : K)^a) (residueSheafCochain G A K a 0 x.1)
      rw [residueSheafCochain_include]
  | succ q ih =>
      change
        (SMul.smul ((-1 : K)^a)
            ((geometricSheafCover G A K).residueCochain a (q + 1)
              (includeLogCochain G A K a (q + 2) x.1)),
          (geometricSheafCover G A K).signedResidue (a + 1) q
            (includeLogDiagonal G A K (a + 1) (q + 1) x.2)) =
        (SMul.smul ((-1 : K)^a)
            (residueSheafCochain G A K a (q + 1) x.1),
          signedResidueDiagonal G A K (a + 1) q x.2)
      rw [residueSheafCochain_include, ih (a + 1) x.2]

/-- The signed actual residue in total degree r + 1. -/
abbrev S (r : Nat) :
    LinearMap (RingHom.id K) (LTot G A K (r + 1)) (DTotK G A K r) :=
  signedResidueDiagonal G A K 0 r

theorem signedResidue_includeLogTotal (r : Nat)
    (x : LTot G A K (r + 1)) :
    (geometricSheafCover G A K).signedResidue 0 r
      (includeLogTotal G A K (r + 1) x) = S G A K r x :=
  signedResidueDiagonal_agrees G A K 0 r x

/-- Geometric divisor pullback on an arbitrary finite diagonal. -/
abbrev genericDivisorDiagonal (a q : Nat) :
    LinearMap (algebraMap R K)
      ((geometricSheafCover G A K).DivTotal a q)
      ((geometricSheafCover G A K).DivKTotal a q) :=
  (geometricSheafCover G A K).divTotalToK a q

section DivisorDiagonalProjections

-- Resolve the subtype projection before the untyped lambda index is inferred.
-- Only the literal identifier below is expanded, to the same Subtype.val I term.
local macro_rules
  | `($p:ident) => do
      unless p.getId == `I.val do Lean.Macro.throwUnsupported
      `(Subtype.val $(Lean.mkIdentFrom p `I))

@[simp]
theorem genericDivisorDiagonal_zero (a : Nat)
    (x : (geometricSheafCover G A K).DivTotal a 0) :
    genericDivisorDiagonal G A K a 0 x =
      (fun I => genericN G (inter G A I.val) K 0 (x I)) := by
  refine (AdaptedCover.divTotalToK_zero (geometricSheafCover G A K) a x).trans ?_
  funext I
  exact geometricPullbackNSemilinear_apply G (inter G A I.val) K 0 (x I)

@[simp]
theorem genericDivisorDiagonal_succ (a q : Nat)
    (x : (geometricSheafCover G A K).DivTotal a (q + 1)) :
    genericDivisorDiagonal G A K a (q + 1) x =
      ((fun I => genericN G (inter G A I.val) K (q + 1) (x.1 I)),
        genericDivisorDiagonal G A K (a + 1) q x.2) := by
  refine (AdaptedCover.divTotalToK_succ (geometricSheafCover G A K) a q x).trans ?_
  apply Prod.ext
  next =>
    funext I
    exact geometricPullbackNSemilinear_apply G (inter G A I.val) K (q + 1) (x.1 I)
  next => rfl

end DivisorDiagonalProjections

/-- The scalar extension of the actual integral divisor total. -/
abbrev genericDivisorTotal (r : Nat) :
    LinearMap (algebraMap R K) (DTot G A r) (DTotK G A K r) :=
  genericDivisorDiagonal G A K 0 r

/-- In degree zero this is exactly the componentwise geometric pullback. -/
@[simp]
theorem genericDivisorTotal_zero_apply
    (x : DTot G A 0) (I : Index (Fin A.card) 0) :
    genericDivisorTotal G A K 0 x I =
      genericN G (inter G A I.val) K 0 (x I) := rfl

section PublicTargets

/-- The normal-first residue sign on every actual finite affine cover. -/
theorem signedResidue_totalD [CharZero K] (r : Nat) (x : LTot G A K (r + 1)) :
    T_DK G A K r (S G A K r x) =
      -(S G A K (r + 1) (T_L G A K (r + 1) x)) := by
  have hlog : (geometricSheafCover G A K).TotalLogarithmic 0 (r + 1)
      (includeLogTotal G A K (r + 1) x) :=
    includeLogDiagonal_logarithmic G A K 0 (r + 1) x
  have h := (geometricSheafCover G A K).signedResidue_differential
    (geometricSheafCover_isAdapted G K A) 0 r
    (includeLogTotal G A K (r + 1) x) hlog
  change (geometricSheafCover G A K).signedResidue 0 (r + 1)
      (T_E G A K (r + 1) (includeLogTotal G A K (r + 1) x)) =
    -(T_DK G A K r
      ((geometricSheafCover G A K).signedResidue 0 r
        (includeLogTotal G A K (r + 1) x))) at h
  rw [includeLogTotal_d, signedResidue_includeLogTotal,
    signedResidue_includeLogTotal] at h
  exact (neg_neg (T_DK G A K r (S G A K r x))).symm.trans
    (congrArg (fun y : DTotK G A K (r + 1) => -y) h).symm

/-- No inhabitedness of the cover indices or its intersections is needed. -/
theorem divisorTotalGeneric_injective [CharZero K] (r : Nat) :
    Function.Injective (genericDivisorTotal G A K r) :=
  (geometricSheafCover G A K).divTotalToK_injective
    (geometricSheafCover_isAdapted G K A) 0 r

/-- Actual generic pullback commutes with the divisor total differential. -/
theorem divisorTotalGeneric_d [CharZero K] (r : Nat) (z : DTot G A r) :
    genericDivisorTotal G A K (r + 1) (T_D G A r z) =
      T_DK G A K r (genericDivisorTotal G A K r z) := by
  rw [T_D_eq_divDifferential G A K r]
  exact (geometricSheafCover G A K).divTotalToK_differential
    (geometricSheafCover_isAdapted G K A) 0 r z

/-- Integral closedness is detected in the next generic total degree.

The accepted integralResidue_cocycle does not specialize directly to this
statement: it constructs an integral preimage for a specified prime-power
scalar from prime, unit, denominator-record, and degree hypotheses. Here
c is arbitrary and z is already supplied. We use its accepted injectivity
and differential ingredients for the same final closedness argument.
-/
theorem scaled_integral_residue_closed [CharZero K] (r : Nat)
    (rho : LTot G A K (r + 1))
    (hclosed : T_L G A K (r + 1) rho = 0)
    (c : K) (z : DTot G A r)
    (hz : genericDivisorTotal G A K r z =
      SMul.smul c (S G A K r rho)) :
    T_D G A r z = 0 := by
  apply divisorTotalGeneric_injective G A K (r + 1)
  calc
    genericDivisorTotal G A K (r + 1) (T_D G A r z) =
        T_DK G A K r (genericDivisorTotal G A K r z) :=
      divisorTotalGeneric_d G A K r z
    _ = T_DK G A K r (SMul.smul c (S G A K r rho)) := by rw [hz]
    _ = SMul.smul c (T_DK G A K r (S G A K r rho)) :=
      map_smul (T_DK G A K r) c (S G A K r rho)
    _ = SMul.smul c (-(S G A K (r + 1)
        (T_L G A K (r + 1) rho))) := by
      rw [signedResidue_totalD G A K r rho]
    _ = 0 := by simp only [hclosed, map_zero, neg_zero, SMul.smul_eq_hSMul, smul_zero]
    _ = genericDivisorTotal G A K (r + 1) 0 :=
      (map_zero (genericDivisorTotal G A K (r + 1))).symm

end PublicTargets

end Projective.CommonResidue.GeometricSNC
