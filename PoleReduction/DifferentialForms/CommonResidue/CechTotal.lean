import PoleReduction.DifferentialForms.FiniteOrderedCech

/-!
# Total cochains on an ordered cover

The recursive diagonal stores Cech cochains from bidegree `(a,q)` through
`(a+q,0)`. Restriction commutes with the differential, so the mixed terms
in `T = delta + (-1)^a d` cancel.
-/

noncomputable section
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.CommonResidue.CechTotal
open FiniteOrderedCech
open scoped BigOperators
universe u v w
variable {ι : Type v} [LinearOrder ι]
variable (S : Type u) [CommRing S]
  (F : ℕ → NonemptySet ι → Type w)
  [∀ q σ, AddCommGroup (F q σ)] [∀ q σ, Module S (F q σ)]

abbrev Cochain (a q : ℕ) := Cochains (F q) a

variable (res : ∀ {σ τ : NonemptySet ι}, σ.val ⊆ τ.val → ∀ q, F q σ →ₗ[S] F q τ)
  (d : ∀ σ q, F q σ →ₗ[S] F (q + 1) σ)

def delta (a q : ℕ) : Cochain F a q →ₗ[S] Cochain F (a + 1) q :=
  FiniteOrderedCech.delta S (F q) (fun h => res h q) a

def derivative (a q : ℕ) : Cochain F a q →ₗ[S] Cochain F a (q + 1) :=
  FiniteOrderedCech.map S (F q) (F (q + 1)) (fun σ => d σ q) a

theorem delta_sq
    (hcomp : ∀ {σ τ υ : NonemptySet ι} (h : σ.val ⊆ τ.val)
      (h' : τ.val ⊆ υ.val) q, (res h' q).comp (res h q) = res (h.trans h') q)
    (a q : ℕ) (x : Cochain F a q) :
    delta S F res (a + 1) q (delta S F res a q x) = 0 :=
  congrArg (fun f => f x) (FiniteOrderedCech.delta_comp S (F q)
    (fun h => res h q) (fun h h' => hcomp h h' q) a)

theorem derivative_delta
    (hcomm : ∀ {σ τ : NonemptySet ι} (h : σ.val ⊆ τ.val) q (x : F q σ),
      d τ q (res h q x) = res h (q + 1) (d σ q x))
    (a q : ℕ) (x : Cochain F a q) :
    derivative S F d (a + 1) q (delta S F res a q x) =
      delta S F res a (q + 1) (derivative S F d a q x) := by
  exact (congrArg (fun f => f x) (FiniteOrderedCech.delta_map S (F q)
    (fun h => res h q) (F (q + 1)) (fun h => res h (q + 1))
    (fun σ => d σ q) (fun h x => (hcomm h q x).symm) a)).symm

omit [LinearOrder ι] in
theorem derivative_sq_apply
    (hdd : ∀ σ q (x : F q σ), d σ (q + 1) (d σ q x) = 0)
    (a q : ℕ) (x : Cochain F a q) :
    derivative S F d a (q + 1) (derivative S F d a q x) = 0 := by
  funext I
  exact hdd I.val q (x I)

theorem mixed_terms
    (hcomm : ∀ {σ τ : NonemptySet ι} (h : σ.val ⊆ τ.val) q (x : F q σ),
      d τ q (res h q x) = res h (q + 1) (d σ q x))
    (a q : ℕ) (x : Cochain F a q) :
    delta S F res a (q + 1) ((-1 : S)^a • derivative S F d a q x) +
      (-1 : S)^(a + 1) • derivative S F d (a + 1) q (delta S F res a q x) = 0 := by
  rw [derivative_delta S F res d hcomm]
  simp [pow_succ]

/-- The actual diagonal starting in bidegree `(a,q)` and ending in degree-zero forms. -/
def Total (a q : Nat) : Type (max v w) :=
  match q with
  | 0 => Cochain F a 0
  | q + 1 => Cochain F a (q + 1) ×
      Total (a + 1) q

instance totalAddCommGroup (a q : Nat) :
    AddCommGroup (Total F a q) :=
  match q with
  | 0 => inferInstanceAs (AddCommGroup (Cochain F a 0))
  | q + 1 =>
      letI := totalAddCommGroup (a + 1) q
      inferInstanceAs (AddCommGroup (Cochain F a (q + 1) ×
        Total F (a + 1) q))

instance totalModule (a q : Nat) :
    Module S (Total F a q) :=
  match q with
  | 0 => inferInstanceAs (Module S (Cochain F a 0))
  | q + 1 =>
      letI := totalModule (a + 1) q
      inferInstanceAs (Module S (Cochain F a (q + 1) ×
        Total F (a + 1) q))

/-- Include one bidegree as the first component of its actual total diagonal. -/
def head (a q : Nat) :
    Cochain F a q →ₗ[S] Total F a q :=
  match q with
  | 0 => LinearMap.id
  | _ + 1 => LinearMap.prod LinearMap.id 0

omit [LinearOrder ι] in
@[simp]
theorem head_zero (a : Nat) (x : Cochain F a 0) :
    head S F a 0 x = x := rfl

omit [LinearOrder ι] in
@[simp]
theorem head_succ (a q : Nat)
    (x : Cochain F a (q + 1)) :
    head S F a (q + 1) x = (x, 0) := rfl

/-- The actual total differential `delta + (-1)^a d`. -/
def differential (a q : Nat) :
    Total F a q →ₗ[S]
      Total F a (q + 1) :=
  match q with
  | 0 =>
      ((-1 : S) ^ a • derivative S F d a 0).prod
        (delta S F res a 0)
  | q + 1 =>
      (((-1 : S) ^ a • derivative S F d a (q + 1)).comp
        (LinearMap.fst S _ _)).prod
        ((((head S F (a + 1) (q + 1)).comp
            (delta S F res a (q + 1))).comp (LinearMap.fst S _ _) +
          (differential (a + 1) q).comp
            (LinearMap.snd S _ _)))

@[simp]
theorem differential_zero (a : Nat)
    (x : Cochain F a 0) :
    differential S F res d a 0 x =
      ((-1 : S) ^ a • derivative S F d a 0 x,
        delta S F res a 0 x) := rfl

@[simp]
theorem differential_succ (a q : Nat)
    (x : Total F a (q + 1)) :
    differential S F res d a (q + 1) x =
      ((-1 : S) ^ a • derivative S F d a (q + 1) x.1,
        head S F (a + 1) (q + 1)
          (delta S F res a (q + 1) x.1) +
        differential S F res d (a + 1) q x.2) := rfl

/-- The horizontal and vertical parts on a single included bidegree. -/
theorem differential_head (a q : Nat)
    (x : Cochain F a q) :
    differential S F res d a q
        (head S F a q x) =
      ((-1 : S) ^ a • derivative S F d a q x,
        head S F (a + 1) q
          (delta S F res a q x)) := by
  cases q <;> simp

variable (hcomp : ∀ {σ τ υ : NonemptySet ι} (h : σ.val ⊆ τ.val)
    (h' : τ.val ⊆ υ.val) q, (res h' q).comp (res h q) = res (h.trans h') q)
  (hcomm : ∀ {σ τ : NonemptySet ι} (h : σ.val ⊆ τ.val) q (x : F q σ),
    d τ q (res h q x) = res h (q + 1) (d σ q x))
  (hdd : ∀ σ q (x : F q σ), d σ (q + 1) (d σ q x) = 0)

include hcomp hcomm in
private theorem total_mixed_cancel (a q : Nat)
    (x : Cochain F a q) :
    head S F (a + 1) (q + 1)
        (delta S F res a (q + 1)
          ((-1 : S) ^ a • derivative S F d a q x)) +
      differential S F res d (a + 1) q
        (head S F (a + 1) q
          (delta S F res a q x)) = 0 := by
  rw [differential_head]
  rw [head_succ]
  apply Prod.ext
  · exact mixed_terms S F res d hcomm a q x
  · change 0 + head S F (a + 2) q
      (delta S F res (a + 1) q
        (delta S F res a q x)) = 0
    rw [delta_sq S F res hcomp, map_zero, add_zero]

include hcomp hcomm hdd in
/-- The actual total differential squares to zero in every degree. -/
theorem differential_sq_apply (a q : Nat)
    (x : Total F a q) :
    differential S F res d a (q + 1)
      (differential S F res d a q x) = 0 := by
  induction q generalizing a with
  | zero =>
      rw [differential_zero, differential_succ]
      apply Prod.ext
      · simp [derivative_sq_apply S F d hdd]
      · change head S F (a + 1) 1
            (delta S F res a 1
              ((-1 : S) ^ a • derivative S F d a 0 x)) +
          differential S F res d (a + 1) 0
            (delta S F res a 0 x) = 0
        simpa only [head_zero] using total_mixed_cancel S F res d hcomp hcomm a 0 x
  | succ q ih =>
      rw [differential_succ, differential_succ]
      apply Prod.ext
      · simp [derivative_sq_apply S F d hdd]
      · rw [map_add, ih (a + 1) x.2, add_zero]
        exact total_mixed_cancel S F res d hcomp hcomm a (q + 1) x.1

include hcomp hcomm hdd in
/-- Square-zero as an equality of the actual total linear maps. -/
theorem differential_comp (a q : Nat) :
    (differential S F res d a (q + 1)).comp
      (differential S F res d a q) = 0 := by
  ext x
  exact differential_sq_apply S F res d hcomp hcomm hdd a q x

/-- A primitive for a diagonal of exterior length zero has no components. -/
def Primitive (a q : Nat) : Type (max v w) :=
  match q with
  | 0 => PUnit
  | q + 1 => Total F a q

/-- The boundary of a primitive; in terminal degree zero it is zero. -/
def primitiveDifferential (a q : Nat) :
    Primitive F a q → Total F a q :=
  match q with
  | 0 => fun _ => 0
  | q + 1 => differential S F res d a q

/-- Prepend the actual local primitive to the remaining higher-intersection primitives. -/
def primitiveCons (a q : Nat) (x : Cochain F a q)
    (y : Primitive F (a + 1) q) :
    Primitive F a (q + 1) :=
  match q with
  | 0 => x
  | _ + 1 => (x, y)

/-- The boundary retains both the signed vertical part and the face defect. -/
theorem primitiveDifferential_cons (a q : Nat)
    (x : Cochain F a q)
    (y : Primitive F (a + 1) q) :
    primitiveDifferential S F res d a (q + 1)
        (primitiveCons F a q x y) =
      ((-1 : S) ^ a • derivative S F d a q x,
        head S F (a + 1) q
          (delta S F res a q x) +
        primitiveDifferential S F res d (a + 1) q y) := by
  cases q <;> simp [primitiveDifferential, primitiveCons]

include hcomp hcomm hdd in
/-- Every chosen primitive has a closed total boundary, including the terminal case. -/
theorem differential_primitive (a q : Nat)
    (x : Primitive F a q) :
    differential S F res d a q
      (primitiveDifferential S F res d a q x) = 0 := by
  cases q with
  | zero =>
      change differential S F res d a 0 0 = 0
      exact map_zero _
  | succ q => exact differential_sq_apply S F res d hcomp hcomm hdd a q x

end Projective.CommonResidue.CechTotal
