import PoleReduction.DifferentialForms.CommonResidue.CechTotal

/-!
# Bounded descent in the total Cech complex

Exact positive Cech rows give a compatible head and a bounded primitive when the
exterior derivative preserves the bounds. Degree-zero gluing turns the head into
a bounded global representative.
-/

noncomputable section
set_option maxRecDepth 2048
open scoped BigOperators

namespace Projective.CommonResidue.CechTotal

open FiniteOrderedCech
universe u v w
variable {ι : Type v} [LinearOrder ι]
variable (R : Type u) [CommRing R]
  (F : ℕ → NonemptySet ι → Type w)
  [∀ q I, AddCommGroup (F q I)] [∀ q I, Module R (F q I)]

variable (B : ∀ q I, Submodule R (F q I))

/-- Each component has the pole bound assigned to its exterior degree. -/
def Bounded (a q : ℕ) : Total F a q → Prop :=
  match q with
  | 0 => fun x => ∀ I, x I ∈ B 0 I.val
  | q + 1 => fun x => (∀ I, x.1 I ∈ B (q + 1) I.val) ∧ Bounded (a + 1) q x.2

def PrimitiveBounded (a q : ℕ) : Primitive F a q → Prop :=
  match q with
  | 0 => fun _ => True
  | q + 1 => Bounded R F B a q

variable (res : ∀ {I J : NonemptySet ι}, I.val ⊆ J.val → ∀ q, F q I →ₗ[R] F q J)
  (d : ∀ I q, F q I →ₗ[R] F (q + 1) I)
  (hcomp : ∀ {I J K : NonemptySet ι} (h : I.val ⊆ J.val)
    (h' : J.val ⊆ K.val) q, (res h' q).comp (res h q) = res (h.trans h') q)
  (hcomm : ∀ {I J : NonemptySet ι} (h : I.val ⊆ J.val) q (x : F q I),
    d J q (res h q x) = res h (q + 1) (d I q x))
  (hdd : ∀ I q (x : F q I), d I (q + 1) (d I q x) = 0)

include hcomp hcomm hdd in
/-- In total degree `q`, elimination uses exact rows only in exterior degrees below `q`. -/
theorem bounded_elimination_of_rows_below
    (hdB : ∀ I q (x : F q I), x ∈ B q I → d I q x ∈ B (q + 1) I)
    (a q : ℕ)
    (hrows : ∀ a i, i < q → ∀ x : Cochain F (a + 1) i,
      (∀ I, x I ∈ B i I.val) → delta R F res (a + 1) i x = 0 →
      ∃ y : Cochain F a i, (∀ I, y I ∈ B i I.val) ∧ delta R F res a i y = x)
    (x : Total F a q) (hx : Bounded R F B a q x)
    (hclosed : (differential R F res d a q x).2 = 0) :
    ∃ eta : Cochain F a q, ∃ nu : Primitive F a q,
      (∀ I, eta I ∈ B q I.val) ∧ delta R F res a q eta = 0 ∧
      PrimitiveBounded R F B a q nu ∧
      x = head R F a q eta + primitiveDifferential R F res d a q nu := by
  induction q generalizing a with
  | zero =>
      refine ⟨x, PUnit.unit, hx, ?_, True.intro, ?_⟩
      · exact (congrArg Prod.snd (differential_zero R F res d a x)).symm.trans hclosed
      · exact (head_zero R F a x).symm.trans (add_zero _).symm
  | succ q ih =>
      have htail :
          (differential R F res d (a + 1) q x.2).2 = 0 := by
        have hh := congrArg
          (fun z : Total F (a + 1) (q + 1) => z.2) hclosed
        rw [differential_succ, head_succ] at hh
        change 0 + (differential R F res d (a + 1) q x.2).2 = 0 at hh
        simpa only [zero_add] using hh
      rcases ih (a + 1) (fun a i hi => hrows a i (Nat.lt_succ_of_lt hi)) x.2 hx.2 htail with
        ⟨eta, nu, hetaB, hetaDelta, hnuB, htail_eq⟩
      obtain ⟨y, hyB, hy⟩ := hrows a q (Nat.lt_succ_self q) eta hetaB hetaDelta
      let eta' : Cochain F a (q + 1) :=
        x.1 - (-1 : R) ^ a • derivative R F d a q y
      let nu' : Primitive F a (q + 1) := primitiveCons F a q y nu
      have heq : x = head R F a (q + 1) eta' +
          primitiveDifferential R F res d a (q + 1) nu' := by
        dsimp only [eta', nu']
        rw [head_succ, primitiveDifferential_cons, hy]
        apply Prod.ext
        · exact (sub_add_cancel _ _).symm
        · change x.2 = 0 + (head R F (a + 1) q eta +
            primitiveDifferential R F res d (a + 1) q nu)
          simpa only [zero_add] using htail_eq
      have heta' : delta R F res a (q + 1) eta' = 0 := by
        have hh := hclosed
        rw [heq, map_add,
          differential_primitive R F res d hcomp hcomm hdd a (q + 1) nu',
          add_zero, differential_head, head_succ] at hh
        exact congrArg Prod.fst hh
      refine ⟨eta', nu', ?_, heta', ?_, heq⟩
      · intro I
        change x.1 I - (-1 : R) ^ a •
          (derivative R F d a q y) I ∈ B (q + 1) I.val
        apply (B (q + 1) I.val).sub_mem (hx.1 I)
        apply (B (q + 1) I.val).smul_mem
        simpa only [derivative, FiniteOrderedCech.map_apply] using
          hdB I.val q (y I) (hyB I)
      · dsimp only [nu']
        cases q with
        | zero => exact hyB
        | succ q => exact ⟨hyB, hnuB⟩

include hcomp hcomm hdd in
/-- Bounded horizontal primitives eliminate all positive Cech components. -/
theorem bounded_elimination
    (hdB : ∀ I q (x : F q I), x ∈ B q I → d I q x ∈ B (q + 1) I)
    (hrows : ∀ a q (x : Cochain F (a + 1) q),
      (∀ I, x I ∈ B q I.val) → delta R F res (a + 1) q x = 0 →
      ∃ y : Cochain F a q, (∀ I, y I ∈ B q I.val) ∧ delta R F res a q y = x)
    (a q : ℕ) (x : Total F a q) (hx : Bounded R F B a q x)
    (hclosed : (differential R F res d a q x).2 = 0) :
    ∃ eta : Cochain F a q, ∃ nu : Primitive F a q,
      (∀ I, eta I ∈ B q I.val) ∧ delta R F res a q eta = 0 ∧
      PrimitiveBounded R F B a q nu ∧
      x = head R F a q eta + primitiveDifferential R F res d a q nu :=
  bounded_elimination_of_rows_below R F B res d hcomp hcomm hdd hdB a q
    (fun a i _ => hrows a i) x hx hclosed

include hcomp hcomm hdd in
/-- On an affine cover, a total primitive of a compatible head has a compatible primitive. -/
theorem head_boundary_has_compatible_primitive
    (hrows : ∀ a q (x : Cochain F (a + 1) q), delta R F res (a + 1) q x = 0 →
      ∃ y : Cochain F a q, delta R F res a q y = x)
    (q : ℕ) (x : Cochain F 0 (q + 1)) (tau : Total F 0 q)
    (htau : differential R F res d 0 q tau = head R F 0 (q + 1) x) :
    ∃ eta : Cochain F 0 q, delta R F res 0 q eta = 0 ∧ derivative R F d 0 q eta = x := by
  have htop : ∀ a q (z : Total F a q),
      Bounded R F (fun q I => (⊤ : Submodule R (F q I))) a q z := by
    intro a q
    induction q generalizing a with
    | zero =>
        intro z I
        exact Submodule.mem_top
    | succ q ih =>
        intro z
        exact ⟨fun I => Submodule.mem_top, ih (a + 1) z.2⟩
  have htauclosed : (differential R F res d 0 q tau).2 = 0 := by
    rw [htau, head_succ]
  obtain ⟨eta, nu, hetaB, heta, hnu, heq⟩ :=
    bounded_elimination R F (fun q I => (⊤ : Submodule R (F q I)))
      res d hcomp hcomm hdd
      (by
        intro I q y hy
        exact Submodule.mem_top)
      (by
        intro a q y hy hdy
        obtain ⟨z, hz⟩ := hrows a q y hdy
        exact ⟨z, fun I => Submodule.mem_top, hz⟩)
      0 q tau (htop 0 q tau) htauclosed
  refine ⟨eta, heta, ?_⟩
  have hdiff :
      head R F 0 (q + 1) x =
        differential R F res d 0 q (head R F 0 q eta) := by
    calc
      head R F 0 (q + 1) x = differential R F res d 0 q tau := htau.symm
      _ = differential R F res d 0 q (head R F 0 q eta) := by
        rw [heq, map_add,
          differential_primitive R F res d hcomp hcomm hdd, add_zero]
  simpa only [head_succ, differential_head, pow_zero, one_smul] using
    (congrArg Prod.fst hdiff).symm

include hcomp hcomm hdd in
/-- Sheaf gluing turns the bounded head into one global bounded form. -/
theorem bounded_global_representative
    (hdB : ∀ I q (x : F q I), x ∈ B q I → d I q x ∈ B (q + 1) I)
    (hrows : ∀ a q (x : Cochain F (a + 1) q),
      (∀ I, x I ∈ B q I.val) → delta R F res (a + 1) q x = 0 →
      ∃ y : Cochain F a q, (∀ I, y I ∈ B q I.val) ∧ delta R F res a q y = x)
    (q : ℕ) (G : Type*) [AddCommGroup G] [Module R G]
    (restrict : G →ₗ[R] Cochain F 0 q) (BG : Submodule R G)
    (hglue : ∀ eta : Cochain F 0 q,
      delta R F res 0 q eta = 0 → (∀ I, eta I ∈ B q I.val) →
        ∃ g ∈ BG, restrict g = eta)
    (x : Total F 0 q) (hx : Bounded R F B 0 q x)
    (hclosed : differential R F res d 0 q x = 0) :
    ∃ g ∈ BG, ∃ nu : Primitive F 0 q,
      PrimitiveBounded R F B 0 q nu ∧
      x = head R F 0 q (restrict g) + primitiveDifferential R F res d 0 q nu := by
  have htailclosed : (differential R F res d 0 q x).2 = 0 := by
    exact congrArg Prod.snd hclosed
  obtain ⟨eta, nu, hetaB, heta, hnu, heq⟩ :=
    bounded_elimination R F B res d hcomp hcomm hdd hdB hrows
      0 q x hx htailclosed
  obtain ⟨g, hg, hrestrict⟩ := hglue eta heta hetaB
  refine ⟨g, hg, nu, hnu, ?_⟩
  rw [hrestrict]
  exact heq

end Projective.CommonResidue.CechTotal
