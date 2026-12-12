import Joint.FlowContext
import Joint.FlowProjection
import Joint.FlowLive
import Joint.FlowPsi
import HOmega

/-!
# Classification and completeness for one normal function

Input zero denotes the fixed reference. A positive input `e+1` selects the
tagged kernel for `e` at the initial node `Nat.pair e 0`. All applications
are indistinguishable by finite normal results in arbitrary contexts.
-/

namespace Joint

open HOmega HOmega.Encoding HOmega.T Encodable Denumerable

variable {a : Code} {P : ℕ → Prop}

theorem output_family (a : Code) (n : ℕ) : Family (output a n) := by
  cases n with
  | zero => exact .base 0 0
  | succ e => exact .input a e 0 (Nat.pair e 0) 0

theorem output_primrec (a : Code) : Primrec (output a) := by
  have kernel := T.primrec_app.comp (U_primrec a) (U_primrec a)
  have seeded := T.primrec_app.comp (T.primrec_app.comp kernel (.const gamma)) (.const (tick 0))
  have pos : Primrec (fun e => value a e 0 (Nat.pair e 0) 0) :=
    T.primrec_app.comp (T.primrec_app.comp seeded (num_pr.comp paired_index)) (.const _)
  exact (Primrec.nat_casesOn₁ ref pos).of_eq (by intro n; cases n <;> rfl)

theorem output_injective (a : Code) : Function.Injective (output a) := by
  have head {x y : T} {s r : Nat} (e : runAt x 0 s 0 = runAt y 0 r 0) : x = y :=
    (T.app.inj (T.app.inj (T.app.inj (T.app.inj e).1).1).1).1
  intro i j h
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ k => exact (V_ne_U a k (T.app.inj (head h)).1).elim
  | succ e =>
    cases j with
    | zero => exact (V_ne_U a e (T.app.inj (head h.symm)).1).elim
    | succ k => exact congrArg Nat.succ (U_injective a (T.app.inj (head h)).1)

theorem psi_primrec (a : Code) : Primrec (fun n => psi a ⬝ num n) :=
  T.primrec_app.comp (.const _) num_pr

theorem psi_injective (a : Code) : Function.Injective (fun n => psi a ⬝ num n) :=
  fun _ _ h => num_inj (T.app.inj h).2

theorem psi_ground (a : Code) (n : ℕ) : (psi a ⬝ num n).Ground :=
  (psi_ready a).1.app (num_ground n)

theorem psi_sol (a : Code) (n : ℕ) : Sol (psi a ⬝ num n) :=
  (output_family a n).sol.back (psi_beta a n).red

theorem psi_bohm (a : Code) (n : ℕ) : Bohm.EqBT (psi a ⬝ num n) ref := by
  intro d z
  exact Iff.trans ⟨fun h => h.move (psi_beta a n),fun h => h.back (psi_beta a n)⟩
    ((output_family a n).bohm (.base 0 0) d z)

theorem psi_bohm_pair (a : Code) (i j : ℕ) : Bohm.EqBT (psi a ⬝ num i) (psi a ⬝ num j) :=
  fun d z => (psi_bohm a i d z).trans (psi_bohm a j d z).symm

theorem psi_context (a : Code) (n : ℕ) (c r : T) (nf : BNF r) :
    BetaRed (c.fill (psi a ⬝ num n)) r ↔ BetaRed (c.fill ref) r := by
  have e := beta_fill (psi_beta a n) c
  rw [ref, ← Family.beta_context (output_family a n) (.base 0 0) c nf]
  refine ⟨?_,e.trans⟩
  intro h
  obtain ⟨s,rs,ys⟩ := h.confluent e
  exact (nf.fixed_beta rs).symm ▸ ys

theorem psi_context_pair (a : Code) (i j : ℕ) (c r : T) (nf : BNF r) :
    BetaRed (c.fill (psi a ⬝ num i)) r ↔ BetaRed (c.fill (psi a ⬝ num j)) r :=
  (psi_context a i c r nf).trans (psi_context a j c r nf).symm

theorem psi_normal_context (a : Code) (n : ℕ) (c r : T) (nf : NF r) :
    Red none (c.fill (psi a ⬝ num n)) r ↔ Red none (c.fill ref) r := by
  have e := (beta_fill (psi_beta a n) c).red
  rw [ref, ← Family.normal_context (output_family a n) (.base 0 0) c nf]
  exact ⟨fun h => e.to_normal h nf,e.trans⟩

theorem psi_morris (a : Code) (i j : ℕ) : Morris (psi a ⬝ num i) (psi a ⬝ num j) := by
  intro c
  constructor
  · rintro ⟨r,e,nf⟩
    exact ⟨r,(psi_context_pair a i j c r nf).mp e,nf⟩
  · rintro ⟨r,e,nf⟩
    exact ⟨r,(psi_context_pair a i j c r nf).mpr e,nf⟩

/-- The reference class with the index zero reserved for the reference itself. -/
def accepted (P : ℕ → Prop) : ℕ → Prop
  | 0 => True
  | e+1 => P e

theorem output_h (spec : ∀ e, P e ↔ Bar a (Nat.pair e 0)) (i j : ℕ) :
    H (output a i) (output a j) ↔ i = j ∨ accepted P i ∧ accepted P j := by
  by_cases h : i = j
  · subst j
    exact ⟨fun _ => .inl rfl,fun _ => .refl (output_family a i).ground⟩
  rw [or_iff_right h]
  cases i with
  | zero =>
    cases j with
    | zero => contradiction
    | succ e =>
      have k := (reduction a e 0 (Nat.pair e 0)).trans (spec e).symm
      exact ⟨fun g => ⟨trivial,k.mp g.symm⟩,fun g => (k.mpr g.2).symm⟩
  | succ e =>
    cases j with
    | zero =>
      have k := (reduction a e 0 (Nat.pair e 0)).trans (spec e).symm
      exact ⟨fun g => ⟨k.mp g,trivial⟩,fun g => k.mpr g.1⟩
    | succ k =>
      have ne : U a e ≠ U a k := fun eq => h (congrArg Nat.succ (U_injective a eq))
      exact (pair_reduction ne 0 (Nat.pair e 0) (Nat.pair k 0)).trans
        (and_congr (spec e).symm (spec k).symm)

theorem psi_output_h (a : Code) (i j : ℕ) :
    H (psi a ⬝ num i) (psi a ⬝ num j) ↔ H (output a i) (output a j) := by
  have h (n : ℕ) := H.red (psi_ground a n) (psi_beta a n).red
  exact ⟨fun e => (h i).symm.trans (e.trans (h j)),fun e => (h i).trans (e.trans (h j).symm)⟩

theorem psi_h (spec : ∀ e, P e ↔ Bar a (Nat.pair e 0)) (i j : ℕ) :
    H (psi a ⬝ num i) (psi a ⬝ num j) ↔ i = j ∨ accepted P i ∧ accepted P j :=
  (psi_output_h a i j).trans (output_h spec i j)

theorem psi_reduction (a : Code) (e : ℕ) :
    H (psi a ⬝ num (e+1)) (psi a ⬝ num 0) ↔ Bar a (Nat.pair e 0) :=
  (psi_output_h a (e+1) 0).trans (reduction a e 0 (Nat.pair e 0))

/-- The inverse image of the reference class is zero together with the
    successors of the accepted indices. -/
theorem psi_class (spec : ∀ e, P e ↔ Bar a (Nat.pair e 0)) (n : ℕ) :
    H (psi a ⬝ num n) (psi a ⬝ num 0) ↔ accepted P n := by
  cases n with
  | zero => exact ⟨fun _ => trivial,fun _ => H.refl (psi_ground a 0)⟩
  | succ e => exact (psi_reduction a e).trans (spec e).symm

/-- Each lightface Π¹₁ set prescribes the entire equivalence relation. -/
theorem classification (hp : Pi11 P) :
    ∃ a : Code, (∀ e, a.mem (Nat.pair e 0)) ∧
      (∀ i j, H (output a i) (output a j) ↔ i = j ∨ accepted P i ∧ accepted P j) ∧
      (∀ i j, H (psi a ⬝ num i) (psi a ⬝ num j) ↔ i = j ∨ accepted P i ∧ accepted P j) := by
  obtain ⟨a,live,spec⟩ := compile_live hp
  exact ⟨a,live,output_h spec,psi_h spec⟩

def refClass (e : ℕ) : Prop := H (ofNat T e) ref

theorem ref_hard (hp : Pi11 P) :
    ∃ a : Code, (∀ e, a.mem (Nat.pair e 0)) ∧
      Primrec (fun e => output a (e+1)) ∧ Function.Injective (fun e => output a (e+1)) ∧
      ∀ e, P e ↔ H (output a (e+1)) ref := by
  obtain ⟨a,live,spec⟩ := compile_live hp
  exact ⟨a,live,(output_primrec a).comp Primrec.succ,(output_injective a).comp Nat.succ_injective,
    fun e => (spec e).trans (reduction a e 0 (Nat.pair e 0)).symm⟩

theorem ref_strong : Universal.Strong refClass := by
  refine ⟨pi11_eq (Primrec.ofNat T) (.const ref),?_⟩
  intro P hp
  obtain ⟨a,_,r,i,e⟩ := ref_hard hp
  refine ⟨fun n => encode (output a (n+1)), Primrec.encode.comp r,
    Encodable.encode_injective.comp i, fun n => ?_⟩
  rw [refClass, ofNat_encode]
  exact e n

theorem complete_of_strong (h : Universal.Strong P) : CompleteSet P := by
  refine ⟨(setPi11_iff _).mpr h.1,fun Q hq => ?_⟩
  obtain ⟨f,hf,i,e⟩ := h.2 Q ((setPi11_iff _).mp hq)
  exact ⟨f,hf.to_comp,i,e⟩

theorem ref_complete : CompleteSet refClass := complete_of_strong ref_strong

/-- Successor lifts any primitive recursive one-one reduction to the input
    predicate to one for the numeral applications. -/
theorem psi_strong_of (hp : Universal.Strong P) (spec : ∀ e, P e ↔ Bar a (Nat.pair e 0)) :
    Universal.Strong (fun n => H (psi a ⬝ num n) (psi a ⬝ num 0)) := by
  refine ⟨pi11_eq (psi_primrec a) (.const _),?_⟩
  intro Q hq
  obtain ⟨f,hf,i,e⟩ := hp.2 Q hq
  exact ⟨fun n => f n + 1, Primrec.succ.comp hf, Nat.succ_injective.comp i,
    fun n => (e n).trans (psi_class spec (f n + 1)).symm⟩

/-- Compile the fixed reference class once. Only the argument of the
    resulting closed abstraction varies. -/
theorem psi_strong : ∃ a : Code, (∀ e, a.mem (Nat.pair e 0)) ∧
    Universal.Strong (fun n => H (psi a ⬝ num n) (psi a ⬝ num 0)) := by
  obtain ⟨a,live,spec⟩ := compile_live ref_strong.1
  exact ⟨a,live,psi_strong_of ref_strong spec⟩

theorem psi_complete : ∃ a : Code, (∀ e, a.mem (Nat.pair e 0)) ∧
    CompleteSet (fun n => H (psi a ⬝ num n) (psi a ⬝ num 0)) := by
  obtain ⟨a,live,h⟩ := psi_strong
  exact ⟨a,live,complete_of_strong h⟩

end Joint
