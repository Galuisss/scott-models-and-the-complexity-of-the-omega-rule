import HOmega.FixedComplete
import HOmega.FixedMorris

namespace HOmega.Universal

open Encoding Fixed Encodable T

/-- Completeness under primitive recursive injections on natural numbers. -/
def Strong (Q : ℕ → Prop) : Prop :=
  Pi11 Q ∧ ∀ P, Pi11 P → ∃ f : ℕ → ℕ, Primrec f ∧ Function.Injective f ∧
    ∀ n, P n ↔ Q (f n)

theorem Strong.complete {P : ℕ → Prop} (h : Strong P) : Complete P := by
  refine ⟨h.1,fun Q hq => ?_⟩
  obtain ⟨f,a,_,e⟩ := h.2 Q hq
  exact ⟨f,a,e⟩

def atInput (u : T) (n : ℕ) := u ⬝ u ⬝ num n ⬝ num 0

/-- Suppress the self-application until a Scott numeral arrives. -/
def gate (u : T) := lam (Encoding.guard (var 0) ⬝ u ⬝ u ⬝ var 0 ⬝ num 0)

variable {u f x y : T} {j : ℕ}

private theorem neutral_nf (p : NF x) (q : NF y) (a : neutral x) : NF (x ⬝ y) := by
  intro z h
  cases h with
  | beta => exact a
  | left h => exact p _ h
  | right h => exact q _ h

private theorem lam_nf (h : NF x) (a : etaFree x) : NF (.lam x) := by
  intro z e
  cases e with
  | lam r => exact h _ r
  | eta => cases z <;> simp [etaFree] at a

theorem gate_ready (h : Ready u) : Ready (gate u) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp [gate, Encoding.guard, I, K', Closed, Scoped, h.1.closed.scoped, (num_closed _).scoped]
  · simp [gate, Encoding.guard, I, K', T.Pure, h.1.pure, num_pure]
  · have a : NF (Encoding.guard (var 0)) :=
      Safe.nf (by simp [Encoding.guard, I, K', Safe, neutral, etaFree])
    have b := neutral_nf (neutral_nf a h.2 trivial) h.2 trivial
    have c := neutral_nf b (y := var 0) (Safe.nf trivial) trivial
    exact lam_nf (neutral_nf c (num_nf 0) trivial) trivial

theorem gate_beta (h : u.Closed) (n : ℕ) :
    BetaRed (gate u ⬝ num n) (atInput u n) := by
  apply BetaRed.beta.trans
  have e :
      (Encoding.guard (var 0) ⬝ u ⬝ u ⬝ var 0 ⬝ num 0).inst (num n) =
      Encoding.guard (num n) ⬝ u ⬝ u ⬝ num n ⬝ num 0 := by
    simp [inst,Encoding.guard,K',I,h.sub,(num_closed _).sub]
  rw [e]
  have g : BetaRed (Encoding.guard (num n) ⬝ u) u :=
    ((guard_beta n).left _).trans (I_beta _)
  exact ((g.left u).left _).left _

structure Witness (u f : T) (j : ℕ) : Prop where
  core : Ready u
  distinct : u ≠ V
  normal : Ready f
  abstraction : ∃ b, f = .lam b
  eval : ∀ n, BetaRed (f ⬝ num n) (atInput u n)
  member : ∀ n, Family (atInput u n)
  base : H (atInput u j) ref
  complete : Strong (fun n => H (atInput u n) ref)

/-- Compile the complete reference class itself once. Every further reduction changes
    only the input numeral, via the injective coding e ↦ pair e 0. -/
theorem master : ∃ u f : T, ∃ j : ℕ, Witness u f j := by
  obtain ⟨a,ha⟩ := compile_pi11 Fixed.master.1
  have spec (e : ℕ) : Class e ↔ H (atInput (U a) (Nat.pair e 0)) ref :=
    (ha e).trans (Fixed.reduction a _).symm
  have z := (spec (encode ref)).mp ((class_code ref).mpr (.refl ref_ground))
  refine ⟨U a,gate (U a),Nat.pair (encode ref) 0,U_ready a,(Fixed.ne a).symm,
    gate_ready (U_ready a),⟨_,rfl⟩,gate_beta (U_ready a).1.closed,(fun n => .input a n 0),z,?_,?_⟩
  · exact pi11_eq (T.primrec_app.comp (T.primrec_app.comp (.const _) num_pr) (.const _)) (.const _)
  · intro P hp
    obtain ⟨w,hw,iw,_,ew⟩ := Fixed.master.2 P hp
    exact ⟨fun n => Nat.pair (w n) 0, paired_index.comp hw, paired_index_inj.comp iw,
      fun n => (ew n).trans (spec _)⟩

namespace Witness

theorem tree (w : Witness u f j) (n : ℕ) : Bohm.EqBT (atInput u n) ref :=
  Family.bohm (w.member n) (.base 0)

theorem same_tree (w : Witness u f j) (n : ℕ) : Bohm.EqBT (f ⬝ num n) ref := by
  intro d z
  exact Iff.trans ⟨fun h => h.move (w.eval n),fun h => h.back (w.eval n)⟩ (w.tree n d z)

theorem equation (w : Witness u f j) (n : ℕ) :
    H (atInput u n) ref ↔ H (f ⬝ num n) (f ⬝ num j) := by
  have h (k : ℕ) := H.red (w.normal.1.app (num_ground k)) (w.eval k).red
  have b := (h j).trans w.base
  exact ⟨fun e => (h n).trans (e.trans b.symm),fun e => (h n).symm.trans (e.trans b)⟩

theorem slice (w : Witness u f j) : Strong (fun n => H (f ⬝ num n) (f ⬝ num j)) := by
  have eq : (fun n => H (atInput u n) ref) = (fun n => H (f ⬝ num n) (f ⬝ num j)) :=
    funext fun n => propext (w.equation n)
  rw [← eq]
  exact w.complete

theorem observations (w : Witness u f j) (n : ℕ) (c r : T) (nf : BNF r) :
    BetaRed (c.fill (f ⬝ num n)) r ↔ BetaRed (c.fill ref) r := by
  have e : BetaRed (c.fill (f ⬝ num n)) (c.fill (atInput u n)) := by
    induction c with
    | atom => exact w.eval n
    | var => exact .refl
    | lam _ h => exact h.lam
    | app _ _ a b => exact a.app b
  rw [ref,← Family.beta_context (w.member n) (.base 0) c nf]
  constructor
  · intro h
    obtain ⟨s,rs,ys⟩ := h.confluent e
    exact (nf.fixed_beta rs).symm ▸ ys
  · exact e.trans

end Witness

/-- A single closed βη-normal abstraction and a fixed numeral suffice. All applications
    have the reference Böhm tree and the argument is the only varying subterm. -/
theorem normal_slice :
    ∃ f : T, ∃ j : ℕ, Ready f ∧ (∃ b, f = .lam b) ∧
      (∀ n, Bohm.EqBT (f ⬝ num n) ref) ∧
      Strong (fun n => H (f ⬝ num n) (f ⬝ num j)) := by
  obtain ⟨u,f,j,w⟩ := master
  exact ⟨f,j,w.normal,w.abstraction,w.same_tree,w.slice⟩

end HOmega.Universal
