import HOmega.EncodingTerms
import HOmega.Stream

/-! Self-comparing numerals and a βη-normal guard. -/

namespace Joint

open HOmega HOmega.Encoding HOmega.T

def tickC : T := lam (lam (lam (var 0 ⬝ var 1)))

/-- Inline successor. The extra binder lifts the whole argument. -/
def nextTick (t : T) : T := lam (var 0 ⬝ tickC ⬝ t.ren Nat.succ)

/-- Each numeral supplies a pair to its argument. The first entry at a
positive index is the comparison step, the second is the predecessor. -/
def tick : Nat → T
  | 0 => lam (var 0 ⬝ lam (lam (lam K)) ⬝ lam (lam K'))
  | n + 1 => nextTick (tick n)

@[simp] theorem nextTick_tick (n : Nat) : nextTick (tick n) = tick (n + 1) := rfl

@[simp] theorem nextTick_sub (t : T) (s : Nat → T) :
    (nextTick t).sub s = nextTick (t.sub s) := by
  simp [nextTick, tickC, sub_ren, ren_sub]

@[simp] theorem nextTick_ren (t : T) (f : Nat → Nat) :
    (nextTick t).ren f = nextTick (t.ren f) := by
  simp [nextTick, tickC, ren_ren]

theorem tick_closed (n : Nat) : (tick n).Closed := by
  induction n with
  | zero => simp [tick, K, K', I, Closed, Scoped]
  | succ n ih =>
    rw [tick, nextTick, ih.ren]
    exact ⟨⟨Nat.zero_lt_succ _, by simp [tickC, Scoped]⟩, ih.scoped 1⟩

theorem tick_pure (n : Nat) : (tick n).Pure := by
  induction n with
  | zero => simp [tick, K, K', I, T.Pure]
  | succ n ih => simp [tick, nextTick, tickC, (tick_closed n).ren, T.Pure, ih]

theorem tick_ground (n : Nat) : (tick n).Ground := ⟨tick_closed n, tick_pure n⟩

theorem tick_safe (n : Nat) : Safe (tick n) := by
  induction n with
  | zero => simp [tick, K, K', I, Safe, neutral, etaFree]
  | succ n ih =>
    rw [tick, nextTick, (tick_closed n).ren]
    refine ⟨⟨by simp [tickC, Safe, neutral, etaFree], ih, trivial⟩, ?_⟩
    cases n <;> trivial

theorem tick_nf (n : Nat) : NF (tick n) := (tick_safe n).nf
theorem tick_ready (n : Nat) : Ready (tick n) := ⟨tick_ground n, tick_nf n⟩

/-- Applying a positive numeral exposes its predecessor. -/
private theorem peel (n : Nat) (t : T) :
    BetaRed (tick (n + 1) ⬝ t) (t ⬝ tickC ⬝ tick n) := by
  rw [tick, nextTick]
  apply BetaRed.beta.trans
  simp only [inst, sub_app, sub_var, ext_zero, sub_ren, ext_succ, sub_id]
  exact .refl

theorem tick_step (i j : Nat) :
    BetaRed (tick (i + 1) ⬝ tick (j + 1)) (tick i ⬝ tick j) := by
  apply (peel _ _).trans
  apply ((peel _ _).left _).trans
  apply ((BetaRed.beta.left _).left _).trans
  apply (BetaRed.beta.left _).trans
  apply BetaRed.beta.trans
  simp [inst, (tick_closed j).ren, (tick_closed j).sub]
  exact .refl

theorem tick_eq (i : Nat) : BetaRed (tick i ⬝ tick i) K := by
  induction i with
  | zero =>
    apply BetaRed.beta.trans
    apply (BetaRed.beta.left _).trans
    apply ((BetaRed.beta.left _).left _).trans
    apply (BetaRed.beta.left _).trans
    exact BetaRed.beta
  | succ i ih => exact (tick_step i i).trans ih

/-- Discard both arguments that a numeral supplies. -/
theorem tick_const (i : Nat) {t : T} (ht : t.Closed) :
    BetaRed (tick i ⬝ lam (lam t)) t := by
  have erase (u v : T) : BetaRed (lam (lam t) ⬝ u ⬝ v) t := by
    apply (BetaRed.beta.left _).trans
    apply BetaRed.beta.trans
    simp [inst, ht.sub]
    exact .refl
  cases i with
  | zero => exact BetaRed.beta.trans (erase _ _)
  | succ i => exact (peel i _).trans (erase _ _)

theorem tick_gt {i j : Nat} (h : j < i) : BetaRed (tick i ⬝ tick j) K' := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => exact (Nat.lt_irrefl _ h).elim
    | succ i =>
      apply (peel _ _).trans
      apply (BetaRed.beta.left _).trans
      apply ((BetaRed.beta.left _).left _).trans
      apply (BetaRed.beta.left _).trans
      exact BetaRed.beta.trans (tick_const i K'_ground.closed)
  | succ j ih =>
    cases i with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ i => exact (tick_step _ _).trans (ih (Nat.lt_of_succ_lt_succ h))

namespace Clock

def dup : T := lam (lam ((var 1 ⬝ var 0) ⬝ (var 1 ⬝ var 0)))

/-- Guard both occurrences of the application `u v` by the comparison. -/
def guardedEta (z : T) : T :=
  let uv := var 1 ⬝ var 0
  lam (lam ((z.ren Nat.succ).ren Nat.succ ⬝ uv ⬝ uv))

/-- At the first projection this reduces to `t t`. -/
def triple (z t : T) : T := z ⬝ t ⬝ t ⬝ t

/-- When the comparison lies below both projections, the self-application
of this probe lies below I, K, the guarded η term, and duplication. -/
def probe (z : T) : T :=
  let w := z.ren Nat.succ
  let q := triple w (var 0)
  lam (w ⬝ I ⬝ (w ⬝ K ⬝ (w ⬝ guardedEta w ⬝ (w ⬝ dup ⬝ (q ⬝ q)))))

end Clock

open Clock

/-- The comparison is inlined at each head position, including under binders. -/
def gamma : T :=
  let z := var 0 ⬝ var 0
  lam (triple z (probe z))

theorem gamma_closed : gamma.Closed := by
  simp [gamma, triple, probe, guardedEta, dup, K, I, Closed, Scoped]

theorem gamma_pure : gamma.Pure := by
  simp [gamma, triple, probe, guardedEta, dup, K, I, T.Pure]

theorem gamma_ground : gamma.Ground := ⟨gamma_closed, gamma_pure⟩

theorem gamma_safe : Safe gamma := by
  simp [gamma, triple, probe, guardedEta, dup, K, I, Safe, neutral, etaFree]

theorem gamma_nf : NF gamma := gamma_safe.nf
theorem gamma_ready : Ready gamma := ⟨gamma_ground, gamma_nf⟩

private theorem probe_beta {z : T} (hz : BetaRed z K) (t : T) :
    BetaRed (probe z ⬝ t) I := by
  apply BetaRed.beta.trans
  rw [inst, sub_app, sub_app, sub_ren]
  simp only [ext_succ, sub_id, I_ground.closed.sub]
  exact ((hz.left _).left _).trans (K_beta _ _)

/-- The identity is recovered on every clock numeral. -/
theorem gamma_beta (n : Nat) : BetaRed (gamma ⬝ tick n) I := by
  apply BetaRed.beta.trans
  let z := tick n ⬝ tick n
  change BetaRed (triple z (probe z)) I
  apply ((((tick_eq n).left _).left _).left _).trans
  apply ((K_beta _ _).left _).trans
  exact probe_beta (tick_eq n) _

end Joint
