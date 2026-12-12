import HOmega.Beta

namespace HOmega.Encoding

open T

variable {d : Option T} {x y : T} {m n : Nat}

def I : T := lam (var 0)
def K : T := lam (lam (var 1))
def K' : T := lam I
def delta : T := lam (var 0 ⬝ var 0)
def omegaT : T := delta ⬝ delta

def num : Nat → T
  | 0 => K
  | n+1 => lam (lam (var 0 ⬝ num n))

/-- A syntax-directed sufficient condition for βη normality. -/
def neutral : T → Prop
  | .lam _ => False
  | _ => True

def etaFree : T → Prop
  | .app (.var 0) (.var 0) => True
  | .app _ (.var 0) => False
  | _ => True

def Safe : T → Prop
  | .atom | .var _ => True
  | .lam b => Safe b ∧ etaFree b
  | .app p q => Safe p ∧ Safe q ∧ neutral p

theorem Safe.nf (h : Safe x) : NF x := by
  intro u e
  induction e with
  | delta h => contradiction
  | beta => exact h.2.2
  | @eta p =>
    have a := h.2
    cases p <;> simp [etaFree] at a
  | lam _ ih => exact ih h.1
  | left _ ih => exact ih h.1
  | right _ ih => exact ih h.2.1

theorem num_closed (n : Nat) : (num n).Closed := by
  induction n with
  | zero => exact Nat.lt_succ_self _
  | succ n ih => exact ⟨Nat.zero_lt_succ _, ih.scoped 2⟩

theorem num_pure (n : Nat) : (num n).Pure := by
  induction n <;> simp [num, K, T.Pure, *]

theorem num_ground (n : Nat) : (num n).Ground := ⟨num_closed n, num_pure n⟩

theorem num_safe (n : Nat) : Safe (num n) := by
  induction n with
  | zero => simp [num, K, Safe, etaFree]
  | succ n ih =>
    refine ⟨⟨⟨trivial, ih, trivial⟩, ?_⟩, trivial⟩
    cases n <;> trivial

theorem num_nf (n : Nat) : NF (num n) := (num_safe n).nf

theorem I_ground : I.Ground := ⟨Nat.zero_lt_succ _, trivial⟩
theorem K_ground : K.Ground := num_ground 0
theorem K'_ground : K'.Ground := ⟨Nat.zero_lt_succ _, trivial⟩
theorem delta_ground : delta.Ground := ⟨⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩, trivial, trivial⟩
theorem omegaT_ground : omegaT.Ground := delta_ground.app delta_ground

theorem I_nf : NF I := Safe.nf (by simp [I, Safe, etaFree])
theorem K_nf : NF K := num_nf 0
theorem K'_nf : NF K' := Safe.nf (by simp [K', I, Safe, etaFree])

theorem weaken (h : Red none x y) (d : Option T) : Red d x y := by
  apply h.bind
  intro u v e
  apply Steps.single
  induction e with
  | delta h => contradiction
  | beta => exact .beta
  | eta => exact .eta
  | lam _ ih => exact .lam ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem upgrade (h : BetaRed x y) : Red d x y := weaken h.red d

theorem I_beta (x : T) : BetaRed (I ⬝ x) x := BetaRed.beta
theorem K_beta (x y : T) : BetaRed (K ⬝ x ⬝ y) x := by
  apply (BetaRed.left BetaRed.beta _).trans
  change BetaRed (lam (x.ren Nat.succ) ⬝ y) x
  exact BetaRed.beta.trans (by rw [inst_ren_succ]; exact .refl)
theorem K'_beta (x y : T) : BetaRed (K' ⬝ x ⬝ y) y := by
  exact (BetaRed.left BetaRed.beta _).trans (I_beta _)

def guard (s : T) := s ⬝ I ⬝ K'

theorem guard_beta (n : Nat) : BetaRed (guard (num n)) I := by
  cases n with
  | zero => exact K_beta I K'
  | succ n =>
    unfold guard
    rw [num]
    apply (BetaRed.left BetaRed.beta _).trans
    apply BetaRed.beta.trans
    simp only [inst, sub_app, sub_var, up_zero, ext_zero, (num_closed _).sub]
    exact BetaRed.beta

inductive SKI
  | s | k | i
  | app (p q : SKI)

def combS := lam (lam (lam (var 2 ⬝ var 0 ⬝ (var 1 ⬝ var 0))))

def SKI.term : SKI → T
  | .s => combS
  | .k => K
  | .i => I
  | .app p q => p.term ⬝ q.term

def SKI.delay (t : T) : SKI → T
  | .s => combS
  | .k => K
  | .i => I
  | .app p q => guard t ⬝ p.delay t ⬝ q.delay t

theorem SKI.unlock_beta (r : SKI) (n : Nat) : BetaRed (r.delay (num n)) r.term := by
  induction r with
  | app p q hp hq =>
    exact ((guard_beta n).app hp).app hq |>.trans ((I_beta _).left _)
  | _ => exact .refl

theorem I_red (x : T) : Red d (I ⬝ x) x := upgrade (I_beta x)
theorem K_red (x y : T) : Red d (K ⬝ x ⬝ y) x := upgrade (K_beta x y)
theorem K'_red (x y : T) : Red d (K' ⬝ x ⬝ y) y := upgrade (K'_beta x y)
theorem guard_red (n : Nat) : Red d (guard (num n)) I := upgrade (guard_beta n)
theorem SKI.unlock (r : SKI) (n : Nat) : Red d (r.delay (num n)) r.term :=
  upgrade (r.unlock_beta n)

theorem SKI.delay_scoped (r : SKI) (h : x.Scoped n) : (r.delay x).Scoped n := by
  induction r <;> simp [delay, guard, combS, K, K', I, Scoped, *]

theorem SKI.delay_pure (r : SKI) (h : x.Pure) : (r.delay x).Pure := by
  induction r <;> simp [delay, guard, combS, K, K', I, T.Pure, *]

theorem SKI.delay_safe (r : SKI) (n : Nat) : Safe (r.delay (var n)) := by
  induction r <;> simp [delay, guard, combS, K, K', I, Safe, neutral, etaFree, *]

@[simp] theorem SKI.delay_sub (r : SKI) (t : T) (s : Nat → T) :
    (r.delay t).sub s = r.delay (t.sub s) := by
  induction r <;> simp [delay, guard, combS, I, K, K', *]

@[simp] theorem SKI.delay_ren (r : SKI) (t : T) (f : Nat → Nat) :
    (r.delay t).ren f = r.delay (t.ren f) := by
  induction r <;> simp [delay, guard, combS, I, K, K', *]

/-- Algorithms for membership and appending one digit to a sequence code. -/
structure Code where
  test : SKI
  append : SKI
  mem : Nat → Prop
  next : Nat → Nat → Nat
  yesβ : ∀ s, mem s → BetaRed (test.term ⬝ num s) K
  noβ : ∀ s, ¬ mem s → BetaRed (test.term ⬝ num s) K'
  pushβ : ∀ s n, BetaRed (append.term ⬝ num s ⬝ num n) (num (next s n))

theorem Code.yes (a : Code) (s : Nat) (hs : a.mem s) :
    Red none (a.test.term ⬝ num s) K := (a.yesβ s hs).red

theorem Code.no (a : Code) (s : Nat) (hs : ¬ a.mem s) :
    Red none (a.test.term ⬝ num s) K' := (a.noβ s hs).red

theorem Code.push (a : Code) (s n : Nat) :
    Red none (a.append.term ⬝ num s ⬝ num n) (num (a.next s n)) := (a.pushβ s n).red

end HOmega.Encoding
