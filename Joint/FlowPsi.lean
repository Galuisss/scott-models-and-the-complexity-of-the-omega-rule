import Joint.KernelSyntax

/-!
# One normal function for all the inputs of a tree program

The successor arm receives both the original argument `e+1` and its predecessor
`e`. Multiplication gives the initial state `Nat.pair e 0 = e * (e+1)`.
The predecessor also labels the kernel, independently of the moving state.
-/

namespace Joint

open HOmega HOmega.Encoding HOmega.T

namespace Input
open HOmega.Represent

private def addStep : PR 3 (fun v => v 1 + 1) :=
  .comp (g := fun _ v => v 1) .succ (fun _ => .proj 1)

private def add := PR.prec (.proj (0 : Fin 1)) addStep

private theorem add_correct (j k : Nat) :
    primrec (fun v : Args 1 => v 0) (fun v => v 1 + 1) (two j k) = k + j := by
  change iterate _ _ (cons k Fin.elim0) j = _
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg Nat.succ ih

private def mulStep := PR.comp (n := 3) (g := fun i v => v i.succ)
  add (fun i => .proj i.succ)

private def multiply := PR.prec (.zero 1) mulStep

private theorem mul_correct (j k : Nat) :
    BetaRed (multiply.compile.term ⬝ num j ⬝ num k) (num (j * k)) := by
  apply (run_two multiply j k).trans
  let f := fun v : Args 3 => primrec (fun w : Args 1 => w 0)
    (fun w => w 1 + 1) (fun i => v i.succ)
  have calc_mul (n : Nat) :
      iterate (fun _ => 0) f (cons k Fin.elim0) n = n * k := by
    induction n with
    | zero => exact (Nat.zero_mul k).symm
    | succ n ih =>
      rw [iterate, ih, Nat.succ_mul, Nat.add_comm (n * k) k]
      exact add_correct (n * k) k
  change BetaRed (num (iterate _ f (cons k Fin.elim0) j)) _
  rw [calc_mul]
  exact .refl

def initial (x t : T) := guard x ⬝ multiply.compile.delay x ⬝ t ⬝ x

def call (x u s : T) :=
  guard x ⬝ u ⬝ u ⬝ gamma ⬝ tick 0 ⬝ s ⬝ num 0

def dispatch (a : Code) (x : T) :=
  x ⬝ call x V (num 0) ⬝
    lam (call x (UTag a (var 5)) (initial x (var 0)))

private theorem initial_beta (e : Nat) :
    BetaRed (initial (num (e+1)) (num e)) (num (Nat.pair e 0)) := by
  have h : BetaRed _ _ := ((guard_beta (e+1)).app (multiply.compile.unlock_beta (e+1))).trans (I_beta _)
  apply ((h.left _).left _).trans
  rw [show Nat.pair e 0 = e * (e+1) by simp [Nat.pair, Nat.mul_succ]]
  exact mul_correct _ _

private theorem call_beta (n : Nat) (u s : T) :
    BetaRed (call (num n) u s) (u ⬝ u ⬝ gamma ⬝ tick 0 ⬝ s ⬝ num 0) := by
  have h : BetaRed _ _ := ((guard_beta n).left u).trans (I_beta u)
  exact ((((h.left _).left _).left _).left _).left _

end Input

open Input

/-- Zero selects the reference. At a successor the tag and the program state
    are both obtained from the supplied Scott numeral. -/
def psi (a : Code) : T :=
  lam (var 0 ⬝ call (var 0) V (num 0) ⬝
    lam (call (var 1) (UTag a (var 5)) (initial (var 1) (var 0))))

def output (a : Code) : Nat → T
  | 0 => refAt 0 0
  | e+1 => value a e 0 (Nat.pair e 0) 0

theorem psi_ready (a : Code) : Ready (psi a) := by
  refine ⟨⟨?_,?_⟩,Safe.nf ?_⟩
  · simp [psi, call, initial, Encoding.guard, I, K', Closed, Scoped, V_ready.1.closed.scoped,
      gamma_closed.scoped, (tick_closed _).scoped, (num_closed _).scoped,
      UTag_scoped a (tag := var 5) (n := 2) (by simp [Scoped]),
      Input.multiply.compile.delay_scoped (x := var 1) (n := 2) (by simp [Scoped])]
  · simp [psi, call, initial, Encoding.guard, I, K', T.Pure, V_ready.1.pure,
      gamma_pure, tick_pure, num_pure, UTag_pure a (tag := var 5) trivial,
      Input.multiply.compile.delay_pure (x := var 1) trivial]
  · simp [psi, call, initial, Encoding.guard, I, K', Safe, etaFree, neutral,
      V_safe, gamma_safe, tick_safe, num_safe, UTag_safe a (tag := var 5) trivial,
      SKI.delay_safe]
    trivial

theorem psi_lam (a : Code) : ∃ b, psi a = .lam b := ⟨_,rfl⟩

private theorem psi_dispatch (a : Code) (n : Nat) :
    BetaRed (psi a ⬝ num n) (dispatch a (num n)) := by
  apply BetaRed.beta.trans
  simp only [dispatch, call, initial, Encoding.guard, inst, sub_lam, sub_app, sub_var,
    up_succ, up_zero, ext_zero, ren_var, V_ready.1.closed.sub, gamma_closed.sub,
    (tick_closed _).sub, (num_closed _).sub, (num_closed _).ren, I_ground.closed.sub,
    K'_ground.closed.sub, UTag_sub, SKI.delay_sub]
  exact .refl

theorem psi_zero (a : Code) : BetaRed (psi a ⬝ num 0) (refAt 0 0) := by
  apply (psi_dispatch a 0).trans
  apply (K_beta _ _).trans
  exact Input.call_beta 0 V (num 0)

theorem psi_succ (a : Code) (e : Nat) :
    BetaRed (psi a ⬝ num (e+1)) (value a e 0 (Nat.pair e 0) 0) := by
  apply (psi_dispatch a (e+1)).trans
  have succ (p q : T) : BetaRed (num (e+1) ⬝ p ⬝ q) (q ⬝ num e) := by
    rw [num]
    apply (BetaRed.left BetaRed.beta _).trans
    apply BetaRed.beta.trans
    simp [inst, (num_closed _).sub]
    exact .refl
  apply (succ _ _).trans
  apply BetaRed.beta.trans
  have h := Input.call_beta (e+1) (U a e) (initial (num (e+1)) (num e))
  apply Steps.trans _ (h.trans (((Input.initial_beta e).right _).left _))
  simp only [call, initial, Encoding.guard, inst, U, sub_app, sub_var, up_succ, ext_zero,
    gamma_closed.sub, (tick_closed _).sub, (num_closed _).sub, (num_closed _).ren,
    I_ground.closed.sub, K'_ground.closed.sub, UTag_sub, SKI.delay_sub]
  exact .refl

theorem psi_beta (a : Code) (n : Nat) :
    BetaRed (psi a ⬝ num n) (output a n) := by
  cases n with
  | zero => exact psi_zero a
  | succ e => exact psi_succ a e

end Joint
