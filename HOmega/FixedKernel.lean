import HOmega.Encoding
import HOmega.Stream

namespace HOmega.Fixed

open Encoding T

/-- A fixed full tree with every transition returning to zero. -/
def full : Code where
  test := .app .k .k
  append := .app .k (.app .k .k)
  mem _ := True
  next _ _ := 0
  yesβ s _ := K_beta K (num s)
  noβ _ h := (h trivial).elim
  pushβ s n := ((K_beta (K ⬝ K) (num s)).left (num n)).trans (K_beta _ _)

def V := W full false
def refAt (n : Nat) := V ⬝ V ⬝ num 0 ⬝ num n
def ref := refAt 0

def choose (a : Code) (u s : T) :=
  guard s ⬝ a.test.delay s ⬝ s
    ⬝ (guard s ⬝ W a true ⬝ u ⬝ s)
    ⬝ (guard s ⬝ K ⬝ (guard s ⬝ V ⬝ V ⬝ num 0 ⬝ num 0))

def U (a : Code) := lam (lam (choose a (var 1) (var 0)))
def J (a : Code) := lam (choose a (U a) (var 0))
def value (a : Code) (s n : Nat) := U a ⬝ U a ⬝ num s ⬝ num n

variable {a : Code} {s : Nat}

theorem V_ready : Ready V := ⟨W_ground _ _, W_nf _ _⟩

theorem refAt_ground (n : Nat) : (refAt n).Ground :=
  (((V_ready.1.app V_ready.1).app (num_ground _)).app (num_ground _))

theorem ref_ground : ref.Ground := refAt_ground 0

theorem U_ready (a : Code) : Ready (U a) := by
  refine ⟨⟨?_,?_⟩,Safe.nf ?_⟩
  · simp [U, choose, V, Encoding.guard, K, K', I, Closed, Scoped, (W_closed _ _).scoped,
      (num_closed _).scoped, a.test.delay_scoped (x := var 0) (n := 2) (Nat.zero_lt_succ _)]
  · simp [U, choose, V, Encoding.guard, K, K', I, T.Pure, W_pure, num_pure,
      a.test.delay_pure (x := var 0) trivial]
  · simp [U, choose, V, Encoding.guard, K, K', I, Safe, W_safe, num_safe, SKI.delay_safe, etaFree, neutral]

theorem ne (a : Code) : V ≠ U a := by
  intro h
  cases T.lam.inj (T.lam.inj h)

theorem value_ground (a : Code) (s n : Nat) : (value a s n).Ground :=
  ((((U_ready a).1.app (U_ready a).1).app (num_ground _)).app (num_ground _))

theorem root (a : Code) : Beta (U a ⬝ U a) (J a) := by
  have e : (lam (choose a (var 1) (var 0))).inst (U a) = J a := by
    simp [J, choose, V, Encoding.guard, K, K', I, inst, (W_closed _ _).sub,
      (num_closed _).sub, (U_ready a).1.closed.ren]
  rw [← e]
  exact .root

private theorem guarded (s : Nat) (p : T) :
    BetaRed (guard (num s) ⬝ p) p := ((guard_beta s).left p).trans (I_beta p)

private theorem dispatch (a : Code) (s : Nat) :
    BetaRed (J a ⬝ num s)
      (a.test.term ⬝ num s ⬝ (W a true ⬝ U a ⬝ num s) ⬝ (K ⬝ ref)) := by
  apply BetaRed.beta.trans
  have e : (choose a (U a) (var 0)).inst (num s) = choose a (U a) (num s) := by
    simp [choose, V, Encoding.guard, K, K', I, inst, (W_closed _ _).sub,
      (num_closed _).sub, (U_ready a).1.closed.sub]
  rw [e]
  have t := (guarded s _).trans (a.test.unlock_beta s)
  have l := ((guarded s (W a true)).left (U a)).left (num s)
  have r := (guarded s K).app ((((guarded s V).left V).left (num 0)).left (num 0))
  exact ((BetaRed.left t _).app l).app r

theorem active (hs : a.mem s) :
    BetaRed (J a ⬝ num s) ((B a true).fill (U a ⬝ U a) ⬝ num s) := by
  apply (dispatch a s).trans
  apply (((a.yesβ s hs).left _).left _).trans
  apply (K_beta _ _).trans
  exact .single (.left (W_apply _ _ (U_ready a).1.closed))

theorem inactive_at (n : Nat) (hs : ¬a.mem s) :
    BetaRed (J a ⬝ num s ⬝ num n) ref := by
  apply ((dispatch a s).left _).trans
  apply ((((a.noβ s hs).left _).left _).left _).trans
  apply ((K'_beta _ _).left _).trans
  exact K_beta _ _

theorem inactive (hs : ¬a.mem s) : BetaRed (J a ⬝ num s ⬝ num 0) ref :=
  inactive_at 0 hs

theorem ref_branch (n : Nat) :
    BetaRed (refAt n) (Encoding.branch ref (refAt (n+1))) := by
  apply ((BetaRed.left (.single (root_beta full false)) _).left _).trans
  exact full_branch false n (V_ready.1.closed.app V_ready.1.closed)
    (a := full) (s := 0) trivial

theorem value_branch (n : Nat) (hs : a.mem s) :
    BetaRed (value a s n) (Encoding.branch (value a (a.next s n) 0) (value a s (n+1))) := by
  apply ((BetaRed.left (.single (root a)) _).left _).trans
  apply ((active hs).left _).trans
  exact full_branch true n ((U_ready a).1.closed.app (U_ready a).1.closed) hs

theorem value_inactive (n : Nat) (hs : ¬a.mem s) :
    BetaRed (value a s n) ref :=
  ((BetaRed.left (.single (root a)) _).left _).trans (inactive_at n hs)

end HOmega.Fixed
