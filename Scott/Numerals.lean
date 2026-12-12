module

public import Scott.SyntaxBeta

@[expose] public section

/-! Unary codes that compare by application. Only the cases i = j and j < i are used. -/

namespace Scott.NumCode

def A : T := .lam (.lam (.lam (.lam (.lam (.var 1)))))
def B : T := .lam (.lam (.lam (.lam (.var 0))))
def P : T := .lam (.lam (.lam (.var 0 ⬝ₜ .var 1)))

/-- The zero code is λx. x A B, the next code is λx. x P (num i). -/
def num : Nat → T
  | 0 => .lam (.var 0 ⬝ₜ A ⬝ₜ B)
  | i+1 => .lam (.var 0 ⬝ₜ P ⬝ₜ num i)

def succ : T := .lam (.lam (.var 0 ⬝ₜ P ⬝ₜ .var 1))

theorem num_closed (i : Nat) : (num i).Closed := by
  induction i with
  | zero => simp [num, A, B, T.Closed, T.Scoped]
  | succ i ih => exact ⟨⟨Nat.zero_lt_succ _, by simp [P, T.Scoped]⟩, ih.scoped 1⟩

theorem succ_closed : succ.Closed := by simp [succ, P, T.Closed, T.Scoped]

theorem red_succ (i : Nat) : Red (succ ⬝ₜ num i) (num (i+1)) := by
  refine (Red.beta _ _).trans ?_
  simp [T.inst, P, num, (num_closed i).ren]
  exact .refl

private theorem peel (i : Nat) (t : T) :
    Red (num (i+1) ⬝ₜ t) (t ⬝ₜ P ⬝ₜ num i) := by
  refine (Red.beta _ _).trans ?_
  simp [P, T.inst, (num_closed i).sub]
  exact .refl

private theorem step (i j : Nat) :
    Red (num (i+1) ⬝ₜ num (j+1)) (num i ⬝ₜ num j) := by
  refine (peel _ _).trans (((peel j _).left _).trans ?_)
  refine (((Red.beta _ _).left _).left _).trans ?_
  refine ((Red.beta _ _).left _).trans ?_
  refine (Red.beta _ _).trans ?_
  simp [T.inst, (num_closed j).ren, (num_closed j).sub]
  exact .refl

private theorem against_B (i : Nat) : Red (num i ⬝ₜ B) (.lam (.lam (.var 0))) := by
  cases i with
  | zero =>
    refine (Red.beta _ _).trans ?_
    refine ((Red.beta _ _).left _).trans ?_
    exact Red.beta _ _
  | succ i =>
    refine (peel i B).trans ?_
    refine ((Red.beta _ _).left _).trans ?_
    exact Red.beta _ _

theorem red_eq (i : Nat) : Red (num i ⬝ₜ num i) (.lam (.lam (.var 1))) := by
  induction i with
  | zero =>
    refine (Red.beta _ _).trans ?_
    refine ((Red.beta _ _).left _).trans ?_
    refine (((Red.beta _ _).left _).left _).trans ?_
    refine ((Red.beta _ _).left _).trans ?_
    exact Red.beta _ _
  | succ i ih => exact (step i i).trans ih

theorem red_gt {i j : Nat} (h : j < i) : Red (num i ⬝ₜ num j) (.lam (.lam (.var 0))) := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => exact (Nat.lt_irrefl _ h).elim
    | succ i =>
      refine (peel _ _).trans ?_
      refine ((Red.beta _ _).left _).trans ?_
      refine (((Red.beta _ _).left _).left _).trans ?_
      refine ((Red.beta _ _).left _).trans ?_
      exact (Red.beta _ _).trans (against_B i)
  | succ j ih =>
    cases i with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ i => exact (step _ _).trans (ih (Nat.lt_of_succ_lt_succ h))

end Scott.NumCode
