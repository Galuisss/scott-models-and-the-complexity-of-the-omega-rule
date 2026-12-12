import HOmega.RepresentPR

namespace HOmega.Represent

open Encoding T

def two (a b : Nat) : Args 2 := cons a (cons b Fin.elim0)

def binary (f : Nat → Nat → Nat) (v : Args 2) := f (v 0) (v 1)

theorem binary_two (f : Nat → Nat → Nat) (a b : Nat) : binary f (two a b) = f a b := rfl

theorem vals_two (a b : Nat) : vals (two a b) = [num a, num b] := by
  rw [two, vals_cons, vals_cons]
  simp [vals]

variable {f g : Args 2 → Nat}

theorem run_two (p : PR 2 f) (a b : Nat) :
    BetaRed (p.compile.term ⬝ num a ⬝ num b) (num (f (two a b))) := by
  have h := p.correct (two a b)
  rw [vals_two] at h
  exact h

/-- Effective specialization to the external natural number parameter. -/
def numeral : Nat → SKI
  | 0 => .k
  | n+1 => .app Compiler.succ (numeral n)

theorem numeral_correct (n : Nat) : BetaRed (numeral n).term (num n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    apply (ih.right Compiler.succ.term).trans
    have h := Compiler.succ_correct (fun _ => n)
    rw [vals_succ] at h
    simp only [vals, List.ofFn_zero, spine] at h
    exact h

private def negBranch : SKI := .app .k (.app .k .i)

private theorem decide_zero (n : Nat) :
    BetaRed (num n ⬝ K ⬝ negBranch.term) (if n = 0 then K else K') := by
  cases n with
  | zero => exact K_beta _ _
  | succ j =>
    rw [num]
    apply (BetaRed.left BetaRed.beta _).trans
    apply BetaRed.beta.trans
    simp [inst, (num_closed _).sub]
    exact (K_beta (K ⬝ I) _).trans (k_closed I_ground.closed)

def test (p : SKI) (e : Nat) :=
  let value := ((E.lit p).ap (.lit (numeral e))).ap (.v (0 : Fin 1))
  ((value.ap (.lit .k)).ap (.lit negBranch)).close

theorem test_correct (p : PR 2 f) (e s : Nat) :
    BetaRed ((test p.compile e).term ⬝ num s)
      (if f (two e s) = 0 then K else K') := by
  have h := E.close_apply
    (((((E.lit p.compile).ap (.lit (numeral e))).ap (.v (0 : Fin 1))).ap (.lit .k)).ap
      (.lit negBranch)) (fun _ => num s)
  simp only [E.eval, List.ofFn_succ, List.ofFn_zero, spine] at h
  apply h.trans
  apply ((((numeral_correct e).right p.compile.term).left _).left _ |>.left _).trans
  apply (((run_two p e s).left _).left _).trans
  exact decide_zero _

/-- The branch predicate is zero on nodes of the tree. The transition appends
    a numeral to a sequence code and is independent of the tree parameter. -/
def makeCode (p : PR 2 f) (q : PR 2 g) (e : Nat) : Code where
  test := test p.compile e
  append := q.compile
  mem s := f (two e s) = 0
  next s n := g (two s n)
  yesβ s hs := by simpa [hs] using test_correct p e s
  noβ s hs := by simpa [hs] using test_correct p e s
  pushβ s n := run_two q s n

@[simp] theorem makeCode_mem (p : PR 2 f) (q : PR 2 g) (e s : Nat) :
    (makeCode p q e).mem s ↔ f (two e s) = 0 := Iff.rfl

@[simp] theorem makeCode_next (p : PR 2 f) (q : PR 2 g) (e s n : Nat) :
    (makeCode p q e).next s n = g (two s n) := rfl

end HOmega.Represent
