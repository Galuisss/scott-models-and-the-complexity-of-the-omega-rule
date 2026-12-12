import HOmega.RepresentBracket

namespace HOmega.Represent

open Encoding T

abbrev Args (n : Nat) := Fin n → Nat

variable {m n k : Nat}

def cons {α : Type} (x : α) (xs : Fin n → α) : Fin (n+1) → α :=
  Fin.cases (motive := fun _ => α) x xs

def drop {α : Type} (v : Fin (n+1) → α) : Fin n → α := fun i => v i.succ

@[simp] theorem cons_zero {α : Type} (x : α) (xs : Fin n → α) : cons x xs 0 = x := rfl

@[simp] theorem cons_succ {α : Type} (x : α) (xs : Fin n → α) (i : Fin n) :
    cons x xs i.succ = xs i := rfl

@[simp] theorem ofFn_cons {α : Type} (x : α) (v : Fin n → α) :
    List.ofFn (cons x v) = x :: List.ofFn v := List.ofFn_succ

def vals (v : Args n) := List.ofFn (fun i => num (v i))

@[simp] theorem vals_cons (x : Nat) (v : Args n) :
    vals (cons x v) = num x :: vals v := List.ofFn_succ

theorem vals_succ (v : Args (n+1)) : vals v = num (v 0) :: vals (drop v) := List.ofFn_succ

def Represents (p : SKI) (f : Args n → Nat) :=
  ∀ v, BetaRed (spine p.term (vals v)) (num (f v))

namespace Compiler

private theorem reduce_many {p q : T} (h : BetaRed p q)
    {x y : Fin n → T} (e : ∀ i, BetaRed (x i) (y i)) :
    BetaRed (spine p (List.ofFn x)) (spine q (List.ofFn y)) := by
  induction n generalizing p q with
  | zero => simpa [spine] using h
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := y), spine, spine]
    exact ih (h.app (e 0)) (fun i => e i.succ)

def zero (n : Nat) := (E.lit (.k) : E (Fin n)).close

def succ := (E.ap (.lit .k)
  (.ap (.ap (.lit .s) (.lit .i)) (.ap (.lit .k) (.v (0 : Fin 1))))).close

def proj (i : Fin n) := (E.v i).close

def comp (n : Nat) (p : SKI) (q : Fin k → SKI) :=
  ((E.lit p).many (fun j => (E.lit (q j)).many (fun i : Fin n => E.v i))).close

theorem zero_correct (n : Nat) : Represents (zero n) (fun _ : Args n => 0) := by
  intro v
  exact E.close_apply (.lit .k) (fun i => num (v i))

theorem succ_correct : Represents succ (fun v : Args 1 => v 0 + 1) := by
  intro v
  unfold succ
  exact (E.close_apply _ (fun i => num (v i))).trans (succ_red (v 0))

theorem proj_correct (i : Fin n) : Represents (proj i) (fun v => v i) := by
  intro v
  exact E.close_apply (.v i) (fun j => num (v j))

theorem comp_correct {f : Args k → Nat} {g : Fin k → Args n → Nat} {p : SKI}
    {q : Fin k → SKI} (hp : Represents p f) (hq : ∀ j, Represents (q j) (g j)) :
    Represents (comp n p q) (fun v => f (fun j => g j v)) := by
  intro v
  unfold comp vals
  apply (E.close_apply _ _).trans
  simp only [E.eval_many, E.eval]
  apply (reduce_many (.refl (a := p.term)) (fun j => hq j v)).trans
  exact hp _

/-- State arguments are self, current numeral, and parameters.
    The optional variable is the predecessor exposed by a Scott numeral. -/
def step (n : Nat) (g : SKI) : E (Option (Fin (n+2))) :=
  let x : E (Option (Fin (n+2))) := .v none
  let r : E (Option (Fin (n+2))) := .v (some 0)
  let args := fun i : Fin n => E.v (some i.succ.succ)
  let prev := ((r.ap r).ap x).many args
  (((E.lit g).ap x).ap prev).many args

def body (n : Nat) (f g : SKI) : E (Fin (n+2)) :=
  let z := (E.lit f).many (fun i : Fin n => E.v i.succ.succ)
  ((E.v (Fin.succ (0 : Fin (n+1)))).ap z).ap (step n g).abstr

def prec (n : Nat) (f g : SKI) :=
  let r := (body n f g).close
  SKI.app r r

def state (f g : SKI) (j : Nat) (v : Args n) :=
  cons (body n f g).close.term (cons (num j) (fun i => num (v i)))

def run (f g : SKI) (j : Nat) (v : Args n) :=
  spine ((prec n f g).term ⬝ num j) (vals v)

theorem unfold_run (f g : SKI) (j : Nat) (v : Args n) :
    BetaRed (run f g j v)
      (num j ⬝ spine f.term (vals v) ⬝ (step n g).abstr.eval (state f g j v)) := by
  have h := (body n f g).close_apply (state f g j v)
  simp only [state, ofFn_cons, spine, body, E.eval, E.eval_many, cons_succ, cons_zero] at h
  exact h

theorem run_zero (f g : SKI) (v : Args n) :
    BetaRed (run f g 0 v) (spine f.term (vals v)) :=
  (unfold_run f g 0 v).trans (K_beta _ _)

private theorem num_succ (j : Nat) (x y : T) :
    BetaRed (num (j+1) ⬝ x ⬝ y) (y ⬝ num j) := by
  rw [num]
  apply (BetaRed.left BetaRed.beta _).trans
  apply BetaRed.beta.trans
  simp [inst, (num_closed _).sub]
  exact .refl

theorem run_succ (f g : SKI) (j : Nat) (v : Args n) :
    BetaRed (run f g (j+1) v) (spine (g.term ⬝ num j ⬝ run f g j v) (vals v)) := by
  apply (unfold_run f g (j+1) v).trans
  apply (num_succ j _ _).trans
  apply (E.abstr_apply _ _ _).trans
  simp only [step, E.eval, E.eval_many, E.extend, state, cons_zero, cons_succ]
  exact .refl

end Compiler

def iterate (f : Args n → Nat) (g : Args (n+2) → Nat) (v : Args n) : Nat → Nat
  | 0 => f v
  | j+1 => g (cons j (cons (iterate f g v j) v))

def primrec (f : Args n → Nat) (g : Args (n+2) → Nat) (v : Args (n+1)) : Nat :=
  iterate f g (drop v) (v 0)

theorem Compiler.prec_correct {f : Args n → Nat} {g : Args (n+2) → Nat}
    {p q : SKI} (hf : Represents p f) (hg : Represents q g) :
    Represents (Compiler.prec n p q) (primrec f g) := by
  have h : ∀ (v : Args n) (j : Nat),
      BetaRed (Compiler.run p q j v) (num (iterate f g v j)) := by
    intro v j
    induction j with
    | zero => exact (Compiler.run_zero p q v).trans (hf v)
    | succ j ih =>
      apply (Compiler.run_succ p q j v).trans
      apply ((ih.right (q.term ⬝ num j)).spine _).trans
      have e := hg (cons j (cons (iterate f g v j) v))
      rw [vals_cons, vals_cons] at e
      exact e
  intro v
  rw [vals_succ]
  exact h (drop v) (v 0)

/-- Finite descriptions of primitive recursive functions, indexed by their semantics. -/
inductive PR : (n : Nat) → (Args n → Nat) → Type
  | zero (n : Nat) : PR n (fun _ => 0)
  | succ : PR 1 (fun v => v 0 + 1)
  | proj {n : Nat} (i : Fin n) : PR n (fun v => v i)
  | comp {n k : Nat} {f : Args k → Nat} {g : Fin k → Args n → Nat}
      (p : PR k f) (q : ∀ j, PR n (g j)) : PR n (fun v => f (fun j => g j v))
  | prec {n : Nat} {f : Args n → Nat} {g : Args (n+2) → Nat}
      (p : PR n f) (q : PR (n+2) g) : PR (n+1) (primrec f g)

namespace PR

variable {f : Args n → Nat}

def compile : {n : Nat} → {f : Args n → Nat} → PR n f → SKI
  | _, _, .zero n => Compiler.zero n
  | _, _, .succ => Compiler.succ
  | _, _, .proj i => Compiler.proj i
  | _, _, @comp n _ _ _ p q => Compiler.comp n p.compile (fun i => (q i).compile)
  | _, _, @prec n _ _ p q => Compiler.prec n p.compile q.compile

theorem correct (p : PR n f) : Represents p.compile f := by
  induction p with
  | zero => exact Compiler.zero_correct _
  | succ => exact Compiler.succ_correct
  | proj => exact Compiler.proj_correct _
  | comp p q hp hq => exact Compiler.comp_correct hp hq
  | prec p q hp hq => exact Compiler.prec_correct hp hq

end PR

end HOmega.Represent
