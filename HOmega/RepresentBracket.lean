import HOmega.EncodingTerms

namespace HOmega.Represent

open Encoding T

theorem ski_ground (r : SKI) : r.term.Ground := by
  induction r with
  | k => exact K_ground
  | i => exact I_ground
  | s => simp [SKI.term, combS, Ground, Closed, Scoped, T.Pure]
  | app _ _ h k => exact h.app k

theorem s_pair (x y : T) : BetaRed (combS ⬝ x ⬝ y)
    (lam (x.ren Nat.succ ⬝ var 0 ⬝ (y.ren Nat.succ ⬝ var 0))) := by
  apply (BetaRed.left BetaRed.beta _).trans
  apply BetaRed.beta.trans
  simp only [inst, sub_lam, sub_app, sub_var, up_zero, up_succ, ext_zero, ext_succ,
    ren_var, sub_ren]
  have h := x.ren_sub var Nat.succ
  rw [sub_id] at h
  rw [h]
  exact .refl

theorem s_red (x y z : T) : BetaRed (combS ⬝ x ⬝ y ⬝ z) (x ⬝ z ⬝ (y ⬝ z)) := by
  apply ((s_pair x y).left z).trans
  apply BetaRed.beta.trans
  simp [inst, sub_ren]
  exact .refl

theorem k_closed {x : T} (hx : x.Closed) : BetaRed (K ⬝ x) (lam x) := by
  apply BetaRed.beta.trans
  change BetaRed (lam (x.ren Nat.succ)) (lam x)
  rw [hx.ren]
  exact .refl

theorem succ_red (n : Nat) :
    BetaRed (K ⬝ (combS ⬝ I ⬝ (K ⬝ num n))) (num (n+1)) := by
  have h : BetaRed (combS ⬝ I ⬝ (K ⬝ num n)) (lam (var 0 ⬝ num n)) := by
    apply (s_pair _ _).trans
    rw [I_ground.closed.ren, (K_ground.closed.app (num_closed n)).ren]
    exact ((I_beta (var 0)).app (K_beta (num n) (var 0))).lam
  apply (h.right K).trans
  exact k_closed (x := lam (var 0 ⬝ num n)) ⟨Nat.zero_lt_succ _, (num_closed n).scoped 1⟩

/-- Open combinatory expressions. The option type singles out a variable to abstract. -/
inductive E (α : Type)
  | lit (r : SKI)
  | v (a : α)
  | ap (p q : E α)

namespace E

variable {α β : Type} {n : Nat}

def eval (ρ : α → T) : E α → T
  | .lit r => r.term
  | .v a => ρ a
  | .ap p q => p.eval ρ ⬝ q.eval ρ

def map (f : α → β) : E α → E β
  | .lit r => .lit r
  | .v a => .v (f a)
  | .ap p q => .ap (p.map f) (q.map f)

theorem eval_map (p : E α) (ρ : β → T) (f : α → β) :
    (p.map f).eval ρ = p.eval (ρ ∘ f) := by
  induction p <;> simp [eval, map, *]

def abstr : E (Option α) → E α
  | .lit r => .ap (.lit .k) (.lit r)
  | .v none => .lit .i
  | .v (some a) => .ap (.lit .k) (.v a)
  | .ap p q => .ap (.ap (.lit .s) p.abstr) q.abstr

def extend (x : T) (ρ : α → T) : Option α → T
  | none => x
  | some a => ρ a

theorem abstr_apply (p : E (Option α)) (ρ : α → T) (x : T) :
    BetaRed (p.abstr.eval ρ ⬝ x) (p.eval (extend x ρ)) := by
  induction p with
  | lit r => exact K_beta _ _
  | v a => cases a with
    | none => exact I_beta x
    | some a => exact K_beta _ _
  | ap p q hp hq =>
    exact (s_red (p.abstr.eval ρ) (q.abstr.eval ρ) x).trans (hp.app hq)

def unvar : E (Fin 0) → SKI
  | .lit r => r
  | .v i => i.elim0
  | .ap p q => .app p.unvar q.unvar

private theorem unvar_eval (p : E (Fin 0)) (ρ : Fin 0 → T) :
    p.unvar.term = p.eval ρ := by
  induction p with
  | lit r => rfl
  | v i => exact i.elim0
  | ap p q hp hq => simp [unvar, SKI.term, eval, hp, hq]

def lastVar (n : Nat) (i : Fin (n+1)) : Option (Fin n) :=
  if h : i.val < n then some ⟨i.val,h⟩ else none

def close : {n : Nat} → E (Fin n) → SKI
  | 0, p => p.unvar
  | n+1, p => (p.map (lastVar n)).abstr.close

private theorem ofFn_snoc (ρ : Fin (n+1) → T) :
    List.ofFn ρ = List.ofFn (fun i : Fin n => ρ i.castSucc) ++ [ρ (Fin.last n)] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := fun i : Fin (n+1) => ρ i.castSucc),
      List.cons_append, ih]
    rfl

private theorem last_env (ρ : Fin (n+1) → T) :
    extend (ρ (Fin.last n)) (fun i : Fin n => ρ i.castSucc) ∘ lastVar n = ρ := by
  funext i
  cases i using Fin.lastCases <;> simp [lastVar, extend]

theorem close_apply (p : E (Fin n)) (ρ : Fin n → T) :
    BetaRed (spine p.close.term (List.ofFn ρ)) (p.eval ρ) := by
  induction n with
  | zero =>
    rw [close, unvar_eval _ ρ, List.ofFn_zero, spine]
    exact .refl
  | succ n ih =>
    rw [close, ofFn_snoc, spine_append]
    apply ((ih _ (fun i => ρ i.castSucc)).left _).trans
    apply (abstr_apply _ _ _).trans
    rw [eval_map, last_env]
    exact .refl

def apps (p : E α) : List (E α) → E α
  | [] => p
  | x :: l => (p.ap x).apps l

theorem eval_apps (p : E α) (ρ : α → T) (l : List (E α)) :
    (p.apps l).eval ρ = spine (p.eval ρ) (l.map (eval ρ)) := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih => exact ih _

def many (p : E α) (args : Fin n → E α) := p.apps (List.ofFn args)

theorem eval_many (p : E α) (ρ : α → T) (args : Fin n → E α) :
    (p.many args).eval ρ = spine (p.eval ρ) (List.ofFn fun i => (args i).eval ρ) := by
  rw [many, eval_apps, List.map_ofFn]
  rfl

end E

end HOmega.Represent
