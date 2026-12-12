import HOmega.HeadForms
import HOmega.Machine

namespace HOmega

open Run

/-- Head evaluation with finite pending arguments and descent under an unapplied binder. -/
inductive HeadRun : T → List T → Prop
  | atom {l} : HeadRun .atom l
  | var {i l} : HeadRun (.var i) l
  | push {p q l} : HeadRun p (q :: l) → HeadRun (p ⬝ q) l
  | pop {b q l} : HeadRun (T.inst b q) l → HeadRun (.lam b) (q :: l)
  | lam {b} : HeadRun b [] → HeadRun (.lam b) []

variable {p q x y a : T} {l r : List T}

theorem HeadRun.head (h : HeadRun p l) : ∃ t, Red none (spine p l) t ∧ HNF t := by
  induction h with
  | atom => exact ⟨_,.refl,0,_,_,.inl rfl,rfl⟩
  | var => exact ⟨_,.refl,0,_,_,.inr ⟨_,rfl⟩,rfl⟩
  | push _ ih => exact ih
  | @pop b q l _ ih =>
    obtain ⟨t,e,f⟩ := ih
    exact ⟨t,(Red.beta.spine l).trans e,f⟩
  | lam _ ih =>
    obtain ⟨_,e,k,u,l,h,rfl⟩ := ih
    exact ⟨_,e.lam,k+1,u,l,h,rfl⟩

theorem HeadRun.ren (h : HeadRun p l) (f : Nat → Nat) :
    HeadRun (p.ren f) (l.map (·.ren f)) := by
  induction h generalizing f with
  | atom => exact .atom
  | var => exact .var
  | push _ ih => exact .push (ih f)
  | pop _ ih =>
    specialize ih f
    rw [T.ren_inst] at ih
    exact .pop ih
  | lam _ ih => exact .lam (ih (upRen f))

theorem HeadRun.append_var (h : HeadRun p l) (i : Nat) :
    HeadRun p (l ++ [.var i]) := by
  induction h with
  | atom => exact .atom
  | var => exact .var
  | push _ ih => exact .push ih
  | pop _ ih => exact .pop ih
  | @lam b h _ =>
    apply HeadRun.pop
    let f : Nat → Nat := fun j => match j with | 0 => i | n+1 => n
    have e : b.inst (.var i) = b.ren f := by
      have a : (fun j => T.var (f j)) = ext (.var i) T.var := by
        funext j
        cases j <;> rfl
      have k := T.sub_ren b f T.var
      rw [a, T.sub_id] at k
      exact k.symm
    change HeadRun (b.inst (.var i)) []
    rw [e]
    exact h.ren f

theorem HeadRun.eta (h : HeadRun p l) :
    HeadRun (.lam (p.ren Nat.succ ⬝ .var 0)) l := by
  cases l with
  | nil => exact .lam (.push ((h.ren Nat.succ).append_var 0))
  | cons q l =>
    apply HeadRun.pop
    change HeadRun ((p.ren Nat.succ).inst q ⬝ q) l
    rw [T.inst_ren_succ]
    exact .push h

theorem BNF.headRun (h : BNF p) (l : List T) (k : ∀ u, p = .lam u → l = []) :
    HeadRun p l := by
  induction p generalizing l with
  | atom => exact .atom
  | var => exact .var
  | lam b ih =>
    rw [k b rfl]
    exact .lam (ih h [] (by simp))
  | app p q ih _ => exact .push (ih h.1 _ (fun b e => False.elim (h.2.2 b e)))

inductive ReplayView : T → T → Prop
  | atom : ReplayView .atom .atom
  | var {i} : ReplayView (.var i) (.var i)
  | lam {b c} : Replay b c → ReplayView (.lam b) (.lam c)
  | app {p q u v} : Replay p q → Replay u v → ReplayView (p ⬝ u) (q ⬝ v)

theorem Run.Replay.expose {P : T → Prop}
    (e : Replay x y) (beta : ∀ {b u}, P (T.inst b u) → P (.lam b ⬝ u))
    (eta : ∀ {p : T}, P p → P (.lam (p.ren Nat.succ ⬝ .var 0)))
    (k : ∀ {u}, ReplayView u y → P u) : P x := by
  induction e with
  | var => exact k .var
  | atom => exact k .atom
  | lam e => exact k (.lam e)
  | app e f => exact k (.app e f)
  | beta _ ih => exact beta (ih k)
  | eta _ ih => exact eta (ih k)

private theorem expose (e : Replay x y) (k : ∀ {u}, ReplayView u y → HeadRun u l) :
    HeadRun x l :=
  e.expose (P := (HeadRun · l)) (fun z => .push (.pop z)) (fun z => z.eta) k

theorem HeadRun.replay (h : HeadRun y r) (e : Replay x y) (g : Args Replay l r) :
    HeadRun x l := by
  induction h generalizing x l with
  | atom =>
    apply expose e
    intro u v
    cases v
    exact .atom
  | var =>
    apply expose e
    intro u v
    cases v
    exact .var
  | push _ ih =>
    apply expose e
    intro u v
    cases v with
    | app a b => exact .push (ih a (.cons b g))
  | pop _ ih =>
    apply expose e
    intro u v
    cases v with
    | lam a =>
      cases g with
      | cons b c => exact .pop (ih (a.inst b) c)
  | lam _ ih =>
    apply expose e
    intro u v
    cases v with
    | lam a =>
      cases g
      exact .lam (ih a .nil)

theorem HeadRun.back (h : HeadRun y l) (e : Red none x y) : HeadRun x l := by
  induction e with
  | refl => exact h
  | step g _ ih => exact (ih h).replay (.one g) (.refl _)

/-- Replacing a distinguished inert head by a closed term can only extend
    the run past the first time that head is reached. -/
theorem HeadRun.unfill (h : HeadRun (p.fill a) (l.map (·.fill a))) (ha : a.Closed) :
    HeadRun p l := by
  generalize ep : p.fill a = x, el : l.map (·.fill a) = r at h
  induction h generalizing p l with
  | atom =>
    cases p with
    | atom => exact .atom
    | var | lam | app => contradiction
  | var =>
    cases p with
    | atom => exact .atom
    | var => exact .var
    | lam | app => contradiction
  | @push u v r _ ih =>
    cases p with
    | atom => exact .atom
    | app b c =>
      obtain ⟨rfl,rfl⟩ := T.app.inj ep
      exact .push (ih (p := b) (l := c :: l) rfl (by simp [el]))
    | var | lam => contradiction
  | @pop b v r _ ih =>
    cases p with
    | atom => exact .atom
    | lam c =>
      cases l with
      | nil => cases el
      | cons t l =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj el
        cases T.lam.inj ep
        exact .pop (ih (p := c.inst t) (l := l) (T.fill_inst _ _ ha) rfl)
    | var | app => contradiction
  | lam _ ih =>
    cases p with
    | atom => exact .atom
    | lam c =>
      cases l with
      | nil => exact .lam (ih (T.lam.inj ep) rfl)
      | cons => cases el
    | var | app => contradiction

theorem Red.hasHead (ha : a.Ground) (e : Red none (p.fill a) q) (hq : NF q) :
    ∃ t, Red none p t ∧ HNF t := by
  have h := (hq.bnf.headRun [] (by simp)).back e
  exact (HeadRun.unfill (l := []) h ha.1).head

theorem HeadRun.of_spine (h : HeadRun (spine x l) r) : HeadRun x (l ++ r) := by
  induction l generalizing x with
  | nil => exact h
  | cons u l ih =>
    cases ih h with
    | push g => exact g

/-- A successful head run survives replacing its inputs by variables or omitting
    a suffix of the stack. Both operations can stop the run at an earlier variable. -/
theorem HeadRun.unsub {s : Nat → T}
    (h : HeadRun (x.sub s) (l.map (·.sub s) ++ r)) : HeadRun x l := by
  generalize ep : x.sub s = p, el : l.map (·.sub s) ++ r = q at h
  induction h generalizing s x l r with
  | atom | var =>
    cases x with
    | atom => exact .atom
    | var => exact .var
    | lam | app => contradiction
  | @push u v l' _ ih =>
    cases x with
    | atom => exact .atom
    | var => exact .var
    | lam => contradiction
    | app b c =>
      obtain ⟨rfl,rfl⟩ := T.app.inj ep
      exact .push (ih (x := b) (l := c :: l) (s := s) (r := r) rfl (by simp [el]))
  | @pop b v l' _ ih =>
    cases x with
    | atom => exact .atom
    | var => exact .var
    | app => contradiction
    | lam c =>
      cases T.lam.inj ep
      cases l with
      | nil =>
        apply HeadRun.lam
        exact ih (x := c) (l := []) (r := l') (T.sub_sub c (up s) (ext v T.var)).symm rfl
      | cons t l =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj el
        exact .pop (ih (x := c.inst t) (l := l) (r := r) (T.sub_inst c t s) rfl)
  | lam _ ih =>
    cases x with
    | atom => exact .atom
    | var => exact .var
    | app => contradiction
    | lam c =>
      cases l with
      | nil => exact .lam (ih (s := up s) (x := c) (l := []) (r := []) (T.lam.inj ep) rfl)
      | cons => cases el

theorem HeadRun.empty (h : HeadRun x l) : HeadRun x [] :=
  HeadRun.unsub (x := x) (s := T.var) (l := []) (r := l) (by simpa using h)

end HOmega
