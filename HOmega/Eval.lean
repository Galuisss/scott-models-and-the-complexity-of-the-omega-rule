import HOmega.HeadContext
import HOmega.MachineProbeBase

namespace HOmega

open Run Probe

/-- A finite head run that recursively evaluates every argument of a neutral head. -/
inductive Eval : T → List T → Prop
  | atom {l} : (∀ u ∈ l, Eval u []) → Eval .atom l
  | var {i l} : (∀ u ∈ l, Eval u []) → Eval (.var i) l
  | push {p q l} : Eval p (q :: l) → Eval (p ⬝ q) l
  | pop {b q l} : Eval (T.inst b q) l → Eval (.lam b) (q :: l)
  | lam {b} : Eval b [] → Eval (.lam b) []

variable {p q x y b M N n : T} {l r : List T}

theorem Eval.ren (h : Eval p l) (f : Nat → Nat) :
    Eval (p.ren f) (l.map (·.ren f)) := by
  induction h generalizing f with
  | atom _ ih =>
    apply Eval.atom
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact ih v hv f
  | var _ ih =>
    apply Eval.var
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact ih v hv f
  | push _ ih => exact .push (ih f)
  | pop _ ih =>
    specialize ih f
    rw [T.ren_inst] at ih
    exact .pop ih
  | lam _ ih => exact .lam (ih (upRen f))

theorem Eval.append_var (h : Eval p l) (i : Nat) :
    Eval p (l ++ [.var i]) := by
  induction h with
  | atom h =>
    apply Eval.atom
    simp only [List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨h,.var (by simp)⟩
  | var h =>
    apply Eval.var
    simp only [List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨h,.var (by simp)⟩
  | push _ ih => exact .push ih
  | pop _ ih => exact .pop ih
  | @lam b h _ =>
    apply Eval.pop
    let f : Nat → Nat := fun j => match j with | 0 => i | n+1 => n
    have e : b.inst (.var i) = b.ren f := by
      have a : (fun j => T.var (f j)) = ext (.var i) T.var := by
        funext j
        cases j <;> rfl
      have k := T.sub_ren b f T.var
      rw [a, T.sub_id] at k
      exact k.symm
    change Eval (b.inst (.var i)) []
    rw [e]
    exact h.ren f

theorem Eval.eta (h : Eval p l) :
    Eval (.lam (p.ren Nat.succ ⬝ .var 0)) l := by
  cases l with
  | nil => exact .lam (.push ((h.ren Nat.succ).append_var 0))
  | cons q l =>
    apply Eval.pop
    change Eval ((p.ren Nat.succ).inst q ⬝ q) l
    rw [T.inst_ren_succ]
    exact .push h

private theorem arg_mem (h : Args Replay l r) (e : x ∈ l) :
    ∃ y ∈ r, Replay x y := by
  induction h with
  | nil => cases e
  | cons a _ ih =>
    rcases List.mem_cons.mp e with rfl|g
    · exact ⟨_, List.mem_cons_self, a⟩
    · obtain ⟨y,m,f⟩ := ih g
      exact ⟨y,List.mem_cons_of_mem _ m,f⟩

private theorem exposeEval (e : Replay x y) (k : ∀ {u}, ReplayView u y → Eval u l) :
    Eval x l :=
  e.expose (P := (Eval · l)) (fun z => .push (.pop z)) (fun z => z.eta) k

theorem Eval.replay (h : Eval y r) (e : Replay x y) (g : Args Replay l r) :
    Eval x l := by
  induction h generalizing x l with
  | atom _ ih =>
    apply exposeEval e
    intro u v
    cases v
    apply Eval.atom
    intro a f
    obtain ⟨b,h,k⟩ := arg_mem g f
    exact ih b h k .nil
  | var _ ih =>
    apply exposeEval e
    intro u v
    cases v
    apply Eval.var
    intro a f
    obtain ⟨b,h,k⟩ := arg_mem g f
    exact ih b h k .nil
  | push _ ih =>
    apply exposeEval e
    intro u v
    cases v with
    | app a b => exact .push (ih a (.cons b g))
  | pop _ ih =>
    apply exposeEval e
    intro u v
    cases v with
    | lam a =>
      cases g with
      | cons b c => exact .pop (ih (a.inst b) c)
  | lam _ ih =>
    apply exposeEval e
    intro u v
    cases v with
    | lam a =>
      cases g
      exact .lam (ih a .nil)

theorem Eval.back (h : Eval y l) (e : Red none x y) : Eval x l := by
  induction e with
  | refl => exact h
  | step g _ ih => exact (ih h).replay (.one g) (.refl _)

theorem BNF.eval (h : BNF p) (l : List T) (e : ∀ u ∈ l, Eval u [])
    (k : ∀ u, p = .lam u → l = []) : Eval p l := by
  induction p generalizing l with
  | atom => exact .atom e
  | var => exact .var e
  | lam b ih =>
    rw [k b rfl]
    exact .lam (ih h [] (by simp) (by simp))
  | app p q ih₁ ih₂ =>
    have a := ih₂ h.2.1 [] (by simp) (by simp)
    exact .push (ih₁ h.1 _ (List.forall_mem_cons.mpr ⟨a,e⟩)
      (fun b f => False.elim (h.2.2 b f)))

private theorem agree_lam (h : Agree x y) : Agree (.lam x) (.lam y) := by
  obtain ⟨u,a,e,f⟩ := h
  obtain ⟨n,k,g⟩ := bnf_normal (p := .lam u) a.bnf
  exact ⟨n,k,e.lam.trans g,f.lam.trans g⟩

private theorem agree_neutral (hp : BNF p) (e : ∀ b, p ≠ .lam b)
    (k : ∀ u ∈ l, Agree (u.fill M) (u.fill N)) :
    Agree (spine p (l.map (·.fill M))) (spine p (l.map (·.fill N))) := by
  induction l generalizing p with
  | nil =>
    obtain ⟨u,n,a⟩ := bnf_normal hp
    exact ⟨u,n,a,a⟩
  | cons v l ih =>
    rw [List.forall_mem_cons] at k
    obtain ⟨q,n,a,b⟩ := k.1
    have h := ih (p := p ⬝ q) ⟨hp,n.bnf,e⟩ (by intro; nofun) k.2
    exact h.back ((a.right p).spine _) ((b.right p).spine _)

/-- Leave an exposed occurrence of M unchanged while replacing the other
    occurrences in its arguments. Then use the head hypothesis once. -/
private theorem expose_fill (h : SameHeadNF M N) (hm : M.Ground) (hn : N.Ground)
    (k : ∀ q : T, q ≠ .atom → q.fill M = p.fill M →
      Agree (spine (q.fill M) (l.map (·.fill M))) (spine (q.fill N) (l.map (·.fill N)))) :
    Agree (spine (p.fill M) (l.map (·.fill M))) (spine (p.fill N) (l.map (·.fill N))) := by
  by_cases e : p = .atom
  · subst p
    have ne : M ≠ .atom := by
      intro e
      subst M
      exact hm.pure
    have a := k M ne (hm.pure.fill M)
    rw [hm.pure.fill,hm.pure.fill] at a
    obtain ⟨n,u,v,w⟩ := a
    refine ⟨n,u,v,h ?_ u w⟩
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact T.fill_pure _ hn.pure
  · exact k p e rfl

theorem Eval.agree (ev : Eval (p.fill M) (l.map (·.fill M)))
    (h : SameHeadNF M N) (hm : M.Ground) (hn : N.Ground) :
    Agree (spine (p.fill M) (l.map (·.fill M))) (spine (p.fill N) (l.map (·.fill N))) := by
  generalize ep : p.fill M = x, el : l.map (·.fill M) = r at ev
  rw [← ep, ← el]
  induction ev generalizing p l with
  | atom =>
    apply expose_fill h hm hn
    intro q ne e
    rw [ep] at e
    cases q <;> contradiction
  | var _ ih =>
    apply expose_fill h hm hn
    intro q ne e
    rw [ep] at e
    cases q with
    | atom | lam | app => contradiction
    | var i =>
      apply agree_neutral (p := .var i) trivial (by intro; nofun)
      intro v hv
      rw [← el] at ih
      exact ih (v.fill M) (List.mem_map_of_mem hv) (p := v) (l := []) rfl rfl
  | @push u v r _ ih =>
    apply expose_fill h hm hn
    intro q ne e
    rw [ep] at e
    cases q with
    | atom | lam | var => contradiction
    | app b c =>
      obtain ⟨rfl,rfl⟩ := T.app.inj e
      exact ih (p := b) (l := c :: l) rfl (by simp [el])
  | @pop b u r _ ih =>
    apply expose_fill h hm hn
    intro q ne e
    rw [ep] at e
    cases q with
    | atom | var | app => contradiction
    | lam c =>
      cases l with
      | nil => cases el
      | cons v l =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj el
        cases T.lam.inj e
        have g := ih (p := c.inst v) (l := l) (T.fill_inst _ _ hm.closed) rfl
        rw [T.fill_inst _ _ hm.closed, T.fill_inst _ _ hn.closed] at g
        exact g.back (Red.beta.spine _) (Red.beta.spine _)
  | lam _ ih =>
    apply expose_fill h hm hn
    intro q ne e
    rw [ep] at e
    cases q with
    | atom | var | app => contradiction
    | lam c =>
      cases l with
      | nil => exact agree_lam (ih (p := c) (l := []) (T.lam.inj e) rfl)
      | cons => cases el

theorem SameHeadNF.ctx (h : SameHeadNF M N) (hm : M.Ground) (hn : N.Ground) (p : T)
    (nf : NF n) (e : Red none (p.fill M) n) : Red none (p.fill N) n := by
  have g := (nf.bnf.eval [] (by simp) (by simp)).back e
  have k := Eval.agree (p := p) (l := []) g h hm hn
  exact (k.symm.move .refl e).of_normal nf

end HOmega
