import HOmega.HeadForms

namespace HOmega

variable {p q : T}

private def abstractAt (a : Nat) (f : Nat → Nat) : T → T
  | .atom => .var a
  | .var i => .var (f i)
  | .lam b => .lam (abstractAt (a+1) (upRen f) b)
  | .app p q => abstractAt a f p ⬝ abstractAt a f q

private theorem abstract_ren (x : T) (a : Nat) (f g r s : Nat → Nat)
    (e : ∀ i, r (f i) = g (s i)) :
    (abstractAt a f x).ren r = abstractAt (r a) g (x.ren s) := by
  induction x generalizing a f g r s with
  | atom => rfl
  | var i => exact congrArg T.var (e i)
  | app _ _ ih₁ ih₂ => simp only [abstractAt,T.ren_app,ih₁ a f g r s e,ih₂ a f g r s e]
  | lam b ih =>
    apply congrArg T.lam
    exact ih (a+1) (upRen f) (upRen g) (upRen r) (upRen s) (by
      intro i
      cases i with
      | zero => rfl
      | succ j => exact congrArg Nat.succ (e j))

private theorem abstract_shift (x : T) (a : Nat) (f : Nat → Nat) :
    abstractAt (a+1) (upRen f) (x.ren Nat.succ) = (abstractAt a f x).ren Nat.succ :=
  (abstract_ren x a f (upRen f) Nat.succ Nat.succ (fun _ => rfl)).symm

private theorem abstract_sub (x : T) {a b : Nat} {f g : Nat → Nat} {s r : Nat → T}
    (e : r b = .var a) (k : ∀ i, abstractAt a f (s i) = r (g i)) :
    abstractAt a f (x.sub s) = (abstractAt b g x).sub r := by
  induction x generalizing a b f g s r with
  | atom => exact e.symm
  | var i => exact k i
  | app _ _ ih₁ ih₂ => simp only [abstractAt,T.sub_app,ih₁ e k,ih₂ e k]
  | lam x ih =>
    apply congrArg T.lam
    apply ih (a := a+1) (b := b+1) (f := upRen f) (g := upRen g)
      (s := up s) (r := up r)
    · rw [up_succ,e]; rfl
    · intro i
      cases i with
      | zero => rfl
      | succ j => rw [up_succ,abstract_shift,k,upRen_succ,up_succ]

private theorem abstract_inst (x y : T) (a : Nat) (f : Nat → Nat) :
    abstractAt a f (x.inst y) =
      (abstractAt (a+1) (upRen f) x).inst (abstractAt a f y) := by
  apply abstract_sub x (s := ext y T.var) (r := ext (abstractAt a f y) T.var)
    (b := a+1) (g := upRen f) rfl
  intro i
  cases i <;> rfl

private theorem abstract_one (h : One none p q) (a : Nat) (f : Nat → Nat) :
    One none (abstractAt a f p) (abstractAt a f q) := by
  induction h generalizing a f with
  | delta e => cases e
  | beta => rw [abstract_inst]; exact .beta
  | eta => simp only [abstractAt,abstract_shift]; exact .eta
  | lam _ ih => exact .lam (ih _ _)
  | left _ ih => exact .left (ih _ _)
  | right _ ih => exact .right (ih _ _)

private theorem abstract_pure (hp : p.Pure) {a : Nat} {f : Nat → Nat} {s : Nat → T}
    (e : ∀ i, abstractAt a f (s i) = .var i) : abstractAt a f (p.sub s) = p := by
  induction p generalizing a f s with
  | atom => contradiction
  | var i => exact e i
  | app _ _ ih₁ ih₂ => rw [T.sub_app,abstractAt,ih₁ hp.1 e,ih₂ hp.2 e]
  | lam p ih =>
    apply congrArg T.lam
    apply ih hp (a := a+1) (f := upRen f) (s := up s)
    intro i
    cases i with
    | zero => rfl
    | succ j => rw [up_succ,abstract_shift,e]; rfl

private theorem abstract_atom (hp : p.Pure) : abstractAt 0 Nat.succ (p.inst .atom) = p := by
  apply abstract_pure hp (s := ext .atom T.var)
  intro i
  cases i <;> rfl

theorem red_uninst_atom (hp : p.Pure) (hq : q.Pure)
    (e : Red none (p.inst .atom) (q.inst .atom)) : Red none p q := by
  have k := e.map (abstractAt 0 Nat.succ) (fun h => abstract_one h _ _)
  rwa [abstract_atom hp, abstract_atom hq] at k

private theorem bnf_sub_neutral (h : BNF p) {s : Nat → T}
    (e : ∀ i, s i = .atom ∨ ∃ j, s i = .var j) : BNF (p.sub s) := by
  induction p generalizing s with
  | atom => trivial
  | var i =>
    rw [T.sub_var]
    rcases e i with k|⟨j,k⟩ <;> rw [k] <;> trivial
  | app p q ih₁ ih₂ =>
    refine ⟨ih₁ h.1 e, ih₂ h.2.1 e, ?_⟩
    cases p with
    | atom | app => intro; nofun
    | lam b => exact False.elim (h.2.2 b rfl)
    | var i =>
      rw [T.sub_var]
      rcases e i with k|⟨j,k⟩ <;> rw [k] <;> intro <;> nofun
  | lam _ ih =>
    apply ih h (s := up s)
    intro i
    cases i with
    | zero => exact .inr ⟨0,rfl⟩
    | succ i =>
      rw [up_succ]
      rcases e i with k|⟨j,k⟩
      · exact .inl (by rw [k]; rfl)
      · exact .inr ⟨j+1, by rw [k]; rfl⟩

theorem bnf_inst_atom (h : BNF p) : BNF (p.inst .atom) := by
  apply bnf_sub_neutral h (s := ext .atom T.var)
  intro i
  cases i with
  | zero => exact .inl rfl
  | succ i => exact .inr ⟨i,rfl⟩

theorem fill_inst_atom (hp : p.Pure) {a : T} (ha : a.Closed) :
    (p.inst .atom).fill a = p.inst a := by
  rw [T.fill_inst _ _ ha,hp.fill,T.fill_atom]

theorem nf_inst_atom (h : NF p) (hp : p.Pure) : NF (p.inst .atom) := by
  intro y e
  have g := abstract_one e 0 Nat.succ
  rw [abstract_atom hp] at g
  exact h _ g

end HOmega
