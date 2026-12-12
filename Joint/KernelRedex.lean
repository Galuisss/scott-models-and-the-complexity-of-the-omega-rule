import Joint.Kernel

/-! # The unique βη-redex of a state -/

namespace Joint

open HOmega HOmega.Encoding HOmega.T

/-- A βη-contraction with its address. A false bit enters the function or
the body of an abstraction, and a true bit enters the argument. -/
inductive Contract : T → List Bool → T → Prop where
  | beta {b x} : Contract (lam b ⬝ x) [] (b.inst x)
  | eta {p : T} : Contract (lam (p.ren Nat.succ ⬝ var 0)) [] p
  | lam {p q l} : Contract p l q → Contract (.lam p) (false :: l) (.lam q)
  | left {p q l x} : Contract p l q → Contract (p ⬝ x) (false :: l) (q ⬝ x)
  | right {p q l x} : Contract p l q → Contract (x ⬝ p) (true :: l) (x ⬝ q)

variable {p q x : T} {l : List Bool}

theorem Contract.one (e : Contract p l q) : One none p q := by
  induction e with
  | beta => exact .beta
  | eta => exact .eta
  | lam _ ih => exact .lam ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem one_iff_contract : One none p q ↔ ∃ l, Contract p l q := by
  constructor
  · intro e
    induction e with
    | delta h => contradiction
    | beta => exact ⟨_, .beta⟩
    | eta => exact ⟨_, .eta⟩
    | lam _ ih => exact ih.elim fun _ h => ⟨_, .lam h⟩
    | left _ ih => exact ih.elim fun _ h => ⟨_, .left h⟩
    | right _ ih => exact ih.elim fun _ h => ⟨_, .right h⟩
  · rintro ⟨_, h⟩
    exact h.one

/-- The address and the contractum are both unique. -/
def OnlyRedex (p : T) (l : List Bool) : Prop :=
  ∃ q, Contract p l q ∧ ∀ {m r}, Contract p m r → m = l ∧ r = q

theorem OnlyRedex.unique (h : OnlyRedex p l) : ∃! q, One none p q := by
  obtain ⟨q, e, u⟩ := h
  refine ⟨q, e.one, ?_⟩
  intro r g
  obtain ⟨_, k⟩ := one_iff_contract.mp g
  exact (u k).2

theorem OnlyRedex.root (hp : NF (lam p)) (hx : NF x) : OnlyRedex (lam p ⬝ x) [] := by
  refine ⟨_, .beta, ?_⟩
  intro m r e
  cases e with
  | beta => exact ⟨rfl, rfl⟩
  | left h => exact (hp _ h.one).elim
  | right h => exact (hx _ h.one).elim

theorem OnlyRedex.extend (h : OnlyRedex (p ⬝ q) l) (hx : NF x) :
    OnlyRedex (p ⬝ q ⬝ x) (false :: l) := by
  obtain ⟨_, e, u⟩ := h
  refine ⟨_, .left e, ?_⟩
  intro m r k
  cases k with
  | left g => exact ⟨congrArg (false :: ·) (u g).1, congrArg (· ⬝ x) (u g).2⟩
  | right g => exact (hx _ g.one).elim

theorem OnlyRedex.run (h : OnlyRedex (p ⬝ q) []) (j s n : Nat) :
    OnlyRedex (runAt (p ⬝ q) j s n) [false, false, false, false] :=
  (((h.extend gamma_nf).extend (tick_nf j)).extend (num_nf s)).extend (num_nf n)

theorem refAt_redex (j n : Nat) : OnlyRedex (refAt j n) [false, false, false, false] :=
  (OnlyRedex.root V_ready.2 V_ready.2).run j 0 n

theorem value_redex (a : Code) (t j s n : Nat) :
    OnlyRedex (value a t j s n) [false, false, false, false] :=
  let h := (U_ready a t).2
  (OnlyRedex.root h h).run j s n

end Joint
