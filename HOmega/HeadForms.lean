import HOmega.Common

namespace HOmega

def lams : Nat → T → T
  | 0, t => t
  | n+1, t => .lam (lams n t)

def HNF (t : T) : Prop :=
  ∃ (k : Nat) (h : T) (l : List T),
    (h = .atom ∨ ∃ i, h = .var i) ∧ t = lams k (spine h l)

def BNF : T → Prop
  | .atom | .var _ => True
  | .lam b => BNF b
  | .app p q => BNF p ∧ BNF q ∧ (∀ b, p ≠ .lam b)

theorem NF.bnf {x : T} (h : NF x) : BNF x := by
  induction x with
  | atom | var => trivial
  | lam _ ih => exact ih (fun _ e => h _ (.lam e))
  | app p q ih₁ ih₂ =>
    refine ⟨ih₁ (fun _ e => h _ (.left e)), ih₂ (fun _ e => h _ (.right e)), ?_⟩
    rintro b rfl
    exact h _ .beta

theorem Red.hasBNF {p q : T} (e : Red none p q) (hq : NF q) :
    ∃ t, Red none p t ∧ BNF t := ⟨q,e,hq.bnf⟩

end HOmega
