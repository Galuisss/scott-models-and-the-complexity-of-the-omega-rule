import HOmega.Library

namespace HOmega

def initSeg (g : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => initSeg g n ++ [g n]

/-- Lightface Π¹₁ in Kleene normal form. -/
def Pi11 (P : ℕ → Prop) : Prop :=
  ∃ R : ℕ → List ℕ → Prop, PrimrecRel R ∧
    ∀ e, P e ↔ ∀ g : ℕ → ℕ, ∃ n, R e (initSeg g n)

/-- We use primitive recursive many-one reductions. -/
def Complete (Q : ℕ → Prop) : Prop :=
  Pi11 Q ∧ ∀ P, Pi11 P → ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e, P e ↔ Q (f e)

end HOmega
