import HOmega.RepresentTree

namespace Joint

open HOmega HOmega.Encoding

private theorem initSeg_cons (g : ℕ → ℕ) (n : ℕ) :
    initSeg g (n+1) = g 0 :: initSeg (fun k => g (k+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [initSeg, ih, List.cons_append]; rfl

/-- Ignore a dummy first digit. Every initial state now passes the membership
    test, even when the original bar was witnessed by the empty prefix. -/
theorem compile_live {P : ℕ → Prop} (hp : Pi11 P) :
    ∃ a : Code, (∀ e, a.mem (Nat.pair e 0)) ∧ ∀ e, P e ↔ Bar a (Nat.pair e 0) := by
  obtain ⟨R,hR,spec⟩ := hp
  let S (e : ℕ) (l : List ℕ) := l ≠ [] ∧ R e l.tail
  have hS : PrimrecRel S := PrimrecPred.and
    (Primrec.eq.comp Primrec.snd (.const [])).not
    (hR.comp Primrec.fst (Primrec.list_tail.comp Primrec.snd))
  obtain ⟨a,live,step⟩ := Represent.represent_tree hS
  refine ⟨a,fun e => (live e []).mpr fun h => h.1 rfl,fun e => ?_⟩
  rw [spec, ← Represent.packed_bar a live step e]
  constructor
  · intro h g
    obtain ⟨n,r⟩ := h (fun k => g (k+1))
    exact ⟨n+1, by rw [initSeg_cons]; exact ⟨List.cons_ne_nil _ _,r⟩⟩
  · intro h g
    let f : ℕ → ℕ
      | 0 => 0
      | k+1 => g k
    obtain ⟨n,r⟩ := h f
    cases n with
    | zero => exact (r.1 rfl).elim
    | succ n =>
      rw [initSeg_cons] at r
      exact ⟨n,r.2⟩

end Joint
