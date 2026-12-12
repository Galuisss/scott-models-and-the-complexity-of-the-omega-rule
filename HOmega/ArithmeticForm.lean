import HOmega.FiniteQuery

namespace HOmega

open Primrec Encodable Denumerable

/-- First-order arithmetic relative to a function oracle. A natural number codes
    the current tuple of number variables. Binding a new number pairs it with
    the old environment. The oracle is used through its graph. -/
inductive Arithmetic : (ℕ → Oracle → Prop) → Prop
  | base {p : ℕ → Prop} : PrimrecPred p → Arithmetic (fun a _ => p a)
  | query {i z : ℕ → ℕ} : Primrec i → Primrec z → Arithmetic (fun a g => g (i a) = z a)
  | neg {p} : Arithmetic p → Arithmetic (fun a g => ¬p a g)
  | conj {p q} : Arithmetic p → Arithmetic q → Arithmetic (fun a g => p a g ∧ q a g)
  | ex {r : ℕ → ℕ → Oracle → Prop} :
      Arithmetic (fun a => r a.unpair.1 a.unpair.2) → Arithmetic (fun a g => ∃ i, r a i g)

/-- The universal function quantifier followed by a first-order formula. -/
def ArithmeticPi11 (P : ℕ → Prop) : Prop :=
  ∃ q, Arithmetic q ∧ ∀ a, P a ↔ ∀ g, q a g

namespace Arithmetic

variable {p q : ℕ → Oracle → Prop}

theorem of_iff (h : Arithmetic p) (e : ∀ a g, p a g ↔ q a g) : Arithmetic q := by
  have a : p = q := funext fun i => funext fun g => propext (e i g)
  exact a ▸ h

theorem imp (h : Arithmetic p) (k : Arithmetic q) :
    Arithmetic (fun a g => p a g → q a g) :=
  (h.conj k.neg).neg.of_iff (by intro a g; simp [not_and])

theorem all {r : ℕ → ℕ → Oracle → Prop}
    (h : Arithmetic (fun a => r a.unpair.1 a.unpair.2)) :
    Arithmetic (fun a g => ∀ i, r a i g) :=
  (Arithmetic.ex (r := fun n i g => ¬r n i g) h.neg).neg.of_iff (by intro a g; simp)

theorem comp {f : ℕ → ℕ} (h : Arithmetic p) (hf : Primrec f) :
    Arithmetic (fun a g => p (f a) g) := by
  induction h generalizing f with
  | base h => exact .base (h.comp hf)
  | query a b => exact .query (a.comp hf) (b.comp hf)
  | neg _ ih => exact .neg (ih hf)
  | conj _ _ ih ik => exact .conj (ih hf) (ik hf)
  | @ex r _ ih =>
    apply Arithmetic.ex (r := fun n i => r (f n) i)
    exact (ih (Primrec₂.natPair.comp (hf.comp (fst.comp unpair)) (snd.comp unpair))).of_iff
      (by intro a g; simp)

end Arithmetic

theorem initSeg_congr {g h : Oracle} {m : ℕ} (e : ∀ i < m, g i = h i) :
    initSeg g m = initSeg h m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [initSeg,initSeg,ih (fun i t => e i (Nat.lt_succ_of_lt t)),e m (by omega)]

theorem initSeg_primrec {α : Type} [Primcodable α] {g : α → Oracle}
    (h : Primrec₂ g) : Primrec₂ (fun l n => initSeg (g l) n) := by
  let step (l : α) (v : ℕ × List ℕ) := v.2 ++ [g l v.1]
  have a : Primrec₂ step :=
    list_concat.comp (snd.comp snd) (h.comp fst (fst.comp snd))
  apply (nat_rec (const []) a).of_eq
  intro l n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun r => step l (n,r)) ih

namespace Local

/-- Guess a finite list of answers and check its agreement with the oracle
    at every queried position. The list itself is coded by a single number. -/
theorem arithmetic {p : ℕ → Oracle → Prop} (h : Local p) : Arithmetic p := by
  obtain ⟨⟨d,b,c⟩,r⟩ := h
  let answers := ofNat (List ℕ)
  have ans : Primrec answers := Primrec.ofNat _
  let test (a z : ℕ) (g : Oracle) :=
    p a (readSeq (answers z)) ∧ ∀ i, i < d a → g i = readSeq (answers z) i
  have a : Arithmetic (fun n g => ∃ z, test n z g) := by
    apply Arithmetic.ex (r := test)
    apply Arithmetic.conj
    · exact .base (r.comp (fst.comp unpair) (ans.comp (snd.comp unpair)))
    · apply Arithmetic.all (r := fun n i g =>
        i < d n.unpair.1 → g i = readSeq (answers n.unpair.2) i)
      have l := fst.comp unpair
      have j := snd.comp unpair
      exact Arithmetic.imp (.base (nat_lt.comp j (b.comp (l.comp l))))
        (.query j ((list_getD 0).comp (ans.comp (j.comp l)) j))
  apply a.of_iff
  intro n g
  constructor
  · rintro ⟨z,f,e⟩
    exact (c n g _ e).mpr f
  · intro f
    refine ⟨encode (initSeg g (d n)), ?_⟩
    unfold test answers
    rw [ofNat_encode]
    have e : ∀ i < d n, g i = readSeq (initSeg g (d n)) i :=
      fun _ hi => (read_initSeg g hi).symm
    exact ⟨(c n g _ e).mp f,e⟩

theorem arithmetic_comp {α : Type} [Primcodable α] {p : α → Oracle → Prop}
    (h : Local p) {f : ℕ → α} (e : Primrec f) : Arithmetic (fun n g => p (f n) g) :=
  (h.comp e).arithmetic

theorem on_prefix {r : ℕ → List ℕ → Prop} (h : PrimrecRel r) :
    Local (fun a : ℕ => fun g => r a.unpair.1 (initSeg g a.unpair.2)) := by
  have b := snd.comp unpair
  refine ⟨⟨_,b,?_⟩,?_⟩
  · intro a g f e
    dsimp only
    rw [initSeg_congr e]
  · exact h.comp ((fst.comp unpair).comp fst)
      ((initSeg_primrec (g := readSeq) (list_getD 0)).comp snd (b.comp fst))

end Local

theorem Pi11.arithmetic {p : ℕ → Prop} (h : Pi11 p) : ArithmeticPi11 p := by
  obtain ⟨r,hr,hp⟩ := h
  exact ⟨_,Arithmetic.ex (r := fun n i g => r n (initSeg g i)) (Local.on_prefix hr).arithmetic,hp⟩

end HOmega
