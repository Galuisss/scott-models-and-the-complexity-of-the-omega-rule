import HOmega.Hierarchy

namespace HOmega
open Primrec

@[simp] theorem initSeg_len (g : ℕ → ℕ) (n : ℕ) : (initSeg g n).length = n := by
  induction n <;> simp [initSeg, *]

abbrev Oracle := ℕ → ℕ
def readSeq (l : List ℕ) (i : ℕ) := l.getD i 0

theorem read_initSeg (g : Oracle) {i n : ℕ} (h : i < n) : readSeq (initSeg g n) i = g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases l : i < n
    · specialize ih l
      unfold readSeq at ih ⊢
      rw [initSeg,List.getD,List.getElem?_append_left (by simpa)]
      exact ih
    · have : i = n := by omega
      subst i
      simp [readSeq,initSeg,List.getD]

variable {α β : Type} [Primcodable α] [Primcodable β]

/-- A local test has a primitive recursive bound on the queried positions. -/
def Local (P : α → Oracle → Prop) :=
  (∃ d : α → ℕ, Primrec d ∧ ∀ a g h, (∀ i < d a, g i = h i) → (P a g ↔ P a h)) ∧
    PrimrecRel fun a l => P a (readSeq l)

namespace Local
variable {P Q : α → Oracle → Prop}

theorem base {p : α → Prop} (e : PrimrecPred p) : Local fun a _ => p a :=
  ⟨⟨fun _ => 0,.const _,fun _ _ _ _ => Iff.rfl⟩,e.comp fst⟩

theorem query {idx : α → ℕ} (e : Primrec idx) {z : α → ℕ} (hz : Primrec z) :
    Local fun a g => g (idx a) = z a := by
  refine ⟨⟨_,succ.comp e,fun a g h k => by dsimp; rw [k _ (Nat.lt_succ_self _)]⟩,?_⟩
  exact Primrec.eq.comp ((list_getD 0).comp snd (e.comp fst)) (hz.comp fst)

theorem neg (e : Local P) : Local fun a g => ¬P a g := by
  obtain ⟨⟨d,b,c⟩,p⟩ := e
  exact ⟨⟨d,b,fun a g h k => not_congr (c a g h k)⟩, p.not⟩

theorem conj (e : Local P) (u : Local Q) : Local fun a g => P a g ∧ Q a g := by
  obtain ⟨⟨d,b,c⟩,p⟩ := e
  obtain ⟨⟨d',b',c'⟩,q⟩ := u
  refine ⟨⟨_,nat_add.comp b b',?_⟩,PrimrecPred.and p q⟩
  intro a g h k
  exact and_congr (c a g h fun i l => k i (by omega)) (c' a g h fun i l => k i (by omega))

theorem imp (e : Local P) (u : Local Q) : Local fun a g => P a g → Q a g := by
  have he : (fun a g => ¬ (P a g ∧ ¬ Q a g)) = (fun a g => P a g → Q a g) := by
    funext a g
    exact propext (by simp [not_and])
  rw [← he]
  exact (e.conj u.neg).neg

theorem comp (e : Local P) {z : β → α} (h : Primrec z) : Local fun a g => P (z a) g := by
  obtain ⟨⟨d,b,c⟩,p⟩ := e
  exact ⟨⟨_,b.comp h,fun _ => c _⟩, p.comp (h.comp fst) snd⟩

/-- An oracle avoiding all finite refutations is exactly an infinite branch. -/
theorem pi11 {R : ℕ × ℕ → Oracle → Prop} (r : Local R) :
    Pi11 fun e => ∀ g : Oracle, ∃ u, R (e,u) g := by
  classical
  obtain ⟨⟨d,b,c⟩,p⟩ := r
  let check (i : ℕ) (el : ℕ × List ℕ) :=
    d (el.1,i) ≤ el.2.length ∧ R (el.1,i) (readSeq el.2)
  have hp : PrimrecRel check := by
    have a : Primrec fun v : ℕ × ℕ × List ℕ => (v.2.1,v.1) := (fst.comp snd).pair fst
    exact PrimrecPred.and (nat_le.comp (b.comp a) (list_length.comp (snd.comp snd)))
      (p.comp a (snd.comp snd))
  refine ⟨fun e l => ∃ i < l.length, check i (e,l),
    ?_,?_⟩
  · exact (hp.exists_mem_list.comp (list_range.comp (list_length.comp snd)) (Primrec.id (α := ℕ × List ℕ))).of_eq (by intro a; simp)
  intro e
  apply forall_congr'
  intro g
  constructor
  · rintro ⟨i,h⟩
    let n := i + d (e,i) + 1
    have hn : d (e,i) ≤ n := by unfold n; omega
    refine ⟨n,i,by rw [initSeg_len]; unfold n; omega,?_,?_⟩
    · simpa only [initSeg_len]
    · exact (c (e,i) (readSeq (initSeg g n)) g (fun _ j => read_initSeg g (Nat.lt_of_lt_of_le j hn))).mpr h
  · rintro ⟨n,i,_,k,h⟩
    have hn : d (e,i) ≤ n := by simpa only [initSeg_len] using k
    exact ⟨i,(c (e,i) (readSeq (initSeg g n)) g (fun _ j => read_initSeg g (Nat.lt_of_lt_of_le j hn))).mp h⟩

end Local
end HOmega
