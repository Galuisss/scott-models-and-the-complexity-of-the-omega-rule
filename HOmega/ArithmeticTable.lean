import HOmega.ArithmeticForm

namespace HOmega

open Primrec

/-- Read one row of a function coded on the natural numbers. -/
def row (k : ℕ) (g : Oracle) : Oracle := fun i => g (Nat.pair k i)

namespace Local

variable {α : Type} [Primcodable α] {p q : α → Oracle → Prop}

theorem onRow (h : Local p) (k : ℕ) : Local (fun a g => p a (row k g)) := by
  obtain ⟨⟨d,b,c⟩,r⟩ := h
  refine ⟨⟨_,Primrec₂.natPair.comp (const k) b,?_⟩,?_⟩
  · intro a g f e
    exact c a _ _ (fun i hi => e _ (Nat.pair_lt_pair_right k hi))
  · have e : Primrec₂ (fun l : List ℕ => row k (readSeq l)) :=
      (list_getD 0).comp₂ .left (Primrec₂.natPair.comp₂ (.const k) .right)
    have u := (initSeg_primrec e).comp (snd (α := α)) (b.comp fst)
    exact (r.comp fst u).of_eq fun x => c x.1 _ _ fun _ hi => read_initSeg _ hi

theorem same {i j : α → ℕ} (a : Primrec i) (b : Primrec j) :
    Local (fun x g => g (i x) = g (j x)) := by
  refine ⟨⟨_,succ.comp (nat_add.comp a b),?_⟩,?_⟩
  · intro x g f e
    dsimp only
    rw [e (i x) (by omega),e (j x) (by omega)]
  · exact Primrec.eq.comp ((list_getD 0).comp snd (a.comp fst))
      ((list_getD 0).comp snd (b.comp fst))

theorem iff (a : Local p) (b : Local q) : Local (fun x g => p x g ↔ q x g) := by
  have e : (fun x g => p x g ↔ q x g) =
      (fun x g => (p x g → q x g) ∧ (q x g → p x g)) := by
    funext x g
    exact propext ⟨fun h => ⟨h.mp,h.mpr⟩,fun h => ⟨h.1,h.2⟩⟩
  rw [e]
  exact (a.imp b).conj (b.imp a)

end Local

namespace Arithmetic

/-- Row 0 supplies the oracle, row 1 the truth values at all assignments.
    Row 2 supplies existential witnesses, rows 3 and 4 store subformula tables. -/
def bit (a : ℕ) (g : Oracle) := row 1 g a = 0

structure Table (p : ℕ → Oracle → Prop) where
  check : ℕ → Oracle → Prop
  finite : Local check
  sound : ∀ g, (∀ i, check i g) → ∀ a, bit a g ↔ p a (row 0 g)
  complete : ∀ f, ∃ g, row 0 g = f ∧ ∀ i, check i g

theorem bit_local : Local bit :=
  Local.query (Primrec₂.natPair.comp (const 1) Primrec.id) (const 0)

private def pack (f t w l r : Oracle) : Oracle := fun n =>
  match n.unpair.1 with
  | 0 => f n.unpair.2
  | 1 => t n.unpair.2
  | 2 => w n.unpair.2
  | 3 => l n.unpair.2
  | _ => r n.unpair.2

variable {p q : ℕ → Oracle → Prop} {f t w l r : Oracle}

@[simp] private theorem pack₀ : row 0 (pack f t w l r) = f := by funext i; simp [row,pack]
@[simp] private theorem pack₁ : row 1 (pack f t w l r) = t := by funext i; simp [row,pack]
@[simp] private theorem pack₂ : row 2 (pack f t w l r) = w := by funext i; simp [row,pack]
@[simp] private theorem pack₃ : row 3 (pack f t w l r) = l := by funext i; simp [row,pack]
@[simp] private theorem pack₄ : row 4 (pack f t w l r) = r := by funext i; simp [row,pack]

private noncomputable def truth (p : ℕ → Prop) : Oracle := by
  classical
  exact fun i => if p i then 0 else 1

@[simp] private theorem truth_eq (p : ℕ → Prop) (a : ℕ) : truth p a = 0 ↔ p a := by
  unfold truth
  split <;> simp_all

namespace Table

/-- Check a child table and force it to use the same original oracle. -/
def child (s : Table p) (k i : ℕ) (g : Oracle) :=
  s.check i (row k g) ∧ row 0 (row k g) i = row 0 g i

theorem child_local (s : Table p) (k : ℕ) : Local (s.child k) :=
  (s.finite.onRow k).conj (Local.same
    (Primrec₂.natPair.comp (const k) (Primrec₂.natPair.comp (const 0) Primrec.id))
    (Primrec₂.natPair.comp (const 0) Primrec.id))

theorem child_sound (s : Table p) (k : ℕ) (g : Oracle) (h : ∀ i, s.child k i g) (a : ℕ) :
    bit a (row k g) ↔ p a (row 0 g) := by
  have e : row 0 (row k g) = row 0 g := funext fun i => (h i).2
  exact (s.sound _ (fun i => (h i).1) a).trans (by rw [e])

def ofLocal (h : Local p) : Table p where
  check := fun a g => bit a g ↔ p a (row 0 g)
  finite := bit_local.iff (h.onRow 0)
  sound := fun _ k => k
  complete := by
    intro f
    refine ⟨pack f (truth (fun i => p i f)) f f f,pack₀,?_⟩
    intro a
    simp [bit]

def binary (s : Table p) (u : Table q) (op : Prop → Prop → Prop)
    (hop : ∀ {a b : ℕ → Oracle → Prop}, Local a → Local b →
      Local (fun i g => op (a i g) (b i g))) : Table (fun i f => op (p i f) (q i f)) where
  check := fun i g => s.child 3 i g ∧ u.child 4 i g ∧
    (bit i g ↔ op (bit i (row 3 g)) (bit i (row 4 g)))
  finite := (s.child_local 3).conj ((u.child_local 4).conj
    (bit_local.iff (hop (bit_local.onRow 3) (bit_local.onRow 4))))
  sound := by
    intro g h i
    have a := s.child_sound 3 g (fun j => (h j).1) i
    have b := u.child_sound 4 g (fun j => (h j).2.1) i
    exact (h i).2.2.trans (by rw [propext a,propext b])
  complete := by
    intro f
    obtain ⟨l,hl,el⟩ := s.complete f
    obtain ⟨r,hr,er⟩ := u.complete f
    refine ⟨pack f (truth (fun i => op (p i f) (q i f))) f l r,pack₀,?_⟩
    intro i
    simp only [child,pack₃,pack₄,pack₀,hl,hr]
    refine ⟨⟨el i,trivial⟩,⟨er i,trivial⟩,?_⟩
    rw [propext (s.sound l el i),propext (u.sound r er i)]
    simp [bit,hl,hr]

/-- For an existential, the challenge index i encodes both the assignment and
    a proposed witness. The second implication checks the stored witness. -/
def quantify {r : ℕ → ℕ → Oracle → Prop}
    (s : Table (fun i => r i.unpair.1 i.unpair.2)) :
    Table (fun a g => ∃ j, r a j g) where
  check := fun i g => s.child 3 i g ∧
    (bit i (row 3 g) → bit i.unpair.1 g) ∧
    (bit i.unpair.1 g → row 2 g i.unpair.1 = i.unpair.2 → bit i (row 3 g))
  finite := by
    have h := bit_local.comp (fst.comp unpair)
    have w : Local (fun i : ℕ => fun g => row 2 g i.unpair.1 = i.unpair.2) :=
      Local.query (Primrec₂.natPair.comp (const 2) (fst.comp unpair)) (snd.comp unpair)
    exact (s.child_local 3).conj (((bit_local.onRow 3).imp h).conj
      (h.imp (w.imp (bit_local.onRow 3))))
  sound := by
    intro g h a
    have ok (j : ℕ) : bit (Nat.pair a j) (row 3 g) ↔ r a j (row 0 g) := by
      simpa only [Nat.unpair_pair] using
        s.child_sound 3 g (fun i => (h i).1) (Nat.pair a j)
    have test (j : ℕ) : (bit (Nat.pair a j) (row 3 g) → bit a g) ∧
        (bit a g → row 2 g a = j → bit (Nat.pair a j) (row 3 g)) := by
      simpa only [Nat.unpair_pair] using (h (Nat.pair a j)).2
    exact ⟨fun e => ⟨row 2 g a,(ok _).mp ((test _).2 e rfl)⟩,
      fun ⟨j,e⟩ => (test j).1 ((ok j).mpr e)⟩
  complete := by
    intro f
    obtain ⟨l,hl,el⟩ := s.complete f
    have witnesses (a : ℕ) : ∃ j, (∃ i, r a i f) → r a j f := by
      by_cases e : ∃ i, r a i f
      · exact ⟨e.choose,fun _ => e.choose_spec⟩
      · exact ⟨0,fun h => (e h).elim⟩
    let w := fun a => Classical.choose (witnesses a)
    refine ⟨pack f (truth (fun a => ∃ j, r a j f)) w l f,pack₀,?_⟩
    intro i
    simp only [child,pack₃,pack₀,hl]
    refine ⟨⟨el i,trivial⟩,?_⟩
    rw [propext (s.sound l el i)]
    simp only [bit,pack₁,pack₂,hl,truth_eq]
    refine ⟨fun e => ⟨_,e⟩,?_⟩
    intro e h
    rw [← h]
    exact Classical.choose_spec (witnesses _) e

end Table

theorem has_table (h : Arithmetic p) : Nonempty (Table p) := by
  induction h with
  | base h => exact ⟨.ofLocal (.base h)⟩
  | query a b => exact ⟨.ofLocal (.query a b)⟩
  | neg _ ih =>
    obtain ⟨t⟩ := ih
    exact ⟨t.binary t (fun a _ => ¬a) (fun h _ => h.neg)⟩
  | conj _ _ ih ik =>
    obtain ⟨s⟩ := ih
    obtain ⟨u⟩ := ik
    exact ⟨s.binary u And (fun h k => h.conj k)⟩
  | @ex r _ ih =>
    obtain ⟨s⟩ := ih
    exact ⟨.quantify (r := r) s⟩

end Arithmetic
end HOmega
