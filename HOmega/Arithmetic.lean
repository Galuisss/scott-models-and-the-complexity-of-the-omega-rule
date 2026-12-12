import HOmega.ArithmeticTable

namespace HOmega

/-- A universal oracle statement fails exactly when a locally correct truth
    table records a false entry at the given assignment. -/
theorem ArithmeticPi11.pi11 {p : ℕ → Prop} (h : ArithmeticPi11 p) : Pi11 p := by
  obtain ⟨r,hr,e⟩ := h
  obtain ⟨t⟩ := hr.has_table
  have localTest : Local (fun x : ℕ × ℕ => fun g =>
      ¬ (¬Arithmetic.bit x.1 g ∧ t.check x.2 g)) :=
    ((Arithmetic.bit_local.neg.comp Primrec.fst).conj (t.finite.comp Primrec.snd)).neg
  have eq : p = (fun a => ∀ g, ∃ i, ¬ (¬Arithmetic.bit a g ∧ t.check i g)) := by
    funext a
    apply propext
    rw [e a]
    constructor
    · intro k g
      apply Classical.byContradiction
      intro ne
      have bad (i : ℕ) := Classical.byContradiction (fun h => ne ⟨i,h⟩)
      exact (bad 0).1 ((t.sound g (fun i => (bad i).2) a).mpr (k _))
    · intro k f
      obtain ⟨g,eg,good⟩ := t.complete f
      obtain ⟨i,hi⟩ := k g
      rw [← eg]
      exact (t.sound g good a).mp (Classical.byContradiction (fun h => hi ⟨h,good i⟩))
  rw [eq]
  exact localTest.pi11

theorem pi11_iff_arithmetic (p : ℕ → Prop) : Pi11 p ↔ ArithmeticPi11 p :=
  ⟨Pi11.arithmetic,ArithmeticPi11.pi11⟩

theorem complete_iff_arithmetic (q : ℕ → Prop) :
    Complete q ↔ ArithmeticPi11 q ∧
      ∀ p, ArithmeticPi11 p → ∃ f : ℕ → ℕ, Primrec f ∧ ∀ n, p n ↔ q (f n) := by
  simp only [Complete,pi11_iff_arithmetic]

end HOmega
