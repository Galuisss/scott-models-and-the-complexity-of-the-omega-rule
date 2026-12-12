module

public import Mathlib.Order.CompletePartialOrder

@[expose] public section

/-!
A family of continuous observations indexed by a state and a depth.
The diagonal map `h` propagates uniform bounds on the next layer.
The states and the arity of their branching may vary with the depth.
-/

namespace Joint

variable {D A Q : Type*} [Preorder D] [Preorder A]

/-- A cut at depth `i` leaves at most `i - j` unfoldings at depth `j`. -/
theorem truncated_le_iterate (a : D) (h : D → D) (u : Q → ℕ → D) (i : ℕ)
    (stop : ∀ q j, i ≤ j → u q j ≤ a)
    (step : ∀ q j x, (∀ r, u r (j + 1) ≤ x) → u q j ≤ h x)
    (q : Q) (j : ℕ) : u q j ≤ h^[i - j] a := by
  suffices ∀ k, i ≤ j + k → u q j ≤ h^[k] a from this (i - j) (by omega)
  intro k
  induction k generalizing q j with
  | zero => exact stop q j
  | succ k ih =>
    intro e
    rw [Function.iterate_succ_apply']
    exact step q j _ (fun r => ih r (j + 1) (by omega))

/-- A continuous family reaching the base bound on each truncated parameter
is bounded by every upper bound of the diagonal iterates at the limit. -/
theorem state_upper (a : D) (h : D → D) (u : Q → ℕ → A → D)
    {C : Set A} {g : A} (hne : C.Nonempty) (hd : DirectedOn (· ≤ ·) C) (hg : IsLUB C g)
    (cont : ∀ q j, ScottContinuous (u q j))
    (stop : ∀ f ∈ C, ∃ i, ∀ q j, i ≤ j → u q j f ≤ a)
    (step : ∀ f ∈ C, ∀ q j x, (∀ r, u r (j + 1) f ≤ x) → u q j f ≤ h x)
    (q : Q) (j : ℕ) {b : D} (hb : ∀ n : ℕ, h^[n] a ≤ b) : u q j g ≤ b := by
  apply (cont q j hne hd hg).2
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨i, hi⟩ := stop f hf
  exact (truncated_le_iterate a h (fun r k => u r k f) i hi (step f hf) q j).trans (hb _)

/-- Forward unfolding at the limit gives the converse inequalities. Hence
all states realize the same supremum, irrespective of their successors. -/
theorem state_lub (a : D) (h : D → D) (u : Q → ℕ → A → D)
    {C : Set A} {g : A} (hne : C.Nonempty) (hd : DirectedOn (· ≤ ·) C) (hg : IsLUB C g)
    (cont : ∀ q j, ScottContinuous (u q j))
    (stop : ∀ f ∈ C, ∃ i, ∀ q j, i ≤ j → u q j f ≤ a)
    (step : ∀ f ∈ C, ∀ q j x, (∀ r, u r (j + 1) f ≤ x) → u q j f ≤ h x)
    (base : ∀ q j, a ≤ u q j g)
    (expand : ∀ q j x, (∀ r, x ≤ u r (j + 1) g) → h x ≤ u q j g)
    (q : Q) (j : ℕ) : IsLUB (Set.range (fun n : ℕ => h^[n] a)) (u q j g) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    change h^[n] a ≤ u q j g
    induction n generalizing q j with
    | zero => exact base q j
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact expand q j _ (fun r => ih r (j + 1))
  · intro b hb
    exact state_upper a h u hne hd hg cont stop step q j (fun n => hb (Set.mem_range_self n))

end Joint
