import HOmega.FixedMorris
import HOmega.FixedComplete

namespace HOmega
open Encoding

/-- The chosen theory separates the two Boolean normal forms. -/
theorem consistent : ¬ H K K' := by
  intro h
  cases rigid h K'_nf with
  | step e _ => exact K_nf _ e

namespace Fixed

/-- Explicitly specialize to the full tree. -/
theorem example_ne : ¬ H (value full 0 0) ref := by
  let p : Path full :=
    { s := fun _ => 0, m := fun _ => 0, live := fun _ => trivial, next := fun _ => rfl }
  exact separate p

theorem example_same_tree : Bohm.EqBT (value full 0 0) ref := bohm full 0

theorem example_same_results (c r : T) (hr : BNF r) :
    BetaRed (c.fill (value full 0 0)) r ↔ BetaRed (c.fill ref) r :=
  Family.beta_context (.input full 0 0) (.base 0) c hr

theorem strict : (∀ p q : T, H p q → Morris p q) ∧
    ∃ p q : T, p.Ground ∧ q.Ground ∧ Morris p q ∧ Bohm.EqBT p q ∧ ¬ H p q :=
  ⟨fun _ _ e => e.morris,_,_,value_ground ..,ref_ground,morris full 0,example_same_tree,example_ne⟩

theorem identical_observations {P : ℕ → Prop} (hp : Pi11 P) :
    ∃ f : ℕ → T, Primrec f ∧ Function.Injective f ∧
    (∀ n, (f n).Ground ∧ Bohm.EqBT (f n) ref ∧
      ∀ c r : T, BNF r → (BetaRed (c.fill (f n)) r ↔ BetaRed (c.fill ref) r)) ∧
      ∀ n, P n ↔ H (f n) ref := by
  obtain ⟨a,e⟩ := compile_pi11 hp
  refine ⟨fun n => value a (Nat.pair n 0) 0,?_,?_,fun n => ?_,
    fun n => (e n).trans (reduction a _).symm⟩
  · exact T.primrec_app.comp (T.primrec_app.comp (.const _) (num_pr.comp paired_index)) (.const _)
  · intro i j h
    exact paired_index_inj (num_inj (T.app.inj (T.app.inj h).1).2)
  · exact ⟨value_ground ..,bohm _ _,fun c _ hr =>
      Family.beta_context (.input _ _ _) (.base 0) c hr⟩

end Fixed
end HOmega
