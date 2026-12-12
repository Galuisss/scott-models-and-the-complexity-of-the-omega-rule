module

public import Scott.Full

@[expose] public section

/-!
A negative answer to equational completeness for Scott-continuous reflexive objects.

`Scott.incomplete` gives the same two closed terms in every universe. The stronger
`Scott.Witness.minimum` makes the first term least among all closed denotations.
-/

namespace Scott

open Witness
universe u

/-- Extensional objects have inverse abstraction and application maps. -/
def Model.Extensional {D : Type u} [PartialOrder D] (M : Model D) : Prop :=
  ∀ x, M.G (M.F x) = x

variable {D : Type u} [CompletePartialOrder D] (M : Model D)

/-- Soundness of beta conversion. -/
theorem Model.sound_beta {s t : T} (h : BEqv s t) (ρ : ℕ → D) :
    M.eval s ρ = M.eval t ρ := by
  obtain ⟨w, hs, ht⟩ := h
  exact (M.eval_red hs ρ).trans (M.eval_red ht ρ).symm

/-- Soundness of beta-eta conversion for the extensional objects. -/
theorem Model.sound_betaEta (he : M.Extensional) {s t : T} (h : BEtaEqv s t) (ρ : ℕ → D) :
    M.eval s ρ = M.eval t ρ := by
  induction h generalizing ρ with
  | refl => rfl
  | symm _ ih => exact (ih ρ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ ρ).trans (ih₂ ρ)
  | lam _ ih => exact M.lam_eq (fun _ => ih _)
  | app _ _ ih₁ ih₂ => rw [Model.eval_app, Model.eval_app, ih₁, ih₂]
  | beta => rw [Model.eval_app, Model.app_lam, Model.eval_inst]
  | @eta t =>
    rw [Model.eval_lam]
    refine Eq.trans (congrArg M.G ?_) (he (M.eval t ρ))
    apply Subtype.ext
    funext x
    simp only [Model.eval_app, Model.eval_var, push_zero, Model.eval_ren]
    rfl

/-- The witness works for all models, whether extensional or not. -/
theorem incomplete :
    ∃ s t : T, s.Closed ∧ t.Closed ∧ ¬ BEqv s t ∧ ¬ BEtaEqv s t ∧
      ∀ (X : Type u) [CompletePartialOrder X] (N : Model X) (ρ : ℕ → X),
        N.eval s ρ = N.eval t ρ := by
  refine ⟨U, UI, closed_U, closed_UI, ne_beta, ne_betaEta, ?_⟩
  intro X _ N ρ
  rw [N.eval_closed closed_U, N.eval_closed closed_UI, eq_UI N]

theorem Model.not_exact_beta :
    ¬ ∀ s t : T, s.Closed → t.Closed → (M.den s = M.den t ↔ BEqv s t) :=
  fun h => ne_beta ((h _ _ closed_U closed_UI).mp (eq_UI M))

theorem Model.not_exact_betaEta :
    ¬ ∀ s t : T, s.Closed → t.Closed → (M.den s = M.den t ↔ BEtaEqv s t) :=
  fun h => ne_betaEta ((h _ _ closed_U closed_UI).mp (eq_UI M))

end Scott
