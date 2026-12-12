module

public import Scott.TermCore
public import Scott.Max
public import Scott.Tail
public import Scott.WitnessSeparation

@[expose] public section

/-! A single closed term below every closed term in every reflexive pointed dcpo. -/

namespace Scott.Witness

universe u
variable {D : Type u} [CompletePartialOrder D] (M : Model D)

private def numV (i : ℕ) := M.den (NumCode.num i)

private theorem guard_eq (y : D) :
    M.app (M.den guard) y = M.app (M.den R) (M.app y y) := by
  unfold guard
  rw [Model.den, Model.app_lam]
  simp only [Model.eval_app, M.eval_closed closed_R,
    Model.eval_var, push_zero]

private theorem guard_eta : M.G (M.F (M.den guard)) = M.den guard := by
  rw [guard, Model.den, Model.eval_lam, Model.FG]

private def runner (z : D) : D :=
  M.eval (loop (.var 2)) (push z (fun _ => ⊥))

private theorem runner_cont : ScottContinuous (runner M) :=
  (sc_env_arg _).comp (M.sc_eval _)

private theorem runner_eq :
    runner M (M.den guard) = M.den (loop guard) := by
  unfold runner Model.den loop
  apply M.lam_eq
  intro x
  apply M.lam_eq
  intro y
  simp only [Model.eval_app, Model.eval_var, push_zero, push_succ,
    M.eval_closed closed_guard, M.eval_closed NumCode.succ_closed]

private theorem runner_apply (z x y : D) :
    M.app (M.app (runner M z) x) y =
      M.app (M.app z y) (M.app (M.app x x) (M.app (M.den NumCode.succ) y)) := by
  unfold runner loop
  simp only [Model.app_lam, Model.eval_app, Model.eval_var, push_zero, push_succ,
    M.eval_closed NumCode.succ_closed]

private def call (z : D) (i : ℕ) : D :=
  M.app (M.app (runner M z) (runner M z)) (numV M i)

private theorem call_cont : ScottContinuous (fun z => call M z 0) :=
  M.app_cont (M.app_cont (runner_cont M) (runner_cont M)) (ScottContinuous.const _)

private theorem call_step (z : D) (i : ℕ) :
    call M z i = M.app (M.app z (numV M i)) (call M z (i+1)) := by
  have h : M.app (M.den NumCode.succ) (numV M i) = numV M (i+1) :=
    M.den_red (NumCode.red_succ i)
  unfold call
  rw [runner_apply, h]

private theorem head_eq : M.den head = call M (M.den guard) 0 := by
  rw [call, runner_eq]
  rfl

/-- The head recursion denotes the greatest common idempotent lower bound. -/
theorem head_greatest : Small M (M.den head) ∧ ∀ a, Small M a → a ≤ M.den head := by
  obtain ⟨a, ha, hall⟩ := (core M).hasGreatest
  change Small M a at ha
  have hg (y : D) (hk : M.app y y ≤ M.den K) (hl : M.app y y ≤ M.den L) :
      M.app a (M.app (M.den guard) y) = M.app (M.den guard) y := by
    have hs : Small M (M.app (M.den guard) y) := by
      rw [guard_eq]
      exact R_small M _ hk hl
    exact le_antisymm (ha.below _).1 (hs.idem.ge.trans (M.app_mono (hall _ hs) le_rfl))
  have hu : M.den head ≤ a := by
    rw [head_eq]
    exact tail_bound M (numV M) (M.den K) (M.den L) (M.den I) (M.den guard) a
      (fun i => M.den_red (NumCode.red_eq i)) (fun _ _ h => M.den_red (NumCode.red_gt h))
      (guard_eta M) (fun i => M.den_red (red_guard i)) hg ha.below (apply_I M)
      (call M) (call_cont M) (call_step M)
  exact ⟨(le_antisymm hu (ha.closed_le closed_head)).symm ▸ ha,
    fun _ hb => hb.closed_le closed_head⟩

theorem den_head_small : Small M (M.den head) := (head_greatest M).1

theorem den_U : M.den U = M.den head := by
  have h := den_head_small M
  exact le_antisymm (h.below _).2 (h.idem.ge.trans (M.app_mono le_rfl h.fst))

theorem minimum {t : T} (ht : t.Closed) : M.den U ≤ M.den t :=
  (den_U M).le.trans ((den_head_small M).closed_le ht)

theorem absorbs {t : T} (ht : t.Closed) : M.den (U ⬝ₜ t) = M.den U := by
  have hs : Small M (M.den U) := (den_U M).symm ▸ den_head_small M
  exact le_antisymm (hs.below _).2 (minimum M (closed_U.app ht))

theorem eq_UI : M.den U = M.den UI := (absorbs M closed_I).symm

end Scott.Witness
