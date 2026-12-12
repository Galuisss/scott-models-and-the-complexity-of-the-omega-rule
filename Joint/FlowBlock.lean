import Joint.FlowSelector
import HOmega.Bohm
import HOmega.Theory

/-!
A block with digit `m` takes the right successor `m` times, then the left one.
The head may be a marked constant. Only the reductions of the successive states
are used, so the clock can change on every right step.
-/

namespace Joint

open HOmega HOmega.Encoding HOmega.T

variable {l r x : T}

theorem branch_query (hl : l.Closed) (hr : r.Closed) (hx : x.Closed) :
    BetaRed (branch l r ⬝ x) (pair l (Bohm.fork x r)) := by
  have e := Bohm.branch_app x hl hr
  rw [hx.ren] at e
  exact e

private theorem pair_beta (hl : l.Closed) (hr : r.Closed) (x : T) :
    BetaRed (pair l r ⬝ x) (x ⬝ l ⬝ r) := by
  apply BetaRed.beta.trans
  simp only [inst, sub_app, sub_var, ext_zero, hl.sub, hr.sub]
  exact .refl

theorem branch_sol (hl : l.Closed) (hr : r.Closed) : Sol (branch l r) := by
  have h := K_ground.closed.app I_ground.closed
  refine ⟨[K ⬝ I, K'], I, ?_, ⟨I_ground,I_nf⟩, ?_⟩
  · simp only [List.forall_mem_cons]
    exact ⟨K_ground.app I_ground,K'_ground,by simp⟩
  · apply ((branch_query hl hr h).red.left K').trans
    apply (pair_right hl (h.app (hr.app (h.app omegaT_ground.closed)))).trans
    exact K_red _ _

/-- Between two pure β segments, a restart may use the extra marker rule.
    In the unmarked calculation the two states can coincide. -/
theorem project_block {R : T → T → Prop} (m : Nat) {p l r : Nat → T}
    (hl : ∀ n, (l n).Closed) (hr : ∀ n, (r n).Closed)
    (split : ∀ n, BetaRed (p n) (branch (l n) (r (n+1))))
    (embed : ∀ {x y}, BetaRed x y → Steps R x y)
    (restart : ∀ n xs, Steps R (spine (r n) xs) (spine (p n) xs)) :
    Steps R (spine (p 0) (block m)) (l m) := by
  have open_at (n : Nat) (z : T) :
      BetaRed (p n ⬝ budget m n ⬝ z)
        (z ⬝ l n ⬝ Bohm.fork (budget m n) (r (n+1))) := by
    have hy := budget_closed m n
    apply (((split n).left _).left _).trans
    apply ((branch_query (hl n) (hr _) hy).left z).trans
    exact pair_beta (hl _) (hy.app ((hr _).app (hy.app omegaT_ground.closed))) z
  suffices go : ∀ k n, n + k = m →
      Steps R (spine (p n ⬝ budget m n) (tail m k)) (l m) from
    go m 0 (Nat.zero_add m)
  intro k
  induction k with
  | zero =>
    intro n eq
    have : n = m := eq
    subst n
    exact embed ((open_at m K).trans (K_beta _ _))
  | succ k ih =>
    intro n eq
    let u := r (n+1) ⬝ (budget m n ⬝ omegaT)
    have emit : BetaRed (p n ⬝ budget m n ⬝ K') (budget m n ⬝ u) :=
      (open_at n K').trans (K'_beta _ _)
    rw [tail, spine, show m-1-k = n by omega]
    apply (embed (emit.spine _)).trans
    rw [show List.replicate k I ++ pick m n :: tail m k =
      (List.replicate (m-1-n) I ++ [pick m n]) ++ tail m k by
        rw [show m-1-n = k by omega, List.append_assoc]; rfl, spine_append]
    apply (embed ((Selector.select_slot (show n < m by omega) u).spine _)).trans
    unfold u
    rw [← budget_succ]
    exact (restart (n+1) (budget m (n+1) :: tail m k)).trans (ih (n+1) (by omega))

end Joint
