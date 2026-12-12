import Joint.Bridge
import Joint.Clock

/-!
# Scott approximants of the normal guard

At a point in every numeral tail closure, self-application lies below both projections.
Here the inlined guard produces a small point, so projecting onto the core
preserves its value. This is the compatibility condition for the tail cuts.
-/

namespace Joint

open HOmega HOmega.T Clock
open Scott (Model push)
open Scott.Witness

universe u
variable {D : Type u} [CompletePartialOrder D] (M : Model D)

private theorem lam_le {b c : Scott.T} {ρ σ : ℕ → D}
    (h : ∀ x, M.eval b (push x ρ) ≤ M.eval c (push x σ)) :
    M.eval (.lam b) ρ ≤ M.eval (.lam c) σ := by
  rw [M.eval_lam, M.eval_lam]
  exact M.contG.monotone h

/-- The guarded expansion of η lies below η when the comparison lies below K. -/
private theorem guardedEta_le (y t : D) (ρ : ℕ → D) (hk : M.app y y ≤ M.den K) :
    M.eval (trAt 2 (guardedEta (var 1 ⬝ var 1))) (push t (push y ρ)) ≤ M.den eta := by
  apply lam_le
  intro u
  apply lam_le
  intro v
  exact (M.app_mono (M.app_mono hk le_rfl) le_rfl).trans (apply_K M (M.app u v) (M.app u v)).le

/-- The four tests in the probe bound its guarded self-application. -/
theorem gamma_small (z y : D) (hk : M.app y y ≤ M.den K) (hl : M.app y y ≤ M.den L) :
    Small M (M.app (val M z gamma) y) := by
  let x := M.app y y
  let ρ := push y (fun _ => z)
  let d := M.eval (trAt 1 (probe (var 0 ⬝ var 0))) ρ
  let t := M.eval (trAt 2 (guardedEta (var 1 ⬝ var 1))) (push d ρ)
  let p := M.app (M.app (M.app x d) d) d
  have hp : M.app (val M z gamma) y = p := by
    exact M.app_lam _ _ _
  have hd : M.app d d = M.app (M.app x (M.den I))
      (M.app (M.app x (M.den K))
        (M.app (M.app x t) (M.app (M.app x (M.den Scott.Witness.dup)) (M.app p p)))) := by
    rw [← M.eval_closed closed_I (push d ρ), ← M.eval_closed closed_K (push d ρ),
      ← M.eval_closed closed_dup (push d ρ)]
    exact M.app_lam _ _ _
  have left (u v : D) : M.app (M.app x u) v ≤ u :=
    (M.app_mono (M.app_mono hk le_rfl) le_rfl).trans (apply_K M u v).le
  have right (u v : D) : M.app (M.app x u) v ≤ v :=
    (M.app_mono (M.app_mono hl le_rfl) le_rfl).trans (apply_L M u v).le
  have hpdd : p ≤ M.app d d := M.app_mono (left d d) le_rfl
  -- Each right projection exposes the next test and finally the bound by p p.
  have h₀ := hpdd.trans hd.le
  have h₁ := h₀.trans (right _ _)
  have h₂ := h₁.trans (right _ _)
  have h₃ := h₂.trans (right _ _)
  have hi := h₀.trans (left _ _)
  have ht : t ≤ M.den eta := guardedEta_le M y d (fun _ => z) hk
  rw [hp]
  exact ⟨le_antisymm ((M.app_mono hi le_rfl).trans (apply_I M p).le)
    (h₃.trans (right _ _)), hi, h₁.trans (left _ _), (h₂.trans (left _ _)).trans ht,
    h₃.trans (left _ _)⟩

theorem gamma_tick (z : D) (j : ℕ) :
    M.app (val M z gamma) (val M z (tick j)) = M.den I :=
  (sound M z (gamma_beta j)).trans (M.eval_closed closed_I _)

/-- At each clock the approximant chooses between the identity and the least
closed value. From depth `i` onwards the `i`-th approximant always cuts. -/
theorem gamma_approximants (z : D) :
    ∃ c : ℕ → D, Monotone c ∧ IsLUB (Set.range c) (val M z gamma) ∧
      (∀ i j, M.app (c i) (val M z (tick j)) = M.den I ∨
              M.app (c i) (val M z (tick j)) = M.den head) ∧
      (∀ i j, i ≤ j → M.app (c i) (val M z (tick j)) = M.den head) := by
  obtain ⟨ha, hmax⟩ := head_greatest M
  refine Scott.tail_approximants M (fun j => val M z (tick j)) (M.den K) (M.den L)
    (M.den I) (val M z gamma) (M.den head) ?_ ?_ ?_ (gamma_tick M z) ?_ ha.below ?_
  · intro i
    exact (sound M z (tick_eq i)).trans (M.eval_closed closed_K _)
  · intro i j hj
    exact (sound M z (tick_gt hj)).trans (M.eval_closed closed_L _)
  · exact congrArg M.G (M.FG _)
  · intro y hk hl
    have hs := gamma_small M z y hk hl
    exact le_antisymm (ha.below _).1 (hs.idem.ge.trans (M.app_mono (hmax _ hs) le_rfl))
  · exact le_antisymm (ha.below _).2 (ha.idem.ge.trans (M.app_mono le_rfl ha.ident))

/-- Upper bounds used when unfolding recursions with a clock parameter. -/
theorem gamma_cuts (z : D) :
    ∃ c : ℕ → D, Monotone c ∧ IsLUB (Set.range c) (val M z gamma) ∧
      (∀ i j, M.app (c i) (val M z (tick j)) ≤ M.den I) ∧
      (∀ i j, i ≤ j → M.app (c i) (val M z (tick j)) ≤ M.den head) := by
  obtain ⟨c, hm, hl, hc, he⟩ := gamma_approximants M z
  refine ⟨c, hm, hl, ?_, fun i j h => (he i j h).le⟩
  intro i j
  rcases hc i j with h | h
  · exact h.le
  · exact h.le.trans (den_head_small M).ident

end Joint
