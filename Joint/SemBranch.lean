import Joint.Bridge
import HOmega.EncodingKernel

/-! Scott interpretation of the binary branch in the clocked tree recursion. -/

namespace Joint

open HOmega HOmega.Encoding HOmega.T
open Scott (push)

universe u
variable {D : Type u} [CompletePartialOrder D] (M : Scott.Model D)

/-- The two open slots occur under the binders for `y` and `z` in
`λy z. z l (y (t (y Ω)))`. -/
def branchOp (l t : D) : D :=
  M.eval (toScott (branch (var 2) (var 3))) (push l (fun _ => t))

theorem sc_branchOp : ScottContinuous (fun p : D × D => branchOp M p.1 p.2) := by
  refine Scott.sc_env (f := fun p : D × D => push p.1 (fun _ => p.2)) ?_ |>.comp (M.sc_eval _)
  intro i
  cases i
  · exact ScottContinuous.fst
  · exact ScottContinuous.snd

theorem branchOp_mono {l t l' t' : D} (hl : l ≤ l') (ht : t ≤ t') :
    branchOp M l t ≤ branchOp M l' t' :=
  (sc_branchOp M).monotone (show (l, t) ≤ (l', t') from ⟨hl, ht⟩)

theorem branchOp_minimum {l t : D} (hl : M.den Scott.Witness.head ≤ l)
    (ht : M.den Scott.Witness.head ≤ t) : M.den Scott.Witness.head ≤ branchOp M l t := by
  apply (Scott.Witness.den_head_small M).eval_le
  intro i
  cases i
  · exact hl
  · exact ht

theorem val_branch (z : D) {l t : T} (hl : l.Closed) (ht : t.Closed) :
    val M z (branch l t) = branchOp M (val M z l) (val M z t) := by
  apply M.lam_eq
  intro y
  apply M.lam_eq
  intro w
  let ρ := push w (push y (fun _ => z))
  let σ := push w (push y (push (val M z l) (fun _ => val M z t)))
  change M.app (M.app w (M.eval (trAt 2 l) ρ))
      (M.app y (M.app (M.eval (trAt 2 t) ρ) (M.app y (M.eval (toScott omegaT) ρ)))) =
    M.app (M.app w (val M z l))
      (M.app y (M.app (val M z t) (M.app y (M.eval (toScott omegaT) σ))))
  rw [val_lift M z hl 2 ρ rfl, val_lift M z ht 2 ρ rfl,
    M.eval_closed (toScott_closed omegaT_ground) ρ,
    M.eval_closed (toScott_closed omegaT_ground) σ]

end Joint
