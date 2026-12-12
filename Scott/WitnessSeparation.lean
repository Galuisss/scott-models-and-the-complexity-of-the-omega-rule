module

public import Scott.Terms
public import Scott.SyntaxSeparation

@[expose] public section

/-! Self-application of the unary codes lets the witness run forever at the head. -/

namespace Scott.Witness

theorem red_R_K : Red (R ⬝ₜ K) I := by
  refine (Red.beta _ _).trans ?_
  refine (Red.beta _ _).trans ?_
  refine ((Red.beta _ _).left _).trans ?_
  exact Red.beta _ _

theorem red_guard (n : Nat) : Red (guard ⬝ₜ NumCode.num n) I := by
  refine (Red.beta _ _).trans ?_
  simp only [T.inst, T.sub_app, closed_R.sub, T.sub_var, ext_zero]
  exact ((NumCode.red_eq n).right R).trans red_R_K

/-- The weak-head strategy leaves the successors suspended. -/
private def counter : Nat → T
  | 0 => NumCode.num 0
  | n+1 => NumCode.succ ⬝ₜ counter n

private theorem red_counter (n : Nat) : Red (counter n) (NumCode.num n) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (ih.right _).trans (NumCode.red_succ n)

private def run (n : Nat) : T := loop guard ⬝ₜ loop guard ⬝ₜ counter n

theorem noHeadLam_head : NoHeadLam head := by
  apply NoHeadLam.of_blocks (r := run)
  intro n
  have h : Red (guard ⬝ₜ counter n) I := ((red_counter n).right _).trans (red_guard n)
  refine ⟨_, .left .root, .step .root ?_⟩
  exact h.head_id (run (n+1))

theorem ne_betaEta : ¬ BEtaEqv U UI := noHeadLam_head.ne_betaEta

theorem ne_beta : ¬ BEqv U UI := noHeadLam_head.ne_beta

end Scott.Witness
