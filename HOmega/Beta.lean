import HOmega.Common

namespace HOmega

/-- Compatible β-reduction without extensionality. -/
inductive Beta : T → T → Prop
  | root {b a} : Beta (.lam b ⬝ a) (b.inst a)
  | lam {b c} : Beta b c → Beta (.lam b) (.lam c)
  | left {b c a} : Beta b c → Beta (b ⬝ a) (c ⬝ a)
  | right {b c a} : Beta b c → Beta (a ⬝ b) (a ⬝ c)

abbrev BetaRed := Steps Beta

variable {p q x y b u : T}

theorem Beta.one (h : Beta p q) : One none p q := by
  induction h with
  | root => exact .beta
  | lam _ ih => exact .lam ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem BetaRed.red (h : BetaRed p q) : Red none p q :=
  h.bind fun e => .single e.one

theorem BetaRed.spine (h : BetaRed p q) (l : List T) :
    BetaRed (spine p l) (spine q l) := by
  induction l generalizing p q with
  | nil => exact h
  | cons u l ih => exact ih (h.map (· ⬝ u) Beta.left)

theorem BetaRed.left (h : BetaRed p q) (u : T) : BetaRed (p ⬝ u) (q ⬝ u) :=
  h.map (· ⬝ u) Beta.left

theorem BetaRed.right (h : BetaRed p q) (u : T) : BetaRed (u ⬝ p) (u ⬝ q) :=
  h.map (u ⬝ ·) Beta.right

theorem BetaRed.lam (h : BetaRed p q) : BetaRed (.lam p) (.lam q) :=
  h.map T.lam Beta.lam

theorem BetaRed.app (h : BetaRed p q) (k : BetaRed x y) : BetaRed (p ⬝ x) (q ⬝ y) :=
  (h.left x).trans (k.right q)

theorem BetaRed.beta : BetaRed (.lam b ⬝ u) (b.inst u) := .single .root

end HOmega
