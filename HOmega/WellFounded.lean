import HOmega.WFExhaust
import HOmega.EncodingKernel

namespace HOmega

open Encoding

/-- Bar induction for the tree presented by a membership test and an extension operation. -/
inductive Bar (a : Code) : Nat → Prop
  | intro {s} : (a.mem s → ∀ n, Bar a (a.next s n)) → Bar a s

variable {a : Code} {s : Nat} {x x' y y' : T}

theorem H.pair (h : H x x') (k : H y y') :
    H (pair x y) (pair x' y') := by
  have e := h.ctx (c := Encoding.pair .atom y) ⟨⟨Nat.zero_lt_succ _, trivial⟩,k.ground.1.closed.scoped 1⟩
  have f := k.ctx (c := Encoding.pair x' .atom) ⟨⟨Nat.zero_lt_succ _,h.ground.2.closed.scoped 1⟩,trivial⟩
  simp only [Encoding.pair,T.fill_lam,T.fill_app,T.fill_var,T.fill_atom,
    k.ground.1.pure.fill,h.ground.2.pure.fill] at e f
  exact e.trans f

private def branch (a : Code) (i : Bool) (s n : Nat) :=
  W a i ⬝ W a i ⬝ num s ⬝ num n

private theorem branch_ground (a : Code) (i : Bool) (s n : Nat) :
    (branch a i s n).Ground :=
  (((W_ground a i).app (W_ground a i)).app (num_ground s)).app (num_ground n)

private theorem dead_head (hx : x.Ground) (e : ¬Sol x) (hy : y.Ground) (hy' : y'.Ground) :
    H (x ⬝ y) (x ⬝ y') :=
  H.uns (hx.app hy) (hx.app hy')
    (fun h => e (Sol.head (l := [y]) h (by simpa)))
    (fun h => e (Sol.head (l := [y']) h (by simpa)))

/-- Induction on the remaining number of Ω inputs before the selector becomes unsolvable. -/
private theorem scan (hs : a.mem s)
    (children : ∀ n, H (branch a false (a.next s n) 0) (branch a true (a.next s n) 0))
    (n m : Nat) (hx : x.Ground) (stop : ¬ Sol (spine x (List.replicate m omegaT))) :
    H (branch a false s n ⬝ x) (branch a true s n ⬝ x) := by
  induction m generalizing n x with
  | zero =>
    have g (i : Bool) := (branch_ground a i s (n+1)).app (hx.app omegaT_ground)
    exact (H.red ((branch_ground a false s n).app hx) (inside false n hx.closed hs)).trans
      (((children n).pair (dead_head hx stop (g false) (g true))).trans
        (H.red ((branch_ground a true s n).app hx) (inside true n hx.closed hs)).symm)
  | succ m ih =>
    have next := ih (n+1) (hx.app omegaT_ground) stop
    exact (H.red ((branch_ground a false s n).app hx) (inside false n hx.closed hs)).trans
      (((children n).pair (next.right hx)).trans
        (H.red ((branch_ground a true s n).app hx) (inside true n hx.closed hs)).symm)

theorem Bar.eq (h : Bar a s) :
    H (W a false ⬝ W a false ⬝ num s ⬝ num 0)
      (W a true ⬝ W a true ⬝ num s ⬝ num 0) := by
  induction h with
  | @intro s _ ih =>
    by_cases hs : a.mem s
    · apply H.omega (branch_ground a false s 0) (branch_ground a true s 0)
      intro x hx
      obtain ⟨m,e⟩ := exhaust x hx
      exact scan hs (ih hs) 0 m hx e
    · exact (H.red (branch_ground a false s 0) (outside false 0 hs)).trans
        (H.red (branch_ground a true s 0) (outside true 0 hs)).symm

end HOmega
