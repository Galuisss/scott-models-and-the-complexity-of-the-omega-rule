import HOmega.EncodingKernel
import HOmega.EncodingBlock

namespace HOmega.Encoding

open T

variable {d : Option T} {x : T} {a : Code} {i : Bool} {s m n : Nat}

def budget (m n : Nat) := spine (Y m) (List.replicate n omegaT)

theorem budget_closed (m n : Nat) : (budget m n).Closed := by
  apply (Y_ground m).closed.spine
  intro t ht
  rw [(List.mem_replicate.mp ht).2]
  exact omegaT_ground.closed

theorem budget_succ (m n : Nat) : budget m (n+1) = budget m n ⬝ omegaT := by
  rw [budget, List.replicate_succ', spine_append]
  rfl

private theorem choose (hn : n < m) (u : T) :
    Red d (spine (budget m n ⬝ u) (List.replicate (m-1-n) I ++ [pick m n])) u := by
  have h := select (d := d) hn u
  rw [List.append_assoc, List.cons_append, spine_append] at h
  exact h

/-- Each nonterminal projection consumes one selector and starts the next guarded call. -/
private theorem walk (hx : x.Closed) (hs : a.mem s)
    (hr : Red d (x ⬝ num s) ((B a i).fill x ⬝ num s))
    (k : Nat) (hk : n + k = m) :
    Red d (spine ((B a i).fill x ⬝ num s ⬝ num n ⬝ budget m n) (tail m k))
      (x ⬝ num (a.next s m) ⬝ num 0) := by
  induction k generalizing n with
  | zero =>
    have hy := budget_closed m n
    have e : n = m := hk
    subst n
    apply ((open_body i m hx hy hs).left K).trans
    exact pair_left ((hx.app (num_closed _)).app (num_closed _))
      (hy.app (((hx.app (num_closed _)).app (num_closed _)).app (hy.app omegaT_ground.closed)))
  | succ k ih =>
    have hy := budget_closed m n
    let u := x ⬝ num s ⬝ num (n+1) ⬝ (budget m n ⬝ omegaT)
    have hu : u.Closed :=
      ((hx.app (num_closed _)).app (num_closed _)).app (hy.app omegaT_ground.closed)
    have emit : Red d ((B a i).fill x ⬝ num s ⬝ num n ⬝ budget m n ⬝ K') (budget m n ⬝ u) :=
      ((open_body i n hx hy hs).left K').trans
        (pair_right ((hx.app (num_closed _)).app (num_closed _)) (hy.app hu))
    rw [tail, spine, show m-1-k = n by omega]
    apply (Red.spine emit _).trans
    rw [show List.replicate k I ++ pick m n :: tail m k =
      (List.replicate (m-1-n) I ++ [pick m n]) ++ tail m k by
        rw [show m-1-n = k by omega, List.append_assoc]; rfl, spine_append]
    apply (Red.spine (choose (show n < m by omega) u) _).trans
    unfold u
    rw [← budget_succ]
    apply (((hr.left _).left _).spine _).trans
    exact ih (n := n+1) (by omega)

theorem project_at (m : Nat) (hx : x.Closed) (hs : a.mem s)
    (hr : Red d (x ⬝ num s) ((B a i).fill x ⬝ num s)) :
    Red d (spine ((B a i).fill x ⬝ num s ⬝ num 0) (block m))
      (x ⬝ num (a.next s m) ⬝ num 0) :=
  walk hx hs hr (n := 0) m (Nat.zero_add m)

/-- The first root step has already been taken. The same proof handles the marked
    constant and the unmarked self-application. -/
theorem project (m : Nat) (hx : x.Closed) (hs : a.mem s) (hr : Red d x ((B a i).fill x)) :
    Red d (spine ((B a i).fill x ⬝ num s ⬝ num 0) (block m))
      (x ⬝ num (a.next s m) ⬝ num 0) :=
  project_at m hx hs (hr.left _)

theorem project_self (i : Bool) (m : Nat) (hs : a.mem s) :
    Red d (spine (W a i ⬝ W a i ⬝ num s ⬝ num 0) (block m))
      (W a i ⬝ W a i ⬝ num (a.next s m) ⬝ num 0) := by
  have r : Red d (W a i ⬝ W a i) ((B a i).fill (W a i ⬝ W a i)) := .single (root a i)
  exact (((r.left _).left _).spine _).trans
    (project m ((W_closed a i).app (W_closed a i)) hs r)

theorem project_atom (i : Bool) (m : Nat) (hs : a.mem s) :
    Red (some (B a i)) (spine (atom ⬝ num s ⬝ num 0) (block m))
      (atom ⬝ num (a.next s m) ⬝ num 0) := by
  have eq : (B a i).fill atom = B a i := by
    generalize B a i = t
    induction t <;> simp [*]
  have r : Red (some (B a i)) atom ((B a i).fill atom) := by
    rw [eq]
    exact .single (.delta rfl)
  exact (((r.left _).left _).spine _).trans (project m trivial hs r)

end HOmega.Encoding
