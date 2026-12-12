import HOmega.EncodingTerms

namespace HOmega.Encoding

open T

variable {d : Option T} {x y : T} {a : Code} {i : Bool} {s n : Nat}

/-- The two slots are written under the selector's binder. -/
def pair (p q : T) := lam (var 0 ⬝ p ⬝ q)

def child (a : Code) (x s n : T) :=
  x ⬝ (guard s ⬝ a.append.delay s ⬝ s ⬝ n) ⬝ num 0

def diverge (s : T) := guard s ⬝ delta ⬝ delta

def more (x s next y : T) := y ⬝ (x ⬝ s ⬝ next ⬝ (y ⬝ diverge s))

def query (a : Code) (i : Bool) (s p : T) :=
  guard s ⬝ K' ⬝ num i.toNat ⬝ (guard s ⬝ a.test.delay s ⬝ s ⬝ p ⬝ diverge s)

/-- Under λs n y z, x is either the self-application u u or the distinguished atom. -/
def body (a : Code) (i : Bool) (x : T) :=
  lam (lam (lam
    (query a i (var 2)
      (pair (child a x (var 3) (var 2))
        (more x (var 3) (lam (lam (var 0 ⬝ var 4))) (var 1))))))

def W (a : Code) (i : Bool) := lam (body a i (var 4 ⬝ var 4))

def B (a : Code) (i : Bool) := body a i atom

private theorem delayed_scoped (r : SKI) (i n : Nat) (h : i < n) :
    (r.delay (var i)).Scoped n := r.delay_scoped h

theorem W_closed (a : Code) (i : Bool) : (W a i).Closed := by
  simp [W, body, query, pair, child, more, diverge, guard, I, K', delta, Closed, Scoped,
    (num_closed _).scoped, delayed_scoped]

theorem B_closed (a : Code) (i : Bool) : (B a i).Closed := by
  simp [B, body, query, pair, child, more, diverge, guard, I, K', delta, Closed, Scoped,
    (num_closed _).scoped, delayed_scoped]

theorem W_pure (a : Code) (i : Bool) : (W a i).Pure := by
  simp [W, body, query, pair, child, more, diverge, guard, I, K', delta, T.Pure, num_pure,
    (fun (r : SKI) (j : Nat) => r.delay_pure (x := var j) trivial)]

theorem W_ground (a : Code) (i : Bool) : (W a i).Ground :=
  ⟨W_closed a i, W_pure a i⟩

theorem W_safe (a : Code) (i : Bool) : Safe (W a i) := by
  simp [W, body, query, pair, child, more, diverge, guard, I, K', delta, Safe,
    neutral, etaFree, SKI.delay_safe, num_safe]

theorem W_nf (a : Code) (i : Bool) : NF (W a i) := (W_safe a i).nf

theorem W_ne (a : Code) : W a false ≠ W a true := by
  simp [W, body, query, num, K]

private theorem SKI.delay_fill (r : SKI) (s x : T) :
    (r.delay s).fill x = r.delay (s.fill x) := by
  induction r <;> simp [delay, guard, combS, I, K, K', *]

private theorem fill_body (x : T) : (B a i).fill x = body a i x := by
  simp [B, body, query, pair, child, more, diverge, guard, I, K', delta, SKI.delay_fill,
    (num_pure _).fill]

private theorem apply_eq (a : Code) (i : Bool) (hx : x.Closed) :
    (B a i).fill (x ⬝ x) = (body a i (var 4 ⬝ var 4)).inst x := by
  rw [fill_body]
  simp [body, query, pair, child, more, diverge, guard, I, K', delta, inst,
    (num_closed _).sub, hx.ren]

theorem W_apply (a : Code) (i : Bool) (hx : x.Closed) :
    Beta (W a i ⬝ x) ((B a i).fill (x ⬝ x)) := by
  rw [apply_eq _ _ hx]
  exact .root

theorem root_beta (a : Code) (i : Bool) :
    Beta (W a i ⬝ W a i) ((B a i).fill (W a i ⬝ W a i)) :=
  W_apply a i (W_closed a i)

theorem root (a : Code) (i : Bool) :
    One d (W a i ⬝ W a i) ((B a i).fill (W a i ⬝ W a i)) := by
  rw [apply_eq _ _ (W_closed a i)]
  exact .beta

def digit (a : Code) (i : Bool) (x : T) (s n : Nat) :=
  lam (query a i (num s)
    (pair (child a x (num s) (num n)) (more x (num s) (num (n+1)) (var 1))))

theorem enter_beta (a : Code) (i : Bool) (s n : Nat) (hx : x.Closed) :
    BetaRed ((B a i).fill x ⬝ num s ⬝ num n) (digit a i x s n) := by
  rw [fill_body]
  apply (BetaRed.left BetaRed.beta _).trans
  apply BetaRed.beta.trans
  unfold digit
  rw [show num (n+1) = lam (lam (var 0 ⬝ num n)) from rfl]
  simp only [query, pair, child, more, diverge, guard, I, K', delta, inst, sub_lam, sub_app,
    sub_var, up_succ, up_zero, ext_zero, SKI.delay_sub, hx.sub,
    (num_closed _).sub, (num_closed _).ren, ren_var]
  exact .refl

private theorem call (r : SKI) (s : Nat) :
    BetaRed (guard (num s) ⬝ r.delay (num s) ⬝ num s) (r.term ⬝ num s) :=
  BetaRed.left (((guard_beta s).app (r.unlock_beta s)).trans (I_beta _)) _

private theorem drop_tag (a : Code) (i : Bool) (s : Nat) (p : T) :
    BetaRed (query a i (num s) p) (a.test.term ⬝ num s ⬝ p ⬝ diverge (num s)) := by
  apply ((BetaRed.left (((guard_beta s).left K').trans (I_beta _)) _).left _).trans
  apply (K'_beta _ _).trans
  exact ((call a.test s).left _).left _

private theorem query_yes (i : Bool) (hs : a.mem s) (p : T) :
    BetaRed (query a i (num s) p) p := by
  apply (drop_tag a i s p).trans
  apply (((a.yesβ s hs).left _).left _).trans
  exact K_beta _ _

private theorem diverge_red (s : Nat) : BetaRed (diverge (num s)) omegaT :=
  BetaRed.left (((guard_beta s).left delta).trans (I_beta _)) _

private theorem query_no (i : Bool) (hs : ¬a.mem s) (p : T) :
    BetaRed (query a i (num s) p) omegaT := by
  apply (drop_tag a i s p).trans
  apply (((a.noβ s hs).left _).left _).trans
  exact (K'_beta _ _).trans (diverge_red _)

theorem outside_beta (i : Bool) (n : Nat) (hs : ¬a.mem s) :
    BetaRed (W a i ⬝ W a i ⬝ num s ⬝ num n) (lam omegaT) := by
  have hw := W_closed a i
  apply ((BetaRed.left (.single (root_beta a i)) _).left _).trans
  apply (enter_beta a i s n (hw.app hw)).trans
  exact (query_no i hs _).lam

private theorem child_red (a : Code) (x : T) (s n : Nat) :
    BetaRed (child a x (num s) (num n)) (x ⬝ num (a.next s n) ⬝ num 0) :=
  (BetaRed.right (((call a.append s).left _).trans (a.pushβ s n)) _).left _

theorem enter (a : Code) (i : Bool) (s n : Nat) (hx : x.Closed) :
    Red d ((B a i).fill x ⬝ num s ⬝ num n) (digit a i x s n) :=
  upgrade (enter_beta a i s n hx)

theorem outside (i : Bool) (n : Nat) (hs : ¬a.mem s) :
    Red none (W a i ⬝ W a i ⬝ num s ⬝ num n) (lam omegaT) :=
  (outside_beta i n hs).red

/-- The λy z. z l (y (t (y Ω))) branch, with both slots under the two binders. -/
def branch (l t : T) : T :=
  lam (pair l (var 1 ⬝ (t ⬝ (var 1 ⬝ omegaT))))

theorem digit_branch (i : Bool) (n : Nat) (x : T) (hs : a.mem s) :
    BetaRed (digit a i x s n)
      (branch (x ⬝ num (a.next s n) ⬝ num 0) (x ⬝ num s ⬝ num (n+1))) := by
  apply (query_yes i hs _).lam.trans
  have l := (child_red a x s n).right (var 0)
  have r := (((diverge_red s).right (var 1)).right (x ⬝ num s ⬝ num (n+1))).right (var 1)
  exact (l.app r).lam.lam

theorem full_branch (i : Bool) (n : Nat) (hx : x.Closed) (hs : a.mem s) :
    BetaRed ((B a i).fill x ⬝ num s ⬝ num n)
      (branch (x ⬝ num (a.next s n) ⬝ num 0) (x ⬝ num s ⬝ num (n+1))) :=
  (enter_beta a i s n hx).trans (digit_branch i n x hs)

theorem pair_red {x' y' : T} (p : Red d x x') (q : Red d y y') :
    Red d (pair x y) (pair x' y') := ((p.right _).app q).lam

theorem open_digit (i : Bool) (n : Nat) (hx : x.Closed) (hy : y.Closed) (hs : a.mem s) :
    Red d (digit a i x s n ⬝ y)
      (pair (x ⬝ num (a.next s n) ⬝ num 0)
        (y ⬝ (x ⬝ num s ⬝ num (n+1) ⬝ (y ⬝ omegaT)))) := by
  apply (upgrade ((digit_branch i n x hs).left y)).trans
  apply Red.beta.trans
  simp [pair, omegaT, delta, inst, (num_closed _).sub, hx.sub, hy.ren]
  exact .refl

theorem open_body (i : Bool) (n : Nat) (hx : x.Closed) (hy : y.Closed) (hs : a.mem s) :
    Red d ((B a i).fill x ⬝ num s ⬝ num n ⬝ y)
      (pair (x ⬝ num (a.next s n) ⬝ num 0)
        (y ⬝ (x ⬝ num s ⬝ num (n+1) ⬝ (y ⬝ omegaT)))) :=
  ((enter a i s n hx).left y).trans (open_digit i n hx hy hs)

theorem inside (i : Bool) (n : Nat) (hy : y.Closed) (hs : a.mem s) :
    Red none (W a i ⬝ W a i ⬝ num s ⬝ num n ⬝ y)
      (pair (W a i ⬝ W a i ⬝ num (a.next s n) ⬝ num 0)
        (y ⬝ (W a i ⬝ W a i ⬝ num s ⬝ num (n+1) ⬝ (y ⬝ omegaT)))) := by
  have hw := W_closed a i
  apply (((Red.left (.single (root a i)) _).left _).left _).trans
  exact open_body i n (hw.app hw) hy hs

theorem pair_apply (hx : x.Closed) (hy : y.Closed) (p : T) :
    Red d (pair x y ⬝ p) (p ⬝ x ⬝ y) := by
  apply Red.beta.trans
  simp only [inst, sub_app, sub_var, ext_zero, hx.sub, hy.sub]
  exact .refl

theorem pair_left (hx : x.Closed) (hy : y.Closed) : Red d (pair x y ⬝ K) x :=
  (pair_apply hx hy _).trans (K_red _ _)

theorem pair_right (hx : x.Closed) (hy : y.Closed) : Red d (pair x y ⬝ K') y :=
  (pair_apply hx hy _).trans (K'_red _ _)

theorem solvable (i : Bool) (hs : a.mem s) :
    Red none (W a i ⬝ W a i ⬝ num s ⬝ num 0 ⬝ (K ⬝ I) ⬝ K') I := by
  have hw := (W_closed a i).app (W_closed a i)
  have hy := K_ground.closed.app I_ground.closed
  apply ((inside i 0 hy hs).left _).trans
  apply (pair_right ((hw.app (num_closed _)).app (num_closed _))
    (hy.app (((hw.app (num_closed _)).app (num_closed _)).app
      (hy.app omegaT_ground.closed)))).trans
  exact K_red _ _

end HOmega.Encoding
