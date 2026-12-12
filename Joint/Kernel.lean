import HOmega.Model
import Joint.KernelSyntax

/-!
# Unfolding the clocked kernels

Two independent slots occur in the reduction lemmas. The recursive call
`x` may be a marked constant or the actual self-application. The parameter
`f` may be `gamma` or a constant whose interpretation varies in the model.
In particular, neither slot has to reduce in order to expose a branch.
-/

namespace Joint

open HOmega HOmega.Encoding HOmega.T Kernel

variable {a : Code} {s : Nat} {x f z : T}

theorem U_primrec (a : Code) : Primrec (U a) := by
  unfold U UTag wrap dispatch
  repeat apply T.primrec_lam.comp
  exact T.primrec_app.comp (.const _) (T.primrec_app.comp (T.primrec_app.comp (.const _) num_pr)
    (.const _))

private theorem VBody_fill (x : T) :
    VBody.fill x = wrap (recurse Fixed.full false x) := by
  simp [VBody, wrap, recurse, Encoding.guard, I, K', nextTick, tickC, (W_pure _ _).fill]

private theorem UBody_fill (a : Code) (t : Nat) (x : T) :
    (UBody a t).fill x = wrap (dispatch a (num t) x) := by
  simp [UBody, wrap, dispatch, recurse, Encoding.guard, I, K', nextTick, tickC,
    (W_pure _ _).fill, V_ready.1.pure.fill, (num_pure _).fill,
    (a.test.delay_pure (x := var 1) trivial).fill]

theorem V_root : Beta (V ⬝ V) (VBody.fill (V ⬝ V)) := by
  have e : (wrap (recurse Fixed.full false (var 5 ⬝ var 5))).inst V =
      VBody.fill (V ⬝ V) := by
    rw [VBody_fill]
    simp [wrap, recurse, Encoding.guard, I, K', inst, (W_closed _ _).sub, V_ready.1.closed.ren]
  rw [← e]
  exact .root

theorem U_root (a : Code) (t : Nat) :
    Beta (U a t ⬝ U a t) ((UBody a t).fill (U a t ⬝ U a t)) := by
  have e : (wrap (dispatch a (num t) (var 5 ⬝ var 5))).inst (U a t) =
      (UBody a t).fill (U a t ⬝ U a t) := by
    rw [UBody_fill]
    simp [wrap, dispatch, recurse, Encoding.guard, I, K', inst, (W_closed _ _).sub,
      V_ready.1.closed.sub, (num_closed _).sub, (U_ready a t).1.closed.ren]
  rw [← e]
  exact .root

theorem beta_fill {p q : T} (h : BetaRed p q) (c : T) :
    BetaRed (c.fill p) (c.fill q) := by
  induction c with
  | atom => exact h
  | var => exact .refl
  | lam _ ih => exact ih.lam
  | app _ _ hp hq => exact hp.app hq

namespace Kernel

private def args (f : T) (j s n : Nat) :=
  ext (num n) (ext (num s) (ext (tick j) (ext f var)))

private theorem wrap_beta (p f : T) (j s n : Nat) :
    BetaRed (wrap p ⬝ f ⬝ tick j ⬝ num s ⬝ num n)
      (f ⬝ tick j ⬝ p.sub (args f j s n)) := by
  apply (((BetaRed.beta.left _).left _).left _).trans
  rw [inst, sub_lam]
  apply ((BetaRed.beta.left _).left _).trans
  rw [inst_up, sub_lam]
  apply (BetaRed.beta.left _).trans
  rw [inst_up, sub_lam]
  apply BetaRed.beta.trans
  rw [inst_up]
  exact .refl

private theorem unlock (s : Nat) (p : T) : BetaRed (guard (num s) ⬝ p) p :=
  ((guard_beta s).left _).trans (I_beta _)

/-- The self-application inserted by `W` contracts to the desired continuation. -/
private theorem pass (i : Bool) (n : Nat) (hz : z.Closed) (hs : a.mem s) :
    BetaRed (guard (num s) ⬝ W a i ⬝ lam z ⬝ num s ⬝ num n)
      (branch (z ⬝ num (a.next s n) ⬝ num 0) (z ⬝ num s ⬝ num (n+1))) := by
  have h : (lam z).Closed := hz.scoped 1
  have k : BetaRed (lam z ⬝ lam z) z := BetaRed.beta.trans (by rw [hz.inst]; exact .refl)
  have e := ((unlock s (W a i)).left (lam z)).snoc (W_apply a i h)
  apply ((BetaRed.left (e.trans (beta_fill k (B a i))) _).left _).trans
  exact full_branch i n hz hs

private theorem recurse_beta (i : Bool) (hx : x.Closed) (hf : f.Closed)
    (j n : Nat) (hs : a.mem s) :
    BetaRed ((recurse a i x).sub (args f j s n))
      (branch (x ⬝ f ⬝ tick (j+1) ⬝ num (a.next s n) ⬝ num 0)
        (x ⬝ f ⬝ tick (j+1) ⬝ num s ⬝ num (n+1))) := by
  simp [recurse, Encoding.guard, I, K', args, (W_closed _ _).sub,
    hx.sub, hf.ren, (tick_closed _).ren]
  exact pass i n ((hx.app hf).app (tick_closed (j+1))) hs

private theorem dispatch_beta (a : Code) (x f : T) (t j s n : Nat) :
    BetaRed ((dispatch a (num t) x).sub (args f j s n))
      (a.test.term ⬝ num s ⬝ (recurse a true x).sub (args f j s n) ⬝ refWith f j 0) := by
  simp [dispatch, Encoding.guard, I, K', args, V_ready.1.closed.sub, (num_closed _).sub]
  apply (((unlock s K').left _).left _).trans
  apply (K'_beta _ _).trans
  have l := (unlock s _).trans (a.test.unlock_beta s)
  have r := (((((unlock s V).left V).left f).left (tick j)).left (num 0)).left (num 0)
  exact ((BetaRed.left l _).left _).app r

end Kernel

theorem VBody_expand (hx : x.Closed) (hf : f.Closed) (j n : Nat) :
    BetaRed (VBody.fill x ⬝ f ⬝ tick j ⬝ num 0 ⬝ num n)
      (f ⬝ tick j ⬝ branch (x ⬝ f ⬝ tick (j+1) ⬝ num 0 ⬝ num 0)
        (x ⬝ f ⬝ tick (j+1) ⬝ num 0 ⬝ num (n+1))) := by
  rw [VBody_fill]
  apply (wrap_beta _ _ _ _ _).trans
  exact (recurse_beta false hx hf j n (a := Fixed.full) (s := 0) trivial).right _

theorem UBody_expand (hx : x.Closed) (hf : f.Closed) (t j n : Nat) (hs : a.mem s) :
    BetaRed ((UBody a t).fill x ⬝ f ⬝ tick j ⬝ num s ⬝ num n)
      (f ⬝ tick j ⬝ branch (x ⬝ f ⬝ tick (j+1) ⬝ num (a.next s n) ⬝ num 0)
        (x ⬝ f ⬝ tick (j+1) ⬝ num s ⬝ num (n+1))) := by
  rw [UBody_fill]
  apply (wrap_beta _ _ _ _ _).trans
  apply BetaRed.right
  apply (dispatch_beta _ _ _ _ _ _ _).trans
  apply (((a.yesβ s hs).left _).left _).trans
  exact (K_beta _ _).trans (recurse_beta true hx hf j n hs)

theorem UBody_exit (x f : T) (t j n : Nat) (hs : ¬a.mem s) :
    BetaRed ((UBody a t).fill x ⬝ f ⬝ tick j ⬝ num s ⬝ num n)
      (f ⬝ tick j ⬝ refWith f j 0) := by
  rw [UBody_fill]
  apply (wrap_beta _ _ _ _ _).trans
  apply BetaRed.right
  apply (dispatch_beta _ _ _ _ _ _ _).trans
  apply (((a.noβ s hs).left _).left _).trans
  exact K'_beta _ _

private theorem start {p q : T} (h : Beta p q) (f : T) (j s n : Nat) :
    BetaRed (p ⬝ f ⬝ tick j ⬝ num s ⬝ num n) (q ⬝ f ⬝ tick j ⬝ num s ⬝ num n) :=
  .single (.left (.left (.left (.left h))))

/-! ## Arbitrary clock parameter -/

theorem refWith_branch (hf : f.Closed) (j n : Nat) :
    BetaRed (refWith f j n)
      (f ⬝ tick j ⬝ branch (refWith f (j+1) 0) (refWith f (j+1) (n+1))) :=
  let h := V_ready.1.closed
  (start V_root f j 0 n).trans (VBody_expand (h.app h) hf j n)

theorem valueWith_branch (hf : f.Closed) (t j n : Nat) (hs : a.mem s) :
    BetaRed (valueWith f a t j s n)
      (f ⬝ tick j ⬝ branch (valueWith f a t (j+1) (a.next s n) 0)
        (valueWith f a t (j+1) s (n+1))) :=
  let h := (U_ready a t).1.closed
  (start (U_root a t) f j s n).trans (UBody_expand (h.app h) hf t j n hs)

theorem valueWith_inactive (_hf : f.Closed) (t j n : Nat) (hs : ¬a.mem s) :
    BetaRed (valueWith f a t j s n) (f ⬝ tick j ⬝ refWith f j 0) :=
  (start (U_root a t) f j s n).trans (UBody_exit _ _ t j n hs)

/-! ## Actual clock, with or without a marker -/

private theorem advance (j : Nat) (p : T) : BetaRed (gamma ⬝ tick j ⬝ p) p :=
  ((gamma_beta j).left _).trans (I_beta _)

theorem VBody_branch (hx : x.Closed) (j n : Nat) :
    BetaRed (runAt (VBody.fill x) j 0 n)
      (branch (runAt x (j+1) 0 0) (runAt x (j+1) 0 (n+1))) :=
  (VBody_expand hx gamma_closed j n).trans (advance _ _)

theorem UBody_branch (hx : x.Closed) (t j n : Nat) (hs : a.mem s) :
    BetaRed (runAt ((UBody a t).fill x) j s n)
      (branch (runAt x (j+1) (a.next s n) 0) (runAt x (j+1) s (n+1))) :=
  (UBody_expand hx gamma_closed t j n hs).trans (advance _ _)

theorem UBody_inactive (_hx : x.Closed) (t j n : Nat) (hs : ¬a.mem s) :
    BetaRed (runAt ((UBody a t).fill x) j s n) (refAt j 0) :=
  (UBody_exit x gamma t j n hs).trans (advance _ _)

theorem ref_branch (j n : Nat) :
    BetaRed (refAt j n) (branch (refAt (j+1) 0) (refAt (j+1) (n+1))) :=
  (refWith_branch gamma_closed j n).trans (advance _ _)

theorem value_branch (t j n : Nat) (hs : a.mem s) :
    BetaRed (value a t j s n)
      (branch (value a t (j+1) (a.next s n) 0) (value a t (j+1) s (n+1))) :=
  (valueWith_branch gamma_closed t j n hs).trans (advance _ _)

theorem value_inactive (t j n : Nat) (hs : ¬a.mem s) :
    BetaRed (value a t j s n) (refAt j 0) :=
  (valueWith_inactive gamma_closed t j n hs).trans (advance _ _)

end Joint
