import HOmega.BohmPaths
import HOmega.EncodingKernel

namespace HOmega.Bohm
open T Run Encoding

variable {p q x y l l' t t' : T} {R : T → T → Prop}

def fork (a t : T) := a ⬝ (t ⬝ (a ⬝ omegaT))

/-- The productive clause λy z. z l (y (t (y Ω))), with l and t closed. -/
abbrev branch := Encoding.branch

theorem branch_app (a : T) (hl : l.Closed) (ht : t.Closed) :
    BetaRed (branch l t ⬝ a) (node 1 0 [l, fork (a.ren Nat.succ) t]) := by
  apply BetaRed.beta.trans
  simp only [Encoding.pair, fork, inst, sub_lam, sub_app, sub_var, up_zero, up_succ,
    ext_zero, hl.sub, ht.sub, omegaT_ground.closed.sub]
  exact .refl

private inductive Lift (R : T → T → Prop) : T → T → Prop where
  | common (p : T) : Lift R p p
  | root {p q : T} : R p q → Lift R p q
  | applied {p q : T} (i : Nat) (l : List T) : R p q →
      Lift R (p ⬝ spine (.var i) l) (q ⬝ spine (.var i) l)
  | pass {p q : T} (i : Nat) (l : List T) : R p q →
      Lift R (fork (spine (.var i) l) p) (fork (spine (.var i) l) q)

private theorem equal_args (l : List T) : Args (Lift R) l l := by
  induction l with
  | nil => exact .nil
  | cons a _ ih => exact .cons (.common a) ih

/-- This form also covers systems with many states. Only the paired heads
    and the closure of the two successor states matter. -/
theorem eq_of_stream (gr : ∀ {p q : T}, R p q → p.Ground ∧ q.Ground)
    (dec : ∀ {p q : T}, R p q → ∃ l l' t t',
      R l l' ∧ R t t' ∧ BetaRed p (branch l t) ∧ BetaRed q (branch l' t'))
    (h : R x y) : EqBT x y := by
  refine eq_of_bisim (R := Lift R) ?_ (.root h)
  intro p q f
  cases f with
  | common p => exact .inl rfl
  | root e =>
    obtain ⟨l,l',t,t',a,b,c,d⟩ := dec e
    exact .inr ⟨2,0,[l,fork (.var 1) t],[l',fork (.var 1) t'],c,d,
      .cons (.root a) (.cons (.pass 1 [] b) .nil)⟩
  | applied i s e =>
    obtain ⟨l,l',t,t',a,b,c,d⟩ := dec e
    have left := (c.left (spine (.var i) s)).trans
      (branch_app _ (gr a).1.closed (gr b).1.closed)
    have right := (d.left (spine (.var i) s)).trans
      (branch_app _ (gr a).2.closed (gr b).2.closed)
    rw [spine_ren,ren_var] at left right
    exact .inr ⟨_,_,_,_,left,right,
      .cons (.root a) (.cons (.pass (i+1) (s.map (·.ren Nat.succ)) b) .nil)⟩
  | @pass p q i s e =>
    let a := spine (.var i) s ⬝ omegaT
    have v : Lift R (p ⬝ a) (q ⬝ a) := by
      have w := Lift.applied i (s ++ [omegaT]) e
      rw [spine_append] at w
      exact w
    refine .inr ⟨0,i,s ++ [p ⬝ a],s ++ [q ⬝ a],?_,?_,Probe.args_snoc (equal_args s) v⟩
    · rw [node,HOmega.lams,spine_append]
      exact .refl
    · rw [node,HOmega.lams,spine_append]
      exact .refl

end HOmega.Bohm
