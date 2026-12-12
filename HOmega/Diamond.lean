import HOmega.Syntax

namespace HOmega

variable {d : Option T} {x y z : T}

theorem Par.refl (x : T) : Par d x x := by
  induction x with
  | atom => exact .atom
  | var => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂

theorem One.par (h : One d x y) : Par d x y := by
  induction h with
  | delta e => exact .delta e
  | beta => exact .beta (.refl _) (.refl _)
  | eta => exact .eta (.refl _)
  | lam _ ih => exact .lam ih
  | left _ ih => exact .app ih (.refl _)
  | right _ ih => exact .app (.refl _) ih

theorem Par.red (h : Par d x y) : Red d x y := by
  induction h with
  | atom | var => exact .refl
  | delta e => exact .single (.delta e)
  | lam _ ih => exact ih.map T.lam (fun e => One.lam e)
  | app _ _ ih₁ ih₂ =>
    exact (ih₁.map (· ⬝ _) (fun e => One.left e)).trans
      (ih₂.map (_ ⬝ ·) (fun e => One.right e))
  | beta _ _ ih₁ ih₂ =>
    exact ((ih₁.map (fun b => .lam b ⬝ _) (fun e => One.left (.lam e))).trans
      (ih₂.map (_ ⬝ ·) (fun e => One.right e))).snoc .beta
  | eta _ ih => exact .step .eta ih

theorem Par.ren (h : Par d x y) (hd : Valid d) (f : Nat → Nat) :
    Par d (x.ren f) (y.ren f) := by
  induction h generalizing f with
  | atom => exact .atom
  | delta e =>
    rw [(hd _ e).ren f]
    exact .delta e
  | var => exact .var
  | lam _ ih => exact .lam (ih _)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ _) (ih₂ _)
  | beta _ _ ih₁ ih₂ =>
    rw [T.ren_inst]
    exact .beta (ih₁ _) (ih₂ _)
  | eta _ ih =>
    simp only [T.ren_lam, T.ren_app, T.ren_var, upRen_zero, T.ren_ren]
    simpa only [T.ren_ren] using! Par.eta (ih f)

theorem Par.sub (h : Par d x y) (hd : Valid d) {s r : Nat → T}
    (e : ∀ i, Par d (s i) (r i)) : Par d (x.sub s) (y.sub r) := by
  have lift {s r : Nat → T} (a : ∀ i, Par d (s i) (r i)) (i : Nat) :
      Par d (up s i) (up r i) := by
    cases i with
    | zero => exact .var
    | succ j => exact (a j).ren hd Nat.succ
  induction h generalizing s r with
  | atom => exact .atom
  | delta e' =>
    rw [(hd _ e').sub r]
    exact .delta e'
  | var => exact e _
  | lam _ ih => exact .lam (ih (lift e))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ e) (ih₂ e)
  | beta _ _ ih₁ ih₂ =>
    rw [T.sub_inst]
    exact .beta (ih₁ (lift e)) (ih₂ e)
  | eta _ ih =>
    simp only [T.sub_lam, T.sub_app, T.sub_var, up_zero, T.sub_ren]
    simpa only [T.ren_sub] using! Par.eta (ih e)

theorem Par.inst (h : Par d x y) (hd : Valid d) {u v : T} (a : Par d u v) :
    Par d (x.inst u) (y.inst v) := by
  apply h.sub hd (s := ext u T.var) (r := ext v T.var)
  intro i
  cases i with
  | zero => exact a
  | succ => exact .var

private theorem shift_inj {p q : T} (h : p.ren Nat.succ = q.ren Nat.succ) : p = q := by
  simpa using congrArg (fun t => t.inst .atom) h

/-- A renaming fixing the source fixes every parallel reduct. -/
theorem Par.fixed (h : Par d x y) (hd : Valid d) {f : Nat → Nat} (e : x.ren f = x) :
    y.ren f = y := by
  induction h generalizing f with
  | atom | var => exact e
  | delta e' => exact (hd _ e').ren _
  | lam _ ih =>
    rw [T.ren_lam]
    exact congrArg T.lam (ih (T.lam.inj e))
  | app _ _ ih₁ ih₂ =>
    obtain ⟨a,b⟩ := T.app.inj e
    rw [T.ren_app, ih₁ a, ih₂ b]
  | beta _ _ ih₁ ih₂ =>
    obtain ⟨a,b⟩ := T.app.inj e
    rw [T.ren_inst, ih₁ (T.lam.inj a), ih₂ b]
  | eta _ ih =>
    apply ih
    apply shift_inj
    rw [T.ren_ren]
    have a := (T.app.inj (T.lam.inj e)).1
    rw [T.ren_ren] at a
    exact a

private theorem Par.unshift {p q : T} (h : Par d (p.ren Nat.succ) q) (hd : Valid d) :
    ∃ r, Par d p r ∧ q = r.ren Nat.succ := by
  refine ⟨q.ren Nat.pred, ?_, ?_⟩
  · have a := h.ren hd Nat.pred
    rw [T.ren_ren] at a
    change Par d (p.ren id) _ at a
    rwa [T.ren_id] at a
  · rw [T.ren_ren]
    apply Eq.symm
    apply h.fixed hd
    rw [T.ren_ren]
    rfl


private def T.nodes : T → Nat
  | .atom | .var _ => 1
  | .lam b => b.nodes + 1
  | .app p q => p.nodes + q.nodes + 1

private theorem nodes_ren (p : T) (f : Nat → Nat) : (p.ren f).nodes = p.nodes := by
  induction p generalizing f with
  | atom | var => rfl
  | lam _ ih => simp only [T.ren_lam, T.nodes, ih]
  | app _ _ ih₁ ih₂ => simp only [T.ren_app, T.nodes, ih₁, ih₂]

private def JoinPar (d : Option T) (x y : T) : Prop :=
  ∃ w, Par d x w ∧ Par d y w

private theorem JoinPar.symm (h : JoinPar d x y) : JoinPar d y x := by
  obtain ⟨w,a,b⟩ := h
  exact ⟨w,b,a⟩

private def DiamondAt (d : Option T) (x : T) : Prop :=
  ∀ {y z}, Par d x y → Par d x z → JoinPar d y z

private theorem Par.lam_cases {b : T} (h : Par d (.lam b) y) :
    (∃ b', Par d b b' ∧ y = .lam b') ∨
    (∃ p, b = p.ren Nat.succ ⬝ .var 0 ∧ Par d p y) := by
  cases h with
  | lam e => exact .inl ⟨_, e, rfl⟩
  | eta e => exact .inr ⟨_, rfl, e⟩

private theorem Par.app_cases {p q : T} (h : Par d (p ⬝ q) y) :
    (∃ p' q', Par d p p' ∧ Par d q q' ∧ y = p' ⬝ q') ∨
    (∃ b b' q', p = .lam b ∧ Par d b b' ∧ Par d q q' ∧ y = b'.inst q') := by
  cases h with
  | app a b => exact .inl ⟨_, _, a, b, rfl⟩
  | beta a b => exact .inr ⟨_, _, _, rfl, a, b, rfl⟩

/-- When the two reductions overlap in λx.(λz.b) x, reducing the inner
    application under the λ gives a parallel reduct of λz.b. -/
private theorem eta_lam {p p' b : T} (hd : Valid d) (ih : DiamondAt d p)
    (h : Par d p p') (k : Par d (p.ren Nat.succ ⬝ .var 0) b) :
    JoinPar d p' (.lam b) := by
  rcases k.app_cases with ⟨q, v, a, e, rfl⟩ | ⟨u, u', v, e, a, g, rfl⟩
  · cases e
    obtain ⟨r,hr,rfl⟩ := a.unshift hd
    obtain ⟨w,t,s⟩ := ih h hr
    exact ⟨w,t,.eta s⟩
  · cases g
    cases p with
    | atom | var | app => contradiction
    | lam t =>
      rw [T.ren_lam] at e
      cases T.lam.inj e
      have b' := a.inst hd (Par.var (i := 0))
      have id' : (t.ren (upRen Nat.succ)).inst (.var 0) = t := by
        unfold T.inst
        rw [T.sub_ren]
        have e' : (fun i => ext (.var 0) T.var (upRen Nat.succ i)) = T.var := by
          funext i
          cases i <;> rfl
        rw [e', T.sub_id]
      rw [id'] at b'
      exact ih h (.lam b')

/-- In the overlap (λx.p x) q, both results are parallel reducts of p q. -/
private theorem beta_app {b b' q q' r v : T} (hd : Valid d)
    (ih : ∀ u : T, u.nodes < (.lam b ⬝ q).nodes → DiamondAt d u)
    (h : Par d b b') (k : Par d q q') (a : Par d (.lam b) r) (g : Par d q v) :
    JoinPar d (b'.inst q') (r ⬝ v) := by
  rcases a.lam_cases with ⟨c,e,rfl⟩ | ⟨p,rfl,e⟩
  · obtain ⟨l,bl,cl⟩ := ih b (by simp only [T.nodes]; omega) h e
    obtain ⟨u,qu,vu⟩ := ih q (by simp only [T.nodes]; omega) k g
    exact ⟨l.inst u, bl.inst hd qu, .beta cl vu⟩
  · have step := h.inst hd k
    have cut : (p.ren Nat.succ ⬝ .var 0).inst q = p ⬝ q := by
      simp [T.inst, T.sub_ren]
    rw [cut] at step
    exact ih (p ⬝ q) (by simp only [T.nodes, nodes_ren]; omega) step (.app e g)

private theorem diamond_at (hd : Valid d) (x : T) : DiamondAt d x := by
  induction x using (measure T.nodes).wf.induction with
  | h x ih =>
    change ∀ u : T, u.nodes < x.nodes → DiamondAt d u at ih
    intro y z h k
    cases x with
    | atom =>
      cases h with
      | atom => exact ⟨_, k, .refl _⟩
      | delta a =>
        cases k with
        | atom => exact ⟨_, .refl _, .delta a⟩
        | delta b =>
          cases Option.some.inj (a.symm.trans b)
          exact ⟨_, .refl _, .refl _⟩
    | var =>
      cases h
      cases k
      exact ⟨_,.var,.var⟩
    | lam b =>
      rcases h.lam_cases with ⟨u,hu,rfl⟩ | ⟨p,rfl,hp⟩ <;>
        rcases k.lam_cases with ⟨v,hv,rfl⟩ | ⟨q,e,hq⟩
      · obtain ⟨w,a,c⟩ := ih b (by simp [T.nodes]) hu hv
        exact ⟨_, .lam a, .lam c⟩
      · subst b
        exact (eta_lam hd (ih q (by simp only [T.nodes, nodes_ren]; omega)) hq hu).symm
      · exact eta_lam hd (ih p (by simp only [T.nodes, nodes_ren]; omega)) hp hv
      · cases shift_inj (T.app.inj e).1
        exact ih p (by simp only [T.nodes, nodes_ren]; omega) hp hq
    | app p q =>
      rcases h.app_cases with ⟨p₁,q₁,hp,hq,rfl⟩ | ⟨b,u,v,rfl,hu,hv,rfl⟩ <;>
        rcases k.app_cases with ⟨p₂,q₂,kp,kq,rfl⟩ | ⟨c,l,r,e,kl,kr,rfl⟩
      · obtain ⟨w,a,a'⟩ := ih p (by simp only [T.nodes]; omega) hp kp
        obtain ⟨t,b,b'⟩ := ih q (by simp only [T.nodes]; omega) hq kq
        exact ⟨_,.app a b,.app a' b'⟩
      · subst p
        exact (beta_app hd ih kl kr hp hq).symm
      · exact beta_app hd ih hu hv kp kq
      · cases T.lam.inj e
        obtain ⟨w,a,a'⟩ := ih b (by simp only [T.nodes]; omega) hu kl
        obtain ⟨t,b,b'⟩ := ih q (by simp only [T.nodes]; omega) hv kr
        exact ⟨_,a.inst hd b,a'.inst hd b'⟩

theorem Par.diamond (hd : Valid d) (h : Par d x y) (k : Par d x z) :
    ∃ w, Par d y w ∧ Par d z w := diamond_at hd x h k

theorem Red.strip (h : Red d x y) (hd : Valid d) (k : Par d x z) :
    ∃ w, Par d y w ∧ Red d z w := by
  induction h generalizing z with
  | refl => exact ⟨_,k,.refl⟩
  | step e _ ih =>
    obtain ⟨u,a,b⟩ := Par.diamond hd e.par k
    obtain ⟨w,c,f⟩ := ih a
    exact ⟨w,c,b.red.trans f⟩

theorem Red.to_normal (h : Red none x y) (k : Red none x z) (hn : NF z) :
    Red none y z := by
  induction h with
  | refl => exact k
  | step e _ ih =>
    obtain ⟨u,a,b⟩ := k.strip (by intro _ f; cases f) e.par
    cases a.red with
    | refl => exact ih b
    | step e _ => exact False.elim (hn _ e)

end HOmega
