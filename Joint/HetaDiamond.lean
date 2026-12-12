import Joint.HetaParallel

/-!
# Confluence with collapse and marker expansion

We extend the parallel diamond argument of `HOmega.Diamond`. Unsolvable
sources join at Ω. For solvable sources the β/η overlaps only inspect
solvable subterms, so the overlap arguments still apply.
-/

namespace Joint.Heta

open HOmega HOmega.Encoding HOmega.T HOmega.Probe

variable {d : System} {x y z : T}

private theorem shift_inj {p q : T} (h : p.ren Nat.succ = q.ren Nat.succ) : p = q := by
  simpa using congrArg (fun t => t.inst .atom) h

/-- A renaming fixing the source fixes every parallel reduct. -/
theorem Parallel.fixed (h : Parallel d x y) {f : Nat → Nat} (e : x.ren f = x) :
    y.ren f = y := by
  induction h generalizing f with
  | atom | var => exact e
  | delta e' => exact (d.valid _ e').ren _
  | collapse => exact omegaT_ground.closed.ren _
  | lam _ ih =>
    rw [T.ren_lam]
    exact congrArg T.lam (ih (T.lam.inj e))
  | app _ _ ih₁ ih₂ =>
    obtain ⟨a, b⟩ := T.app.inj e
    rw [T.ren_app, ih₁ a, ih₂ b]
  | beta _ _ ih₁ ih₂ =>
    obtain ⟨a, b⟩ := T.app.inj e
    rw [T.ren_inst, ih₁ (T.lam.inj a), ih₂ b]
  | eta _ ih =>
    apply ih
    apply shift_inj
    rw [T.ren_ren]
    have a := (T.app.inj (T.lam.inj e)).1
    rw [T.ren_ren] at a
    exact a

private theorem Parallel.unshift {p q : T} (h : Parallel d (p.ren Nat.succ) q) :
    ∃ r, Parallel d p r ∧ q = r.ren Nat.succ := by
  refine ⟨q.ren Nat.pred, ?_, ?_⟩
  · have a := h.ren Nat.pred
    rw [T.ren_ren] at a
    change Parallel d (p.ren id) _ at a
    rwa [T.ren_id] at a
  · rw [T.ren_ren]
    apply Eq.symm
    apply h.fixed
    rw [T.ren_ren]
    rfl

private def Join (d : System) (x y : T) : Prop :=
  ∃ w, Parallel d x w ∧ Parallel d y w

private theorem Join.symm (h : Join d x y) : Join d y x := by
  obtain ⟨w, a, b⟩ := h
  exact ⟨w, b, a⟩

private def DiamondAt (d : System) (x : T) : Prop :=
  ∀ {y z}, Parallel d x y → Parallel d x z → Join d y z

theorem Parallel.var_eq {i : Nat} (h : Parallel d (.var i) y) : y = .var i := by
  cases h with
  | var => rfl
  | collapse h => exact (h (Live.variable _ _)).elim

theorem Parallel.lam_cases {b : T} (h : Parallel d (.lam b) y) (live : Live d (.lam b)) :
    (∃ b', Parallel d b b' ∧ y = .lam b') ∨
    (∃ p, b = p.ren Nat.succ ⬝ .var 0 ∧ Parallel d p y) := by
  cases h with
  | lam e => exact .inl ⟨_, e, rfl⟩
  | eta e => exact .inr ⟨_, rfl, e⟩
  | collapse h => exact (h live).elim

private theorem Parallel.app_cases {p q : T} (h : Parallel d (p ⬝ q) y) (live : Live d (p ⬝ q)) :
    (∃ p' q', Parallel d p p' ∧ Parallel d q q' ∧ y = p' ⬝ q') ∨
    (∃ b b' q', p = .lam b ∧ Parallel d b b' ∧ Parallel d q q' ∧ y = b'.inst q') := by
  cases h with
  | app a b => exact .inl ⟨_, _, a, b, rfl⟩
  | beta a b => exact .inr ⟨_, _, _, rfl, a, b, rfl⟩
  | collapse h => exact (h live).elim

/-- When the two reductions overlap in λx.(λz.b) x, reducing the inner
    application under the λ gives a parallel reduct of λz.b. -/
private theorem eta_lam {p p' b : T} (live : Live d (p.ren Nat.succ ⬝ .var 0))
    (ih : DiamondAt d p)
    (h : Parallel d p p') (k : Parallel d (p.ren Nat.succ ⬝ .var 0) b) :
    Join d p' (.lam b) := by
  rcases k.app_cases live with ⟨q, v, a, e, rfl⟩ | ⟨u, u', v, e, a, g, rfl⟩
  · cases e.var_eq
    obtain ⟨r, hr, rfl⟩ := a.unshift
    obtain ⟨w, t, s⟩ := ih h hr
    exact ⟨w, t, .eta s⟩
  · cases g.var_eq
    cases p with
    | atom | var | app => contradiction
    | lam t =>
      rw [T.ren_lam] at e
      cases T.lam.inj e
      have b' := a.inst (Parallel.var (i := 0))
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
private theorem beta_app {b b' q q' r v : T} (live : Live d (.lam b))
    (ih : ∀ u : T, size u < size (.lam b ⬝ q) → DiamondAt d u)
    (h : Parallel d b b') (k : Parallel d q q') (a : Parallel d (.lam b) r) (g : Parallel d q v) :
    Join d (b'.inst q') (r ⬝ v) := by
  rcases a.lam_cases live with ⟨c, e, rfl⟩ | ⟨p, rfl, e⟩
  · obtain ⟨l, bl, cl⟩ := ih b (by simp only [size]; omega) h e
    obtain ⟨u, qu, vu⟩ := ih q (by simp only [size]; omega) k g
    exact ⟨l.inst u, bl.inst qu, .beta cl vu⟩
  · have step := h.inst k
    have cut : (p.ren Nat.succ ⬝ .var 0).inst q = p ⬝ q := by
      simp [T.inst, T.sub_ren]
    rw [cut] at step
    exact ih (p ⬝ q) (by simp only [size, size_ren]; omega) step (.app e g)

private theorem diamond_at (d : System) (x : T) : DiamondAt d x := by
  induction x using (measure size).wf.induction with
  | h x ih =>
    change ∀ u : T, size u < size x → DiamondAt d u at ih
    intro y z h k
    by_cases live : Live d x
    case neg =>
      exact ⟨omegaT, .collapse (fun a => live (h.live_iff.mpr a)),
        .collapse (fun a => live (k.live_iff.mpr a))⟩
    cases x with
    | atom =>
      cases h with
      | atom => exact ⟨_, k, .refl _⟩
      | collapse a => exact (a live).elim
      | delta a =>
        cases k with
        | atom => exact ⟨_, .refl _, .delta a⟩
        | collapse b => exact (b live).elim
        | delta b =>
          cases Option.some.inj (a.symm.trans b)
          exact ⟨_, .refl _, .refl _⟩
    | var =>
      rw [h.var_eq, k.var_eq]
      exact ⟨_, .var, .var⟩
    | lam b =>
      rcases h.lam_cases live with ⟨u, hu, rfl⟩ | ⟨p, rfl, hp⟩ <;>
        rcases k.lam_cases live with ⟨v, hv, rfl⟩ | ⟨q, e, hq⟩
      · obtain ⟨w, a, c⟩ := ih b (by simp [size]) hu hv
        exact ⟨_, .lam a, .lam c⟩
      · subst b
        exact (eta_lam live.body (ih q (by simp only [size, size_ren]; omega)) hq hu).symm
      · exact eta_lam live.body (ih p (by simp only [size, size_ren]; omega)) hp hv
      · cases shift_inj (T.app.inj e).1
        exact ih p (by simp only [size, size_ren]; omega) hp hq
    | app p q =>
      rcases h.app_cases live with ⟨p₁, q₁, hp, hq, rfl⟩ | ⟨b, u, v, rfl, hu, hv, rfl⟩ <;>
        rcases k.app_cases live with ⟨p₂, q₂, kp, kq, rfl⟩ | ⟨c, l, r, e, kl, kr, rfl⟩
      · obtain ⟨w, a, a'⟩ := ih p (by simp only [size]; omega) hp kp
        obtain ⟨t, b, b'⟩ := ih q (by simp only [size]; omega) hq kq
        exact ⟨_, .app a b, .app a' b'⟩
      · subst p
        exact (beta_app live.left ih kl kr hp hq).symm
      · exact beta_app live.left ih hu hv kp kq
      · cases T.lam.inj e
        obtain ⟨w, a, a'⟩ := ih b (by simp only [size]; omega) hu kl
        obtain ⟨t, b, b'⟩ := ih q (by simp only [size]; omega) hv kr
        exact ⟨_, a.inst b, a'.inst b'⟩

theorem Parallel.diamond (h : Parallel d x y) (k : Parallel d x z) :
    ∃ w, Parallel d y w ∧ Parallel d z w := diamond_at d x h k

theorem Reduces.strip (h : Reduces d x y) (k : Parallel d x z) :
    ∃ w, Parallel d y w ∧ Reduces d z w := by
  induction h generalizing z with
  | refl => exact ⟨_, k, .refl⟩
  | step e _ ih =>
    obtain ⟨u, a, b⟩ := Parallel.diamond e k
    obtain ⟨w, c, f⟩ := ih a
    exact ⟨w, c, .step b f⟩

theorem Reduces.confluent (h : Reduces d x y) (k : Reduces d x z) :
    ∃ w, Reduces d y w ∧ Reduces d z w := by
  induction h generalizing z with
  | refl => exact ⟨_, k, .refl⟩
  | step e _ ih =>
    obtain ⟨u, a, b⟩ := k.strip e
    obtain ⟨w, g, f⟩ := ih b
    exact ⟨_, g, .step a f⟩

/-- Every equation in the least theory has a common reduct. -/
theorem meet (h : Heta x y) : ∃ z, Reduces plain x z ∧ Reduces plain y z := by
  induction h with
  | refl => exact ⟨_, .refl, .refl⟩
  | symm _ ih =>
    obtain ⟨z, a, b⟩ := ih
    exact ⟨z, b, a⟩
  | trans _ _ ih ik =>
    obtain ⟨_, a, b⟩ := ih
    obtain ⟨_, f, g⟩ := ik
    obtain ⟨z, u, v⟩ := b.confluent f
    exact ⟨z, a.trans u, g.trans v⟩
  | app _ _ ih ik =>
    obtain ⟨_, a, b⟩ := ih
    obtain ⟨_, f, g⟩ := ik
    exact ⟨_, a.app f, b.app g⟩
  | lam _ ih =>
    obtain ⟨_, a, b⟩ := ih
    exact ⟨_, a.lam, b.lam⟩
  | beta => exact ⟨_, .single (.beta (.refl _) (.refl _)), .refl⟩
  | eta => exact ⟨_, .single (.eta (.refl _)), .refl⟩
  | uns hp hq a b =>
    refine ⟨omegaT, .single (.collapse ?_), .single (.collapse ?_)⟩
    · rw [Live, hp.fill]
      exact noHead_iff.mp a
    · rw [Live, hq.fill]
      exact noHead_iff.mp b

theorem Reduces.erase (h : Reduces d x y) : Heta (x.fill d.mark) (y.fill d.mark) := by
  induction h with
  | refl => exact .refl (fill_pure _ d.ground.pure)
  | step e _ ih => exact e.erase.trans ih

/-- On ordinary open terms, equality is exactly joinability by βη and collapse. -/
theorem iff_common_reduct (hx : x.Pure) (hy : y.Pure) :
    Heta x y ↔ ∃ z, Reduces plain x z ∧ Reduces plain y z := by
  refine ⟨meet, ?_⟩
  rintro ⟨_, h, k⟩
  simpa only [hx.fill, hy.fill] using h.erase.trans k.erase.symm

end Joint.Heta
