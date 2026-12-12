import HOmega.OpenCompleteness

/-!
# The least sensible extensional λ-theory

The terms may be open. Purity excludes the auxiliary marker. Unsolvability
means that no β-reduct has a head normal form. We give the equational rules
explicitly, prove substitution, and check the least-theory characterization.
-/

namespace Joint

open HOmega HOmega.Encoding HOmega.T

inductive Heta : T → T → Prop
  | refl {p : T} : p.Pure → Heta p p
  | symm {p q} : Heta p q → Heta q p
  | trans {p q r} : Heta p q → Heta q r → Heta p r
  | app {p q u v} : Heta p q → Heta u v → Heta (p ⬝ u) (q ⬝ v)
  | lam {p q} : Heta p q → Heta (.lam p) (.lam q)
  | beta {b u : T} : b.Pure → u.Pure → Heta (.lam b ⬝ u) (b.inst u)
  | eta {p : T} : p.Pure → Heta (.lam (p.ren Nat.succ ⬝ .var 0)) p
  | uns {p q : T} : p.Pure → q.Pure → NoHead p → NoHead q → Heta p q

namespace Heta

variable {p q r : T} {σ : Nat → T}

theorem sub (h : Heta p q) (e : ∀ i, (σ i).Pure) : Heta (p.sub σ) (q.sub σ) := by
  have lift {τ : Nat → T} (a : ∀ i, (τ i).Pure) : ∀ i, (up τ i).Pure := by
    rintro (_|i)
    · trivial
    · exact (a i).ren _
  induction h generalizing σ with
  | refl hp => exact .refl (hp.sub e)
  | symm _ ih => exact .symm (ih e)
  | trans _ _ ih ik => exact .trans (ih e) (ik e)
  | app _ _ ih ik => exact .app (ih e) (ik e)
  | lam _ ih => exact .lam (ih (lift e))
  | beta hb hu =>
    rw [sub_inst]
    exact .beta (hb.sub (lift e)) (hu.sub e)
  | eta hp =>
    simp only [sub_lam, sub_app, sub_var, up_zero, sub_ren]
    simpa only [ren_sub] using! Heta.eta (hp.sub e)
  | uns hp hq a b => exact .uns (hp.sub e) (hq.sub e) (a.sub _) (b.sub _)

theorem one (h : One none p q) (hp : p.Pure) : Heta p q := by
  induction h with
  | delta e => contradiction
  | beta => exact .beta hp.1 hp.2
  | eta => exact .eta ((pure_ren _ _).mp hp.1)
  | lam _ ih => exact .lam (ih hp)
  | left _ ih => exact .app (ih hp.1) (.refl hp.2)
  | right _ ih => exact .app (.refl hp.1) (ih hp.2)

theorem red (h : Red none p q) (hp : p.Pure) : Heta p q := by
  induction h with
  | refl => exact .refl hp
  | step e _ ih => exact .trans (one e hp) (ih (e.pure hp))

/-- A congruence on ordinary terms containing β, η and all equations
between unsolvables. -/
structure Theory (R : T → T → Prop) : Prop where
  pure : ∀ {p q : T}, R p q → p.Pure ∧ q.Pure
  refl : ∀ {p : T}, p.Pure → R p p
  symm : ∀ {p q}, R p q → R q p
  trans : ∀ {p q r}, R p q → R q r → R p r
  app : ∀ {p q u v}, R p q → R u v → R (p ⬝ u) (q ⬝ v)
  lam : ∀ {p q}, R p q → R (.lam p) (.lam q)
  sub : ∀ {p q : T} {σ : Nat → T}, R p q → (∀ i, (σ i).Pure) → R (p.sub σ) (q.sub σ)
  beta : ∀ {b u : T}, b.Pure → u.Pure → R (.lam b ⬝ u) (b.inst u)
  eta : ∀ {p : T}, p.Pure → R (.lam (p.ren Nat.succ ⬝ .var 0)) p
  uns : ∀ {p q : T}, p.Pure → q.Pure → NoHead p → NoHead q → R p q

theorem openH (h : Heta p q) : OpenH p q := by
  induction h with
  | refl hp => exact .refl hp
  | symm _ ih => exact .symm ih
  | trans _ _ ih ik => exact .trans ih ik
  | app _ _ ih ik => exact .app ih ik
  | lam _ ih => exact .lam ih
  | beta hb hu => exact .beta hb hu
  | eta hp =>
    apply OpenH.iff_instances.mpr
    exact ⟨⟨hp.ren _, trivial⟩, hp, fun _ hg =>
      H.model.one_sub .eta ⟨hp.ren _, trivial⟩ hg⟩
  | uns hp hq a b => exact .uns hp hq a b

theorem pure (h : Heta p q) : p.Pure ∧ q.Pure :=
  ⟨h.openH.sound.1, h.openH.sound.2.1⟩

theorem theory : Theory Heta :=
  ⟨pure, refl, symm, trans, app, lam, sub, beta, eta, uns⟩

theorem least : Heta p q ↔ ∀ R, Theory R → R p q := by
  refine ⟨?_, fun h => h Heta theory⟩
  intro h R m
  induction h with
  | refl hp => exact m.refl hp
  | symm _ ih => exact m.symm ih
  | trans _ _ ih ik => exact m.trans ih ik
  | app _ _ ih ik => exact m.app ih ik
  | lam _ ih => exact m.lam ih
  | beta hb hu => exact m.beta hb hu
  | eta hp => exact m.eta hp
  | uns hp hq a b => exact m.uns hp hq a b

private theorem head_lams (n : Nat) : HeadRun (HOmega.lams n p) [] ↔ HeadRun p [] := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    constructor
    · intro h
      cases h with
      | lam e => exact ih.mp e
    · exact fun e => .lam (ih.mpr e)

/-- Close both sides with the same binders and use normal-form rigidity to
transfer a solvability test. -/
theorem head_back (h : Heta p q) (a : HeadRun q []) : HeadRun p [] := by
  obtain ⟨i, hi⟩ := p.scope_bound
  obtain ⟨j, hj⟩ := q.scope_bound
  let n := max i j
  have hp : p.Scoped n := hi.mono (Nat.le_max_left _ _)
  have hq : q.Scoped n := hj.mono (Nat.le_max_right _ _)
  have eq := (close_iff p q hp hq).mp h.openH
  have t := ((head_lams n).mpr a).sol eq.ground.2
  obtain ⟨l, u, g, nu, e⟩ := t
  have k : Sol (HOmega.lams n p) := ⟨l, u, g, nu, eq.headNF.2 (fun u hu => (g u hu).pure) nu.2 e⟩
  exact (head_lams n).mp k.headRun

private theorem hnf_run (h : HNF p) : HeadRun p [] := by
  obtain ⟨n, b, l, hb, rfl⟩ := h
  apply (head_lams n).mpr
  suffices ∀ (u : T) (r : List T), HeadRun u (l ++ r) → HeadRun (spine u l) r by
    apply this
    rcases hb with rfl | ⟨_, rfl⟩
    · exact .atom
    · exact .var
  induction l with
  | nil => exact fun _ _ h => h
  | cons x l ih => exact fun u r h => ih (u ⬝ x) r (.push h)

theorem noHead_iff : NoHead p ↔ ¬HeadRun p [] := by
  refine ⟨fun h e => h e.beta_head, ?_⟩
  rintro h ⟨t, e, a⟩
  exact h ((hnf_run a).back e.red)

private theorem loop {l : List T} (h : HeadRun p l)
    (e : p = omegaT ∨ p = delta ∧ ∃ r, l = delta :: r) : False := by
  induction h with
  | atom | var => simp [omegaT, delta] at e
  | push _ ih =>
    rcases e with e | ⟨e, _⟩
    · obtain ⟨rfl, rfl⟩ := T.app.inj e
      exact ih (.inr ⟨rfl, _, rfl⟩)
    · contradiction
  | pop _ ih =>
    rcases e with e | ⟨e, _, g⟩
    · contradiction
    · cases T.lam.inj e
      cases (List.cons.inj g).1
      exact ih (.inl rfl)
  | lam => simp [omegaT] at e

theorem noHead_omega : NoHead omegaT :=
  noHead_iff.mpr fun h => loop h (.inl rfl)

end Heta
end Joint
