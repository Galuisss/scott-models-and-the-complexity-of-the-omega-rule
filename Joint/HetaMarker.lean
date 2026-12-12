import Joint.HetaDiamond

/-!
# Lifting a reduction through a marked self-application

The only step strictly inside the erased marker is its root contraction.
An unsolvable subterm may instead collapse at the marker or above it, since
the collapse test in the marked system uses erasure.
-/

namespace Joint.Heta

open HOmega HOmega.Encoding HOmega.T

structure Label where
  w : T
  b : T
  ready : Ready w
  abs : ∃ r, w = .lam r
  closed : b.Closed
  step : One none (w ⬝ w) (b.fill (w ⬝ w))

def Label.system (m : Label) : System where
  mark := m.w ⬝ m.w
  body := some m.b
  ground := m.ready.1.app m.ready.1
  valid := by
    intro b e
    rw [← Option.some.inj e]
    exact m.closed
  expand := by
    intro b e
    rw [← Option.some.inj e]
    exact m.step

variable {c : System} {p q x y : T}

theorem Parallel.normal (e : Parallel c p q) (hp : p.Pure) (nf : NF p) : q = p := by
  induction e with
  | atom | delta => contradiction
  | var => rfl
  | lam _ ih => exact congrArg T.lam (ih hp (fun _ h => nf _ (.lam h)))
  | app _ _ a b =>
    rw [a hp.1 (fun _ h => nf _ (.left h)), b hp.2 (fun _ h => nf _ (.right h))]
  | beta => exact (nf _ .beta).elim
  | eta => exact (nf _ .eta).elim
  | collapse h => exact (h (.normal hp nf)).elim

/-- One ordinary βη-step or one collapse at any depth. -/
private inductive Rewrite : T → T → Prop
  | one {p q : T} : One none p q → Rewrite p q
  | collapse {p : T} : ¬Live plain p → Rewrite p omegaT
  | lam {p q : T} : Rewrite p q → Rewrite (.lam p) (.lam q)
  | left {p q u : T} : Rewrite p q → Rewrite (p ⬝ u) (q ⬝ u)
  | right {p q u : T} : Rewrite p q → Rewrite (u ⬝ p) (u ⬝ q)

private theorem Rewrite.not_normal (e : Rewrite p q) (hp : p.Pure) (nf : NF p) : False := by
  induction e with
  | one h => exact nf _ h
  | collapse h => exact h (.normal hp nf)
  | lam _ ih => exact ih hp (fun _ h => nf _ (.lam h))
  | left _ ih => exact ih hp.1 (fun _ h => nf _ (.left h))
  | right _ ih => exact ih hp.2 (fun _ h => nf _ (.right h))

private theorem Parallel.rewrites (e : Parallel plain p q) : Steps Rewrite p q := by
  induction e with
  | atom | var => exact .refl
  | delta e => cases e
  | collapse h => exact .single (.collapse h)
  | lam _ ih => exact ih.map T.lam Rewrite.lam
  | app _ _ a b => exact (a.map (· ⬝ _) Rewrite.left).trans (b.map (_ ⬝ ·) Rewrite.right)
  | beta _ _ a b =>
    exact ((a.map (fun r => T.lam r ⬝ _) (fun h => Rewrite.left (.lam h))).trans
      (b.map (_ ⬝ ·) Rewrite.right)).snoc (.one .beta)
  | eta _ ih => exact .step (.one .eta) ih

private theorem Rewrite.lift (m : Label) (e : Rewrite p q) (h : p = x.fill m.system.mark) :
    ∃ y, Parallel m.system x y ∧ y.fill m.system.mark = q := by
  induction e generalizing x with
  | one e =>
    rw [h] at e
    obtain ⟨y, a, b⟩ := e.mark m.ready.1 m.ready.2 m.abs m.step
    exact ⟨y, .of_one a, b⟩
  | collapse e =>
    subst_vars
    refine ⟨omegaT, .collapse ?_, omegaT_ground.pure.fill _⟩
    rw [Live, (fill_pure _ m.system.ground.pure).fill] at e
    exact e
  | lam _ ih =>
    cases x with
    | lam x =>
      obtain ⟨y, a, b⟩ := ih (T.lam.inj h)
      exact ⟨_, .lam a, congrArg T.lam b⟩
    | atom | var | app => contradiction
  | left e ih =>
    cases x with
    | atom =>
      cases (T.app.inj h).1
      exact (e.not_normal m.ready.1.pure m.ready.2).elim
    | app x u =>
      obtain ⟨a, b⟩ := T.app.inj h
      obtain ⟨y, v, w⟩ := ih a
      exact ⟨_, .app v (.refl u), by rw [fill_app, w, ← b]⟩
    | lam | var => contradiction
  | right e ih =>
    cases x with
    | atom =>
      cases (T.app.inj h).2
      exact (e.not_normal m.ready.1.pure m.ready.2).elim
    | app u x =>
      obtain ⟨a, b⟩ := T.app.inj h
      obtain ⟨y, v, w⟩ := ih b
      exact ⟨_, .app (.refl u) v, by rw [fill_app, ← a, w]⟩
    | lam | var => contradiction

theorem Label.lift (m : Label) (e : Reduces plain (x.fill m.system.mark) q) :
    ∃ y, Reduces m.system x y ∧ y.fill m.system.mark = q := by
  have h := e.bind (S := Rewrite) Parallel.rewrites
  clear e
  generalize eq : x.fill m.system.mark = p at h
  induction h generalizing x with
  | refl => exact ⟨_, .refl, eq⟩
  | step k _ ih =>
    obtain ⟨y, g, hy⟩ := k.lift m eq.symm
    obtain ⟨z, r, hz⟩ := ih hy
    exact ⟨z, .step g r, hz⟩

end Joint.Heta
