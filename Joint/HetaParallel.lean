import Joint.HetaTheory

/-!
# Parallel βη-reduction with collapse

The same rules cover ordinary terms and terms containing a marker. A marker
abbreviates a closed term and may expand by one designated contraction.
Solvability is always tested after erasing the marker.
-/

namespace Joint.Heta

open HOmega HOmega.Encoding HOmega.T

structure System where
  mark : T
  body : Option T
  ground : mark.Ground
  valid : Valid body
  expand : ∀ b, body = some b → One none mark (b.fill mark)

def plain : System := ⟨I, none, I_ground, valid_none, by intro _ h; cases h⟩

def Live (c : System) (p : T) := HeadRun (p.fill c.mark) []

variable {c : System} {p q x y z : T}

theorem Live.left (h : Live c (p ⬝ q)) : Live c p := by
  cases h with
  | push e => exact e.empty

theorem Live.body (h : Live c (.lam p)) : Live c p := by
  cases h with
  | lam e => exact e

theorem Live.normal (hp : p.Pure) (nf : NF p) : Live c p := by
  rw [Live, hp.fill]
  exact nf.bnf.headRun [] (by simp)

theorem Live.variable (c : System) (i : Nat) : Live c (.var i) := HeadRun.var

theorem Live.unsub {σ : Nat → T} (h : Live c (p.sub σ)) : Live c p := by
  rw [Live, fill_sub _ _ c.ground.closed] at h
  exact HeadRun.unsub (s := fun i => (σ i).fill c.mark) (x := p.fill c.mark)
    (l := []) (r := []) h

theorem Live.unren {f : Nat → Nat} (h : Live c (p.ren f)) : Live c p := by
  have e := sub_ren p f T.var
  rw [sub_id] at e
  rw [e] at h
  exact h.unsub

inductive Parallel (c : System) : T → T → Prop
  | atom : Parallel c .atom .atom
  | delta {b} : c.body = some b → Parallel c .atom b
  | var {i} : Parallel c (.var i) (.var i)
  | lam {b b'} : Parallel c b b' → Parallel c (.lam b) (.lam b')
  | app {p p' q q'} : Parallel c p p' → Parallel c q q' → Parallel c (p ⬝ q) (p' ⬝ q')
  | beta {b b' u u'} :
      Parallel c b b' → Parallel c u u' → Parallel c (.lam b ⬝ u) (b'.inst u')
  | eta {p p'} : Parallel c p p' → Parallel c (.lam (p.ren Nat.succ ⬝ .var 0)) p'
  | collapse {p : T} : ¬Live c p → Parallel c p omegaT

namespace Parallel

theorem refl (x : T) : Parallel c x x := by
  induction x with
  | atom => exact .atom
  | var => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ a b => exact .app a b

theorem of_one (h : One c.body p q) : Parallel c p q := by
  induction h with
  | delta e => exact .delta e
  | beta => exact .beta (.refl _) (.refl _)
  | eta => exact .eta (.refl _)
  | lam _ ih => exact .lam ih
  | left _ ih => exact .app ih (.refl _)
  | right _ ih => exact .app (.refl _) ih

/-- Erasing a parallel step gives an equation in the ordinary theory. -/
theorem erase (h : Parallel c p q) : Heta (p.fill c.mark) (q.fill c.mark) := by
  have pure (u : T) := fill_pure u c.ground.pure
  induction h with
  | atom | var => exact .refl (pure _)
  | delta e => exact Heta.one (c.expand _ e) c.ground.pure
  | lam _ ih => exact .lam ih
  | app _ _ a b => exact .app a b
  | beta _ _ a b =>
    rw [fill_inst _ _ c.ground.closed]
    exact (Heta.app (.lam a) b).trans (.beta (pure _) (pure _))
  | eta _ ih =>
    rw [fill_lam, fill_app, fill_ren _ _ c.ground.closed, fill_var]
    exact (Heta.eta (pure _)).trans ih
  | collapse e =>
    rw [omegaT_ground.pure.fill]
    exact .uns (pure _) omegaT_ground.pure (noHead_iff.mpr e) noHead_omega

theorem live_iff (h : Parallel c p q) : Live c p ↔ Live c q :=
  ⟨h.erase.symm.head_back, h.erase.head_back⟩

theorem ren (h : Parallel c x y) (f : Nat → Nat) : Parallel c (x.ren f) (y.ren f) := by
  induction h generalizing f with
  | atom => exact .atom
  | delta e =>
    rw [(c.valid _ e).ren f]
    exact .delta e
  | var => exact .var
  | lam _ ih => exact .lam (ih _)
  | app _ _ ih ik => exact .app (ih _) (ik _)
  | beta _ _ ih ik =>
    rw [ren_inst]
    exact .beta (ih _) (ik _)
  | eta _ ih =>
    simp only [ren_lam, ren_app, ren_var, upRen_zero, ren_ren]
    simpa only [ren_ren] using! Parallel.eta (ih f)
  | collapse e =>
    rw [omegaT_ground.closed.ren]
    exact .collapse fun a => e a.unren

theorem sub (h : Parallel c x y) {σ τ : Nat → T} (e : ∀ i, Parallel c (σ i) (τ i)) :
    Parallel c (x.sub σ) (y.sub τ) := by
  have lift {s t : Nat → T} (a : ∀ i, Parallel c (s i) (t i)) (i : Nat) :
      Parallel c (up s i) (up t i) := by
    cases i with
    | zero => exact .var
    | succ j => exact (a j).ren Nat.succ
  induction h generalizing σ τ with
  | atom => exact .atom
  | delta e' =>
    rw [(c.valid _ e').sub τ]
    exact .delta e'
  | var => exact e _
  | lam _ ih => exact .lam (ih (lift e))
  | app _ _ ih ik => exact .app (ih e) (ik e)
  | beta _ _ ih ik =>
    rw [sub_inst]
    exact .beta (ih (lift e)) (ik e)
  | eta _ ih =>
    simp only [sub_lam, sub_app, sub_var, up_zero, sub_ren]
    simpa only [ren_sub] using! Parallel.eta (ih e)
  | collapse a =>
    rw [omegaT_ground.closed.sub]
    exact .collapse fun b => a b.unsub

theorem inst (h : Parallel c x y) (a : Parallel c p q) :
    Parallel c (x.inst p) (y.inst q) := by
  apply h.sub (σ := ext p T.var) (τ := ext q T.var)
  rintro (_|i)
  · exact a
  · exact .var

theorem pure (h : Parallel c x y) (hx : x.Pure) : y.Pure := by
  induction h with
  | atom | delta => contradiction
  | var => trivial
  | lam _ ih => exact ih hx
  | app _ _ ih ik => exact ⟨ih hx.1, ik hx.2⟩
  | beta _ _ ih ik => exact (ih hx.1).inst (ik hx.2)
  | eta _ ih => exact ih ((pure_ren _ _).mp hx.1)
  | collapse => exact omegaT_ground.pure

end Parallel

abbrev Reduces (c : System) := Steps (Parallel c)

namespace Reduces

theorem lam (h : Reduces c x y) : Reduces c (.lam x) (.lam y) :=
  h.map T.lam Parallel.lam

theorem left (h : Reduces c x y) (u : T) : Reduces c (x ⬝ u) (y ⬝ u) :=
  h.map (· ⬝ u) fun e => .app e (.refl _)

theorem right (h : Reduces c x y) (u : T) : Reduces c (u ⬝ x) (u ⬝ y) :=
  h.map (u ⬝ ·) fun e => .app (.refl _) e

theorem app (h : Reduces c x y) (k : Reduces c p q) : Reduces c (x ⬝ p) (y ⬝ q) :=
  (h.left _).trans (k.right _)

theorem ordinary (h : Red c.body x y) : Reduces c x y :=
  h.bind fun e => .single (.of_one e)

theorem beta (h : BetaRed x y) : Reduces c x y := ordinary (upgrade h)

theorem live_iff (h : Reduces c x y) : Live c x ↔ Live c y := by
  induction h with
  | refl => exact Iff.rfl
  | step e _ ih => exact e.live_iff.trans ih

theorem pure (h : Reduces c x y) (hx : x.Pure) : y.Pure := by
  induction h with
  | refl => exact hx
  | step e _ ih => exact ih (e.pure hx)

end Reduces
end Joint.Heta
