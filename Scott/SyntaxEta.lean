module

public import Scott.SyntaxHead

@[expose] public section

/-! Parallel η-contraction and preservation of weak-head divergence. -/

namespace Scott

inductive EPar : T → T → Prop where
  | var {i} : EPar (.var i) (.var i)
  | lam {p q} : EPar p q → EPar (.lam p) (.lam q)
  | app {p p' q q'} : EPar p p' → EPar q q' → EPar (p ⬝ₜ q) (p' ⬝ₜ q')
  | eta {p q} : EPar p q → EPar (.lam (p.ren Nat.succ ⬝ₜ .var 0)) q

abbrev EtaRed := Steps EPar

variable {p q r s t u v b b' : T}

theorem T.shift_inj (h : p.ren Nat.succ = q.ren Nat.succ) : p = q := by
  simpa only [T.inst_ren_succ] using congrArg (fun t => t.inst (.var 0)) h

theorem T.sub_shift (p : T) (σ : Nat → T) :
    (p.ren Nat.succ).sub (up σ) = (p.sub σ).ren Nat.succ := by
  simp only [T.sub_ren, T.ren_sub, up_succ]

theorem T.ren_shift (p : T) (f : Nat → Nat) :
    (p.ren Nat.succ).ren (upRen f) = (p.ren f).ren Nat.succ := by
  simp only [T.ren_ren, upRen_succ]

theorem EPar.refl (p : T) : EPar p p := by
  induction p with
  | var => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ hp hq => exact .app hp hq

theorem EPar.red (e : EPar p q) : EtaRed p q := .single e

theorem EPar.ren (h : EPar p q) (f : Nat → Nat) : EPar (p.ren f) (q.ren f) := by
  induction h generalizing f with
  | var => exact .var
  | lam _ ih => exact .lam (ih _)
  | app _ _ hp hq => exact .app (hp f) (hq f)
  | eta _ ih =>
    rw [T.ren_lam, T.ren_app, T.ren_var, upRen_zero, T.ren_shift]
    exact .eta (ih f)

theorem EPar.sub₂ (h : EPar p q) {σ τ : Nat → T} (e : ∀ i, EPar (σ i) (τ i)) :
    EPar (p.sub σ) (q.sub τ) := by
  induction h generalizing σ τ with
  | var => exact e _
  | lam _ ih =>
    apply EPar.lam
    apply ih
    intro i
    cases i with
    | zero => exact .var
    | succ i => exact (e i).ren _
  | app _ _ hp hq => exact .app (hp e) (hq e)
  | eta _ ih =>
    rw [T.sub_lam, T.sub_app, T.sub_var, up_zero, T.sub_shift]
    exact .eta (ih e)

theorem EPar.sub (h : EPar p q) (σ : Nat → T) : EPar (p.sub σ) (q.sub σ) :=
  h.sub₂ fun _ => .refl _

theorem EPar.inst (h : EPar b b') (g : EPar p q) : EPar (b.inst p) (b'.inst q) := by
  apply h.sub₂ (σ := ext p T.var) (τ := ext q T.var)
  intro i
  cases i
  · exact g
  · exact .var

/-- An η-contraction does not introduce a free variable. -/
theorem EPar.sub_fix (h : EPar p q) (σ : Nat → T) (e : p.sub σ = p) :
    q.sub σ = q := by
  induction h generalizing σ with
  | var => exact e
  | lam _ ih =>
    rw [T.sub_lam] at e ⊢
    exact congrArg T.lam (ih _ (T.lam.inj e))
  | app _ _ hp hq =>
    rw [T.sub_app] at e ⊢
    rw [hp _ (T.app.inj e).1, hq _ (T.app.inj e).2]
  | eta _ ih =>
    rw [T.sub_lam, T.sub_app, T.sub_shift] at e
    exact ih σ (T.shift_inj (T.app.inj (T.lam.inj e)).1)

theorem EPar.shift_inv (h : EPar (p.ren Nat.succ) q) :
    ∃ t, q = t.ren Nat.succ ∧ EPar p t := by
  let σ := fun i => (ext (.var 0) T.var i).ren Nat.succ
  have e (z : T) : z.sub σ = (z.inst (.var 0)).ren Nat.succ :=
    (T.ren_sub _ _ _).symm
  refine ⟨q.inst (.var 0), ?_, ?_⟩
  · rw [← e]
    exact (h.sub_fix σ (by rw [e, T.inst_ren_succ])).symm
  · simpa only [T.inst_ren_succ] using h.inst (EPar.refl (.var 0))

theorem EPar.body_inv (h : EPar (p.ren Nat.succ ⬝ₜ .var 0) q) :
    ∃ t, q = t.ren Nat.succ ⬝ₜ .var 0 ∧ EPar p t := by
  cases h with
  | app hp hq =>
    cases hq
    obtain ⟨t,rfl,h⟩ := hp.shift_inv
    exact ⟨t,rfl,h⟩

/-- Simulate a weak-head step under η expansion.
An expanded function in head position first consumes the supplied argument. -/
theorem EPar.head_app (e : EPar p q) (d : EPar u v) (h : H (q ⬝ₜ v) t) :
    ∃ w, Hs (p ⬝ₜ u) w ∧ EPar w t := by
  induction e generalizing u v t with
  | var => cases h with | left h => cases h
  | lam e =>
    cases h with
    | root => exact ⟨_, H.root.hs, e.inst d⟩
    | left h => cases h
  | app _ f ih _ =>
    cases h with
    | left h =>
      obtain ⟨w, hw, ew⟩ := ih f h
      exact ⟨_, hw.left _, .app ew d⟩
  | @eta a b e ih =>
    obtain ⟨w, hw, ew⟩ := ih d h
    refine ⟨w, .step .root ?_, ew⟩
    simpa only [T.inst, T.sub_app, T.sub_var, ext_zero, T.sub_ren, ext_succ, T.sub_id] using hw

theorem NoHeadLam.epar (h : NoHeadLam p) (e : EPar p q) : NoHeadLam q := by
  intro b g
  generalize he : T.lam b = t at g
  induction g generalizing p with
  | refl =>
    subst_vars
    cases e <;> exact h _ .refl
  | step d _ ih =>
    cases e with
    | var => cases d
    | lam | eta => exact h _ .refl
    | app e f =>
      obtain ⟨w, hw, ew⟩ := e.head_app f d
      exact ih (h.hs hw) ew he

theorem NoHeadLam.eta (h : NoHeadLam p) (e : EtaRed p q) : NoHeadLam q := by
  induction e with
  | refl => exact h
  | step e _ ih => exact ih (h.epar e)

theorem EtaRed.lam (h : EtaRed p q) : EtaRed (.lam p) (.lam q) :=
  h.map T.lam (fun e => .lam e)

theorem EtaRed.app (h : EtaRed p q) (g : EtaRed u v) : EtaRed (p ⬝ₜ u) (q ⬝ₜ v) :=
  Steps.trans (h.map (· ⬝ₜ u) (fun e => EPar.app e (.refl _)))
    (g.map (q ⬝ₜ ·) (fun e => EPar.app (.refl _) e))

theorem EtaRed.inst (h : EtaRed p q) (g : EtaRed u v) : EtaRed (p.inst u) (q.inst v) :=
  Steps.trans (h.map (fun b => b.inst u) (fun e => EPar.inst e (.refl _)))
    (g.map (q.inst ·) (fun e => EPar.inst (.refl _) e))

theorem EtaRed.eta (p : T) : EtaRed (.lam (p.ren Nat.succ ⬝ₜ .var 0)) p :=
  .single (.eta (.refl _))

theorem EPar.diamond (h : EPar p q) (e : EPar p u) :
    ∃ v, EPar q v ∧ EPar u v := by
  induction h generalizing u with
  | var =>
    cases e
    exact ⟨_,.var,.var⟩
  | app _ _ hp hq =>
    cases e with
    | app a b =>
      obtain ⟨_, ha, ha'⟩ := hp a
      obtain ⟨_, hb, hb'⟩ := hq b
      exact ⟨_, .app ha hb, .app ha' hb'⟩
  | lam e₀ ih =>
    cases e with
    | lam f =>
      obtain ⟨_, ha, hb⟩ := ih f
      exact ⟨_, .lam ha, .lam hb⟩
    | eta f =>
      obtain ⟨_,ha,hb⟩ := ih (.app (f.ren Nat.succ) .var)
      obtain ⟨a,rfl,_⟩ := e₀.body_inv
      obtain ⟨b,rfl,hb'⟩ := hb.body_inv
      obtain ⟨c,hc,ha'⟩ := ha.body_inv
      have eq : b = c := T.shift_inj (T.app.inj hc).1
      subst c
      exact ⟨_, .eta ha', hb'⟩
  | @eta a b f ih =>
    generalize he : T.lam (a.ren Nat.succ ⬝ₜ .var 0) = t at e
    cases e with
    | var | app => cases he
    | lam g =>
      cases he
      obtain ⟨_,rfl,g'⟩ := g.body_inv
      obtain ⟨_, ha, hb⟩ := ih g'
      exact ⟨_, ha, .eta hb⟩
    | eta g =>
      have eq := T.shift_inj (T.app.inj (T.lam.inj he)).1
      subst_vars
      exact ih g

end Scott
