import HOmega.Model
import HOmega.Solvability

namespace HOmega

variable {p q u : T} {l r : List T} {σ : Nat → T}

/-- Absence of a β head normal form, with free variables permitted. -/
def NoHead (p : T) := ¬ ∃ t, BetaRed p t ∧ HNF t

private theorem head_spine (h : HeadRun p (l ++ r)) : HeadRun (spine p l) r := by
  induction l generalizing p with
  | nil => exact h
  | cons _ _ ih => exact ih (.push h)

private theorem head_normal (h : HNF p) : HeadRun p [] := by
  obtain ⟨k,b,l,e,rfl⟩ := h
  induction k with
  | zero =>
    apply head_spine
    rcases e with rfl|⟨i,rfl⟩
    · exact .atom
    · exact .var
  | succ _ ih => exact .lam ih

theorem NoHead.sub (h : NoHead p) (σ : Nat → T) : NoHead (p.sub σ) := by
  rintro ⟨t,e,n⟩
  have a := (head_normal n).back e.red
  have k := HeadRun.unsub (x := p) (l := []) (r := []) (s := σ) a
  exact h k.beta_head

theorem NoHead.uns (h : NoHead p) : ¬ Sol p := fun e => h e.headRun.beta_head

theorem OpenModel.uns_head {R : T → T → Prop} (m : OpenModel R)
    (hp : p.Pure) (hq : q.Pure) (a : NoHead p) (b : NoHead q) : R p q :=
  m.sound (OpenEq.uns H.model hp hq (fun τ _ => (a.sub τ).uns) (fun τ _ => (b.sub τ).uns))

/-- Open β-congruence with sensibility and the ω-rule only on closed pairs. -/
inductive OpenH : T → T → Prop
  | refl {p : T} : p.Pure → OpenH p p
  | symm {p q : T} : OpenH p q → OpenH q p
  | trans {p q r : T} : OpenH p q → OpenH q r → OpenH p r
  | app {p q u v : T} : OpenH p q → OpenH u v → OpenH (p ⬝ u) (q ⬝ v)
  | lam {p q : T} : OpenH p q → OpenH (.lam p) (.lam q)
  | beta {b u : T} : b.Pure → u.Pure → OpenH (.lam b ⬝ u) (b.inst u)
  | uns {p q : T} : p.Pure → q.Pure → NoHead p → NoHead q → OpenH p q
  | omega {p q : T} : p.Ground → q.Ground →
      (∀ x : T, x.Ground → OpenH (p ⬝ x) (q ⬝ x)) → OpenH p q

namespace OpenH

private theorem pure_up (h : ∀ i, (σ i).Pure) : ∀ i, (up σ i).Pure := by
  rintro (_|i)
  · trivial
  · exact (h i).ren _

theorem sub (h : OpenH p q) (e : ∀ i, (σ i).Pure) : OpenH (p.sub σ) (q.sub σ) := by
  induction h generalizing σ with
  | refl hp => exact .refl (hp.sub e)
  | symm _ ih => exact .symm (ih e)
  | trans _ _ ih ik => exact .trans (ih e) (ik e)
  | app _ _ ih ik => exact .app (ih e) (ik e)
  | lam _ ih => exact .lam (ih (pure_up e))
  | beta hb hu =>
    rw [T.sub_inst]
    exact .beta (hb.sub (pure_up e)) (hu.sub e)
  | uns hp hq a b => exact .uns (hp.sub e) (hq.sub e) (a.sub _) (b.sub _)
  | omega hp hq g _ =>
    rw [hp.closed.sub,hq.closed.sub]
    exact .omega hp hq g

theorem fill (h : OpenH p q) (c : T) : OpenH (c.fill p) (c.fill q) := by
  induction c with
  | atom => exact h
  | var i => exact .refl (p := .var i) trivial
  | lam _ ih => exact .lam ih
  | app _ _ a b => exact .app a b

theorem model : Model OpenH where
  refl h := .refl h.pure
  symm := OpenH.symm
  trans := OpenH.trans
  ctx h _ := h.fill _
  beta h := .beta h.pure.1 h.pure.2
  uns hp hq f g := .uns hp.pure hq.pure
    (fun e => f ((sol_iff_beta_hnf hp).mpr e))
    (fun e => g ((sol_iff_beta_hnf hq).mpr e))
  omega := OpenH.omega

theorem sound (h : OpenH p q) : OpenEq H p q := by
  have m := H.model.open_model
  induction h with
  | refl hp => exact m.refl hp
  | symm _ ih => exact m.symm ih
  | trans _ _ ih ik => exact m.trans ih ik
  | app _ _ ih ik => exact m.app ih ik
  | lam _ ih => exact m.lam ih
  | beta hb hu => exact m.beta hb hu
  | uns hp hq a b => exact m.uns_head hp hq a b
  | omega hp hq _ ih => exact m.omega hp.pure hq.pure ih

private theorem unbind (hp : p.Pure) (hq : q.Pure) (h : OpenH (.lam p) (.lam q)) :
    OpenH p q := by
  let lift := fun i => T.var (i+1)
  have hl : ∀ i, (lift i).Pure := fun _ => trivial
  have drop (b : T) (hb : b.Pure) : OpenH ((T.lam b).sub lift ⬝ .var 0) b := by
    have e : ext (.var 0) lift = T.var := by funext i; cases i <;> rfl
    have a := OpenH.beta (u := .var 0) (hb.sub (pure_up hl)) trivial
    rw [T.inst_up,e,T.sub_id] at a
    exact a
  exact (drop p hp).symm.trans (((h.sub hl).app (.refl (p := .var 0) trivial)).trans (drop q hq))

private theorem recover (n : Nat) (h : OpenEq H p q) (hp : p.Scoped n) (hq : q.Scoped n) :
    OpenH p q := by
  induction n generalizing p q with
  | zero => exact model.sound ((OpenEq.closed_iff ⟨hp,h.1⟩ ⟨hq,h.2.1⟩).mp h)
  | succ n ih => exact unbind h.1 h.2.1 (ih (H.model.open_model.lam h) hp hq)

theorem iff_instances : OpenH p q ↔ OpenEq H p q := by
  refine ⟨sound, fun h => ?_⟩
  obtain ⟨n,hp⟩ := p.scope_bound
  obtain ⟨m,hq⟩ := q.scope_bound
  exact recover (max n m) h (hp.mono (Nat.le_max_left ..)) (hq.mono (Nat.le_max_right ..))

theorem open_model : OpenModel OpenH := by
  have e : OpenH = OpenEq H := by funext a b; exact propext iff_instances
  exact e.symm ▸ H.model.open_model

theorem least : OpenH p q ↔ ∀ R, OpenModel R → R p q := iff_instances.trans H.open_iff

theorem closed_iff (hp : p.Ground) (hq : q.Ground) : OpenH p q ↔ H p q :=
  iff_instances.trans (OpenEq.closed_iff hp hq)

end OpenH
end HOmega
